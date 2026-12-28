"""Independently close all 408 pruned prefixes. See DeepJointCensus.md."""
import hashlib
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeLarge as large

# Retain the public evaluator up to the last input layer. Use its rank
# oracle but neither Date::advance nor Date::finish at the last date.
CLOSE = r"""
using namespace prefix;
int main() {
  init_choose();
  int sizes[] = {255, 255, 1445, 2025};
  for (int i = 0; i < 4; ++i) banks[i].read(sizes[i]);
  int u, n, j, cut;
  while (std::cin >> u >> n >> j >> cut) {
    Task row(u,n,j,true);
    Layer current = row.initial();
    Profiles unused;
    for (int t = 0; t <= j; ++t) {
      Date step(row,t);
      Layer next;
      Weight lost = 0;
      for (const auto &[id, w] : current) {
        bool pending = (id >> 12) & 1;
        if (w < (Weight(1) << cut)) {
          lost += w * (pending ? 5 : 1);
        } else if (t < j) {
          step.advance(id,w,next,unused);
        } else {
          int k = (id >> 16) & 255, a = (id >> 4) & 255, f = id & 15;
          require(k + 2 * pending <= a && a <= n);
          Marks marks = Marks::unpack(id >> 24);
          Word masks = marks.retired, bit = Word(1) << (j % 4);
          if (k > 3) masks = merge(masks,marks.active);
          else {
            for (int i = 0; i < k; ++i) {
              masks = insert(masks,bit | (marks.active & 15));
              marks.active >>= 4;
            }
            require(!marks.active);
          }
          Weight product = w * banks[3].quote(masks,bit);
          Weight denom = Weight(1) << (50+k);
          auto charge = [&](int factor) -> Weight {
            Weight v = product * factor;
            return v / denom + (v % denom != 0 ? 1 : 0);
          };
          // Compact only after rounding. Modes zero and one stay at k.
          int key = (a*(n+1) + k)*16 + (k || pending ? f | 8 : f);
          if (!pending) next[key] += charge(4);
          else {
            next[key] += charge(f & 8 ? 12 : 3);
            Weight other = charge(f & 8 ? 3 : 1);
            next[key] += other;
            next[key+16] += other;
          }
        }
      }
      current.swap(next);
      std::cout << lost << ' ';
    }
    for (const auto &[id,w] : current)
      if (w) std::cout << id << ' ' << w << ' ';
    std::cout << std::endl;
  }
  return !std::cin.eof();
}
"""


def close(n, j, raw):
    """Evaluate each Lean compatibility predicate, with and without c."""
    values = list(map(int, raw.split()))
    assert len(values) >= j + 1 and min(values) >= 0
    drops = values[:j+1]
    joint = [0] * (8*(n+1)**2)
    profile = [0] * (8*(n+1))
    incoming = outgoing = 0
    for key, w in zip(values[j+1::2], values[j+2::2], strict=True):
        pair, f = divmod(key, 16)
        a, c = divmod(pair, n+1)
        assert c <= a <= n
        incoming += w
        x = int(bool(f & 8) or c != 0)
        y, z = f//4 % 2, f//2 % 2
        low = x + y + (z if j % 4 == 0 else 0)
        high = x + y + z
        extra = (f % 2) if j % 4 == 0 else 0
        for h in range(4):
            for m in range(2):
                if min(a, low) <= h <= min(a, high) and m <= min(extra, a-h):
                    outgoing += w
                    pos = 8*a + 2*h + m
                    profile[pos] += w
                    joint[8*(n+1)*c + pos] += w
    assert incoming <= outgoing <= 2*incoming
    assert [sum(joint[i::len(profile)]) for i in range(len(profile))] == profile
    return " ".join(map(str, drops+joint)) + " \n"


def run():
    fold = large.fold
    fold.validate_sources()
    weights = large.early.weights()
    ws = {(True,k,n): weights[u,n] for k,u in enumerate(large.deep.WIDTH)
          for n in range(29,46)}
    specs = [large.guard.spec_for((k,n,j),ws)
             for n in range(29,46) for k in range(3) for j in range(36,44)]
    source = Path(fold.__file__).with_suffix(".cpp").read_text()
    code, main = source.split("int main() {")
    assert main.strip().startswith("using namespace prefix;")
    digest = hashlib.sha256()
    with tempfile.TemporaryDirectory() as tmp:
        program = Path(tmp) / "joint"
        compiler = shlex.split(os.environ.get("CXX", "c++"))
        if Path("/opt/homebrew/include/boost").is_dir():
            compiler.extend(["-isystem", "/opt/homebrew/include"])
        subprocess.run([*compiler, "-std=c++17", "-O3", "-x", "c++", "-", "-o", program],
                       input=code+CLOSE, text=True, check=True)
        with subprocess.Popen([program], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              text=True) as proc:
            proc.stdin.write(fold.header())
            for i, spec in enumerate(specs, 1):
                proc.stdin.write(" ".join(map(str, spec)) + "\n")
                proc.stdin.flush()
                _, n, j, _ = spec
                result = close(n, j, proc.stdout.readline())
                large.guard.decode(spec, result)
                digest.update(result.encode())
                if i % 24 == 0:
                    print("Joint rows", i, flush=True)
            proc.stdin.close()
            assert proc.wait() == 0
    print("Joint output", digest.hexdigest())
    assert len(specs) == 408
    assert digest.hexdigest() == "99a8bed1ddc2cc5e4c68e8559d7111d612ff74d9fea196ad3d2b2a80fde23c4a"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    run()
