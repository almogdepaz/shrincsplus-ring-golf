"""Measure prefix work at the endpoints for the DeepLargeClosure estimate."""
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeLarge as large


def instrument(path):
    code = Path(large.fold.__file__).with_suffix('.cpp').read_text()
    # Append three counters after the public row fields.
    for pattern,replacement in [
        ('struct Date {', 'long long visits = 0;\nstruct Date {'),
        ('Weight value = base * rate;', '++visits; Weight value = base * rate;'),
        ('Layer current = row.initial(), next;',
         'visits = 0; long long count = 0, peak = 0; Layer current = row.initial(), next;'),
        ('next.clear();',
         'next.clear(); count += current.size(); peak = std::max(peak,(long long)current.size());'),
        ('  profiles(out);\n}',
         '  profiles(out); std::cout << count << " " << peak << " " << visits;\n}'),
    ]:
        assert code.count(pattern) == 1
        code = code.replace(pattern,replacement)
    source = path.with_suffix('.cpp')
    source.write_text(code)
    flags = ['-isystem','/opt/homebrew/include'] if Path('/opt/homebrew/include/boost').is_dir() else []
    subprocess.run([*shlex.split(os.getenv('CXX','c++')), '-std=c++17','-O3',
                    *flags,source,'-o',path],check=True)


def run():
    weights = large.early.weights()
    keys = [(k,n,j) for n in (29,37,45) for k in range(3) for j in (36,43)]
    ws = {(True,k,n):weights[16<<k,n] for k,n,j in keys}
    specs = [large.guard.spec_for(key,ws) for key in keys]
    states = peak = edges = 0
    with tempfile.TemporaryDirectory() as tmp:
        program = Path(tmp)/'sample'
        instrument(program)
        rows = large.fold.generate(program,specs,centers=True)
        for spec,raw in zip(specs,rows,strict=True):
            data,num,big,work = raw.rsplit(None,3)
            large.guard.decode(spec,data)
            states += int(num)
            peak = max(peak,int(big))
            edges += int(work)
            print(spec,num,big,work,flush=True)
    print(states,peak,edges)
    assert (states,peak,edges) == (11242397,375187,386936851)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    run()
