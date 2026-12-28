"""Emit the 21 full-slice modules (and 5 corners modules) into OUTDIR and print the build order."""
import sys, subprocess
out = sys.argv[1]
import os
G = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'genK.py')
counts = {0: [552, 609, 629, 626, 626, 598, 562, 543, 523], 1: [331, 376, 425, 454, 464, 454, 429, 449],
          2: [331, 376, 425, 454, 464, 454, 429, 449], 4: [603, 681, 751, 812, 863, 849, 841, 840, 774, 833],
          5: [380, 443, 503, 558, 600, 635, 648, 648, 664]}
bounds = {(0,0): (115,1812), (1,0): (115,1893), (1,1): (116,2113), (1,2): (116,2335), (1,3): (117,2557),
          (1,4): (118,2778), (2,0): (115,1893), (2,1): (117,2115), (2,2): (118,2339), (2,3): (120,2563),
          (2,4): (121,2787), (4,0): (138,2142), (4,1): (140,2365), (4,2): (143,2590), (4,3): (145,2815),
          (4,4): (148,3041), (5,0): (142,2146), (5,1): (145,2369), (5,2): (147,2595), (5,3): (150,2820),
          (5,4): (152,3045)}
P = {0: 700, 1: 700, 2: 700, 4: 200, 5: 200}
ceil8 = lambda v: -(-v // 8) * 8
order = []
for sh in (0, 1, 2, 4, 5):
    c = ','.join(map(str, counts[sh]))
    order.append(subprocess.run(['python3', '-I', '-B', G, 'corners', out, str(sh), str(P[sh]), c],
                                capture_output=True, text=True, check=True).stdout.strip())
    for m in ([0] if sh == 0 else range(5)):
        lt, ls = bounds[(sh, m)]
        heavy = sh >= 4 and m >= 1
        run = 200 if heavy else 700
        order.append(subprocess.run(['python3', '-I', '-B', G, 'slice', out, str(sh), str(m), '0', str(8 - m),
                                     str(ceil8(lt + 2)), str(ceil8(ls + 2)), str(run), str(P[sh]), c, str(6 if heavy else 12)],
                                    capture_output=True, text=True, check=True).stdout.strip())
print(' '.join(order))
