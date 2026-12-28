import sys
sys.path.insert(0, r"C:\Users\Lenovo\.gemini\antigravity\brain\cf1b6d0d-fde0-43c0-8f4b-616d04a7a849\scratch")
from test_width1_band_theorem import band1_W_knot
from check_W_true_498 import load_polys, D

def corner_and_run_stats(w):
    L = len(w)
    i0 = next(i for i in range(L) if w[i] != w[i-1])
    wr = w[i0:] + w[:i0]
    runs = []
    for ch in wr:
        if runs and runs[-1][0] == ch: runs[-1][1] += 1
        else: runs.append([ch, 1])
    C = len(runs)
    N1 = sum(1 for _, l in runs if l == 1)
    surplus_ge3 = sum(l - 2 for _, l in runs if l >= 3)
    assert 2 * C - L == N1 - surplus_ge3
    return C, N1, surplus_ge3

test_words = [
    ("L=12 max (unknot)", "eeeenuwwwwsd"),
    ("L=14 max (unknot)", "eeneeuswwnwwsd"),
    ("L=16 max (unknot)", "eeennnwussddwwus"),
    ("L=18 max (unknot)", "eeennwwwsueeddwwsu"),
    ("L=22 max (unknot)", "dsseunednnuusssdennwww"),
    ("3_1 (L=24)",        "wwwdsseennnuusswdddeeuun"),
    ("3_1 flipped(L=24)", "wnuuessdeeuuwwwdseennddw"),
]

polys = dict(load_polys(r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\lattice_conjecture\data\min_L_plus_C.txt"))
for k in ("4_1", "5_1", "8_19", "9_1", "9_31", "9_40", "10_64", "10_77", "10_125"):
    if k in polys: test_words.append((k, polys[k]))

print(f"{'Name':20s} {'L':>3s} {'C':>3s} {'N1':>3s} {'S>=3':>4s} {'2C-L':>5s} | {'MEAN4':>6s} {'4*Save':>6s} {'4Save-(2C-L)':>12s} | {'BEST4':>6s}")
for name, w in test_words:
    L = len(w)
    C, N1, s3 = corner_and_run_stats(w)
    res = [band1_W_knot(w, a) for a in range(3)]
    mean4 = sum(r[0] for r in res)
    best4 = sum(r[1] for r in res)
    base  = 0.5 * (L + C)
    save4 = 4.0 * (base - mean4) # Note: MEAN4 <= 3L/4 - kappa  <=>  4*Save - (2C - L) >= 4*kappa? WAIT: CHECK FACTOR OF 2!!
    # Check algebra:
    #   base - Save = (L + C)/2 - Save <= 3L/4 - kappa
    #   <=> Save >= (2C - L)/4 + kappa
    #   <=> 4 * Save >= (2C - L) + 4 * kappa!!
    diff = save4 - (2 * C - L)
    assert abs((0.75 * L - mean4) - diff / 4.0) < 1e-9
    print(f"{name:20s} {L:3d} {C:3d} {N1:3d} {s3:4d} {2*C-L:5d} | {mean4:6.2f} {save4:6.2f} {diff:+12.2f} | {best4:6.2f}")

# Check minimum of 4*Save - (2C - L) over ALL 249 knots in polygons.txt and min_L_plus_C.txt!
for label, pth in [
    ("polygons.txt", r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\arc_index\polygons.txt"),
    ("min_L_plus_C.txt", r"C:\Users\Lenovo\.gemini\antigravity\scratch\-K-NOT_THEORY\lattice_conjecture\data\min_L_plus_C.txt"),
]:
    all_p = load_polys(pth)
    min_diff = 1e9; worst_k = None
    for name, w in all_p:
        L = len(w); C, N1, s3 = corner_and_run_stats(w)
        mean4 = sum(band1_W_knot(w, a)[0] for a in range(3))
        save4 = 4.0 * (0.5 * (L + C) - mean4)
        diff = save4 - (2 * C - L)
        if diff < min_diff:
            min_diff = diff; worst_k = (name, L, C, N1, s3, round(save4, 2), round(diff, 2))
    print(f"\n[{label}] Minimum of 4*Save - (2C - L) across all 249 knots: {min_diff:+.2f} at {worst_k}  (>= +8.00 proves L >= 4*alpha + 4!)")
