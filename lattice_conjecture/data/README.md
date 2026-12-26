# Data
| File | Content |
|---|---|
| `polygons_1295.txt` | name, alpha, word: 1295 polygons. The 249 table polygons, longer random polygons of small knots, some unknots and dense cycles (`ham`). Not shortest in general; the same name occurs many times |
| `W_table.csv` | for the 249 table polygons: L, C and the least cost W for each axis (linear programs, floating point) |
| `min_L_plus_C.txt` | search for the least L + C (`minX`), 249 knots: name, alpha, L, C, L + C - 6 alpha - 6, length saved, word |
| `min_corners_short_run.txt` | search for the least C at the table length (`minC`): name, alpha, L, C at the start, least C found, length saved, word |
| `min_corners_long_run.txt` | the same, 90 seconds each, for the 7 knots left over by the short run |

Letters: e, w = +x, -x; n, s = +y, -y; u, d = +z, -z.
The table with 801 knots is `../experiments/inv.csv`; the 249 words are in `../../arc_index/polygons.txt`.
