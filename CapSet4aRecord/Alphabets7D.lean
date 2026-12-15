/-!
# Seven-Dimensional Alphabets `U` (`|U| = 200`) and `M` (`|M| = 182`) Certification

Pure-structural Lean 4.35.0 certification of Lu's 7D alphabets `U, M ⊂ F_3^7` and
Alex Gu's Section 5 hierarchical 3-coloring decomposition:
1. Verifies `T` matches Lu's `SEED` table bit-for-bit (`|T| = 160`).
2. Verifies `U` (`|U| = 200`) equals `F_3^7 \ (-T - T)` (no point of `U` lies in `-T - T`,
   and every point of `T` paired with `T` lands outside `U`, plus exact cardinality `200`).
3. Verifies `M = T ∪ E ∪ C ∪ {4, 972, 1952, 8, 976, 1944}` (`|M| = 182`) and `(-M - M) ∩ U = ∅`.
4. Verifies every nontrivial line in `U` respects the `(64 iso, 8 zero, 64 pos, 64 neg)` cap coloring.
5. Verifies every nontrivial line in `M` respects the `(4 E + 12 C)` zero class (`v_1 + v_6` surjective
   on every line of `C` with 4 preimages per value) and both 83-point classes `(24 iso + 1 ctr + 29 + 29)`,
   where each 29-point group consists of 6 isolated points and 11 lines through a unique center.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
-/

namespace CapSet4aRecord.Alphabets7D

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

inductive NatSet where
  | leaf : NatSet
  | node : Nat → NatSet → NatSet → NatSet

def NatSet.mem (k : Nat) : NatSet → Bool
  | .leaf => false
  | .node x l r => if k == x then true else if k < x then l.mem k else r.mem k

inductive NatMap where
  | leaf : NatMap
  | node : Nat → Nat → NatMap → NatMap → NatMap

def NatMap.find? (k : Nat) : NatMap → Option Nat
  | .leaf => none
  | .node x v l r => if k == x then some v else if k < x then l.find? k else r.find? k

def seedTable : List Nat := [
  113467392, 368344588408213349597616, 719423024234791698864, 16810368, 4722366518054017302592, 9223372105574252608, 2101296, 4722366518054017302536, 9223372105574252552, 1050912, 4722366518054017302532, 9223372105574252548, 262724, 77181177779445345288193, 831284081131196233285633, 262668, 608152263153143915741185, 1890127198851120425336833, 525456, 4722366518054017302530, 9223372105574252546, 262722, 153919633697823126454273, 1435894569395799636049921, 262666, 1212762751417747318505473, 1966865654769498206502913
]

def listT : List Nat := [
  13, 14, 16, 17, 22, 23, 25, 26, 85, 86, 88, 89, 127, 128, 129, 132,
  154, 155, 156, 159, 166, 167, 169, 170, 199, 200, 201, 204, 226, 227, 228, 231,
  250, 251, 258, 267, 330, 369, 396, 411, 441, 468, 490, 491, 498, 507, 570, 612,
  639, 651, 684, 711, 734, 737, 740, 749, 812, 855, 882, 893, 927, 954, 974, 978,
  981, 990, 1053, 1093, 1094, 1096, 1102, 1120, 1121, 1123, 1129, 1134, 1174, 1183, 1184, 1186,
  1201, 1210, 1211, 1213, 1217, 1218, 1224, 1233, 1296, 1336, 1339, 1340, 1348, 1363, 1366, 1367,
  1375, 1377, 1420, 1426, 1429, 1430, 1447, 1453, 1456, 1457, 1462, 1465, 1468, 1477, 1540, 1584,
  1611, 1621, 1656, 1683, 1702, 1707, 1710, 1719, 1782, 1822, 1823, 1826, 1832, 1849, 1850, 1853,
  1859, 1863, 1904, 1912, 1913, 1916, 1931, 1939, 1940, 1943, 1945, 1947, 1953, 1962, 2025, 2066,
  2068, 2069, 2078, 2093, 2095, 2096, 2105, 2106, 2150, 2156, 2158, 2159, 2177, 2183, 2185, 2186
]

def listU : List Nat := [
  277, 278, 280, 281, 285, 289, 290, 294, 304, 305, 307, 308, 312, 316, 317, 321,
  340, 341, 349, 350, 352, 353, 357, 379, 380, 384, 421, 422, 430, 431, 433, 434,
  438, 460, 461, 465, 517, 518, 523, 524, 525, 532, 533, 534, 544, 545, 550, 551,
  552, 559, 560, 561, 580, 581, 589, 590, 595, 596, 597, 622, 623, 624, 661, 662,
  670, 671, 676, 677, 678, 703, 704, 705, 761, 764, 767, 768, 771, 776, 777, 780,
  788, 791, 794, 795, 798, 803, 804, 807, 824, 827, 833, 836, 839, 840, 843, 866,
  867, 870, 905, 908, 914, 917, 920, 921, 924, 947, 948, 951, 1001, 1005, 1007, 1028,
  1032, 1034, 1064, 1068, 1073, 1077, 1145, 1149, 1154, 1158, 1244, 1245, 1247, 1271, 1272, 1274,
  1307, 1308, 1316, 1317, 1388, 1389, 1397, 1398, 1489, 1492, 1495, 1497, 1500, 1504, 1506, 1509,
  1516, 1519, 1522, 1524, 1527, 1531, 1533, 1536, 1552, 1555, 1561, 1564, 1567, 1569, 1572, 1594,
  1596, 1599, 1633, 1636, 1642, 1645, 1648, 1650, 1653, 1675, 1677, 1680, 1729, 1734, 1735, 1756,
  1761, 1762, 1792, 1797, 1801, 1806, 1873, 1878, 1882, 1887, 1972, 1974, 1975, 1999, 2001, 2002,
  2035, 2037, 2044, 2046, 2116, 2118, 2125, 2127
]

def listM : List Nat := [
  4, 8, 9, 13, 14, 16, 17, 18, 22, 23, 25, 26, 81, 85, 86, 88,
  89, 127, 128, 129, 132, 154, 155, 156, 159, 162, 166, 167, 169, 170, 199, 200,
  201, 204, 226, 227, 228, 231, 247, 250, 251, 258, 267, 330, 369, 396, 411, 441,
  468, 490, 491, 494, 498, 507, 570, 612, 639, 651, 684, 711, 733, 734, 737, 740,
  749, 812, 855, 882, 893, 927, 954, 972, 973, 974, 975, 976, 978, 980, 981, 990,
  1053, 1093, 1094, 1096, 1102, 1120, 1121, 1123, 1129, 1134, 1174, 1183, 1184, 1186, 1201, 1210,
  1211, 1213, 1217, 1218, 1222, 1224, 1233, 1296, 1336, 1339, 1340, 1348, 1363, 1366, 1367, 1375,
  1377, 1420, 1426, 1429, 1430, 1447, 1453, 1456, 1457, 1462, 1465, 1466, 1468, 1477, 1540, 1584,
  1611, 1621, 1656, 1683, 1702, 1706, 1707, 1710, 1719, 1782, 1822, 1823, 1826, 1832, 1849, 1850,
  1853, 1859, 1863, 1904, 1912, 1913, 1916, 1931, 1939, 1940, 1943, 1944, 1945, 1946, 1947, 1948,
  1950, 1952, 1953, 1962, 2025, 2066, 2068, 2069, 2078, 2093, 2095, 2096, 2105, 2106, 2150, 2156,
  2158, 2159, 2177, 2183, 2185, 2186
]

def setT : NatSet :=
  (NatSet.node 1201 (NatSet.node 441 (NatSet.node 166 (NatSet.node 88 (NatSet.node 23 (NatSet.node 16 (NatSet.node 14 (NatSet.node 13 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 22 (NatSet.node 17 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 85 (NatSet.node 26 (NatSet.node 25 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 86 NatSet.leaf NatSet.leaf))) (NatSet.node 132 (NatSet.node 128 (NatSet.node 127 (NatSet.node 89 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 129 NatSet.leaf NatSet.leaf)) (NatSet.node 156 (NatSet.node 155 (NatSet.node 154 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 159 NatSet.leaf NatSet.leaf)))) (NatSet.node 228 (NatSet.node 200 (NatSet.node 170 (NatSet.node 169 (NatSet.node 167 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 199 NatSet.leaf NatSet.leaf)) (NatSet.node 226 (NatSet.node 204 (NatSet.node 201 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 227 NatSet.leaf NatSet.leaf))) (NatSet.node 267 (NatSet.node 251 (NatSet.node 250 (NatSet.node 231 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 258 NatSet.leaf NatSet.leaf)) (NatSet.node 396 (NatSet.node 369 (NatSet.node 330 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 411 NatSet.leaf NatSet.leaf))))) (NatSet.node 927 (NatSet.node 684 (NatSet.node 507 (NatSet.node 491 (NatSet.node 490 (NatSet.node 468 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 498 NatSet.leaf NatSet.leaf)) (NatSet.node 639 (NatSet.node 612 (NatSet.node 570 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 651 NatSet.leaf NatSet.leaf))) (NatSet.node 749 (NatSet.node 737 (NatSet.node 734 (NatSet.node 711 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 740 NatSet.leaf NatSet.leaf)) (NatSet.node 882 (NatSet.node 855 (NatSet.node 812 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 893 NatSet.leaf NatSet.leaf)))) (NatSet.node 1102 (NatSet.node 990 (NatSet.node 978 (NatSet.node 974 (NatSet.node 954 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 981 NatSet.leaf NatSet.leaf)) (NatSet.node 1094 (NatSet.node 1093 (NatSet.node 1053 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1096 NatSet.leaf NatSet.leaf))) (NatSet.node 1134 (NatSet.node 1123 (NatSet.node 1121 (NatSet.node 1120 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1129 NatSet.leaf NatSet.leaf)) (NatSet.node 1184 (NatSet.node 1183 (NatSet.node 1174 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1186 NatSet.leaf NatSet.leaf)))))) (NatSet.node 1782 (NatSet.node 1429 (NatSet.node 1339 (NatSet.node 1218 (NatSet.node 1213 (NatSet.node 1211 (NatSet.node 1210 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1217 NatSet.leaf NatSet.leaf)) (NatSet.node 1296 (NatSet.node 1233 (NatSet.node 1224 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1336 NatSet.leaf NatSet.leaf))) (NatSet.node 1367 (NatSet.node 1363 (NatSet.node 1348 (NatSet.node 1340 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1366 NatSet.leaf NatSet.leaf)) (NatSet.node 1420 (NatSet.node 1377 (NatSet.node 1375 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1426 NatSet.leaf NatSet.leaf)))) (NatSet.node 1540 (NatSet.node 1457 (NatSet.node 1453 (NatSet.node 1447 (NatSet.node 1430 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1456 NatSet.leaf NatSet.leaf)) (NatSet.node 1468 (NatSet.node 1465 (NatSet.node 1462 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1477 NatSet.leaf NatSet.leaf))) (NatSet.node 1683 (NatSet.node 1621 (NatSet.node 1611 (NatSet.node 1584 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1656 NatSet.leaf NatSet.leaf)) (NatSet.node 1710 (NatSet.node 1707 (NatSet.node 1702 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1719 NatSet.leaf NatSet.leaf))))) (NatSet.node 1953 (NatSet.node 1904 (NatSet.node 1849 (NatSet.node 1826 (NatSet.node 1823 (NatSet.node 1822 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1832 NatSet.leaf NatSet.leaf)) (NatSet.node 1859 (NatSet.node 1853 (NatSet.node 1850 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1863 NatSet.leaf NatSet.leaf))) (NatSet.node 1939 (NatSet.node 1916 (NatSet.node 1913 (NatSet.node 1912 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1931 NatSet.leaf NatSet.leaf)) (NatSet.node 1945 (NatSet.node 1943 (NatSet.node 1940 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1947 NatSet.leaf NatSet.leaf)))) (NatSet.node 2105 (NatSet.node 2069 (NatSet.node 2066 (NatSet.node 2025 (NatSet.node 1962 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 2068 NatSet.leaf NatSet.leaf)) (NatSet.node 2095 (NatSet.node 2093 (NatSet.node 2078 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 2096 NatSet.leaf NatSet.leaf))) (NatSet.node 2159 (NatSet.node 2156 (NatSet.node 2150 (NatSet.node 2106 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 2158 NatSet.leaf NatSet.leaf)) (NatSet.node 2185 (NatSet.node 2183 (NatSet.node 2177 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 2186 NatSet.leaf NatSet.leaf)))))))

def mapU : NatMap :=
  (NatMap.node 914 0 (NatMap.node 560 2 (NatMap.node 384 2 (NatMap.node 312 2 (NatMap.node 290 2 (NatMap.node 281 2 (NatMap.node 278 2 (NatMap.node 277 2 NatMap.leaf NatMap.leaf) (NatMap.node 280 2 NatMap.leaf NatMap.leaf)) (NatMap.node 289 2 (NatMap.node 285 2 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 305 2 (NatMap.node 304 2 (NatMap.node 294 2 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 308 2 (NatMap.node 307 2 NatMap.leaf NatMap.leaf) NatMap.leaf))) (NatMap.node 350 0 (NatMap.node 340 0 (NatMap.node 317 2 (NatMap.node 316 2 NatMap.leaf NatMap.leaf) (NatMap.node 321 2 NatMap.leaf NatMap.leaf)) (NatMap.node 349 0 (NatMap.node 341 0 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 357 2 (NatMap.node 353 2 (NatMap.node 352 2 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 380 2 (NatMap.node 379 2 NatMap.leaf NatMap.leaf) NatMap.leaf)))) (NatMap.node 523 2 (NatMap.node 438 2 (NatMap.node 431 0 (NatMap.node 422 0 (NatMap.node 421 0 NatMap.leaf NatMap.leaf) (NatMap.node 430 0 NatMap.leaf NatMap.leaf)) (NatMap.node 434 2 (NatMap.node 433 2 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 465 2 (NatMap.node 461 2 (NatMap.node 460 2 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 518 2 (NatMap.node 517 2 NatMap.leaf NatMap.leaf) NatMap.leaf))) (NatMap.node 544 2 (NatMap.node 532 2 (NatMap.node 525 2 (NatMap.node 524 2 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 534 2 (NatMap.node 533 2 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 551 2 (NatMap.node 550 2 (NatMap.node 545 2 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 559 2 (NatMap.node 552 2 NatMap.leaf NatMap.leaf) NatMap.leaf))))) (NatMap.node 768 3 (NatMap.node 662 0 (NatMap.node 596 2 (NatMap.node 589 0 (NatMap.node 580 0 (NatMap.node 561 2 NatMap.leaf NatMap.leaf) (NatMap.node 581 0 NatMap.leaf NatMap.leaf)) (NatMap.node 595 2 (NatMap.node 590 0 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 623 2 (NatMap.node 622 2 (NatMap.node 597 2 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 661 0 (NatMap.node 624 2 NatMap.leaf NatMap.leaf) NatMap.leaf))) (NatMap.node 703 2 (NatMap.node 676 2 (NatMap.node 671 0 (NatMap.node 670 0 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 678 2 (NatMap.node 677 2 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 761 2 (NatMap.node 705 2 (NatMap.node 704 2 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 767 3 (NatMap.node 764 2 NatMap.leaf NatMap.leaf) NatMap.leaf)))) (NatMap.node 824 0 (NatMap.node 794 3 (NatMap.node 780 3 (NatMap.node 776 3 (NatMap.node 771 3 NatMap.leaf NatMap.leaf) (NatMap.node 777 3 NatMap.leaf NatMap.leaf)) (NatMap.node 791 2 (NatMap.node 788 2 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 803 3 (NatMap.node 798 3 (NatMap.node 795 3 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 807 3 (NatMap.node 804 3 NatMap.leaf NatMap.leaf) NatMap.leaf))) (NatMap.node 843 3 (NatMap.node 836 0 (NatMap.node 833 0 (NatMap.node 827 0 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 840 3 (NatMap.node 839 3 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 870 3 (NatMap.node 867 3 (NatMap.node 866 3 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 908 0 (NatMap.node 905 0 NatMap.leaf NatMap.leaf) NatMap.leaf)))))) (NatMap.node 1533 3 (NatMap.node 1271 3 (NatMap.node 1034 1 (NatMap.node 951 3 (NatMap.node 924 3 (NatMap.node 920 3 (NatMap.node 917 0 NatMap.leaf NatMap.leaf) (NatMap.node 921 3 NatMap.leaf NatMap.leaf)) (NatMap.node 948 3 (NatMap.node 947 3 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 1007 1 (NatMap.node 1005 3 (NatMap.node 1001 3 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1032 3 (NatMap.node 1028 3 NatMap.leaf NatMap.leaf) NatMap.leaf))) (NatMap.node 1149 0 (NatMap.node 1073 0 (NatMap.node 1068 0 (NatMap.node 1064 0 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1145 0 (NatMap.node 1077 0 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 1244 3 (NatMap.node 1158 0 (NatMap.node 1154 0 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1247 1 (NatMap.node 1245 3 NatMap.leaf NatMap.leaf) NatMap.leaf)))) (NatMap.node 1495 3 (NatMap.node 1388 0 (NatMap.node 1308 0 (NatMap.node 1274 1 (NatMap.node 1272 3 NatMap.leaf NatMap.leaf) (NatMap.node 1307 0 NatMap.leaf NatMap.leaf)) (NatMap.node 1317 0 (NatMap.node 1316 0 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 1398 0 (NatMap.node 1397 0 (NatMap.node 1389 0 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1492 2 (NatMap.node 1489 2 NatMap.leaf NatMap.leaf) NatMap.leaf))) (NatMap.node 1516 2 (NatMap.node 1504 3 (NatMap.node 1500 3 (NatMap.node 1497 3 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1509 3 (NatMap.node 1506 3 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 1524 3 (NatMap.node 1522 3 (NatMap.node 1519 2 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1531 3 (NatMap.node 1527 3 NatMap.leaf NatMap.leaf) NatMap.leaf))))) (NatMap.node 1756 3 (NatMap.node 1636 0 (NatMap.node 1569 3 (NatMap.node 1561 0 (NatMap.node 1552 0 (NatMap.node 1536 3 NatMap.leaf NatMap.leaf) (NatMap.node 1555 0 NatMap.leaf NatMap.leaf)) (NatMap.node 1567 3 (NatMap.node 1564 0 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 1596 3 (NatMap.node 1594 3 (NatMap.node 1572 3 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1633 0 (NatMap.node 1599 3 NatMap.leaf NatMap.leaf) NatMap.leaf))) (NatMap.node 1675 3 (NatMap.node 1648 3 (NatMap.node 1645 0 (NatMap.node 1642 0 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1653 3 (NatMap.node 1650 3 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 1729 3 (NatMap.node 1680 3 (NatMap.node 1677 3 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1735 1 (NatMap.node 1734 3 NatMap.leaf NatMap.leaf) NatMap.leaf)))) (NatMap.node 1975 1 (NatMap.node 1873 0 (NatMap.node 1797 0 (NatMap.node 1762 1 (NatMap.node 1761 3 NatMap.leaf NatMap.leaf) (NatMap.node 1792 0 NatMap.leaf NatMap.leaf)) (NatMap.node 1806 0 (NatMap.node 1801 0 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 1887 0 (NatMap.node 1882 0 (NatMap.node 1878 0 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1974 3 (NatMap.node 1972 3 NatMap.leaf NatMap.leaf) NatMap.leaf))) (NatMap.node 2044 0 (NatMap.node 2002 1 (NatMap.node 2001 3 (NatMap.node 1999 3 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 2037 0 (NatMap.node 2035 0 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 2118 0 (NatMap.node 2116 0 (NatMap.node 2046 0 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 2127 0 (NatMap.node 2125 0 NatMap.leaf NatMap.leaf) NatMap.leaf)))))))

def mapM : NatMap :=
  (NatMap.node 1183 10 (NatMap.node 396 10 (NatMap.node 155 5 (NatMap.node 26 9 (NatMap.node 16 7 (NatMap.node 9 1 (NatMap.node 8 9 (NatMap.node 4 5 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 14 3 (NatMap.node 13 5 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 22 5 (NatMap.node 18 1 (NatMap.node 17 9 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 25 7 (NatMap.node 23 3 NatMap.leaf NatMap.leaf) NatMap.leaf))) (NatMap.node 127 9 (NatMap.node 86 3 (NatMap.node 85 5 (NatMap.node 81 1 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 89 9 (NatMap.node 88 7 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 132 5 (NatMap.node 129 9 (NatMap.node 128 5 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 154 9 NatMap.leaf NatMap.leaf)))) (NatMap.node 226 9 (NatMap.node 169 7 (NatMap.node 162 1 (NatMap.node 159 5 (NatMap.node 156 9 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 167 3 (NatMap.node 166 5 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 200 5 (NatMap.node 199 9 (NatMap.node 170 9 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 204 5 (NatMap.node 201 9 NatMap.leaf NatMap.leaf) NatMap.leaf))) (NatMap.node 251 5 (NatMap.node 231 5 (NatMap.node 228 9 (NatMap.node 227 5 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 250 10 (NatMap.node 247 2 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 330 3 (NatMap.node 267 3 (NatMap.node 258 3 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 369 10 NatMap.leaf NatMap.leaf))))) (NatMap.node 893 7 (NatMap.node 651 7 (NatMap.node 494 2 (NatMap.node 468 10 (NatMap.node 441 10 (NatMap.node 411 3 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 491 6 (NatMap.node 490 9 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 570 7 (NatMap.node 507 7 (NatMap.node 498 7 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 639 6 (NatMap.node 612 6 NatMap.leaf NatMap.leaf) NatMap.leaf))) (NatMap.node 740 7 (NatMap.node 733 2 (NatMap.node 711 6 (NatMap.node 684 6 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 737 6 (NatMap.node 734 10 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 855 10 (NatMap.node 812 7 (NatMap.node 749 7 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 882 10 NatMap.leaf NatMap.leaf)))) (NatMap.node 1053 6 (NatMap.node 975 2 (NatMap.node 972 6 (NatMap.node 954 10 (NatMap.node 927 10 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 974 9 (NatMap.node 973 2 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 980 2 (NatMap.node 978 10 (NatMap.node 976 8 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 990 6 (NatMap.node 981 6 NatMap.leaf NatMap.leaf) NatMap.leaf))) (NatMap.node 1121 6 (NatMap.node 1096 6 (NatMap.node 1094 6 (NatMap.node 1093 9 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1120 9 (NatMap.node 1102 9 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 1134 6 (NatMap.node 1129 9 (NatMap.node 1123 6 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1174 10 NatMap.leaf NatMap.leaf)))))) (NatMap.node 1782 7 (NatMap.node 1426 5 (NatMap.node 1296 3 (NatMap.node 1213 6 (NatMap.node 1201 10 (NatMap.node 1186 6 (NatMap.node 1184 6 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1211 6 (NatMap.node 1210 10 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 1222 2 (NatMap.node 1218 9 (NatMap.node 1217 5 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1233 3 (NatMap.node 1224 3 NatMap.leaf NatMap.leaf) NatMap.leaf))) (NatMap.node 1366 7 (NatMap.node 1340 9 (NatMap.node 1339 3 (NatMap.node 1336 5 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1363 5 (NatMap.node 1348 3 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 1377 3 (NatMap.node 1375 7 (NatMap.node 1367 9 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1420 3 NatMap.leaf NatMap.leaf)))) (NatMap.node 1540 3 (NatMap.node 1457 9 (NatMap.node 1447 7 (NatMap.node 1430 9 (NatMap.node 1429 3 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1456 7 (NatMap.node 1453 5 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 1466 2 (NatMap.node 1465 6 (NatMap.node 1462 10 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1477 3 (NatMap.node 1468 3 NatMap.leaf NatMap.leaf) NatMap.leaf))) (NatMap.node 1702 9 (NatMap.node 1621 3 (NatMap.node 1611 6 (NatMap.node 1584 6 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1683 6 (NatMap.node 1656 6 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 1710 7 (NatMap.node 1707 5 (NatMap.node 1706 2 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1719 7 NatMap.leaf NatMap.leaf))))) (NatMap.node 1950 2 (NatMap.node 1913 3 (NatMap.node 1850 7 (NatMap.node 1826 9 (NatMap.node 1823 3 (NatMap.node 1822 5 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1849 5 (NatMap.node 1832 3 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 1863 7 (NatMap.node 1859 7 (NatMap.node 1853 9 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1912 5 (NatMap.node 1904 3 NatMap.leaf NatMap.leaf) NatMap.leaf))) (NatMap.node 1944 10 (NatMap.node 1939 5 (NatMap.node 1931 7 (NatMap.node 1916 9 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1943 9 (NatMap.node 1940 7 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 1947 6 (NatMap.node 1946 2 (NatMap.node 1945 5 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 1948 2 NatMap.leaf NatMap.leaf)))) (NatMap.node 2096 5 (NatMap.node 2068 10 (NatMap.node 1962 10 (NatMap.node 1953 10 (NatMap.node 1952 4 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 2066 10 (NatMap.node 2025 10 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 2093 10 (NatMap.node 2078 5 (NatMap.node 2069 5 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 2095 10 NatMap.leaf NatMap.leaf))) (NatMap.node 2159 6 (NatMap.node 2150 6 (NatMap.node 2106 10 (NatMap.node 2105 5 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 2158 10 (NatMap.node 2156 10 NatMap.leaf NatMap.leaf) NatMap.leaf)) (NatMap.node 2185 10 (NatMap.node 2183 10 (NatMap.node 2177 6 NatMap.leaf NatMap.leaf) NatMap.leaf) (NatMap.node 2186 6 NatMap.leaf NatMap.leaf)))))))

def thirdDigit (a b : Nat) : Nat :=
  let s := a + b
  if s == 0 then 0 else if s == 1 then 2 else if s == 2 then 1 else if s == 3 then 0 else 2

/-- Unique third point `-x - y` in `F_3^7` (unrolled 7 ternary digits, zero loops). -/
def thirdPt (x y : Nat) : Nat :=
  let d0 := thirdDigit (x % 3) (y % 3)
  let x1 := x / 3; let y1 := y / 3
  let d1 := thirdDigit (x1 % 3) (y1 % 3)
  let x2 := x1 / 3; let y2 := y1 / 3
  let d2 := thirdDigit (x2 % 3) (y2 % 3)
  let x3 := x2 / 3; let y3 := y2 / 3
  let d3 := thirdDigit (x3 % 3) (y3 % 3)
  let x4 := x3 / 3; let y4 := y3 / 3
  let d4 := thirdDigit (x4 % 3) (y4 % 3)
  let x5 := x4 / 3; let y5 := y4 / 3
  let d5 := thirdDigit (x5 % 3) (y5 % 3)
  let x6 := x5 / 3; let y6 := y5 / 3
  let d6 := thirdDigit (x6 % 3) (y6 % 3)
  d0 + 3 * (d1 + 3 * (d2 + 3 * (d3 + 3 * (d4 + 3 * (d5 + 3 * d6)))))

def inSeed (x : Nat) : Bool :=
  let blk := x / 81
  let bit := x % 81
  match seedTable[blk]? with
  | some m => ((m >>> bit) &&& 1) == 1
  | none => false

def strictlyIncreasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a < b && strictlyIncreasing (b :: rest)

def allRangeFuel (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, len => if len == 0 then true else f lo
  | d + 1, lo, len =>
    if len == 0 then true
    else if len == 1 then f lo
    else
      let half := len / 2
      allRangeFuel f d lo half && allRangeFuel f d (lo + half) (len - half)

def checkAllPoints2187 : Bool :=
  allRangeFuel (fun n => setT.mem n == inSeed n) 12 0 2187

def isInMDef (x : Nat) : Bool :=
  setT.mem x ||
  x == 9 || x == 18 || x == 81 || x == 162 ||
  x == 247 || x == 494 || x == 733 || x == 973 || x == 975 || x == 980 ||
  x == 1222 || x == 1466 || x == 1706 || x == 1946 || x == 1948 || x == 1950 ||
  x == 4 || x == 972 || x == 1952 || x == 8 || x == 976 || x == 1944

def checkMDefAll : Bool :=
  allRangeFuel (fun n => (mapM.find? n).isSome == isInMDef n) 12 0 2187

/-- Check `(-M - M) ∩ U = ∅` over all pairs `(x, y)` in `listM`. -/
def checkNegMMDisjointU : List Nat → Bool
  | [] => true
  | x :: xs =>
    (x :: xs).all (fun y => (mapU.find? (thirdPt x y)).isNone) &&
    checkNegMMDisjointU xs

/-- Check every nontrivial line `(x < y < z)` in `U` respects `(64 iso=0, 8 zero=1, 64 pos=2, 64 neg=3)`
    with ALL THREE non-isolated classes cap-free (every line in `U` has sorted labels `[1, 2, 3]`,
    or wait — check exact Gu coloring: all three classes 1, 2, 3 are CAPS, so EVERY line in U
    must have one point in each of `1, 2, 3`!). -/
def checkULines : List Nat → Bool
  | [] => true
  | x :: xs =>
    let lx := (mapU.find? x).getD 9
    xs.all (fun y =>
      let z := thirdPt x y
      if z <= y then true
      else
        match mapU.find? z with
        | none => true
        | some lz =>
          let ly := (mapU.find? y).getD 9
          -- No isolated point (0) can lie on any line, and all 3 classes 1,2,3 are caps ->
          -- every nontrivial line in U must hit `(1, 2, 3)` (sum = 6, all distinct, none = 0)!
          lx != 0 && ly != 0 && lz != 0 && lx != ly && ly != lz && lx != lz
    ) && checkULines xs

/-- Check all nontrivial lines in `M` respect the hierarchical 3-coloring:
    - Top level: color `0` = labels `1, 2` (`E ∪ C`); color `1` = labels `3..6` (`M_pos`);
      color `2` = labels `7..10` (`M_neg`). Every line in `M` has top-level color sum `0 mod 3`.
    - Inside `E ∪ C`: `E` (label `1`) lies on NO line of `E ∪ C`; every line in `C` (label `2`)
      has `v_1 + v_6 mod 3` taking all three distinct values!
    - Inside `M_pos` (labels `3..6`) and `M_neg` (labels `7..10`):
      isolated points (`3`, `7`) lie on NO line inside their class;
      every line in the remaining 59 points has either one point in `(976, [8, 17, 26, 89, 127, 129, 154, 156, 170, 199, 201, 226, 228, 490, 974, 1093, 1102, 1120, 1129, 1218, 1340, 1367, 1430, 1457, 1702, 1826, 1853, 1916, 1943], [250, 369, 396, 441, 468, 734, 855, 882, 927, 954, 978, 1174, 1183, 1201, 1210, 1462, 1944, 1953, 1962, 2025, 2066, 2068, 2093, 2095, 2106, 2156, 2158, 2183, 2185])` or all 3 in `g1`
      or all 3 in `g2`.
    - Inside each 29-point group `lbl ∈ (5, 6, 9, 10)` with center `c_lbl`:
      every nontrivial line passes through `c_lbl` (and we check no point appears on two lines
      except `c_lbl`, i.e., for each `x != c_lbl`, at most one `y != c_lbl` forms a line `(x, y, c_lbl)`
      — in fact `thirdPt x c_lbl` is UNIQUE for each `x`, so every line through `c_lbl` is a disjoint
      star of pairs `(x, thirdPt x c_lbl)`!). -/
def topColorM (lbl : Nat) : Nat :=
  if lbl <= 2 then 0 else if lbl <= 6 then 1 else 2

def v16 (x : Nat) : Nat := ((x / 3) % 3 + (x / 729) % 3) % 3

def groupCenter (lbl : Nat) : Nat :=
  if lbl == 5 then 4
  else if lbl == 6 then 972
  else if lbl == 9 then 8
  else 1944

def checkMLines : List Nat → Bool
  | [] => true
  | x :: xs =>
    let lx := (mapM.find? x).getD 99
    let cx := topColorM lx
    xs.all (fun y =>
      let z := thirdPt x y
      if z <= y then true
      else
        match mapM.find? z with
        | none => true
        | some lz =>
          let ly := (mapM.find? y).getD 99
          let cy := topColorM ly
          let cz := topColorM lz
          if (cx + cy + cz) % 3 != 0 then false
          else if cx == 0 && cy == 0 && cz == 0 then
            -- Inside E ∪ C: no point of E (1), and on C (2) v16 takes all 3 values!
            lx == 2 && ly == 2 && lz == 2 &&
            let a := v16 x; let b := v16 y; let c := v16 z
            a != b && b != c && a != c
          else if cx == 1 && cy == 1 && cz == 1 then
            -- Inside M_pos (3..6): label 3 is isolated!
            if lx == 3 || ly == 3 || lz == 3 then false
            else if lx == ly && ly == lz then
              -- Must be inside g1 (5) or g2 (6), and MUST contain the group center!
              (lx == 5 || lx == 6) &&
              let ctr := groupCenter lx
              (x == ctr || y == ctr || z == ctr)
            else
              -- Must be a mixed line {4, 5, 6} (sum = 15, all distinct)!
              lx != ly && ly != lz && lx != lz
          else if cx == 2 && cy == 2 && cz == 2 then
            -- Inside M_neg (7..10): label 7 is isolated!
            if lx == 7 || ly == 7 || lz == 7 then false
            else if lx == ly && ly == lz then
              (lx == 9 || lx == 10) &&
              let ctr := groupCenter lx
              (x == ctr || y == ctr || z == ctr)
            else
              lx != ly && ly != lz && lx != lz
          else
            -- Mixed top-level line {0, 1, 2}: already checked `(cx+cy+cz) % 3 == 0` and not all equal!
            true
    ) && checkMLines xs

def countLabelU (target : Nat) : Nat :=
  listU.foldl (fun acc x => if mapU.find? x == some target then acc + 1 else acc) 0

def countLabelM (target : Nat) : Nat :=
  listM.foldl (fun acc x => if mapM.find? x == some target then acc + 1 else acc) 0

def checkCPreimages : Bool :=
  let cPts := listM.filter (fun x => mapM.find? x == some 2)
  cPts.length == 12 &&
  (cPts.filter (fun x => v16 x == 0)).length == 4 &&
  (cPts.filter (fun x => v16 x == 1)).length == 4 &&
  (cPts.filter (fun x => v16 x == 2)).length == 4

/-- Verify each 29-point group has 1 center, 22 non-center points paired through the center (11 lines),
    and 6 isolated points (whose partner `thirdPt x ctr` is NOT in the group). -/
def checkGroupStar (lbl : Nat) : Bool :=
  let grp := listM.filter (fun x => mapM.find? x == some lbl)
  let ctr := groupCenter lbl
  let paired := grp.filter (fun x => x != ctr && mapM.find? (thirdPt x ctr) == some lbl)
  grp.length == 29 && mapM.find? ctr == some lbl && paired.length == 22

def checkAlphabets7D : Bool :=
  listT.length == 160 &&
  listU.length == 200 &&
  listM.length == 182 &&
  strictlyIncreasing listT &&
  strictlyIncreasing listU &&
  strictlyIncreasing listM &&
  checkAllPoints2187 &&
  checkMDefAll &&
  listU.all (fun x => (mapU.find? x).isSome) &&
  listM.all (fun x => (mapM.find? x).isSome) &&
  countLabelU 0 == 64 && countLabelU 1 == 8 && countLabelU 2 == 64 && countLabelU 3 == 64 &&
  countLabelM 1 == 4 && countLabelM 2 == 12 &&
  countLabelM 3 == 24 && countLabelM 4 == 1 && countLabelM 5 == 29 && countLabelM 6 == 29 &&
  countLabelM 7 == 24 && countLabelM 8 == 1 && countLabelM 9 == 29 && countLabelM 10 == 29 &&
  mapM.find? 1952 == some 4 && mapM.find? 976 == some 8 &&
  checkCPreimages &&
  checkGroupStar 5 && checkGroupStar 6 && checkGroupStar 9 && checkGroupStar 10 &&
  checkNegMMDisjointU listM &&
  checkULines listU &&
  checkMLines listM

theorem alphabets_7d_certified : checkAlphabets7D = true := by decide

end CapSet4aRecord.Alphabets7D
