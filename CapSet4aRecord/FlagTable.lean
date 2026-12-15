/-!
# Binary Flag Table Certificate (`m = 3`, `rs = (2, 2, 2, 2, 1)`, 401 Edges)

Pure-structural Lean 4.35.0 certification of our new 9-row, 401-edge binary subspace flag table
with block widths `(2, 2, 2, 2, 1)` satisfying both Wu v4 lower-end constraints and Alex Gu's
symmetric upper-end constraints, with exact window mass `23,335,297,024 / 2^36` and
`eta = (15/16) * (23335297024 / 2^36) = 42728205 / 134217728 ≈ 0.318349935114`.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
-/

namespace CapSet4aRecord.FlagTable

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

inductive NatSet where
  | leaf : NatSet
  | node : Nat → NatSet → NatSet → NatSet

def NatSet.mem (k : Nat) : NatSet → Bool
  | .leaf => false
  | .node x l r =>
    if k == x then true
    else if k < x then l.mem k
    else r.mem k

def edgesByP : List (Nat × Nat) := [
  (0, 250), (0, 500), (1, 251), (1, 751), (2, 502), (2, 752), (3, 503), (3, 753),
  (4, 254), (4, 754), (5, 255), (5, 505), (6, 256), (6, 506), (7, 257), (7, 507),
  (8, 258), (8, 508), (9, 259), (9, 509), (10, 260), (10, 510), (11, 511), (11, 761),
  (12, 262), (12, 512), (13, 263), (13, 513), (14, 264), (14, 514), (15, 515), (15, 765),
  (16, 266), (16, 516), (17, 517), (17, 767), (18, 518), (18, 768), (20, 270), (20, 770),
  (21, 271), (21, 771), (22, 272), (22, 522), (23, 273), (23, 773), (24, 274), (24, 524),
  (25, 275), (25, 775), (26, 276), (26, 526), (27, 277), (27, 777), (28, 278), (28, 778),
  (30, 280), (30, 780), (31, 531), (31, 781), (32, 532), (32, 782), (33, 283), (33, 783),
  (34, 284), (34, 784), (35, 535), (35, 785), (36, 286), (36, 786), (37, 287), (37, 537),
  (38, 288), (38, 788), (40, 290), (40, 790), (41, 291), (41, 541), (42, 292), (42, 542),
  (44, 294), (44, 794), (46, 96), (50, 300), (50, 800), (51, 201), (52, 202), (53, 203),
  (54, 204), (55, 305), (55, 555), (56, 206), (57, 207), (58, 208), (60, 560), (60, 810),
  (61, 311), (61, 811), (62, 312), (62, 562), (64, 214), (66, 316), (66, 566), (70, 320),
  (70, 570), (71, 321), (71, 821), (72, 322), (72, 572), (74, 78), (76, 326), (76, 826),
  (80, 580), (80, 830), (81, 331), (81, 581), (82, 582), (82, 832), (84, 88), (86, 336),
  (86, 836), (90, 94), (100, 200), (101, 201), (102, 352), (102, 602), (103, 353), (103, 603),
  (104, 204), (105, 205), (106, 356), (106, 856), (107, 607), (107, 857), (108, 208), (110, 610),
  (110, 860), (111, 211), (112, 142), (114, 614), (114, 864), (116, 216), (120, 370), (120, 620),
  (121, 221), (122, 222), (124, 374), (124, 874), (126, 128), (130, 630), (130, 880), (131, 231),
  (132, 232), (134, 384), (134, 884), (136, 138), (140, 146), (150, 200), (151, 401), (151, 901),
  (152, 202), (153, 203), (154, 404), (154, 904), (155, 205), (156, 206), (157, 207), (158, 658),
  (158, 908), (160, 210), (161, 411), (161, 911), (162, 662), (164, 914), (166, 416), (170, 220),
  (171, 421), (171, 921), (172, 192), (174, 194), (176, 426), (176, 926), (180, 230), (181, 431),
  (181, 681), (182, 682), (184, 934), (186, 436), (190, 196), (200, 450), (200, 950), (201, 701),
  (201, 951), (202, 452), (202, 952), (204, 454), (204, 704), (206, 706), (206, 956), (210, 212),
  (220, 240), (230, 240), (250, 1000), (251, 1001), (252, 1002), (253, 1003), (254, 1004), (255, 1005),
  (256, 1006), (257, 307), (257, 407), (258, 308), (258, 358), (260, 410), (261, 1011), (262, 1012),
  (264, 314), (266, 1016), (270, 1020), (271, 1021), (272, 1022), (274, 1024), (276, 1026), (280, 430),
  (281, 1031), (282, 382), (284, 1034), (286, 1036), (290, 440), (300, 310), (300, 330), (301, 451),
  (302, 332), (304, 1054), (306, 456), (310, 1060), (320, 340), (330, 340), (350, 360), (350, 380),
  (351, 361), (351, 371), (352, 1102), (354, 364), (356, 366), (356, 376), (360, 1110), (370, 390),
  (380, 390), (400, 1150), (401, 451), (402, 408), (404, 414), (406, 456), (410, 460), (420, 422),
  (420, 424), (430, 432), (430, 434), (450, 470), (450, 480), (500, 600), (500, 650), (501, 551),
  (501, 601), (502, 1002), (503, 1003), (504, 554), (504, 604), (505, 1005), (506, 556), (506, 656),
  (507, 1007), (508, 1008), (510, 1010), (511, 611), (512, 1012), (514, 1014), (516, 1016), (520, 1020),
  (521, 621), (522, 1022), (524, 574), (526, 626), (530, 1030), (531, 1031), (532, 1032), (534, 584),
  (536, 636), (540, 690), (550, 700), (551, 561), (551, 571), (552, 702), (554, 1054), (556, 576),
  (556, 586), (560, 590), (570, 590), (580, 1080), (600, 700), (601, 1101), (602, 612), (602, 622),
  (604, 624), (604, 634), (606, 1106), (610, 640), (620, 640), (630, 1130), (650, 660), (650, 670),
  (651, 661), (651, 671), (652, 702), (654, 674), (654, 684), (656, 676), (656, 686), (660, 664),
  (660, 666), (670, 1170), (680, 730), (700, 710), (700, 720), (750, 1000), (751, 1001), (752, 802),
  (752, 902), (753, 803), (753, 903), (754, 1004), (755, 855), (755, 905), (756, 1006), (757, 1007),
  (758, 1008), (760, 1010), (761, 1011), (762, 862), (764, 1014), (766, 866), (770, 920), (771, 1021),
  (772, 872), (774, 1024), (776, 1026), (780, 1030), (781, 881), (782, 1032), (784, 1034), (786, 1036),
  (790, 940), (800, 820), (801, 831), (802, 812), (802, 822), (804, 814), (804, 834), (806, 816),
  (810, 1060), (820, 840), (830, 840), (850, 870), (851, 1101), (852, 1102), (854, 954), (856, 1106),
  (860, 1110), (870, 890), (880, 890), (900, 1150), (901, 931), (902, 912), (902, 922), (904, 954),
  (906, 916), (910, 960), (920, 1170), (930, 932), (930, 936), (950, 970), (950, 980), (1000, 1050),
  (1000, 1100), (1001, 1051), (1001, 1151), (1002, 1052), (1002, 1152), (1004, 1104), (1004, 1154), (1006, 1056),
  (1006, 1156), (1010, 1040), (1020, 1070), (1020, 1120), (1030, 1040), (1050, 1200), (1100, 1200), (1150, 1160),
  (1150, 1180)
]

def edgesByQ : List (Nat × Nat) := [
  (74, 78), (84, 88), (90, 94), (46, 96), (126, 128), (136, 138), (112, 142), (140, 146),
  (172, 192), (174, 194), (190, 196), (100, 200), (150, 200), (51, 201), (101, 201), (52, 202),
  (152, 202), (53, 203), (153, 203), (54, 204), (104, 204), (105, 205), (155, 205), (56, 206),
  (156, 206), (57, 207), (157, 207), (58, 208), (108, 208), (160, 210), (111, 211), (210, 212),
  (64, 214), (116, 216), (170, 220), (121, 221), (122, 222), (180, 230), (131, 231), (132, 232),
  (220, 240), (230, 240), (0, 250), (1, 251), (4, 254), (5, 255), (6, 256), (7, 257),
  (8, 258), (9, 259), (10, 260), (12, 262), (13, 263), (14, 264), (16, 266), (20, 270),
  (21, 271), (22, 272), (23, 273), (24, 274), (25, 275), (26, 276), (27, 277), (28, 278),
  (30, 280), (33, 283), (34, 284), (36, 286), (37, 287), (38, 288), (40, 290), (41, 291),
  (42, 292), (44, 294), (50, 300), (55, 305), (257, 307), (258, 308), (300, 310), (61, 311),
  (62, 312), (264, 314), (66, 316), (70, 320), (71, 321), (72, 322), (76, 326), (300, 330),
  (81, 331), (302, 332), (86, 336), (320, 340), (330, 340), (102, 352), (103, 353), (106, 356),
  (258, 358), (350, 360), (351, 361), (354, 364), (356, 366), (120, 370), (351, 371), (124, 374),
  (356, 376), (350, 380), (282, 382), (134, 384), (370, 390), (380, 390), (151, 401), (154, 404),
  (257, 407), (402, 408), (260, 410), (161, 411), (404, 414), (166, 416), (171, 421), (420, 422),
  (420, 424), (176, 426), (280, 430), (181, 431), (430, 432), (430, 434), (186, 436), (290, 440),
  (200, 450), (301, 451), (401, 451), (202, 452), (204, 454), (306, 456), (406, 456), (410, 460),
  (450, 470), (450, 480), (0, 500), (2, 502), (3, 503), (5, 505), (6, 506), (7, 507),
  (8, 508), (9, 509), (10, 510), (11, 511), (12, 512), (13, 513), (14, 514), (15, 515),
  (16, 516), (17, 517), (18, 518), (22, 522), (24, 524), (26, 526), (31, 531), (32, 532),
  (35, 535), (37, 537), (41, 541), (42, 542), (501, 551), (504, 554), (55, 555), (506, 556),
  (60, 560), (551, 561), (62, 562), (66, 566), (70, 570), (551, 571), (72, 572), (524, 574),
  (556, 576), (80, 580), (81, 581), (82, 582), (534, 584), (556, 586), (560, 590), (570, 590),
  (500, 600), (501, 601), (102, 602), (103, 603), (504, 604), (107, 607), (110, 610), (511, 611),
  (602, 612), (114, 614), (120, 620), (521, 621), (602, 622), (604, 624), (526, 626), (130, 630),
  (604, 634), (536, 636), (610, 640), (620, 640), (500, 650), (506, 656), (158, 658), (650, 660),
  (651, 661), (162, 662), (660, 664), (660, 666), (650, 670), (651, 671), (654, 674), (656, 676),
  (181, 681), (182, 682), (654, 684), (656, 686), (540, 690), (550, 700), (600, 700), (201, 701),
  (552, 702), (652, 702), (204, 704), (206, 706), (700, 710), (700, 720), (680, 730), (1, 751),
  (2, 752), (3, 753), (4, 754), (11, 761), (15, 765), (17, 767), (18, 768), (20, 770),
  (21, 771), (23, 773), (25, 775), (27, 777), (28, 778), (30, 780), (31, 781), (32, 782),
  (33, 783), (34, 784), (35, 785), (36, 786), (38, 788), (40, 790), (44, 794), (50, 800),
  (752, 802), (753, 803), (60, 810), (61, 811), (802, 812), (804, 814), (806, 816), (800, 820),
  (71, 821), (802, 822), (76, 826), (80, 830), (801, 831), (82, 832), (804, 834), (86, 836),
  (820, 840), (830, 840), (755, 855), (106, 856), (107, 857), (110, 860), (762, 862), (114, 864),
  (766, 866), (850, 870), (772, 872), (124, 874), (130, 880), (781, 881), (134, 884), (870, 890),
  (880, 890), (151, 901), (752, 902), (753, 903), (154, 904), (755, 905), (158, 908), (161, 911),
  (902, 912), (164, 914), (906, 916), (770, 920), (171, 921), (902, 922), (176, 926), (901, 931),
  (930, 932), (184, 934), (930, 936), (790, 940), (200, 950), (201, 951), (202, 952), (854, 954),
  (904, 954), (206, 956), (910, 960), (950, 970), (950, 980), (250, 1000), (750, 1000), (251, 1001),
  (751, 1001), (252, 1002), (502, 1002), (253, 1003), (503, 1003), (254, 1004), (754, 1004), (255, 1005),
  (505, 1005), (256, 1006), (756, 1006), (507, 1007), (757, 1007), (508, 1008), (758, 1008), (510, 1010),
  (760, 1010), (261, 1011), (761, 1011), (262, 1012), (512, 1012), (514, 1014), (764, 1014), (266, 1016),
  (516, 1016), (270, 1020), (520, 1020), (271, 1021), (771, 1021), (272, 1022), (522, 1022), (274, 1024),
  (774, 1024), (276, 1026), (776, 1026), (530, 1030), (780, 1030), (281, 1031), (531, 1031), (532, 1032),
  (782, 1032), (284, 1034), (784, 1034), (286, 1036), (786, 1036), (1010, 1040), (1030, 1040), (1000, 1050),
  (1001, 1051), (1002, 1052), (304, 1054), (554, 1054), (1006, 1056), (310, 1060), (810, 1060), (1020, 1070),
  (580, 1080), (1000, 1100), (601, 1101), (851, 1101), (352, 1102), (852, 1102), (1004, 1104), (606, 1106),
  (856, 1106), (360, 1110), (860, 1110), (1020, 1120), (630, 1130), (400, 1150), (900, 1150), (1001, 1151),
  (1002, 1152), (1004, 1154), (1006, 1156), (1150, 1160), (670, 1170), (920, 1170), (1150, 1180), (1050, 1200),
  (1100, 1200)
]

def edgeSet : NatSet :=
  (NatSet.node 275240 (NatSet.node 80214 (NatSet.node 32776 (NatSet.node 15512 (NatSet.node 7756 (NatSet.node 4253 (NatSet.node 2001 (NatSet.node 500 (NatSet.node 250 NatSet.leaf NatSet.leaf) (NatSet.node 1501 NatSet.leaf NatSet.leaf)) (NatSet.node 3252 (NatSet.node 3002 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 5754 (NatSet.node 5254 (NatSet.node 4503 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 6755 (NatSet.node 6505 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 11759 (NatSet.node 10258 (NatSet.node 9007 (NatSet.node 8006 NatSet.leaf NatSet.leaf) (NatSet.node 9257 NatSet.leaf NatSet.leaf)) (NatSet.node 11509 (NatSet.node 10508 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 14261 (NatSet.node 13010 (NatSet.node 12760 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 15262 (NatSet.node 14511 NatSet.leaf NatSet.leaf) NatSet.leaf)))) (NatSet.node 25270 (NatSet.node 20266 (NatSet.node 18014 (NatSet.node 16763 (NatSet.node 16513 NatSet.leaf NatSet.leaf) (NatSet.node 17764 NatSet.leaf NatSet.leaf)) (NatSet.node 19515 (NatSet.node 19265 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 22017 (NatSet.node 21767 (NatSet.node 20516 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 23268 (NatSet.node 23018 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 29023 (NatSet.node 27021 (NatSet.node 26521 (NatSet.node 25770 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 28022 (NatSet.node 27772 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 30524 (NatSet.node 30274 (NatSet.node 29523 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 32025 (NatSet.node 31525 NatSet.leaf NatSet.leaf) NatSet.leaf))))) (NatSet.node 50790 (NatSet.node 42033 (NatSet.node 38280 (NatSet.node 35278 (NatSet.node 34027 (NatSet.node 33026 NatSet.leaf NatSet.leaf) (NatSet.node 34527 NatSet.leaf NatSet.leaf)) (NatSet.node 37780 (NatSet.node 35778 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 40532 (NatSet.node 39531 (NatSet.node 39281 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 41533 (NatSet.node 40782 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 45786 (NatSet.node 44285 (NatSet.node 43284 (NatSet.node 42784 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 45286 (NatSet.node 44535 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 47788 (NatSet.node 46787 (NatSet.node 46537 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 50290 (NatSet.node 48288 NatSet.leaf NatSet.leaf) NatSet.leaf)))) (NatSet.node 67704 (NatSet.node 57596 (NatSet.node 53042 (NatSet.node 51791 (NatSet.node 51541 NatSet.leaf NatSet.leaf) (NatSet.node 52792 NatSet.leaf NatSet.leaf)) (NatSet.node 55794 (NatSet.node 55294 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 63951 (NatSet.node 63300 (NatSet.node 62800 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 66453 (NatSet.node 65202 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 75560 (NatSet.node 70206 (NatSet.node 69305 (NatSet.node 69055 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 72708 (NatSet.node 71457 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 77061 (NatSet.node 76561 (NatSet.node 75810 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 78062 (NatSet.node 77812 NatSet.leaf NatSet.leaf) NatSet.leaf)))))) (NatSet.node 163380 (NatSet.node 128102 (NatSet.node 100830 (NatSet.node 90322 (NatSet.node 88070 (NatSet.node 83066 (NatSet.node 82816 NatSet.leaf NatSet.leaf) (NatSet.node 87820 NatSet.leaf NatSet.leaf)) (NatSet.node 89571 (NatSet.node 89071 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 95326 (NatSet.node 92578 (NatSet.node 90572 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 100580 (NatSet.node 95826 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 107836 (NatSet.node 103082 (NatSet.node 101831 (NatSet.node 101581 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 105088 (NatSet.node 103332 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 125200 (NatSet.node 112594 (NatSet.node 108336 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 127852 (NatSet.node 126451 NatSet.leaf NatSet.leaf) NatSet.leaf)))) (NatSet.node 140142 (NatSet.node 134357 (NatSet.node 131455 (NatSet.node 129353 (NatSet.node 129103 NatSet.leaf NatSet.leaf) (NatSet.node 130204 NatSet.leaf NatSet.leaf)) (NatSet.node 133356 (NatSet.node 132856 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 138110 (NatSet.node 135208 (NatSet.node 134607 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 138961 (NatSet.node 138360 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 151471 (NatSet.node 145216 (NatSet.node 143364 (NatSet.node 143114 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 150620 (NatSet.node 150370 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 155874 (NatSet.node 155374 (NatSet.node 152722 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 163130 (NatSet.node 157628 NatSet.leaf NatSet.leaf) NatSet.leaf))))) (NatSet.node 212720 (NatSet.node 193404 (NatSet.node 187700 (NatSet.node 168384 (NatSet.node 165232 (NatSet.node 163981 NatSet.leaf NatSet.leaf) (NatSet.node 167884 NatSet.leaf NatSet.leaf)) (NatSet.node 175146 (NatSet.node 170138 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 190202 (NatSet.node 189651 (NatSet.node 189151 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 192904 (NatSet.node 191453 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 200210 (NatSet.node 196457 (NatSet.node 195206 (NatSet.node 193955 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 198408 (NatSet.node 198158 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 203162 (NatSet.node 202161 (NatSet.node 201661 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 207916 (NatSet.node 205914 NatSet.leaf NatSet.leaf) NatSet.leaf)))) (NatSet.node 237696 (NatSet.node 225230 (NatSet.node 217694 (NatSet.node 214671 (NatSet.node 214171 NatSet.leaf NatSet.leaf) (NatSet.node 215192 NatSet.leaf NatSet.leaf)) (NatSet.node 220926 (NatSet.node 220426 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 228182 (NatSet.node 226931 (NatSet.node 226681 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 232936 (NatSet.node 230934 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 253452 (NatSet.node 251951 (NatSet.node 250950 (NatSet.node 250450 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 252952 (NatSet.node 252201 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 258206 (NatSet.node 255704 (NatSet.node 255454 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 262712 (NatSet.node 258456 NatSet.leaf NatSet.leaf) NatSet.leaf))))))) (NatSet.node 752351 (NatSet.node 502908 (NatSet.node 356034 (NatSet.node 325410 (NatSet.node 319755 (NatSet.node 316002 (NatSet.node 313500 (NatSet.node 287740 NatSet.leaf NatSet.leaf) (NatSet.node 314751 NatSet.leaf NatSet.leaf)) (NatSet.node 318504 (NatSet.node 317253 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 321657 (NatSet.node 321557 (NatSet.node 321006 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 322858 (NatSet.node 322808 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 341022 (NatSet.node 333516 (NatSet.node 328512 (NatSet.node 327261 NatSet.leaf NatSet.leaf) (NatSet.node 330314 NatSet.leaf NatSet.leaf)) (NatSet.node 339771 (NatSet.node 338520 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 350430 (NatSet.node 346026 (NatSet.node 343524 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 352882 (NatSet.node 352281 NatSet.leaf NatSet.leaf) NatSet.leaf)))) (NatSet.node 437880 (NatSet.node 381054 (NatSet.node 375330 (NatSet.node 362940 (NatSet.node 358536 NatSet.leaf NatSet.leaf) (NatSet.node 375310 NatSet.leaf NatSet.leaf)) (NatSet.node 377832 (NatSet.node 376701 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 400340 (NatSet.node 388560 (NatSet.node 382956 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 437860 (NatSet.node 412840 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 445376 (NatSet.node 441102 (NatSet.node 439121 (NatSet.node 439111 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 445366 (NatSet.node 442864 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 475390 (NatSet.node 462890 (NatSet.node 451110 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 501701 (NatSet.node 501150 NatSet.leaf NatSet.leaf) NatSet.leaf))))) (NatSet.node 641012 (NatSet.node 626851 (NatSet.node 537934 (NatSet.node 525422 (NatSet.node 507956 (NatSet.node 505414 NatSet.leaf NatSet.leaf) (NatSet.node 512960 NatSet.leaf NatSet.leaf)) (NatSet.node 537932 (NatSet.node 525424 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 625600 (NatSet.node 562980 (NatSet.node 562970 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 626801 (NatSet.node 625650 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 633056 (NatSet.node 630554 (NatSet.node 629753 (NatSet.node 628502 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 632255 (NatSet.node 630604 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 636008 (NatSet.node 634757 (NatSet.node 633156 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 639361 (NatSet.node 638510 NatSet.leaf NatSet.leaf) NatSet.leaf)))) (NatSet.node 675690 (NatSet.node 658126 (NatSet.node 651871 (NatSet.node 646016 (NatSet.node 643514 NatSet.leaf NatSet.leaf) (NatSet.node 651020 NatSet.leaf NatSet.leaf)) (NatSet.node 655574 (NatSet.node 653522 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 666032 (NatSet.node 664781 (NatSet.node 663530 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 670636 (NatSet.node 668084 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 695576 (NatSet.node 689321 (NatSet.node 689311 (NatSet.node 688200 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 693554 (NatSet.node 690702 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 713090 (NatSet.node 700590 (NatSet.node 695586 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 750700 (NatSet.node 726080 NatSet.leaf NatSet.leaf) NatSet.leaf)))))) (NatSet.node 983536 (NatSet.node 939751 (NatSet.node 815702 (NatSet.node 775640 (NatSet.node 755634 (NatSet.node 753122 (NatSet.node 753112 NatSet.leaf NatSet.leaf) (NatSet.node 755624 NatSet.leaf NatSet.leaf)) (NatSet.node 763140 (NatSet.node 758606 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 813170 (NatSet.node 813160 (NatSet.node 788630 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 814421 (NatSet.node 814411 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 825666 (NatSet.node 820676 (NatSet.node 818184 (NatSet.node 818174 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 825664 (NatSet.node 820686 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 875710 (NatSet.node 850730 (NatSet.node 838670 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 938500 (NatSet.node 875720 NatSet.leaf NatSet.leaf) NatSet.leaf)))) (NatSet.node 953362 (NatSet.node 944655 (NatSet.node 942153 (NatSet.node 940902 (NatSet.node 940802 NatSet.leaf NatSet.leaf) (NatSet.node 942053 NatSet.leaf NatSet.leaf)) (NatSet.node 944605 (NatSet.node 943504 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 948508 (NatSet.node 947257 (NatSet.node 946006 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 952261 (NatSet.node 951010 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 968524 (NatSet.node 963420 (NatSet.node 958366 (NatSet.node 956014 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 965872 (NatSet.node 964771 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 977131 (NatSet.node 976030 (NatSet.node 971026 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 981034 (NatSet.node 978532 NatSet.leaf NatSet.leaf) NatSet.leaf))))) (NatSet.node 1133416 (NatSet.node 1064851 (NatSet.node 1005834 (NatSet.node 1003312 (NatSet.node 1000820 (NatSet.node 988440 NatSet.leaf NatSet.leaf) (NatSet.node 1002081 NatSet.leaf NatSet.leaf)) (NatSet.node 1005814 (NatSet.node 1003322 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 1025840 (NatSet.node 1013560 (NatSet.node 1008316 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1063370 (NatSet.node 1038340 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 1100890 (NatSet.node 1071106 (NatSet.node 1068454 (NatSet.node 1066102 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1088390 (NatSet.node 1076110 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 1128412 (NatSet.node 1127181 (NatSet.node 1126150 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1130954 (NatSet.node 1128422 NatSet.leaf NatSet.leaf) NatSet.leaf)))) (NatSet.node 1256104 (NatSet.node 1251050 (NatSet.node 1163436 (NatSet.node 1151170 (NatSet.node 1138460 NatSet.leaf NatSet.leaf) (NatSet.node 1163432 NatSet.leaf NatSet.leaf)) (NatSet.node 1188480 (NatSet.node 1188470 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 1252401 (NatSet.node 1252301 (NatSet.node 1251100 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1253652 (NatSet.node 1253552 NatSet.leaf NatSet.leaf) NatSet.leaf))) (NatSet.node 1276120 (NatSet.node 1258656 (NatSet.node 1258556 (NatSet.node 1256154 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1276070 (NatSet.node 1263540 NatSet.leaf NatSet.leaf) NatSet.leaf)) (NatSet.node 1376200 (NatSet.node 1313700 (NatSet.node 1288540 NatSet.leaf NatSet.leaf) NatSet.leaf) (NatSet.node 1438680 (NatSet.node 1438660 NatSet.leaf NatSet.leaf) NatSet.leaf))))))))

def hasEdge (p q : Nat) : Bool := edgeSet.mem (p * 1250 + q)

def bdim2 (s : Nat) : Nat :=
  if s == 0 then 0 else if s == 4 then 2 else 1

def decodeProfile (idx : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let p4 := idx % 2
  let t1 := idx / 2
  let p3 := t1 % 5
  let t2 := t1 / 5
  let p2 := t2 % 5
  let t3 := t2 / 5
  let p1 := t3 % 5
  let p0 := t3 / 5
  (p0, p1, p2, p3, p4)

def encodeProfile (p0 p1 p2 p3 p4 : Nat) : Nat :=
  (((p0 * 5 + p1) * 5 + p2) * 5 + p3) * 2 + p4

def profileDim (idx : Nat) : Nat :=
  let (p0, p1, p2, p3, p4) := decodeProfile idx
  bdim2 p0 + bdim2 p1 + bdim2 p2 + bdim2 p3 + p4

def isExt2 (a b : Nat) : Bool :=
  (a == 0 && (b == 1 || b == 2 || b == 3)) ||
  ((a == 1 || a == 2 || a == 3) && b == 4)

def join2 (a b : Nat) : Nat :=
  if a == 0 then b else if b == 0 then a else if a == b then a else 4

def changingBlock (pIdx qIdx : Nat) : Option Nat :=
  if pIdx >= 1250 || qIdx >= 1250 then none
  else
    let (p0, p1, p2, p3, p4) := decodeProfile pIdx
    let (q0, q1, q2, q3, q4) := decodeProfile qIdx
    let c0 := p0 != q0
    let c1 := p1 != q1
    let c2 := p2 != q2
    let c3 := p3 != q3
    let c4 := p4 != q4
    let cnt := (if c0 then 1 else 0) + (if c1 then 1 else 0) + (if c2 then 1 else 0) +
               (if c3 then 1 else 0) + (if c4 then 1 else 0)
    if cnt != 1 then none
    else if c0 && isExt2 p0 q0 then some 0
    else if c1 && isExt2 p1 q1 then some 1
    else if c2 && isExt2 p2 q2 then some 2
    else if c3 && isExt2 p3 q3 then some 3
    else if c4 && p4 == 0 && q4 == 1 then some 4
    else none

def edgeWeight (pIdx d : Nat) : Nat :=
  let (p0, p1, p2, p3, p4) := decodeProfile pIdx
  let r0 := bdim2 p0
  let r1 := bdim2 p1
  let r2 := bdim2 p2
  let r3 := bdim2 p3
  let r4 := p4
  let rTot := r0 + r1 + r2 + r3 + r4
  let f4 := 0
  let f3 := 1 - r4
  let f2 := f3 + (2 - r3)
  let f1 := f2 + (2 - r2)
  let f0 := f1 + (2 - r1)
  let fd := match d with
    | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | _ => f4
  let expVal := r0 * f0 + r1 * f1 + r2 * f2 + r3 * f3 + r4 * f4 + rTot + fd
  let spanChoices := match rTot with
    | 0 => 1 | 1 => 7 | 2 => 42 | 3 => 168 | _ => 0
  (1 <<< expVal) * spanChoices

/-- Check strictly sorted by `(p, q)`, valid 1-dim extension with `dim(p) <= 3`,
    out-degree `<= 2` in a single changing block, membership in `edgeSet`, and exact mass sum. -/
def checkByPAux (prevP prevQ : Nat) (first : Bool) (runP runCnt runBlk : Nat) (mass : Nat) :
    List (Nat × Nat) → Bool
  | [] => mass == 23335297024
  | (p, q) :: rest =>
    let ordOk := first || (prevP < p || (prevP == p && prevQ < q))
    if !ordOk || profileDim p > 3 || !hasEdge p q then false
    else
      match changingBlock p q with
      | none => false
      | some d =>
        if !first && p == runP then
          if runCnt >= 2 || runBlk != d then false
          else checkByPAux p q false runP (runCnt + 1) runBlk (mass + edgeWeight p d) rest
        else
          checkByPAux p q false p 1 d (mass + edgeWeight p d) rest

/-- Check `edgesByQ` is strictly sorted by `(q, p)`, has the same 401 edges (all in `edgeSet`
    and `edgesByQ.length = 401`, and `edgeSet` size = 401), and has in-degree `<= 2` in one block. -/
def checkByQAux (prevQ prevP : Nat) (first : Bool) (runQ runCnt runBlk : Nat) :
    List (Nat × Nat) → Bool
  | [] => true
  | (p, q) :: rest =>
    let ordOk := first || (prevQ < q || (prevQ == q && prevP < p))
    if !ordOk || !hasEdge p q then false
    else
      match changingBlock p q with
      | none => false
      | some d =>
        if !first && q == runQ then
          if runCnt >= 2 || runBlk != d then false
          else checkByQAux q p false runQ (runCnt + 1) runBlk rest
        else
          checkByQAux q p false q 1 d rest

def NatSet.count : NatSet → Nat
  | .leaf => 0
  | .node _ l r => 1 + l.count + r.count

def checkBasicAndMass : Bool :=
  edgesByP.length == 401 &&
  edgesByQ.length == 401 &&
  edgeSet.count == 401 &&
  checkByPAux 0 0 true 0 0 9 0 edgesByP &&
  checkByQAux 0 0 true 0 0 9 edgesByQ

def ext2List (s : Nat) : List Nat :=
  if s == 0 then [1, 2, 3] else if s == 4 then [] else [4]

def extensionsOf (pIdx : Nat) : List (Nat × Nat) :=
  let (p0, p1, p2, p3, p4) := decodeProfile pIdx
  (ext2List p0).map (fun s => (encodeProfile s p1 p2 p3 p4, 0)) ++
  (ext2List p1).map (fun s => (encodeProfile p0 s p2 p3 p4, 1)) ++
  (ext2List p2).map (fun s => (encodeProfile p0 p1 s p3 p4, 2)) ++
  (ext2List p3).map (fun s => (encodeProfile p0 p1 p2 s p4, 3)) ++
  (if p4 == 0 then [(encodeProfile p0 p1 p2 p3 1, 4)] else [])

def joinProfiles (a b : Nat) : Nat :=
  let (a0, a1, a2, a3, a4) := decodeProfile a
  let (b0, b1, b2, b3, b4) := decodeProfile b
  encodeProfile (join2 a0 b0) (join2 a1 b1) (join2 a2 b2) (join2 a3 b3)
    (if a4 == 1 || b4 == 1 then 1 else 0)

def checkOneProfileArcs (p : Nat) : Bool :=
  let exts := extensionsOf p
  exts.all fun (ai, bi) =>
    exts.all fun (aj, bj) =>
      if ai == aj then true
      else
        let ab := joinProfiles ai aj
        if !hasEdge ai ab then true
        else
          let bidirOk := !hasEdge aj ab || (bi == bj)
          let noTri := exts.all fun (ak, _) =>
            if ak == ai || ak == aj then true
            else !(hasEdge aj (joinProfiles aj ak) && hasEdge ak (joinProfiles ak ai))
          bidirOk && noTri

def allRangeFuel (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, len => if len == 0 then true else f lo
  | d + 1, lo, len =>
    if len == 0 then true
    else if len == 1 then f lo
    else
      let half := len / 2
      allRangeFuel f d lo half && allRangeFuel f d (lo + half) (len - half)

def checkTrianglesAndBidir : Bool :=
  allRangeFuel (fun n => if profileDim n <= 2 then checkOneProfileArcs n else true) 11 0 1250

theorem flag_table_basic_and_mass : checkBasicAndMass = true := by decide

theorem flag_table_triangles_and_bidir : checkTrianglesAndBidir = true := by decide

theorem flag_table_eta_identity :
    15 * 23335297024 * 134217728 = 16 * (2 ^ 36) * 42728205 := by decide

theorem flag_table_beats_wu_v4 :
    10661655 * 134217728 < 42728205 * 33554432 := by decide

end CapSet4aRecord.FlagTable
