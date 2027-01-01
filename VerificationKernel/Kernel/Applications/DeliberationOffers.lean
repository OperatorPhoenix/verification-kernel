import VerificationKernel.Kernel.Composition.LearnedDeliberation

/-! # Offers extracted from two numerical donors

Each binding states the two ordinary offers and the cost-adjusted learning offer on
every real input of its own straight-line source. The two shift laws below act
on the same source difference. The source constants and the complete expressions
remain explicit. The frozen campaign's continuation results have separate contracts.
-/

namespace FreshDeliberation
open VerificationKernel.Mechanics.Recovered.LearnedDeliberationField VerificationKernel.Mechanics.Recovered.LearnedDeliberationLoop

theorem shifted_up (x y t : ℝ) : max (x-y+t) 0 = max (x+t) y-y := by
  calc
    _ = max ((x+t)-y) (y-y) := by congr 1 <;> ring
    _ = _ := shifted_hinge _ _ _

theorem shifted_down (x y t : ℝ) : max (x-y-t) 0 = max (x-t) y-y := by
  calc
    _ = max ((x-t)-y) (y-y) := by congr 1 <;> ring
    _ = _ := shifted_hinge _ _ _

local macro "normalize_offers " a:term ", " b:term ", " c:term ", " d:term ", " h:term : tactic =>
  `(tactic| (dsimp only
             refine ⟨by ring, by ring, ?_⟩
             unfold option
             simp only [add_comm $h $a, add_comm $h $c, add_comm $h ($a-$b), add_comm $h ($c-$d),
               shifted_up, shifted_down]
             ring_nf))

theorem source_0fc53442dfeb (a b c d h fee : ℝ) :
    let n518797929f66 : ℝ := fee
    let nc3f86a0e3fef : ℝ := b
    let n046f41556c14 : ℝ := d
    let n7d471fda9301 : ℝ := a
    let n60f1072d5ee5 : ℝ := c
    let n7e0ca94fa4eb : ℝ := h
    let n54622dc6ee49 : ℝ := (1/2 : ℝ)
    let ndd3ab5f35774 : ℝ := 0
    let ncca94c8428b2 : ℝ := n7d471fda9301 - nc3f86a0e3fef
    let n331f609ab508 : ℝ := n60f1072d5ee5 - n046f41556c14
    let n9dc0fc68b37e : ℝ := (3/2 : ℝ)
    let nd3f801152632 : ℝ := n9dc0fc68b37e * ncca94c8428b2
    let n0d811c5d78b8 : ℝ := n331f609ab508 + nd3f801152632
    let nc896f0463c89 : ℝ := ncca94c8428b2 + n7e0ca94fa4eb
    let n867b789e7867 : ℝ := max nc896f0463c89 ndd3ab5f35774
    let n0c5a00c7373c : ℝ := ncca94c8428b2 - n7e0ca94fa4eb
    let n54ac2dad96de : ℝ := max n0c5a00c7373c ndd3ab5f35774
    let n12a3e7e12274 : ℝ := n54ac2dad96de + n867b789e7867
    let n577b86ea5ddf : ℝ := n9dc0fc68b37e * n12a3e7e12274
    let ndfbd1fb4f502 : ℝ := n331f609ab508 + n7e0ca94fa4eb
    let n84fea978aac3 : ℝ := max ndfbd1fb4f502 ndd3ab5f35774
    let n9230c52df078 : ℝ := n331f609ab508 - n7e0ca94fa4eb
    let n246a88e7c5b9 : ℝ := max n9230c52df078 ndd3ab5f35774
    let nad2aad79ead1 : ℝ := n246a88e7c5b9 + n84fea978aac3
    let nd606c8a359ce : ℝ := nad2aad79ead1 + n577b86ea5ddf
    let naa89411c01e4 : ℝ := n54622dc6ee49 * nd606c8a359ce
    let nee7c71b151ae : ℝ := naa89411c01e4 - n518797929f66
    n0d811c5d78b8 = (3/2 : ℝ)*(a-b)+1*(c-d) ∧ ndd3ab5f35774=0 ∧
    nee7c71b151ae = (3/2 : ℝ)*option (a-b) 0 h + 1*option (c-d) 0 h - fee := by
  normalize_offers a, b, c, d, h

theorem source_2a74de8aee15 (a b c d h fee : ℝ) :
    let n00544a660e3a : ℝ := h
    let n319956907f5e : ℝ := c
    let ne50844ffd403 : ℝ := b
    let n0255f61abfa9 : ℝ := fee
    let n7875ec718081 : ℝ := d
    let ne50658a5bb3d : ℝ := a
    let n9411a78a396d : ℝ := (1/2 : ℝ)
    let n40732b72acdd : ℝ := 0
    let ne51594380f50 : ℝ := n7875ec718081 + ne50844ffd403
    let n2c9174bf0176 : ℝ := n319956907f5e + ne50658a5bb3d
    let nb150c983da88 : ℝ := n2c9174bf0176 - ne51594380f50
    let n9dd2732e5670 : ℝ := n00544a660e3a + ne50658a5bb3d
    let n04e02be3dc02 : ℝ := max n9dd2732e5670 ne50844ffd403
    let n5359e39e8614 : ℝ := ne50658a5bb3d - n00544a660e3a
    let ne2122a6c8f8f : ℝ := max n5359e39e8614 ne50844ffd403
    let n0787b75a5a73 : ℝ := ne2122a6c8f8f + n04e02be3dc02
    let n4e5948d98ffc : ℝ := n9411a78a396d * n0787b75a5a73
    let n9b34911bd4bd : ℝ := n00544a660e3a + n319956907f5e
    let nc5af0e8e6348 : ℝ := max n9b34911bd4bd n7875ec718081
    let n364185718a93 : ℝ := n319956907f5e - n00544a660e3a
    let ndd6b2d3c39ed : ℝ := max n364185718a93 n7875ec718081
    let n8a13943bd187 : ℝ := ndd6b2d3c39ed + nc5af0e8e6348
    let n5f228ef0739a : ℝ := n9411a78a396d * n8a13943bd187
    let nd4da012862c4 : ℝ := n4e5948d98ffc + n5f228ef0739a
    let n625f18e7c7f0 : ℝ := nd4da012862c4 - ne51594380f50
    let n0c185ac3c4e5 : ℝ := n625f18e7c7f0 - n0255f61abfa9
    nb150c983da88 = 1*(a-b)+1*(c-d) ∧ n40732b72acdd=0 ∧
    n0c185ac3c4e5 = 1*option (a-b) 0 h + 1*option (c-d) 0 h - fee := by
  normalize_offers a, b, c, d, h

theorem source_6cd67bc750e3 (a b c d h fee : ℝ) :
    let ne7955ea7aa25 : ℝ := fee
    let n7d65fa47b1ab : ℝ := c
    let na80fd33f958e : ℝ := h
    let n8dbf90973c55 : ℝ := b
    let nc16ed372e394 : ℝ := d
    let n738604ff9ead : ℝ := a
    let nd975ca8dde13 : ℝ := (1/2 : ℝ)
    let n08490b246e12 : ℝ := 0
    let n4cbade59c03b : ℝ := n8dbf90973c55 + nc16ed372e394
    let n438134efe767 : ℝ := n7d65fa47b1ab + n738604ff9ead
    let n7e7fcc48017a : ℝ := n438134efe767 - n4cbade59c03b
    let n540d94818cd2 : ℝ := n738604ff9ead + na80fd33f958e
    let n99147666c8cf : ℝ := max n540d94818cd2 n8dbf90973c55
    let n67eb70ff56df : ℝ := n738604ff9ead - na80fd33f958e
    let nf5dc0cdf0429 : ℝ := max n67eb70ff56df n8dbf90973c55
    let n80991e3a1b03 : ℝ := nf5dc0cdf0429 + n99147666c8cf
    let n2b04a19106f9 : ℝ := nd975ca8dde13 * n80991e3a1b03
    let n6e27c7bf9537 : ℝ := n7d65fa47b1ab + na80fd33f958e
    let n14aac0da5b64 : ℝ := max n6e27c7bf9537 nc16ed372e394
    let n1526a51ff5f6 : ℝ := n7d65fa47b1ab - na80fd33f958e
    let n507391a4f012 : ℝ := max n1526a51ff5f6 nc16ed372e394
    let nbc72eaec5458 : ℝ := n14aac0da5b64 + n507391a4f012
    let n79b6d1965712 : ℝ := nd975ca8dde13 * nbc72eaec5458
    let n8fcf4a5b508d : ℝ := n79b6d1965712 + n2b04a19106f9
    let n8db9e78bdf0d : ℝ := n8fcf4a5b508d - n4cbade59c03b
    let nddc60efb929f : ℝ := n8db9e78bdf0d - ne7955ea7aa25
    n7e7fcc48017a = 1*(a-b)+1*(c-d) ∧ n08490b246e12=0 ∧
    nddc60efb929f = 1*option (a-b) 0 h + 1*option (c-d) 0 h - fee := by
  normalize_offers a, b, c, d, h

theorem source_772650733e01 (a b c d h fee : ℝ) :
    let n3e3f08d0abf0 : ℝ := fee
    let nc41aa53e0b70 : ℝ := c
    let nac0606bf25ce : ℝ := d
    let n7765e344c3af : ℝ := b
    let na29b55b94e2b : ℝ := a
    let nbc80d2fe3143 : ℝ := h
    let n04dab9d3c842 : ℝ := (1/2 : ℝ)
    let n7cd352e7066a : ℝ := 0
    let n60f4dd581be0 : ℝ := nac0606bf25ce + n7765e344c3af
    let n99f3d10cf23e : ℝ := na29b55b94e2b + nc41aa53e0b70
    let n9a7fde622d56 : ℝ := n99f3d10cf23e - n60f4dd581be0
    let n75e0294ae433 : ℝ := nbc80d2fe3143 + na29b55b94e2b
    let nc6089ae1d194 : ℝ := max n75e0294ae433 n7765e344c3af
    let n1572bf070651 : ℝ := na29b55b94e2b - nbc80d2fe3143
    let n32e23edffa57 : ℝ := max n1572bf070651 n7765e344c3af
    let n400ed4ff79cc : ℝ := nc6089ae1d194 + n32e23edffa57
    let n378adbe75b83 : ℝ := n04dab9d3c842 * n400ed4ff79cc
    let n718ae13b072c : ℝ := nc41aa53e0b70 + nbc80d2fe3143
    let n003fe5c1a4f8 : ℝ := max n718ae13b072c nac0606bf25ce
    let n4001252efe78 : ℝ := nc41aa53e0b70 - nbc80d2fe3143
    let n1927d8874079 : ℝ := max n4001252efe78 nac0606bf25ce
    let n2af0a9b35c58 : ℝ := n003fe5c1a4f8 + n1927d8874079
    let n0ca6130db85e : ℝ := n04dab9d3c842 * n2af0a9b35c58
    let n9a20c9ebde75 : ℝ := n0ca6130db85e + n378adbe75b83
    let n4d01436a1053 : ℝ := n9a20c9ebde75 - n60f4dd581be0
    let n40361555de94 : ℝ := n4d01436a1053 - n3e3f08d0abf0
    n9a7fde622d56 = 1*(a-b)+1*(c-d) ∧ n7cd352e7066a=0 ∧
    n40361555de94 = 1*option (a-b) 0 h + 1*option (c-d) 0 h - fee := by
  normalize_offers a, b, c, d, h

theorem source_95568f052430 (a b c d h fee : ℝ) :
    let nceee2a96116c : ℝ := c
    let nc157a4ab8346 : ℝ := b
    let ndcd63880367c : ℝ := h
    let nf2f8c8ed0786 : ℝ := a
    let n12486eb157cf : ℝ := fee
    let n0c2b0ee5bf00 : ℝ := d
    let n652591994159 : ℝ := (1/2 : ℝ)
    let n2fe9173854bb : ℝ := 0
    let n5f72d08854a6 : ℝ := nf2f8c8ed0786 - nc157a4ab8346
    let n050f4cac5827 : ℝ := nceee2a96116c - n0c2b0ee5bf00
    let n0fee536f26e7 : ℝ := (3/2 : ℝ)
    let n3a0493fe3362 : ℝ := n0fee536f26e7 * n5f72d08854a6
    let n9bb10b71ef1c : ℝ := n3a0493fe3362 + n050f4cac5827
    let n550fa9e03a92 : ℝ := n5f72d08854a6 + ndcd63880367c
    let n5bf27605230c : ℝ := max n550fa9e03a92 n2fe9173854bb
    let n4b4cfcf9809e : ℝ := n5f72d08854a6 - ndcd63880367c
    let nfd55a26e803f : ℝ := max n4b4cfcf9809e n2fe9173854bb
    let nb4b6da624884 : ℝ := n5bf27605230c + nfd55a26e803f
    let n49cc718df609 : ℝ := n0fee536f26e7 * nb4b6da624884
    let n761eafbb6ed8 : ℝ := ndcd63880367c + n050f4cac5827
    let n3f842e4c7662 : ℝ := max n761eafbb6ed8 n2fe9173854bb
    let nfacbdd0b6210 : ℝ := n050f4cac5827 - ndcd63880367c
    let nde0dc60180e3 : ℝ := max nfacbdd0b6210 n2fe9173854bb
    let nd48fd414f6be : ℝ := n3f842e4c7662 + nde0dc60180e3
    let ndfb312d7c1ec : ℝ := n49cc718df609 + nd48fd414f6be
    let n4caa6f7e3e0b : ℝ := n652591994159 * ndfb312d7c1ec
    let n4efdfe250109 : ℝ := n4caa6f7e3e0b - n12486eb157cf
    n9bb10b71ef1c = (3/2 : ℝ)*(a-b)+1*(c-d) ∧ n2fe9173854bb=0 ∧
    n4efdfe250109 = (3/2 : ℝ)*option (a-b) 0 h + 1*option (c-d) 0 h - fee := by
  normalize_offers a, b, c, d, h

theorem source_9d1069f651fb (a b c d h fee : ℝ) :
    let n54658e39391a : ℝ := d
    let n4d143cd11999 : ℝ := h
    let n1cc25cdac5ab : ℝ := a
    let nb7dc2d81f3ce : ℝ := c
    let n2a62af49d580 : ℝ := b
    let nf152a86a1b96 : ℝ := fee
    let nd6a2217acb8e : ℝ := (1/2 : ℝ)
    let nc2d2f5dff583 : ℝ := 0
    let n6a41aa8be0d8 : ℝ := n54658e39391a + n2a62af49d580
    let n8ef2fabc857b : ℝ := n1cc25cdac5ab + nb7dc2d81f3ce
    let n277c1e6f4c71 : ℝ := n8ef2fabc857b - n6a41aa8be0d8
    let n71a1dff7ee07 : ℝ := n4d143cd11999 + n1cc25cdac5ab
    let nc23c65001fe6 : ℝ := max n71a1dff7ee07 n2a62af49d580
    let n960d77dcc605 : ℝ := n1cc25cdac5ab - n4d143cd11999
    let nd82451c2780a : ℝ := max n960d77dcc605 n2a62af49d580
    let n0af0fd560441 : ℝ := nc23c65001fe6 + nd82451c2780a
    let na6be2e157033 : ℝ := nd6a2217acb8e * n0af0fd560441
    let n468be5389eae : ℝ := n4d143cd11999 + nb7dc2d81f3ce
    let n51f0f5da0316 : ℝ := max n468be5389eae n54658e39391a
    let n4fdf69916924 : ℝ := nb7dc2d81f3ce - n4d143cd11999
    let na300a67bec39 : ℝ := max n4fdf69916924 n54658e39391a
    let nf62d7c0a1876 : ℝ := n51f0f5da0316 + na300a67bec39
    let nc150a5340c4c : ℝ := nd6a2217acb8e * nf62d7c0a1876
    let n2812afad22bb : ℝ := nc150a5340c4c + na6be2e157033
    let nfd89094c7312 : ℝ := n2812afad22bb - n6a41aa8be0d8
    let n8ea89a073c9f : ℝ := nfd89094c7312 - nf152a86a1b96
    n277c1e6f4c71 = 1*(a-b)+1*(c-d) ∧ nc2d2f5dff583=0 ∧
    n8ea89a073c9f = 1*option (a-b) 0 h + 1*option (c-d) 0 h - fee := by
  normalize_offers a, b, c, d, h

theorem source_df75ae8d278f (a b c d h fee : ℝ) :
    let n8367ad6dc4b7 : ℝ := c
    let n7f6767ac9729 : ℝ := fee
    let n1aeac14566d1 : ℝ := b
    let nf7c0277e5fe4 : ℝ := h
    let n3081375ca2b6 : ℝ := a
    let nc8f7b735061b : ℝ := d
    let nb542a5aa2812 : ℝ := (1/2 : ℝ)
    let na247ad4a8d18 : ℝ := 0
    let n929a6d14572b : ℝ := n3081375ca2b6 - n1aeac14566d1
    let nfa7ffc4181f1 : ℝ := n8367ad6dc4b7 - nc8f7b735061b
    let n4f1660c99bd6 : ℝ := (3/2 : ℝ)
    let n8815b6cc1a54 : ℝ := n4f1660c99bd6 * n929a6d14572b
    let ne0027c60e002 : ℝ := n8815b6cc1a54 + nfa7ffc4181f1
    let n4bebdfe0bf46 : ℝ := n929a6d14572b + nf7c0277e5fe4
    let ndbb4f9dccc23 : ℝ := max n4bebdfe0bf46 na247ad4a8d18
    let n2757bd8460cd : ℝ := n929a6d14572b - nf7c0277e5fe4
    let neeee74be8698 : ℝ := max n2757bd8460cd na247ad4a8d18
    let n751e8b50bb69 : ℝ := neeee74be8698 + ndbb4f9dccc23
    let n3e674c26572e : ℝ := n4f1660c99bd6 * n751e8b50bb69
    let n95ffb168dcc1 : ℝ := nf7c0277e5fe4 + nfa7ffc4181f1
    let na6782a2360ac : ℝ := max n95ffb168dcc1 na247ad4a8d18
    let nab8718fc8c8b : ℝ := nfa7ffc4181f1 - nf7c0277e5fe4
    let ne5ce134214b0 : ℝ := max nab8718fc8c8b na247ad4a8d18
    let n4869cff651ae : ℝ := ne5ce134214b0 + na6782a2360ac
    let n8c46e31bd141 : ℝ := n4869cff651ae + n3e674c26572e
    let n89bf4552fc2b : ℝ := nb542a5aa2812 * n8c46e31bd141
    let n326a0f4f8802 : ℝ := n89bf4552fc2b - n7f6767ac9729
    ne0027c60e002 = (3/2 : ℝ)*(a-b)+1*(c-d) ∧ na247ad4a8d18=0 ∧
    n326a0f4f8802 = (3/2 : ℝ)*option (a-b) 0 h + 1*option (c-d) 0 h - fee := by
  normalize_offers a, b, c, d, h

theorem source_feeb255e7dd5 (a b c d h fee : ℝ) :
    let nfe870e6c6093 : ℝ := h
    let n6926922734ca : ℝ := d
    let n6c7b1b0fc10e : ℝ := b
    let n67dc76dc340f : ℝ := a
    let nf3f6688a1123 : ℝ := fee
    let n76b0094a83a0 : ℝ := c
    let n73ab4ebbf831 : ℝ := (1/2 : ℝ)
    let n621c6f724229 : ℝ := 0
    let nf51818f082ed : ℝ := n67dc76dc340f - n6c7b1b0fc10e
    let n368a63225981 : ℝ := n76b0094a83a0 - n6926922734ca
    let nce27866b70ff : ℝ := (3/2 : ℝ)
    let n28e29d83239a : ℝ := nce27866b70ff * nf51818f082ed
    let n4c4d5d25c59d : ℝ := n368a63225981 + n28e29d83239a
    let nc563fd6c2b6c : ℝ := nf51818f082ed + nfe870e6c6093
    let n35aa4dd1448c : ℝ := max nc563fd6c2b6c n621c6f724229
    let n1526d06ddcf6 : ℝ := nf51818f082ed - nfe870e6c6093
    let n9e66c61c5bc8 : ℝ := max n1526d06ddcf6 n621c6f724229
    let n88c4ac43c2a0 : ℝ := n9e66c61c5bc8 + n35aa4dd1448c
    let nc4aa3e7fb8ff : ℝ := nce27866b70ff * n88c4ac43c2a0
    let nf0f304bae0cf : ℝ := n368a63225981 + nfe870e6c6093
    let n12264df2db71 : ℝ := max nf0f304bae0cf n621c6f724229
    let ndb1c310489e0 : ℝ := n368a63225981 - nfe870e6c6093
    let nd6cc8cae6fa9 : ℝ := max ndb1c310489e0 n621c6f724229
    let n89b37a2c1bbf : ℝ := n12264df2db71 + nd6cc8cae6fa9
    let n466e203ba586 : ℝ := n89b37a2c1bbf + nc4aa3e7fb8ff
    let nf840df2289dd : ℝ := n73ab4ebbf831 * n466e203ba586
    let nf57391127185 : ℝ := nf840df2289dd - nf3f6688a1123
    n4c4d5d25c59d = (3/2 : ℝ)*(a-b)+1*(c-d) ∧ n621c6f724229=0 ∧
    nf57391127185 = (3/2 : ℝ)*option (a-b) 0 h + 1*option (c-d) 0 h - fee := by
  normalize_offers a, b, c, d, h

end FreshDeliberation
