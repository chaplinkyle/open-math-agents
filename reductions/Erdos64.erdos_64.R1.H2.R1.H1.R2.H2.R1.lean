import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R2

-- Reduction Erdos64.erdos_64.R1.H2.R1.H1.R2.H2.R1 of step Erdos64.erdos_64.R1.H2.R1.H1.R2.H2
-- Credit: @chaplinkyle

/- Structural reduction of the non-bipartite nearly-cubic two-terminal case
(`R1.H2.R1.H1.R2.H2`): by the handshaking lemma, `|V|` is even; assuming no dyadic cycle of
length `2 ^ k` (`k ≥ 2`), `D` is `C_4`-free and `C_8`-free. Splitting on the presence of a
triangle yields:
- `H1` (triangle-free, girth ≥ 5): Moore expansion around a degree-3 neighbor of `a`
  establishes `8 ≤ |V|` and `Even |V|`.
- `H2` (contains a triangle): since `¬ D.Adj a b`, every triangle has at least two vertices
  of degree 3, external neighbors of any triangle are pairwise distinct, and parity yields
  `6 ≤ |V|` and `Even |V|`. -/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H2_R1

open SimpleGraph
open scoped Classical

private theorem exists_four_cycle_of_two_common {V : Type} (D : SimpleGraph V)
    [Fintype V] [DecidableRel D.Adj] {u v x y : V}
    (huv : u ≠ v) (hxy : x ≠ y)
    (hux : D.Adj u x) (hxv : D.Adj x v) (hvy : D.Adj v y) (hyu : D.Adj y u) :
    ∃ (k : ℕ) (w : V) (c : D.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  have hux_ne : u ≠ x := D.ne_of_adj hux
  have huy_ne : u ≠ y := (D.ne_of_adj hyu).symm
  have hvx_ne : v ≠ x := (D.ne_of_adj hxv).symm
  have hvy_ne : v ≠ y := D.ne_of_adj hvy
  let c : D.Walk u u := .cons hux (.cons hxv (.cons hvy (.cons hyu .nil)))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [c], ?_⟩
    · simp [c, Sym2.eq_iff, huv, huv.symm, hxy, hxy.symm, hux_ne, hux_ne.symm,
        huy_ne, huy_ne.symm, hvx_ne, hvx_ne.symm, hvy_ne, hvy_ne.symm]
    · simp [c, huv.symm, hxy, hux_ne.symm, huy_ne.symm, hvx_ne.symm, hvy_ne]
  exact ⟨2, u, c, le_refl 2, hc, by simp [c]⟩

private theorem common_neighbor_le_one {V : Type} (D : SimpleGraph V)
    [Fintype V] [DecidableRel D.Adj]
    (hno : ¬ ∃ (k : ℕ) (w : V) (c : D.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (u v : V) (huv : u ≠ v) :
    (D.neighborFinset u ∩ D.neighborFinset v).card ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
  rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hx hy
  exact hno (exists_four_cycle_of_two_common D huv hxy hx.1 hx.2.symm hy.2 hy.1.symm)

private theorem no_eight_cycle {V : Type} (D : SimpleGraph V)
    [Fintype V] [DecidableRel D.Adj]
    (hno : ¬ ∃ (k : ℕ) (w : V) (c : D.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ¬ ∃ (v : V) (c : D.Walk v v), c.IsCycle ∧ c.length = 8 := by
  rintro ⟨v, c, hc, hlen⟩
  exact hno ⟨3, v, c, by omega, hc, by simpa using hlen⟩

private theorem not_two_common {V : Type} (D : SimpleGraph V)
    [Fintype V] [DecidableRel D.Adj]
    (hc4 : ∀ u v, u ≠ v → (D.neighborFinset u ∩ D.neighborFinset v).card ≤ 1)
    {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y)
    (hux : D.Adj u x) (hvx : D.Adj v x) (huy : D.Adj u y) (hvy : D.Adj v y) : False := by
  have hle := hc4 u v huv
  have hsub : ({x, y} : Finset V) ⊆ D.neighborFinset u ∩ D.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact ⟨hux, hvx⟩
    · exact ⟨huy, hvy⟩
  have h2 : 2 ≤ ({x, y} : Finset V).card := by rw [Finset.card_pair hxy]
  have := Finset.card_le_card hsub
  omega

private theorem even_card_nearly_cubic {V : Type} (D : SimpleGraph V)
    [Fintype V] [DecidableRel D.Adj] (a b : V) (hab : a ≠ b)
    (hda : D.degree a = 2) (hdb : D.degree b = 2)
    (h3 : ∀ x, x ≠ a → x ≠ b → D.degree x = 3) :
    Even (Fintype.card V) := by
  have hhand : ∑ v : V, D.degree v = 2 * D.edgeFinset.card :=
    D.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, D.degree v = 2 + 2 + 3 * (Fintype.card V - 2) := by
    let R : Finset V := (Finset.univ.erase a).erase b
    have hb_in : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    have ha_in : a ∈ (Finset.univ : Finset V) := Finset.mem_univ a
    have h1 : ∑ v : V, D.degree v = D.degree a + ∑ v ∈ Finset.univ.erase a, D.degree v :=
      (Finset.add_sum_erase Finset.univ (fun v => D.degree v) ha_in).symm
    have h2 : ∑ v ∈ Finset.univ.erase a, D.degree v = D.degree b + ∑ v ∈ R, D.degree v :=
      (Finset.add_sum_erase (Finset.univ.erase a) (fun v => D.degree v) hb_in).symm
    have hRsum : ∑ v ∈ R, D.degree v = 3 * R.card := by
      have hcongr : ∑ v ∈ R, D.degree v = ∑ _v ∈ R, 3 := by
        refine Finset.sum_congr rfl ?_
        intro v hv
        simp only [R, Finset.mem_erase] at hv
        exact h3 v hv.2.1 hv.1
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    have hRcard : R.card = Fintype.card V - 2 := by
      simp only [R, Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha_in, Finset.card_univ]
      omega
    rw [h1, h2, hda, hdb, hRsum, hRcard]
    omega
  have h2le : 2 ≤ Fintype.card V := by
    have hpair : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
    have hle : ({a, b} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  exact ⟨Fintype.card V / 2, by omega⟩

private theorem card_ge_eight_triangle_free {V : Type} (D : SimpleGraph V)
    [Fintype V] [DecidableRel D.Adj] (a b : V) (hab : a ≠ b) (hnadj : ¬ D.Adj a b)
    (hda : D.degree a = 2) (hdb : D.degree b = 2)
    (h3 : ∀ x, x ≠ a → x ≠ b → D.degree x = 3)
    (hc4 : ∀ u v, u ≠ v → (D.neighborFinset u ∩ D.neighborFinset v).card ≤ 1)
    (htri : ∀ x y z, D.Adj x y → D.Adj y z → ¬ D.Adj z x) :
    8 ≤ Fintype.card V := by
  have ha_pos : 0 < (D.neighborFinset a).card := by
    rw [D.card_neighborFinset_eq_degree, hda]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp ha_pos
  have hav : D.Adj a v := (mem_neighborFinset D a v).mp hv
  have hva : v ≠ a := (D.ne_of_adj hav).symm
  have hvb : v ≠ b := fun h => hnadj (h ▸ hav)
  have hdv : D.degree v = 3 := h3 v hva hvb
  let N1 : Finset V := D.neighborFinset v
  let B : V → Finset V := fun u => (D.neighborFinset u).erase v
  let N2 : Finset V := N1.biUnion B
  have hv_not_N1 : v ∉ N1 := by simp [N1, mem_neighborFinset]
  have hdisj_B : (N1 : Set V).PairwiseDisjoint B := by
    intro u1 hu1 u2 hu2 hne
    change Disjoint (B u1) (B u2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [B, Finset.mem_erase, mem_neighborFinset] at hw1 hw2
    simp only [N1, Finset.mem_coe, mem_neighborFinset] at hu1 hu2
    exact not_two_common D hc4 hne hw1.1.symm hu1.symm hu2.symm hw1.2 hw2.2
  have hdisj12 : Disjoint (insert v N1) N2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [N2, Finset.mem_biUnion, B, Finset.mem_erase, mem_neighborFinset, N1] at hw2
    rcases hw2 with ⟨u, hvu, hwv, huw⟩
    simp only [Finset.mem_insert, N1, mem_neighborFinset] at hw1
    rcases hw1 with hw_eq | hvw
    · exact hwv hw_eq
    · exact htri v u w hvu huw hvw.symm
  have hN1_card : N1.card = 3 := by rw [D.card_neighborFinset_eq_degree, hdv]
  have hdiff_pos : 0 < (N1 \ ({a, b} : Finset V)).card := by
    have hsub : (N1 ∩ ({a, b} : Finset V)).card ≤ ({a, b} : Finset V).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hpair : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
    have hsum := Finset.card_sdiff_add_card_inter N1 ({a, b} : Finset V)
    omega
  obtain ⟨u0, hu0_mem⟩ := Finset.card_pos.mp hdiff_pos
  have hu0_N1 : u0 ∈ N1 := (Finset.mem_sdiff.mp hu0_mem).1
  have hu0_not : u0 ∉ ({a, b} : Finset V) := (Finset.mem_sdiff.mp hu0_mem).2
  have hu0_a : u0 ≠ a := fun h => hu0_not (by simp [h])
  have hu0_b : u0 ≠ b := fun h => hu0_not (by simp [h])
  have hN2_ge : 4 ≤ N2.card := by
    rw [Finset.card_biUnion hdisj_B]
    rw [← Finset.add_sum_erase N1 (fun u => (B u).card) hu0_N1]
    have hBu0 : (B u0).card = 2 := by
      have hvu0 : D.Adj v u0 := (mem_neighborFinset D v u0).mp hu0_N1
      have hv_in : v ∈ D.neighborFinset u0 := (mem_neighborFinset D u0 v).mpr hvu0.symm
      rw [Finset.card_erase_of_mem hv_in, D.card_neighborFinset_eq_degree, h3 u0 hu0_a hu0_b]
    have hrest : ∀ u ∈ N1.erase u0, 1 ≤ (B u).card := by
      intro u hu
      have huN : u ∈ N1 := Finset.mem_of_mem_erase hu
      have hvu : D.Adj v u := (mem_neighborFinset D v u).mp huN
      have hv_in : v ∈ D.neighborFinset u := (mem_neighborFinset D u v).mpr hvu.symm
      have hdu : 2 ≤ D.degree u := by
        by_cases hua : u = a
        · subst hua; omega
        · by_cases hub : u = b
          · subst hub; omega
          · have := h3 u hua hub; omega
      have hcard : (B u).card = D.degree u - 1 := by
        simp [B, Finset.card_erase_of_mem hv_in, D.card_neighborFinset_eq_degree]
      omega
    have hsum_rest : (N1.erase u0).card ≤ ∑ u ∈ N1.erase u0, (B u).card := by
      calc (N1.erase u0).card = ∑ _u ∈ N1.erase u0, 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ u ∈ N1.erase u0, (B u).card := Finset.sum_le_sum hrest
    have herase_card : (N1.erase u0).card = 2 := by
      rw [Finset.card_erase_of_mem hu0_N1, hN1_card]
    omega
  have hUcard : (insert v N1 ∪ N2).card = 1 + N1.card + N2.card := by
    rw [Finset.card_union_of_disjoint hdisj12, Finset.card_insert_of_notMem hv_not_N1]
    omega
  have hle : (insert v N1 ∪ N2).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

private theorem triangle_at_least_two_deg_three {V : Type} (D : SimpleGraph V)
    [Fintype V] [DecidableRel D.Adj] (a b : V) (hnadj : ¬ D.Adj a b)
    (h3 : ∀ x, x ≠ a → x ≠ b → D.degree x = 3)
    (x y z : V) (hxy : D.Adj x y) (hyz : D.Adj y z) (hzx : D.Adj z x) :
    (D.degree x = 3 ∧ D.degree y = 3) ∨
    (D.degree y = 3 ∧ D.degree z = 3) ∨
    (D.degree z = 3 ∧ D.degree x = 3) := by
  by_cases hx : x = a ∨ x = b
  · rcases hx with hxa | hxb
    · have hy_ne_a : y ≠ a := hxa ▸ (D.ne_of_adj hxy).symm
      have hy_ne_b : y ≠ b := fun h => hnadj (hxa ▸ h ▸ hxy)
      have hz_ne_a : z ≠ a := hxa ▸ D.ne_of_adj hzx
      have hz_ne_b : z ≠ b := fun h => hnadj (hxa ▸ h ▸ hzx.symm)
      exact Or.inr (Or.inl ⟨h3 y hy_ne_a hy_ne_b, h3 z hz_ne_a hz_ne_b⟩)
    · have hy_ne_b : y ≠ b := hxb ▸ (D.ne_of_adj hxy).symm
      have hy_ne_a : y ≠ a := fun h => hnadj (hxb ▸ h ▸ hxy.symm)
      have hz_ne_b : z ≠ b := hxb ▸ D.ne_of_adj hzx
      have hz_ne_a : z ≠ a := fun h => hnadj (hxb ▸ h ▸ hzx)
      exact Or.inr (Or.inl ⟨h3 y hy_ne_a hy_ne_b, h3 z hz_ne_a hz_ne_b⟩)
  · push Not at hx
    have hdx : D.degree x = 3 := h3 x hx.1 hx.2
    by_cases hy : y = a ∨ y = b
    · rcases hy with hya | hyb
      · have hz_ne_a : z ≠ a := hya ▸ (D.ne_of_adj hyz).symm
        have hz_ne_b : z ≠ b := fun h => hnadj (hya ▸ h ▸ hyz)
        exact Or.inr (Or.inr ⟨h3 z hz_ne_a hz_ne_b, hdx⟩)
      · have hz_ne_b : z ≠ b := hyb ▸ (D.ne_of_adj hyz).symm
        have hz_ne_a : z ≠ a := fun h => hnadj (hyb ▸ h ▸ hyz.symm)
        exact Or.inr (Or.inr ⟨h3 z hz_ne_a hz_ne_b, hdx⟩)
    · push Not at hy
      exact Or.inl ⟨hdx, h3 y hy.1 hy.2⟩

private theorem triangle_ext_neighbors_distinct {V : Type} (D : SimpleGraph V)
    [Fintype V] [DecidableRel D.Adj]
    (hc4 : ∀ u v, u ≠ v → (D.neighborFinset u ∩ D.neighborFinset v).card ≤ 1)
    (x y z wx wy wz : V)
    (hxy : D.Adj x y) (hyz : D.Adj y z) (hzx : D.Adj z x)
    (hxw : D.Adj x wx) (_hwy : wx ≠ y) (hwz : wx ≠ z)
    (hyw : D.Adj y wy) (hwx : wy ≠ x) (_hwyz : wy ≠ z)
    (hzw : D.Adj z wz) (_hwzx : wz ≠ x) (hwzy : wz ≠ y) :
    wx ≠ wy ∧ wy ≠ wz ∧ wz ≠ wx := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact not_two_common D hc4 (D.ne_of_adj hxy) hwz.symm hzx.symm hyz hxw (h ▸ hyw)
  · intro h
    exact not_two_common D hc4 (D.ne_of_adj hyz) hwx.symm hxy.symm hzx hyw (h ▸ hzw)
  · intro h
    exact not_two_common D hc4 (D.ne_of_adj hzx) hwzy.symm hyz.symm hxy hzw (h ▸ hxw)

private theorem card_ge_six_of_triangle {V : Type} (D : SimpleGraph V)
    [Fintype V] [DecidableRel D.Adj]
    (heven : Even (Fintype.card V))
    (hc4 : ∀ u v, u ≠ v → (D.neighborFinset u ∩ D.neighborFinset v).card ≤ 1)
    {x y z : V} (hxy : D.Adj x y) (hyz : D.Adj y z) (hzx : D.Adj z x)
    (hdx : D.degree x = 3) (hdy : D.degree y = 3) :
    6 ≤ Fintype.card V := by
  have hx_ne_y : x ≠ y := D.ne_of_adj hxy
  have hy_ne_z : y ≠ z := D.ne_of_adj hyz
  have hz_ne_x : z ≠ x := D.ne_of_adj hzx
  have hx_ext : 0 < ((D.neighborFinset x).erase y |>.erase z).card := by
    have hy_in : y ∈ D.neighborFinset x := (mem_neighborFinset D x y).mpr hxy
    have hz_in : z ∈ (D.neighborFinset x).erase y :=
      Finset.mem_erase.mpr ⟨hy_ne_z.symm, (mem_neighborFinset D x z).mpr hzx.symm⟩
    rw [Finset.card_erase_of_mem hz_in, Finset.card_erase_of_mem hy_in,
      D.card_neighborFinset_eq_degree, hdx]
    omega
  obtain ⟨wx, hwx_mem⟩ := Finset.card_pos.mp hx_ext
  have hwx_z : wx ≠ z := (Finset.mem_erase.mp hwx_mem).1
  have hwx_y : wx ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hwx_mem).2).1
  have hxwx : D.Adj x wx :=
    (mem_neighborFinset D x wx).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hwx_mem).2).2
  have hwx_x : wx ≠ x := (D.ne_of_adj hxwx).symm
  have hy_ext : 0 < ((D.neighborFinset y).erase x |>.erase z).card := by
    have hx_in : x ∈ D.neighborFinset y := (mem_neighborFinset D y x).mpr hxy.symm
    have hz_in : z ∈ (D.neighborFinset y).erase x :=
      Finset.mem_erase.mpr ⟨hz_ne_x, (mem_neighborFinset D y z).mpr hyz⟩
    rw [Finset.card_erase_of_mem hz_in, Finset.card_erase_of_mem hx_in,
      D.card_neighborFinset_eq_degree, hdy]
    omega
  obtain ⟨wy, hwy_mem⟩ := Finset.card_pos.mp hy_ext
  have hwy_z : wy ≠ z := (Finset.mem_erase.mp hwy_mem).1
  have hwy_x : wy ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hwy_mem).2).1
  have hywy : D.Adj y wy :=
    (mem_neighborFinset D y wy).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hwy_mem).2).2
  have hwy_y : wy ≠ y := (D.ne_of_adj hywy).symm
  have hwx_wy : wx ≠ wy := fun h =>
    not_two_common D hc4 hx_ne_y hwx_z.symm hzx.symm hyz hxwx (h ▸ hywy)
  let S : Finset V := {x, y, z, wx, wy}
  have hScard : S.card = 5 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem (by simp [hx_ne_y, hz_ne_x.symm, hwx_x.symm, hwy_x.symm]),
      Finset.card_insert_of_notMem (by simp [hy_ne_z, hwx_y.symm, hwy_y.symm]),
      Finset.card_insert_of_notMem (by simp [hwx_z.symm, hwy_z.symm]),
      Finset.card_pair hwx_wy]
  have h5 : 5 ≤ Fintype.card V := by
    have := Finset.card_le_univ S
    omega
  rcases heven with ⟨m, hm⟩
  omega

/-- Triangle-free (girth ≥ 5) non-bipartite nearly-cubic case, with `Even |V|`, `8 ≤ |V|`,
`C_4`-freeness, and `C_8`-freeness. -/
def H1 : Prop :=
  ∀ (V : Type) (D : SimpleGraph V) [Fintype V] [DecidableRel D.Adj]
    (a b : V), a ≠ b → ¬ D.Adj a b →
    Even (Fintype.card V) →
    8 ≤ Fintype.card V →
    D.degree a = 2 → D.degree b = 2 →
    (∀ x, x ≠ a → x ≠ b → D.degree x = 3) →
    (∀ (U : Finset V) (p q : V × V), U.Nonempty → (a ∉ U ∨ b ∉ U) →
      ¬ (∀ x ∈ U, ∀ y ∉ U, D.Adj x y →
        (x, y) = p ∨ ((x, y) = q ∧ a ∉ U ∧ b ∉ U))) →
    (¬ ∃ f : V → Bool, ∀ x y, D.Adj x y → f x ≠ f y) →
    (∀ u v, u ≠ v → (D.neighborFinset u ∩ D.neighborFinset v).card ≤ 1) →
    (¬ ∃ (v : V) (c : D.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ x y z, D.Adj x y → D.Adj y z → ¬ D.Adj z x) →
    ∃ (k : ℕ) (x : V) (c : D.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Triangle-containing non-bipartite nearly-cubic case, with `Even |V|`, `6 ≤ |V|`,
`C_4`-freeness, `C_8`-freeness, at least two degree-3 vertices per triangle, and pairwise
distinct external neighbors on every triangle. -/
def H2 : Prop :=
  ∀ (V : Type) (D : SimpleGraph V) [Fintype V] [DecidableRel D.Adj]
    (a b : V), a ≠ b → ¬ D.Adj a b →
    Even (Fintype.card V) →
    6 ≤ Fintype.card V →
    D.degree a = 2 → D.degree b = 2 →
    (∀ x, x ≠ a → x ≠ b → D.degree x = 3) →
    (∀ (U : Finset V) (p q : V × V), U.Nonempty → (a ∉ U ∨ b ∉ U) →
      ¬ (∀ x ∈ U, ∀ y ∉ U, D.Adj x y →
        (x, y) = p ∨ ((x, y) = q ∧ a ∉ U ∧ b ∉ U))) →
    (¬ ∃ f : V → Bool, ∀ x y, D.Adj x y → f x ≠ f y) →
    (∀ u v, u ≠ v → (D.neighborFinset u ∩ D.neighborFinset v).card ≤ 1) →
    (¬ ∃ (v : V) (c : D.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ x y z, D.Adj x y → D.Adj y z → D.Adj z x →
      (D.degree x = 3 ∧ D.degree y = 3) ∨
      (D.degree y = 3 ∧ D.degree z = 3) ∨
      (D.degree z = 3 ∧ D.degree x = 3)) →
    (∀ x y z wx wy wz, D.Adj x y → D.Adj y z → D.Adj z x →
      D.Adj x wx → wx ≠ y → wx ≠ z → D.Adj y wy → wy ≠ x → wy ≠ z →
      D.Adj z wz → wz ≠ x → wz ≠ y → wx ≠ wy ∧ wy ≠ wz ∧ wz ≠ wx) →
    (∃ x y z, D.Adj x y ∧ D.Adj y z ∧ D.Adj z x) →
    ∃ (k : ℕ) (x : V) (c : D.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 V D _ _ a b hab hnadj hda hdb h3 hcut hnonbip
  by_contra hno
  have hc4 := common_neighbor_le_one D hno
  have hc8 := no_eight_cycle D hno
  have heven := even_card_nearly_cubic D a b hab hda hdb h3
  by_cases htri : ∃ x y z, D.Adj x y ∧ D.Adj y z ∧ D.Adj z x
  · have htwo := triangle_at_least_two_deg_three D a b hnadj h3
    have hext := triangle_ext_neighbors_distinct D hc4
    rcases htri with ⟨x, y, z, hxy, hyz, hzx⟩
    have h6 : 6 ≤ Fintype.card V := by
      rcases htwo x y z hxy hyz hzx with ⟨hdx, hdy⟩ | ⟨hdy, hdz⟩ | ⟨hdz, hdx⟩
      · exact card_ge_six_of_triangle D heven hc4 hxy hyz hzx hdx hdy
      · exact card_ge_six_of_triangle D heven hc4 hyz hzx hxy hdy hdz
      · exact card_ge_six_of_triangle D heven hc4 hzx hxy hyz hdz hdx
    exact hno (h2 V D a b hab hnadj heven h6 hda hdb h3 hcut hnonbip hc4 hc8
      htwo hext ⟨x, y, z, hxy, hyz, hzx⟩)
  · push Not at htri
    have h8 := card_ge_eight_triangle_free D a b hab hnadj hda hdb h3 hc4 htri
    exact hno (h1 V D a b hab hnadj heven h8 hda hdb h3 hcut hnonbip hc4 hc8 htri)

end OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H2_R1
