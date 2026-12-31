module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.primitive_11_weil_identity.real_11_unitary_diagonalization
import TauCeti.Order.Hom.PowersetCard
import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Coordinates
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic
import TauCeti.Data.Finset.Sort
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_pos.primitive22_weil_identity
import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType

public section

open TauCeti ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace HodgeAtoms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The sign of a partner index is the negative of the sign of the index. -/
private lemma slotSignFin8_partnerFin8 (j : Fin 8) :
    slotSignFin8 (partnerFin8 j) = -slotSignFin8 j := by
  by_cases h : j.val % 2 = 0
  · have h1 : (j.val + 1) % 2 ≠ 0 := by omega
    simp [slotSignFin8_def, partnerFin8_val, h, h1]
  · have h1 : (j.val - 1) % 2 = 0 := by omega
    simp [slotSignFin8_def, partnerFin8_val, h, h1]

/-- The square of a slot sign is one. -/
private lemma slotSignFin8_mul_self (j : Fin 8) :
    slotSignFin8 j * slotSignFin8 j = 1 := by
  by_cases h : j.val % 2 = 0 <;> simp [slotSignFin8_def, h]

/-- The partner of an element of a partner pair lies in the same pair. -/
private lemma partnerFin8_mem_pairFinset {i : Fin 4} {x : Fin 8}
    (hx : x ∈ pairFinset i) : partnerFin8 x ∈ pairFinset i := by
  rw [mem_pairFinset] at hx ⊢
  rcases hx with rfl | rfl
  · exact Or.inr (partnerFin8_even i)
  · exact Or.inl (partnerFin8_odd i)

/-- An element of a partner pair has index twice the pair index or twice plus one. -/
private lemma div_pairFinset {i : Fin 4} {x : Fin 8} (hx : x ∈ pairFinset i) :
    x.val / 2 = i.val := by
  rw [mem_pairFinset] at hx
  rcases hx with rfl | rfl
  · show (2 * i.val) / 2 = i.val
    omega
  · show (2 * i.val + 1) / 2 = i.val
    omega

/-- Distinct partner pairs are disjoint. -/
private lemma disjoint_pairFinset {i j : Fin 4} (h : i ≠ j) :
    Disjoint (pairFinset i) (pairFinset j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  exact h (Fin.ext ((div_pairFinset hxi).symm.trans (div_pairFinset hxj)))

/-- The union of two distinct partner pairs has four elements. -/
private lemma card_pairUnion_pairFinset {i j : Fin 4} (h : i ≠ j) :
    (pairFinset i ∪ pairFinset j).card = 4 := by
  rw [Finset.card_union_of_disjoint (disjoint_pairFinset h), card_pairFinset, card_pairFinset]

/-- The alternating derivation by `J` in frame components: the signed partner-flip sum. -/
private theorem theta_rel_apply [FiniteDimensional ℝ V] (B : OrthonormalBasis (Fin 8) ℝ V) (J : AlmostComplexStructure V)
    (hJb : ∀ j : Fin 8, J (B j) = slotSignFin8 j • B (partnerFin8 j))
    (a : V [⋀^Fin 4]→L[ℝ] ℝ) :
    ∀ (s : Finset (Fin 8)) (hs : s.card = 4),
      (∑ i, a (Function.update (B ∘ s.orderEmbOfFin hs) i (J (B (s.orderEmbOfFin hs i))))) =
      ∑ j ∈ s, slotSignFin8 j * (B.alternatingFormCoeffs 4) a (insert (partnerFin8 j) (s.erase j)) := by
    intro s hs
    have hA : ∀ (t : Finset (Fin 8)) (ht : t.card = 4),
        (B.alternatingFormCoeffs 4) a t = a (B ∘ t.orderEmbOfFin ht) := by
      intro t ht
      exact B.alternatingFormCoeffs_apply _ ⟨t, ht⟩
    have hterm : ∀ i : Fin 4, slotSignFin8 (s.orderEmbOfFin hs i) *
        (B.alternatingFormCoeffs 4) a (insert (partnerFin8 (s.orderEmbOfFin hs i)) (s.erase (s.orderEmbOfFin hs i))) =
        a (Function.update (B ∘ s.orderEmbOfFin hs) i (J (B (s.orderEmbOfFin hs i)))) := by
      intro i
      set j := s.orderEmbOfFin hs i with hjdef
      have hupd : Function.update (B ∘ s.orderEmbOfFin hs) i (B (partnerFin8 j)) =
          B ∘ Function.update (s.orderEmbOfFin hs) i (partnerFin8 j) := by
        funext k
        by_cases hk : k = i
        · subst hk
          simp [Function.update_self]
        · simp [Function.update_of_ne hk]
      have hsmul : a (Function.update (B ∘ s.orderEmbOfFin hs) i (J (B j))) =
          slotSignFin8 j *
            a (Function.update (B ∘ s.orderEmbOfFin hs) i (B (partnerFin8 j))) := by
        rw [hJb j]
        rw [show a (Function.update (B ∘ s.orderEmbOfFin hs) i
              (slotSignFin8 j • B (partnerFin8 j))) =
            a.toAlternatingMap (Function.update (B ∘ s.orderEmbOfFin hs) i
              (slotSignFin8 j • B (partnerFin8 j))) from rfl,
          AlternatingMap.map_update_smul]
        simp [smul_eq_mul]
      rw [hsmul, hupd]
      by_cases hpmem : partnerFin8 j ∈ s
      · obtain ⟨i', hi'⟩ : ∃ i', s.orderEmbOfFin hs i' = partnerFin8 j := by
          have hrange : partnerFin8 j ∈ Set.range (s.orderEmbOfFin hs) := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_coe.mpr hpmem
          obtain ⟨i', hi'⟩ := hrange
          exact ⟨i', hi'⟩
        have hii' : i' ≠ i := by
          intro h
          subst h
          rw [hjdef] at hi'
          exact partnerFin8_ne_self j hi'.symm
        have hzero1 : a (B ∘ Function.update (s.orderEmbOfFin hs) i (partnerFin8 j)) = 0 := by
          apply ContinuousAlternatingMap.map_eq_zero_of_eq a _ (i := i) (j := i') ?_ (fun h => hii' h.symm)
          show B (Function.update (s.orderEmbOfFin hs) i (partnerFin8 j) i) =
            B (Function.update (s.orderEmbOfFin hs) i (partnerFin8 j) i')
          rw [Function.update_self, Function.update_of_ne hii', hi']
        have hzero2 : (B.alternatingFormCoeffs 4) a (insert (partnerFin8 j) (s.erase j)) = 0 := by
          refine B.alternatingFormCoeffs_apply_of_card_ne _ ?_
          rw [Finset.insert_eq_self.mpr (Finset.mem_erase.mpr
            ⟨partnerFin8_ne_self j, hpmem⟩),
            Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s hs i), hs]
          norm_num
        rw [hzero1, hzero2]
      · have hcard : (insert (partnerFin8 j) (s.erase j)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by
            intro hmem
            exact hpmem (Finset.mem_erase.mp hmem).2),
            Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s hs i), hs]
        have hupd2 : Function.update (s.orderEmbOfFin hs) i (partnerFin8 j) =
            (insert (partnerFin8 j) (s.erase j)).orderEmbOfFin hcard := by
          apply Finset.orderEmbOfFin_unique
          · intro x
            by_cases hx : x = i
            · subst hx
              simp only [Function.update_self]
              exact Finset.mem_insert_self _ _
            · rw [Function.update_of_ne hx]
              exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨fun h => hx ((s.orderEmbOfFin hs).strictMono.injective (h.trans hjdef)),
                  Finset.orderEmbOfFin_mem s hs x⟩)
          · intro a1 b1 hab
            by_cases ha : a1 = i
            · rw [ha] at hab ⊢
              have hb : b1 ≠ i := fun h => by rw [h] at hab; exact lt_irrefl _ hab
              rw [Function.update_self, Function.update_of_ne hb]
              have hlt1 : j.val < (s.orderEmbOfFin hs b1).val := by
                have h2 := (s.orderEmbOfFin hs).strictMono hab
                exact h2
              have hne : s.orderEmbOfFin hs b1 ≠ partnerFin8 j := by
                intro h
                apply hpmem
                rw [← h]
                exact Finset.orderEmbOfFin_mem s hs b1
              have hlt2 : (partnerFin8 j).val < (s.orderEmbOfFin hs b1).val := by
                have hne2 : (s.orderEmbOfFin hs b1).val ≠ (partnerFin8 j).val :=
                  fun h => hne (Fin.ext h)
                rw [partnerFin8_val] at hne2 ⊢
                by_cases he : j.val % 2 = 0
                · rw [ite_eq_left he] at hne2 ⊢; omega
                · rw [ite_eq_right he] at hne2 ⊢; omega
              exact hlt2
            · by_cases hb : b1 = i
              · rw [hb] at hab ⊢
                rw [Function.update_of_ne ha, Function.update_self]
                have hlt1 : (s.orderEmbOfFin hs a1).val < j.val := by
                  have h2 := (s.orderEmbOfFin hs).strictMono hab
                  exact h2
                have hne : s.orderEmbOfFin hs a1 ≠ partnerFin8 j := by
                  intro h
                  apply hpmem
                  rw [← h]
                  exact Finset.orderEmbOfFin_mem s hs a1
                have hlt2 : (s.orderEmbOfFin hs a1).val < (partnerFin8 j).val := by
                  have hne2 : (s.orderEmbOfFin hs a1).val ≠ (partnerFin8 j).val :=
                    fun h => hne (Fin.ext h)
                  rw [partnerFin8_val] at hne2 ⊢
                  by_cases he : j.val % 2 = 0
                  · rw [ite_eq_left he] at hne2 ⊢; omega
                  · rw [ite_eq_right he] at hne2 ⊢; omega
                exact hlt2
              · rw [Function.update_of_ne ha, Function.update_of_ne hb]
                exact (s.orderEmbOfFin hs).strictMono hab
        rw [hupd2, ← hA _ hcard]
    calc (∑ i, a (Function.update (B ∘ s.orderEmbOfFin hs) i
            (J (B (s.orderEmbOfFin hs i)))))
        = ∑ i : Fin 4, slotSignFin8 (s.orderEmbOfFin hs i) *
            (B.alternatingFormCoeffs 4) a (insert (partnerFin8 (s.orderEmbOfFin hs i))
              (s.erase (s.orderEmbOfFin hs i))) :=
          Finset.sum_congr rfl (fun i _ => (hterm i).symm)
      _ = ∑ j ∈ Finset.univ.image (s.orderEmbOfFin hs),
            slotSignFin8 j * (B.alternatingFormCoeffs 4) a (insert (partnerFin8 j) (s.erase j)) := by
          rw [Finset.sum_image (fun a _ b _ hab =>
            (s.orderEmbOfFin hs).strictMono.injective hab)]
      _ = ∑ j ∈ s, slotSignFin8 j * (B.alternatingFormCoeffs 4) a (insert (partnerFin8 j) (s.erase j)) := by
          rw [Finset.image_orderEmbOfFin_univ]


/-- If the two-flip operator kills `g` on `Bool^4` transversals, the complement
operator is `-1` on `g`. -/
private theorem bool4_E2_complement (σ : Fin 4 → Bool → ℝ)
    (hσnot : ∀ i b, σ i (!b) = -σ i b) (hσsq : ∀ i b, σ i b * σ i b = 1)
    (g : (Fin 4 → Bool) → ℝ)
    (hE2 : ∀ α : Fin 4 → Bool, bool4E2 σ g α = 0) (α : Fin 4 → Bool) :
    bool4P σ g α = -g α := by
  have hE2E2 : bool4E2 σ (bool4E2 σ g) α = 0 := by
    rw [bool4E2_apply]
    show (∑ i, ∑ j, (if j ≠ i then σ i (α i) * σ j (α j) *
      bool4E2 σ g (bool4Flip (bool4Flip α i) j) else 0)) = 0
    simp [hE2]
  have h := bool4E2_sq σ hσnot hσsq g α
  rw [hE2E2, hE2 α] at h
  linarith [h]

/-- Flipping one slot of a transversal image of `cf` gives the image of the flipped
transversal. -/
private lemma flip_image_cf (cf : Fin 4 → Bool → Fin 8)
    (hpartner_cf : ∀ (i : Fin 4) (b : Bool), partnerFin8 (cf i b) = cf i (!b))
    (hcfdiv : ∀ (i : Fin 4) (b : Bool), (cf i b).val / 2 = i.val)
    (δ : Fin 4 → Bool) (t : Fin 4) :
    insert (partnerFin8 (cf t (δ t)))
        ((Finset.univ.image (fun j => cf j (δ j))).erase (cf t (δ t))) =
      Finset.univ.image (fun j => cf j (bool4Flip δ t j)) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
  rw [hpartner_cf]
  constructor
  · rintro (rfl | ⟨hxne, j, rfl⟩)
    · exact ⟨t, by rw [bool4Flip_apply_self]⟩
    · have hjt : j ≠ t := fun h => hxne (by rw [h])
      exact ⟨j, by rw [bool4Flip_apply_of_ne hjt]⟩
  · rintro ⟨j, rfl⟩
    by_cases hjt : j = t
    · subst hjt
      exact Or.inl (by rw [bool4Flip_apply_self])
    · refine Or.inr ⟨?_, j, by rw [bool4Flip_apply_of_ne hjt]⟩
      rw [bool4Flip_apply_of_ne hjt]
      intro h
      apply hjt
      exact Fin.ext (by
        have h2 := congrArg (fun x : Fin 8 => x.val / 2) h
        rwa [hcfdiv, hcfdiv] at h2)

/-- Applying `J` in one slot of a real form, at the continuous multilinear level. -/
private lemma compSlot31_apply [FiniteDimensional ℝ V] (J : AlmostComplexStructure V) (a : V [⋀^Fin 4]→L[ℝ] ℝ)
    (i : Fin 4) (v : Fin 4 → V) :
    (a.toContinuousMultilinearMap.compContinuousLinearMap
      (Function.update (fun _ => ContinuousLinearMap.id ℝ V) i
        J.toLinearMap.toContinuousLinearMap)) v =
      a (Function.update v i (J (v i))) := by
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine congrArg a.toContinuousMultilinearMap (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp [Function.update_self]
  · simp [Function.update_of_ne hj]

/-- The alternating derivation of a real form by `J`, as a continuous alternating map. -/
private noncomputable def thetaOp [FiniteDimensional ℝ V] (J : AlmostComplexStructure V) (a : V [⋀^Fin 4]→L[ℝ] ℝ) :
    V [⋀^Fin 4]→L[ℝ] ℝ :=
  ⟨∑ i, a.toContinuousMultilinearMap.compContinuousLinearMap
      (Function.update (fun _ => ContinuousLinearMap.id ℝ V) i
        J.toLinearMap.toContinuousLinearMap),
    fun v _ _ hv hab => by
      have h2 := (J.toLinearMap.alternatingDerivation a.toAlternatingMap).map_eq_zero_of_eq
        v hv hab
      rw [LinearMap.alternatingDerivation_apply] at h2
      have h3 : (∑ i, a (Function.update v i (J (v i)))) = 0 := h2
      rw [← h3]
      simp
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [Function.update_self]
      · simp [Function.update_of_ne hj]⟩

/-- The alternating derivation computed slot by slot. -/
private lemma thetaOp_apply [FiniteDimensional ℝ V] (J : AlmostComplexStructure V) (a : V [⋀^Fin 4]→L[ℝ] ℝ)
    (v : Fin 4 → V) :
    (thetaOp J a) v = ∑ i, a (Function.update v i (J (v i))) := by
  simp [thetaOp]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [Function.update_self]
  · simp [Function.update_of_ne hj]

/-- The squared derivation relation in frame components: the double partner-flip sum
over a four-set equals `-4` times the component. -/
private theorem theta2_apply [FiniteDimensional ℝ V] (B : OrthonormalBasis (Fin 8) ℝ V)
    (J : AlmostComplexStructure V)
    (hJb : ∀ j : Fin 8, J (B j) = slotSignFin8 j • B (partnerFin8 j))
    (a : V [⋀^Fin 4]→L[ℝ] ℝ)
    (hΘ2 : ∀ v : Fin 4 → V, ∑ i, ∑ j, a (Function.update (Function.update v i (J (v i))) j
        (J ((Function.update v i (J (v i))) j))) = -4 * a v)
    (s : Finset (Fin 8)) (hs : s.card = 4) :
    (∑ x ∈ s, slotSignFin8 x * (B.alternatingFormCoeffs 4)
        (thetaOp J a)
        (insert (partnerFin8 x) (s.erase x))) =
      -4 * (B.alternatingFormCoeffs 4) a s := by
  have hΘa : ∀ w : Fin 4 → V,
      (thetaOp J a) w =
        ∑ j, a (Function.update w j (J (w j))) :=
    fun w => thetaOp_apply J a w
  calc (∑ x ∈ s, slotSignFin8 x * (B.alternatingFormCoeffs 4)
        (thetaOp J a)
        (insert (partnerFin8 x) (s.erase x)))
      = ∑ i, (thetaOp J a)
          (Function.update (B ∘ s.orderEmbOfFin hs) i (J (B (s.orderEmbOfFin hs i)))) :=
        (theta_rel_apply B J hJb _ s hs).symm
    _ = ∑ i, ∑ j, a (Function.update (Function.update (B ∘ s.orderEmbOfFin hs) i
          (J (B (s.orderEmbOfFin hs i)))) j
          (J ((Function.update (B ∘ s.orderEmbOfFin hs) i (J (B (s.orderEmbOfFin hs i)))) j))) :=
        Finset.sum_congr rfl (fun i _ => hΘa _)
    _ = -4 * a (B ∘ s.orderEmbOfFin hs) := hΘ2 _
    _ = -4 * (B.alternatingFormCoeffs 4) a s := by
        congr 1
        exact (B.alternatingFormCoeffs_apply _ ⟨s, hs⟩).symm

/-- Frame components of the derived form are the partner-flip sums of components. -/
private lemma frameComp_theta_apply [FiniteDimensional ℝ V] (B : OrthonormalBasis (Fin 8) ℝ V)
    (J : AlmostComplexStructure V)
    (hJb : ∀ j : Fin 8, J (B j) = slotSignFin8 j • B (partnerFin8 j))
    (a : V [⋀^Fin 4]→L[ℝ] ℝ) (t : Finset (Fin 8)) (ht : t.card = 4) :
    (B.alternatingFormCoeffs 4) (thetaOp J a) t =
      ∑ k ∈ t, slotSignFin8 k * (B.alternatingFormCoeffs 4) a (insert (partnerFin8 k) (t.erase k)) := by
  have hJc : ∀ v : V, J.toLinearMap.toContinuousLinearMap v = J v := fun v => rfl
  have h1 : (B.alternatingFormCoeffs 4) (thetaOp J a) t =
      (thetaOp J a)
        (B ∘ t.orderEmbOfFin ht) := by
    exact B.alternatingFormCoeffs_apply _ ⟨t, ht⟩
  rw [h1, thetaOp_apply]
  exact theta_rel_apply B J hJb a t ht

/-- Components on two full partner pairs vanish under the squared derivation
relation. -/
private theorem theta2_pairpair_eq_zero [FiniteDimensional ℝ V]
    (B : OrthonormalBasis (Fin 8) ℝ V) (J : AlmostComplexStructure V)
    (hJb : ∀ j : Fin 8, J (B j) = slotSignFin8 j • B (partnerFin8 j))
    (a : V [⋀^Fin 4]→L[ℝ] ℝ)
    (hΘ2 : ∀ v : Fin 4 → V, ∑ i, ∑ j, a (Function.update (Function.update v i (J (v i))) j
        (J ((Function.update v i (J (v i))) j))) = -4 * a v)
    {i j : Fin 4} (hij : i ≠ j) :
    (B.alternatingFormCoeffs 4) a (pairFinset i ∪ pairFinset j) = 0 := by
  have hs : (pairFinset i ∪ pairFinset j).card = 4 := card_pairUnion_pairFinset hij
  have hsum := theta2_apply B J hJb a hΘ2 (pairFinset i ∪ pairFinset j) hs
  have hterm0 : ∀ x ∈ pairFinset i ∪ pairFinset j,
      slotSignFin8 x * (B.alternatingFormCoeffs 4)
          (thetaOp J a)
          (insert (partnerFin8 x) ((pairFinset i ∪ pairFinset j).erase x)) = 0 := by
    intro x hx
    have hp : partnerFin8 x ∈ pairFinset i ∪ pairFinset j := by
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_union_left _ (partnerFin8_mem_pairFinset h)
      · exact Finset.mem_union_right _ (partnerFin8_mem_pairFinset h)
    have hcard : (insert (partnerFin8 x) ((pairFinset i ∪ pairFinset j).erase x)).card ≠ 4 := by
      rw [Finset.insert_eq_self.mpr (Finset.mem_erase.mpr ⟨partnerFin8_ne_self x, hp⟩),
        Finset.card_erase_of_mem hx, hs]
      norm_num
    rw [B.alternatingFormCoeffs_apply_of_card_ne _ hcard, mul_zero]
  rw [Finset.sum_eq_zero hterm0] at hsum
  linarith [hsum]

/-- The two-flip operator kills the transversal components under the squared
derivation relation. -/
private theorem theta2_transversal_E2 [FiniteDimensional ℝ V]
    (B : OrthonormalBasis (Fin 8) ℝ V) (J : AlmostComplexStructure V)
    (hJb : ∀ j : Fin 8, J (B j) = slotSignFin8 j • B (partnerFin8 j))
    (a : V [⋀^Fin 4]→L[ℝ] ℝ) (cf : Fin 4 → Bool → Fin 8)
    (hpartner_cf : ∀ (i : Fin 4) (b : Bool), partnerFin8 (cf i b) = cf i (!b))
    (hslotcf : ∀ (i : Fin 4) (b : Bool), slotSignFin8 (cf i b) = (if b then -1 else 1))
    (hcfdiv : ∀ (i : Fin 4) (b : Bool), (cf i b).val / 2 = i.val)
    (hΘ2 : ∀ v : Fin 4 → V, ∑ i, ∑ j, a (Function.update (Function.update v i (J (v i))) j
        (J ((Function.update v i (J (v i))) j))) = -4 * a v)
    (γ : Fin 4 → Bool) :
    bool4E2 (fun i b => slotSignFin8 (cf i b))
      (fun δ => (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (δ j)))) γ = 0 := by
  have hinj : ∀ δ : Fin 4 → Bool, Function.Injective (fun j => cf j (δ j)) := by
    intro δ i j hij
    have h2 := congrArg (fun x : Fin 8 => x.val / 2) hij
    rw [hcfdiv, hcfdiv] at h2
    exact Fin.ext h2
  have hcard : ∀ δ : Fin 4 → Bool,
      (Finset.univ.image (fun j => cf j (δ j))).card = 4 := by
    intro δ
    rw [Finset.card_image_of_injective _ (hinj δ), Finset.card_univ, Fintype.card_fin]
  have hσnot : ∀ (i : Fin 4) (b : Bool),
      slotSignFin8 (cf i (!b)) = -slotSignFin8 (cf i b) := by
    intro i b
    cases b <;> simp [hslotcf]
  have hσsq : ∀ (i : Fin 4) (b : Bool),
      slotSignFin8 (cf i b) * slotSignFin8 (cf i b) = 1 := by
    intro i b
    cases b <;> simp [hslotcf]
  have hsum := theta2_apply B J hJb a hΘ2
    (Finset.univ.image (fun j => cf j (γ j))) (hcard γ)
  have hcompΘ : ∀ δ : Fin 4 → Bool,
      (B.alternatingFormCoeffs 4) (thetaOp J a)
          (Finset.univ.image (fun j => cf j (δ j))) =
        bool4T (fun i b => slotSignFin8 (cf i b))
          (fun ε => (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (ε j)))) δ := by
    intro δ
    rw [frameComp_theta_apply B J hJb a _ (hcard δ), bool4T_apply]
    show (∑ k ∈ Finset.univ.image (fun j => cf j (δ j)),
        slotSignFin8 k * (B.alternatingFormCoeffs 4) a (insert (partnerFin8 k)
          ((Finset.univ.image (fun j => cf j (δ j))).erase k))) =
      ∑ j, slotSignFin8 (cf j (δ j)) *
        (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j' => cf j' (bool4Flip δ j j')))
    rw [Finset.sum_image (fun x _ y _ hxy => (hinj δ) hxy)]
    apply Finset.sum_congr rfl
    intro j _
    rw [flip_image_cf cf hpartner_cf hcfdiv δ j]
  have hLHS : (∑ x ∈ Finset.univ.image (fun j => cf j (γ j)),
        slotSignFin8 x * (B.alternatingFormCoeffs 4)
          (thetaOp J a)
          (insert (partnerFin8 x)
            ((Finset.univ.image (fun j => cf j (γ j))).erase x))) =
      bool4T (fun i b => slotSignFin8 (cf i b))
        (bool4T (fun i b => slotSignFin8 (cf i b))
          (fun δ => (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (δ j))))) γ := by
    rw [bool4T_apply]
    show (∑ x ∈ Finset.univ.image (fun j => cf j (γ j)),
        slotSignFin8 x * (B.alternatingFormCoeffs 4)
          (thetaOp J a)
          (insert (partnerFin8 x)
            ((Finset.univ.image (fun j => cf j (γ j))).erase x))) =
      ∑ i, slotSignFin8 (cf i (γ i)) *
        bool4T (fun i b => slotSignFin8 (cf i b))
          (fun δ => (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (δ j))))
          (bool4Flip γ i)
    rw [Finset.sum_image (fun x _ y _ hxy => (hinj γ) hxy)]
    apply Finset.sum_congr rfl
    intro i _
    rw [flip_image_cf cf hpartner_cf hcfdiv γ i, hcompΘ]
  rw [hLHS, bool4T_sq _ hσnot hσsq _ γ] at hsum
  linarith [hsum]

/-- The one-pair flip relation: flipping both single slots of a one-pair component
negates it up to the slot signs, under the squared derivation relation. -/
private theorem theta2_onepair_flip [FiniteDimensional ℝ V]
    (B : OrthonormalBasis (Fin 8) ℝ V) (J : AlmostComplexStructure V)
    (hJb : ∀ j : Fin 8, J (B j) = slotSignFin8 j • B (partnerFin8 j))
    (a : V [⋀^Fin 4]→L[ℝ] ℝ) (cf : Fin 4 → Bool → Fin 8)
    (hcfval : ∀ (i : Fin 4) (b : Bool), (cf i b).val = 2 * i.val + (if b then 1 else 0))
    (hpartner_cf : ∀ (i : Fin 4) (b : Bool), partnerFin8 (cf i b) = cf i (!b))
    (hslotcf : ∀ (i : Fin 4) (b : Bool), slotSignFin8 (cf i b) = (if b then -1 else 1))
    (hdiv : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i → x.val / 2 = i.val)
    (hmem_pair : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i ↔ x.val / 2 = i.val)
    (hΘ2 : ∀ v : Fin 4 → V, ∑ i, ∑ j, a (Function.update (Function.update v i (J (v i))) j
        (J ((Function.update v i (J (v i))) j))) = -4 * a v)
    {p r s' : Fin 4} (hpr : p ≠ r) (hps : p ≠ s') (hrs : r ≠ s') (α β : Bool) :
    (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)}) =
      -slotSignFin8 (cf r α) * slotSignFin8 (cf s' β) *
        (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) := by
  have hcfdiv : ∀ (i : Fin 4) (b : Bool), (cf i b).val / 2 = i.val := by
    intro i b
    rw [hcfval]
    cases b <;> simp <;> omega
  have hσflip : ∀ (i : Fin 4) (b : Bool),
      slotSignFin8 (cf i (!b)) = -slotSignFin8 (cf i b) := by
    intro i b
    cases b <;> simp [hslotcf]
  have hnr : ∀ b : Bool, cf r b ∉ pairFinset p := by
    intro b
    rw [hmem_pair, hcfdiv]
    exact fun h => hpr (Fin.ext h).symm
  have hns : ∀ b : Bool, cf s' b ∉ pairFinset p := by
    intro b
    rw [hmem_pair, hcfdiv]
    exact fun h => hps (Fin.ext h).symm
  have hne_uv : cf r α ≠ cf s' β := by
    intro h
    have h2 := congrArg (fun x : Fin 8 => x.val / 2) h
    rw [hcfdiv, hcfdiv] at h2
    exact hrs (Fin.ext h2)
  have hne_u'u : cf r (!α) ≠ cf r α := by
    intro h
    have hv := congrArg Fin.val h
    rw [hcfval, hcfval] at hv
    cases α <;> simp at hv
  have hne_v'u : cf s' (!β) ≠ cf r α := by
    intro h
    have h2 := congrArg (fun x : Fin 8 => x.val / 2) h
    rw [hcfdiv, hcfdiv] at h2
    exact hrs (Fin.ext h2).symm
  have hne_u_v' : cf r α ≠ cf s' (!β) := by
    intro h
    have h2 := congrArg (fun x : Fin 8 => x.val / 2) h
    rw [hcfdiv, hcfdiv] at h2
    exact hrs (Fin.ext h2)
  have hdisj_s : Disjoint (pairFinset p) {cf r α, cf s' β} := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    rcases Finset.mem_insert.mp hx2 with h | h
    · rw [h] at hx
      exact hnr α hx
    · rw [Finset.mem_singleton] at h
      rw [h] at hx
      exact hns β hx
  have hcard_s : (pairFinset p ∪ {cf r α, cf s' β}).card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj_s, card_pairFinset, Finset.card_pair hne_uv]
  have hdisj_tu : Disjoint (pairFinset p) {cf r (!α), cf s' β} := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    rcases Finset.mem_insert.mp hx2 with h | h
    · rw [h] at hx
      exact hnr (!α) hx
    · rw [Finset.mem_singleton] at h
      rw [h] at hx
      exact hns β hx
  have hcard_tu : (pairFinset p ∪ {cf r (!α), cf s' β}).card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj_tu, card_pairFinset,
      Finset.card_pair (by
        intro h
        have h2 := congrArg (fun x : Fin 8 => x.val / 2) h
        rw [hcfdiv, hcfdiv] at h2
        exact hrs (Fin.ext h2))]
  have hdisj_tv : Disjoint (pairFinset p) {cf r α, cf s' (!β)} := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    rcases Finset.mem_insert.mp hx2 with h | h
    · rw [h] at hx
      exact hnr α hx
    · rw [Finset.mem_singleton] at h
      rw [h] at hx
      exact hns (!β) hx
  have hcard_tv : (pairFinset p ∪ {cf r α, cf s' (!β)}).card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj_tv, card_pairFinset,
      Finset.card_pair hne_u_v']
  -- Set identities for single and double flips, by extensionality and logic.
  have hflip_u : insert (partnerFin8 (cf r α))
        ((pairFinset p ∪ {cf r α, cf s' β}).erase (cf r α)) =
      pairFinset p ∪ {cf r (!α), cf s' β} := by
    rw [hpartner_cf]
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    have t1 : x = cf r α → x ∉ pairFinset p := fun h => by rw [h]; exact hnr α
    have t2 : x = cf s' β → x ∉ pairFinset p := fun h => by rw [h]; exact hns β
    have t3 : x = cf r (!α) → x ∉ pairFinset p := fun h => by rw [h]; exact hnr (!α)
    have t4 : x = cf r α → x ≠ cf s' β := fun h => by rw [h]; exact hne_uv
    have t5 : x = cf r (!α) → x ≠ cf r α := fun h => by rw [h]; exact hne_u'u
    have t6 : x = cf r (!α) → x ≠ cf s' β := by
      intro h h2
      have h3 : cf r (!α) = cf s' β := h.symm.trans h2
      have h4 := congrArg (fun x : Fin 8 => x.val / 2) h3
      rw [hcfdiv, hcfdiv] at h4
      exact hrs (Fin.ext h4)
    have t7 : x = cf s' β → x ≠ cf r (!α) := fun h h2 => t6 h2 h
    have t8 : x = cf s' β → x ≠ cf r α := fun h h2 => t4 h2 h
    constructor
    · rintro (rfl | ⟨hxne, (h | h | h)⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h
      · exact (hxne h).elim
      · exact Or.inr (Or.inr h)
    · rintro (h | rfl | h)
      · exact Or.inr ⟨fun hh => t1 hh h, Or.inl h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun hh => t4 hh h, Or.inr (Or.inr h)⟩
  have hflip_v : insert (partnerFin8 (cf s' β))
        ((pairFinset p ∪ {cf r α, cf s' β}).erase (cf s' β)) =
      pairFinset p ∪ {cf r α, cf s' (!β)} := by
    rw [hpartner_cf]
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    have t1 : x = cf r α → x ∉ pairFinset p := fun h => by rw [h]; exact hnr α
    have t2 : x = cf s' β → x ∉ pairFinset p := fun h => by rw [h]; exact hns β
    have t3 : x = cf s' (!β) → x ∉ pairFinset p := fun h => by rw [h]; exact hns (!β)
    have t4 : x = cf r α → x ≠ cf s' β := fun h => by rw [h]; exact hne_uv
    have t5 : x = cf s' (!β) → x ≠ cf s' β := by
      intro h h2
      have h3 : cf s' (!β) = cf s' β := h.symm.trans h2
      have hv := congrArg Fin.val h3
      rw [hcfval, hcfval] at hv
      cases β <;> simp at hv
    have t6 : x = cf r α → x ≠ cf s' (!β) := by
      intro h h2
      have h3 : cf r α = cf s' (!β) := h.symm.trans h2
      have h4 := congrArg (fun x : Fin 8 => x.val / 2) h3
      rw [hcfdiv, hcfdiv] at h4
      exact hrs (Fin.ext h4)
    have t7 : x = cf s' (!β) → x ≠ cf r α := fun h h2 => t6 h2 h
    have t8 : x = cf s' β → x ≠ cf r α := fun h h2 => t4 h2 h
    constructor
    · rintro (rfl | ⟨hxne, (h | h | h)⟩)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact (hxne h).elim
    · rintro (h | rfl | rfl)
      · exact Or.inr ⟨fun hh => t2 hh h, Or.inl h⟩
      · exact Or.inr ⟨fun hh => t4 rfl hh, Or.inr (Or.inl rfl)⟩
      · exact Or.inl rfl
  have hflip_u_u : insert (partnerFin8 (cf r (!α)))
        ((pairFinset p ∪ {cf r (!α), cf s' β}).erase (cf r (!α))) =
      pairFinset p ∪ {cf r α, cf s' β} := by
    rw [hpartner_cf, Bool.not_not]
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    have t1 : x = cf r α → x ∉ pairFinset p := fun h => by rw [h]; exact hnr α
    have t2 : x = cf s' β → x ∉ pairFinset p := fun h => by rw [h]; exact hns β
    have t3 : x = cf r (!α) → x ∉ pairFinset p := fun h => by rw [h]; exact hnr (!α)
    have t4 : x = cf r α → x ≠ cf s' β := fun h => by rw [h]; exact hne_uv
    have t5 : x = cf r (!α) → x ≠ cf r α := fun h => by rw [h]; exact hne_u'u
    have t6 : x = cf r (!α) → x ≠ cf s' β := by
      intro h h2
      have h3 : cf r (!α) = cf s' β := h.symm.trans h2
      have h4 := congrArg (fun x : Fin 8 => x.val / 2) h3
      rw [hcfdiv, hcfdiv] at h4
      exact hrs (Fin.ext h4)
    have t7 : x = cf s' β → x ≠ cf r (!α) := fun h h2 => t6 h2 h
    have t8 : x = cf s' β → x ≠ cf r α := fun h h2 => t4 h2 h
    constructor
    · rintro (rfl | ⟨hxne, (h | h | h)⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h
      · exact (hxne h).elim
      · exact Or.inr (Or.inr h)
    · rintro (h | rfl | h)
      · exact Or.inr ⟨fun hh => t3 hh h, Or.inl h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun hh => t7 h hh, Or.inr (Or.inr h)⟩
  have hflip_v_tu : insert (partnerFin8 (cf s' β))
        ((pairFinset p ∪ {cf r (!α), cf s' β}).erase (cf s' β)) =
      pairFinset p ∪ {cf r (!α), cf s' (!β)} := by
    rw [hpartner_cf]
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    have t1 : x = cf r (!α) → x ∉ pairFinset p := fun h => by rw [h]; exact hnr (!α)
    have t2 : x = cf s' β → x ∉ pairFinset p := fun h => by rw [h]; exact hns β
    have t3 : x = cf s' (!β) → x ∉ pairFinset p := fun h => by rw [h]; exact hns (!β)
    have t4 : x = cf r (!α) → x ≠ cf s' β := by
      intro h h2
      have h3 : cf r (!α) = cf s' β := h.symm.trans h2
      have h4 := congrArg (fun x : Fin 8 => x.val / 2) h3
      rw [hcfdiv, hcfdiv] at h4
      exact hrs (Fin.ext h4)
    have t5 : x = cf s' (!β) → x ≠ cf s' β := by
      intro h h2
      have h3 : cf s' (!β) = cf s' β := h.symm.trans h2
      have hv := congrArg Fin.val h3
      rw [hcfval, hcfval] at hv
      cases β <;> simp at hv
    have t6 : x = cf r (!α) → x ≠ cf s' (!β) := by
      intro h h2
      have h3 : cf r (!α) = cf s' (!β) := h.symm.trans h2
      have h4 := congrArg (fun x : Fin 8 => x.val / 2) h3
      rw [hcfdiv, hcfdiv] at h4
      exact hrs (Fin.ext h4)
    have t7 : x = cf s' (!β) → x ≠ cf r (!α) := fun h h2 => t6 h2 h
    have t8 : x = cf s' β → x ≠ cf r (!α) := fun h h2 => t4 h2 h
    constructor
    · rintro (rfl | ⟨hxne, (h | h | h)⟩)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact (hxne h).elim
    · rintro (h | rfl | rfl)
      · exact Or.inr ⟨fun hh => t2 hh h, Or.inl h⟩
      · exact Or.inr ⟨fun hh => t8 hh rfl, Or.inr (Or.inl rfl)⟩
      · exact Or.inl rfl
  have hflip_u_tv : insert (partnerFin8 (cf r α))
        ((pairFinset p ∪ {cf r α, cf s' (!β)}).erase (cf r α)) =
      pairFinset p ∪ {cf r (!α), cf s' (!β)} := by
    rw [hpartner_cf]
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    have t1 : x = cf r α → x ∉ pairFinset p := fun h => by rw [h]; exact hnr α
    have t2 : x = cf s' (!β) → x ∉ pairFinset p := fun h => by rw [h]; exact hns (!β)
    have t3 : x = cf r (!α) → x ∉ pairFinset p := fun h => by rw [h]; exact hnr (!α)
    have t4 : x = cf r α → x ≠ cf s' (!β) := by
      intro h h2
      have h3 : cf r α = cf s' (!β) := h.symm.trans h2
      have h4 := congrArg (fun x : Fin 8 => x.val / 2) h3
      rw [hcfdiv, hcfdiv] at h4
      exact hrs (Fin.ext h4)
    have t5 : x = cf r (!α) → x ≠ cf r α := fun h => by rw [h]; exact hne_u'u
    have t6 : x = cf r (!α) → x ≠ cf s' (!β) := by
      intro h h2
      have h3 : cf r (!α) = cf s' (!β) := h.symm.trans h2
      have h4 := congrArg (fun x : Fin 8 => x.val / 2) h3
      rw [hcfdiv, hcfdiv] at h4
      exact hrs (Fin.ext h4)
    have t7 : x = cf s' (!β) → x ≠ cf r (!α) := fun h h2 => t6 h2 h
    have t8 : x = cf s' (!β) → x ≠ cf r α := fun h h2 => t4 h2 h
    constructor
    · rintro (rfl | ⟨hxne, (h | h | h)⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h
      · exact (hxne h).elim
      · exact Or.inr (Or.inr h)
    · rintro (h | rfl | rfl)
      · exact Or.inr ⟨fun hh => t1 hh h, Or.inl h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun hh => t8 rfl hh, Or.inr (Or.inr rfl)⟩
  have hflip_v_v : insert (partnerFin8 (cf s' (!β)))
        ((pairFinset p ∪ {cf r α, cf s' (!β)}).erase (cf s' (!β))) =
      pairFinset p ∪ {cf r α, cf s' β} := by
    rw [hpartner_cf, Bool.not_not]
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    have t1 : x = cf r α → x ∉ pairFinset p := fun h => by rw [h]; exact hnr α
    have t2 : x = cf s' β → x ∉ pairFinset p := fun h => by rw [h]; exact hns β
    have t3 : x = cf s' (!β) → x ∉ pairFinset p := fun h => by rw [h]; exact hns (!β)
    have t4 : x = cf r α → x ≠ cf s' β := fun h => by rw [h]; exact hne_uv
    have t5 : x = cf s' (!β) → x ≠ cf s' β := by
      intro h h2
      have h3 : cf s' (!β) = cf s' β := h.symm.trans h2
      have hv := congrArg Fin.val h3
      rw [hcfval, hcfval] at hv
      cases β <;> simp at hv
    have t6 : x = cf r α → x ≠ cf s' (!β) := by
      intro h h2
      have h3 : cf r α = cf s' (!β) := h.symm.trans h2
      have h4 := congrArg (fun x : Fin 8 => x.val / 2) h3
      rw [hcfdiv, hcfdiv] at h4
      exact hrs (Fin.ext h4)
    have t7 : x = cf s' (!β) → x ≠ cf r α := fun h h2 => t6 h2 h
    have t8 : x = cf s' β → x ≠ cf r α := fun h h2 => t4 h2 h
    constructor
    · rintro (rfl | ⟨hxne, (h | h | h)⟩)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact (hxne h).elim
    · rintro (h | rfl | rfl)
      · exact Or.inr ⟨fun hh => t3 hh h, Or.inl h⟩
      · exact Or.inr ⟨fun hh => t6 rfl hh, Or.inr (Or.inl rfl)⟩
      · exact Or.inl rfl

  have hcomp_tu : (B.alternatingFormCoeffs 4) (thetaOp J a)
        (pairFinset p ∪ {cf r (!α), cf s' β}) =
      slotSignFin8 (cf r (!α)) * (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) +
        slotSignFin8 (cf s' β) *
          (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)}) := by
    rw [frameComp_theta_apply B J hJb a _ hcard_tu,
      Finset.sum_union hdisj_tu, Finset.sum_pair (by
        intro h
        have h2 := congrArg (fun x : Fin 8 => x.val / 2) h
        rw [hcfdiv, hcfdiv] at h2
        exact hrs (Fin.ext h2))]
    have hpair0 : (∑ k ∈ pairFinset p, slotSignFin8 k * (B.alternatingFormCoeffs 4) a
        (insert (partnerFin8 k) ((pairFinset p ∪ {cf r (!α), cf s' β}).erase k))) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hp : partnerFin8 k ∈ pairFinset p ∪ {cf r (!α), cf s' β} :=
        Finset.mem_union_left _ (partnerFin8_mem_pairFinset hk)
      have hkt : k ∈ pairFinset p ∪ {cf r (!α), cf s' β} := Finset.mem_union_left _ hk
      have hcard : (insert (partnerFin8 k)
          ((pairFinset p ∪ {cf r (!α), cf s' β}).erase k)).card ≠ 4 := by
        rw [Finset.insert_eq_self.mpr (Finset.mem_erase.mpr ⟨partnerFin8_ne_self k, hp⟩),
          Finset.card_erase_of_mem hkt, hcard_tu]
        norm_num
      rw [B.alternatingFormCoeffs_apply_of_card_ne _ hcard, mul_zero]
    rw [hpair0, zero_add, hflip_u_u, hflip_v_tu]
  have hcomp_tv : (B.alternatingFormCoeffs 4) (thetaOp J a)
        (pairFinset p ∪ {cf r α, cf s' (!β)}) =
      slotSignFin8 (cf r α) * (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)}) +
        slotSignFin8 (cf s' (!β)) * (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) := by
    rw [frameComp_theta_apply B J hJb a _ hcard_tv,
      Finset.sum_union hdisj_tv, Finset.sum_pair hne_u_v']
    have hpair0 : (∑ k ∈ pairFinset p, slotSignFin8 k * (B.alternatingFormCoeffs 4) a
        (insert (partnerFin8 k) ((pairFinset p ∪ {cf r α, cf s' (!β)}).erase k))) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hp : partnerFin8 k ∈ pairFinset p ∪ {cf r α, cf s' (!β)} :=
        Finset.mem_union_left _ (partnerFin8_mem_pairFinset hk)
      have hkt : k ∈ pairFinset p ∪ {cf r α, cf s' (!β)} := Finset.mem_union_left _ hk
      have hcard : (insert (partnerFin8 k)
          ((pairFinset p ∪ {cf r α, cf s' (!β)}).erase k)).card ≠ 4 := by
        rw [Finset.insert_eq_self.mpr (Finset.mem_erase.mpr ⟨partnerFin8_ne_self k, hp⟩),
          Finset.card_erase_of_mem hkt, hcard_tv]
        norm_num
      rw [B.alternatingFormCoeffs_apply_of_card_ne _ hcard, mul_zero]
    rw [hpair0, zero_add, hflip_u_tv, hflip_v_v]
  have hterm_u : slotSignFin8 (cf r α) * (B.alternatingFormCoeffs 4)
        (thetaOp J a)
        (insert (partnerFin8 (cf r α)) ((pairFinset p ∪ {cf r α, cf s' β}).erase (cf r α))) =
      -(B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) +
        slotSignFin8 (cf r α) * slotSignFin8 (cf s' β) *
          (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)}) := by
    rw [hflip_u, hcomp_tu, hσflip r α]
    have hsq : slotSignFin8 (cf r α) * slotSignFin8 (cf r α) = 1 := slotSignFin8_mul_self _
    linear_combination (-(B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β})) * hsq
  have hterm_v : slotSignFin8 (cf s' β) * (B.alternatingFormCoeffs 4)
        (thetaOp J a)
        (insert (partnerFin8 (cf s' β)) ((pairFinset p ∪ {cf r α, cf s' β}).erase (cf s' β))) =
      -(B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) +
        slotSignFin8 (cf s' β) * slotSignFin8 (cf r α) *
          (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)}) := by
    rw [hflip_v, hcomp_tv, hσflip s' β]
    have hsq : slotSignFin8 (cf s' β) * slotSignFin8 (cf s' β) = 1 := slotSignFin8_mul_self _
    linear_combination (-(B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β})) * hsq
  have hsum := theta2_apply B J hJb a hΘ2 (pairFinset p ∪ {cf r α, cf s' β}) hcard_s
  rw [Finset.sum_union hdisj_s, Finset.sum_pair hne_uv] at hsum
  have hpair0 : (∑ x ∈ pairFinset p, slotSignFin8 x * (B.alternatingFormCoeffs 4)
      (thetaOp J a)
      (insert (partnerFin8 x) ((pairFinset p ∪ {cf r α, cf s' β}).erase x))) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hp : partnerFin8 k ∈ pairFinset p ∪ {cf r α, cf s' β} :=
      Finset.mem_union_left _ (partnerFin8_mem_pairFinset hk)
    have hkt : k ∈ pairFinset p ∪ {cf r α, cf s' β} := Finset.mem_union_left _ hk
    have hcard : (insert (partnerFin8 k)
        ((pairFinset p ∪ {cf r α, cf s' β}).erase k)).card ≠ 4 := by
      rw [Finset.insert_eq_self.mpr (Finset.mem_erase.mpr ⟨partnerFin8_ne_self k, hp⟩),
        Finset.card_erase_of_mem hkt, hcard_s]
      norm_num
    rw [B.alternatingFormCoeffs_apply_of_card_ne _ hcard, mul_zero]
  rw [hpair0, zero_add, hterm_u, hterm_v] at hsum
  have hσσ : (slotSignFin8 (cf r α) * slotSignFin8 (cf s' β)) *
      (slotSignFin8 (cf r α) * slotSignFin8 (cf s' β)) = 1 := by
    have h1 := slotSignFin8_mul_self (cf r α)
    have h2 := slotSignFin8_mul_self (cf s' β)
    nlinarith [h1, h2]
  have h2 : slotSignFin8 (cf r α) * slotSignFin8 (cf s' β) *
      (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)}) =
      -(B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) := by
    linarith [hsum]
  calc (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)})
      = (slotSignFin8 (cf r α) * slotSignFin8 (cf s' β)) *
          (slotSignFin8 (cf r α) * slotSignFin8 (cf s' β) *
            (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)})) := by
        rw [← mul_assoc, hσσ, one_mul]
    _ = (slotSignFin8 (cf r α) * slotSignFin8 (cf s' β)) *
          (-(B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β})) := by rw [h2]
    _ = -slotSignFin8 (cf r α) * slotSignFin8 (cf s' β) *
          (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) := by ring

/-- Every index in `Fin 8` is a `cf` slot. -/
private lemma exists_cf_eq (cf : Fin 4 → Bool → Fin 8)
    (hcfval : ∀ (i : Fin 4) (b : Bool), (cf i b).val = 2 * i.val + (if b then 1 else 0))
    (x : Fin 8) : ∃ i b, x = cf i b := by
  refine ⟨⟨x.val / 2, by have h := x.isLt; omega⟩, decide (x.val % 2 = 1), Fin.ext ?_⟩
  rw [hcfval]
  by_cases hp : x.val % 2 = 1 <;> simp [hp] <;> omega

/-- The complement relation for transversal components, from the two-flip
relation. -/
private theorem compl_transversal_mixed [FiniteDimensional ℝ V] (B : OrthonormalBasis (Fin 8) ℝ V)
    (a : V [⋀^Fin 4]→L[ℝ] ℝ) (cf : Fin 4 → Bool → Fin 8)
    (hcfval : ∀ (i : Fin 4) (b : Bool), (cf i b).val = 2 * i.val + (if b then 1 else 0))
    (hcfdiv : ∀ (i : Fin 4) (b : Bool), (cf i b).val / 2 = i.val)
    (hpartner_cf : ∀ (i : Fin 4) (b : Bool), partnerFin8 (cf i b) = cf i (!b))
    (hslotcf : ∀ (i : Fin 4) (b : Bool), slotSignFin8 (cf i b) = (if b then -1 else 1))
    (hE2 : ∀ γ : Fin 4 → Bool, bool4E2 (fun i b => slotSignFin8 (cf i b))
      (fun δ => (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (δ j)))) γ = 0)
    (γ : Fin 4 → Bool)
    (hs : (Finset.univ.image (fun j => cf j (γ j))).card = 4) :
    (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (γ j)))ᶜ =
      -(((Set.powersetCard.sign ⟨Finset.univ.image (fun j => cf j (γ j)), hs⟩).val : ℝ)) *
        (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (γ j))) := by
  have hinj : Function.Injective (fun j => cf j (γ j)) := by
    intro i j hij
    have h2 := congrArg (fun x : Fin 8 => x.val / 2) hij
    rw [hcfdiv, hcfdiv] at h2
    exact Fin.ext h2
  have hσnot : ∀ (i : Fin 4) (b : Bool),
      slotSignFin8 (cf i (!b)) = -slotSignFin8 (cf i b) := by
    intro i b
    cases b <;> simp [hslotcf]
  have hσsq : ∀ (i : Fin 4) (b : Bool),
      slotSignFin8 (cf i b) * slotSignFin8 (cf i b) = 1 := by
    intro i b
    cases b <;> simp [hslotcf]
  have hcompl_img : (Finset.univ.image (fun j => cf j (γ j)))ᶜ =
      Finset.univ.image (fun j => cf j (!γ j)) := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
    obtain ⟨i, b, rfl⟩ := exists_cf_eq cf hcfval x
    constructor
    · intro hx
      have hγb : γ i ≠ b := fun h => hx ⟨i, by rw [h]⟩
      refine ⟨i, ?_⟩
      cases hγi : γ i <;> cases b
      · exact (hγb hγi).elim
      · rfl
      · rfl
      · exact (hγb hγi).elim
    · rintro ⟨j, hj⟩
      rintro ⟨k, hk⟩
      have hkj : k = j := by
        have h2 := congrArg (fun x : Fin 8 => x.val / 2) hk
        have h3 := congrArg (fun x : Fin 8 => x.val / 2) hj
        rw [hcfdiv, hcfdiv] at h2
        rw [hcfdiv, hcfdiv] at h3
        exact Fin.ext (h2.trans h3.symm)
      rw [hkj] at hk
      have hv := congrArg Fin.val hk
      have hv2 := congrArg Fin.val hj
      rw [hcfval, hcfval] at hv hv2
      have hvv : (if γ j then (1 : ℕ) else 0) = (if !γ j then 1 else 0) := by omega
      cases hγ : γ j <;> simp [hγ] at hvv
  have hP : (∏ i, slotSignFin8 (cf i (γ i))) *
        (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (!γ j))) =
      -(B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (γ j))) := by
    have h := bool4_E2_complement _ hσnot hσsq _ hE2 γ
    rw [bool4P_apply] at h
    exact h
  have hsign : ((Set.powersetCard.sign
        ⟨Finset.univ.image (fun j => cf j (γ j)), hs⟩).val : ℝ) =
      ∏ i, slotSignFin8 (cf i (γ i)) := by
    have hsignCast : ∀ (s : Finset (Fin 8)) (hs' : s.card = 4),
        ((Set.powersetCard.sign ⟨s, hs'⟩).val : ℝ)
          = (-1 : ℝ) ^ ((∑ x ∈ s, x.val) - 6) := by
      intro s hs'
      rw [Set.powersetCard.sign_fin]
      simp [Units.val_pow_eq_pow_val]
    rw [hsignCast]
    have hsumval : (∑ x ∈ Finset.univ.image (fun j => cf j (γ j)), x.val) =
        12 + ∑ j, (if γ j then 1 else 0) := by
      rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
      simp only [hcfval]
      rw [Finset.sum_add_distrib]
      have h12 : (∑ j : Fin 4, 2 * j.val) = 12 := by
        simp [Fin.sum_univ_four]
      rw [h12]
    rw [hsumval]
    have hexp : 12 + (∑ j, (if γ j then 1 else 0)) - 6 =
        (∑ j, (if γ j then 1 else 0)) + 6 := by omega
    rw [hexp, pow_add]
    have hprod : (∏ i, slotSignFin8 (cf i (γ i))) =
        (-1 : ℝ) ^ (∑ j, (if γ j then 1 else 0)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro j _
      cases hγ : γ j <;> simp [hγ, hslotcf]
    rw [hprod]
    norm_num
  have hprodsq : (∏ i, slotSignFin8 (cf i (γ i))) * (∏ i, slotSignFin8 (cf i (γ i))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp [hσsq]
  rw [hcompl_img]
  calc (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (!γ j)))
      = (∏ i, slotSignFin8 (cf i (γ i))) *
          ((∏ i, slotSignFin8 (cf i (γ i))) *
            (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (!γ j)))) := by
        rw [← mul_assoc, hprodsq, one_mul]
    _ = (∏ i, slotSignFin8 (cf i (γ i))) *
          (-(B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (γ j)))) := by rw [hP]
    _ = -(((Set.powersetCard.sign
          ⟨Finset.univ.image (fun j => cf j (γ j)), hs⟩).val : ℝ)) *
          (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (γ j))) := by
        rw [hsign]
        ring

/-- The complement relation for one-pair components, from primitivity and the
one-pair flip relation. -/
private theorem compl1_mixed [FiniteDimensional ℝ V] (B : OrthonormalBasis (Fin 8) ℝ V)
    (a : V [⋀^Fin 4]→L[ℝ] ℝ) (cf : Fin 4 → Bool → Fin 8)
    (hcfval : ∀ (i : Fin 4) (b : Bool), (cf i b).val = 2 * i.val + (if b then 1 else 0))
    (hcfdiv : ∀ (i : Fin 4) (b : Bool), (cf i b).val / 2 = i.val)
    (hpartner_cf : ∀ (i : Fin 4) (b : Bool), partnerFin8 (cf i b) = cf i (!b))
    (hslotcf : ∀ (i : Fin 4) (b : Bool), slotSignFin8 (cf i b) = (if b then -1 else 1))
    (hdiv : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i → x.val / 2 = i.val)
    (hmem_pair : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i ↔ x.val / 2 = i.val)
    (hpairdisj : ∀ {i j : Fin 4}, i ≠ j → Disjoint (pairFinset i) (pairFinset j))
    (hSumP2pair : ∀ i : Fin 4, (∑ x ∈ pairFinset i, x.val) = 4 * i.val + 1)
    (hPb : ∀ {p q r s' : Fin 4}, p ≠ q → p ≠ r → p ≠ s' → q ≠ r → q ≠ s' → r ≠ s' →
      ∀ α β : Bool, (B.alternatingFormCoeffs 4) a (pairFinset q ∪ {cf r α, cf s' β}) +
        (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) = 0)
    (hflip1 : ∀ {p r s' : Fin 4}, p ≠ r → p ≠ s' → r ≠ s' → ∀ α β : Bool,
      (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)}) =
        -slotSignFin8 (cf r α) * slotSignFin8 (cf s' β) *
          (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}))
    {p r s' : Fin 4} (hpr : p ≠ r) (hps : p ≠ s') (hrs : r ≠ s') (α β : Bool)
    (hs : (pairFinset p ∪ {cf r α, cf s' β}).card = 4) :
    (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β})ᶜ =
      -(((Set.powersetCard.sign ⟨pairFinset p ∪ {cf r α, cf s' β}, hs⟩).val : ℝ)) *
        (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) := by
  have hne1 : p.val ≠ r.val := fun h => hpr (Fin.ext h)
  have hne2 : p.val ≠ s'.val := fun h => hps (Fin.ext h)
  have hne3 : r.val ≠ s'.val := fun h => hrs (Fin.ext h)
  have hp0 := p.isLt
  have hr0 := r.isLt
  have hs0 := s'.isLt
  set q : Fin 4 := ⟨6 - p.val - r.val - s'.val, by omega⟩ with hqdef
  have hqv : q.val = 6 - p.val - r.val - s'.val := rfl
  have hq1 : q ≠ p := by
    intro h
    have hv := congrArg Fin.val h
    rw [hqv] at hv
    omega
  have hq2 : q ≠ r := by
    intro h
    have hv := congrArg Fin.val h
    rw [hqv] at hv
    omega
  have hq3 : q ≠ s' := by
    intro h
    have hv := congrArg Fin.val h
    rw [hqv] at hv
    omega
  have hcf_inj : ∀ {i j : Fin 4} {b c : Bool}, cf i b = cf j c ↔ i = j ∧ b = c := by
    intro i j b c
    constructor
    · intro h
      have hij : i = j := Fin.ext (by
        have h2 := congrArg (fun x : Fin 8 => x.val / 2) h
        rwa [hcfdiv, hcfdiv] at h2)
      subst hij
      refine ⟨rfl, ?_⟩
      have hv := congrArg Fin.val h
      rw [hcfval, hcfval] at hv
      cases b <;> cases c <;> simp_all
    · rintro ⟨rfl, rfl⟩
      rfl
  have hcompl : (pairFinset p ∪ {cf r α, cf s' β})ᶜ =
      pairFinset q ∪ {cf r (!α), cf s' (!β)} := by
    ext x
    obtain ⟨i, b, rfl⟩ := exists_cf_eq cf hcfval x
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      hmem_pair, hcfdiv, hcf_inj]
    have hval : i.val = p.val ∨ i.val = q.val ∨ i.val = r.val ∨ i.val = s'.val := by
      have hi := i.isLt
      have hp := p.isLt
      have hr := r.isLt
      have hs' := s'.isLt
      have hq4 := q.isLt
      have hqv : q.val = 6 - p.val - r.val - s'.val := rfl
      omega
    rcases hval with h | h | h | h
    · have hi : i = p := Fin.ext h
      subst hi
      simp [hpr, hps, Ne.symm hq1, Bool.not_ne_self]
      omega
    · have hi : i = q := Fin.ext h
      subst hi
      simp [hq1, hq2, hq3]
      omega
    · have hi : i = r := Fin.ext h
      subst hi
      cases b <;> cases α <;> simp [hpr, hrs] <;> omega
    · have hi : i = s' := Fin.ext h
      subst hi
      cases b <;> cases β <;> simp [hps, Ne.symm hrs] <;> omega
  have hPb' := hPb (p := p) (q := q) (r := r) (s' := s') (Ne.symm hq1) hpr hps
    hq2 hq3 hrs (!α) (!β)
  have hfl := hflip1 hpr hps hrs α β
  have hsign : ((Set.powersetCard.sign ⟨pairFinset p ∪ {cf r α, cf s' β}, hs⟩).val : ℝ) =
      -slotSignFin8 (cf r α) * slotSignFin8 (cf s' β) := by
    have hne_uv : cf r α ≠ cf s' β := by
      intro h
      exact hrs ((hcf_inj.mp h).1)
    have hdisj : Disjoint (pairFinset p) {cf r α, cf s' β} := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      rcases Finset.mem_insert.mp hx2 with h | h
      · rw [h] at hx
        rw [hmem_pair, hcfdiv] at hx
        exact hne1 hx.symm
      · rw [Finset.mem_singleton] at h
        rw [h] at hx
        rw [hmem_pair, hcfdiv] at hx
        exact hne2 hx.symm
    have hsumval : (∑ x ∈ pairFinset p ∪ {cf r α, cf s' β}, x.val) =
        (4 * p.val + 1) + (2 * r.val + (if α then 1 else 0)) +
          (2 * s'.val + (if β then 1 else 0)) := by
      rw [Finset.sum_union hdisj, Finset.sum_pair hne_uv, hSumP2pair p, hcfval r α,
        hcfval s' β]
      ring
    rw [Set.powersetCard.sign_fin]
    simp only [Units.val_pow_eq_pow_val, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [hsumval]
    have hexp : (4 * p.val + 1) + (2 * r.val + (if α then 1 else 0)) +
          (2 * s'.val + (if β then 1 else 0)) - 6 =
        ((if α then 1 else 0) + (if β then 1 else 0)) +
          (4 * p.val + 2 * r.val + 2 * s'.val - 5) := by
      have hp := p.isLt
      have hr := r.isLt
      have hs' := s'.isLt
      omega
    rw [hexp, pow_add]
    have hodd : Odd (4 * p.val + 2 * r.val + 2 * s'.val - 5) :=
      ⟨2 * p.val + r.val + s'.val - 3, by
        have hp := p.isLt
        have hr := r.isLt
        have hs' := s'.isLt
        omega⟩
    push_cast
    rw [Odd.neg_one_pow hodd]
    cases α <;> cases β <;> simp [hslotcf]
  rw [hcompl]
  have hcomp_neg : (B.alternatingFormCoeffs 4) a (pairFinset q ∪ {cf r (!α), cf s' (!β)}) =
      -(B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)}) := by
    linarith [hPb']
  rw [hcomp_neg, hfl, hsign]
  ring

/-- A partner pair is the two `cf` slots of its line. -/
private lemma pairFinset_eq_cf_pair (cf : Fin 4 → Bool → Fin 8)
    (hcfval : ∀ (i : Fin 4) (b : Bool), (cf i b).val = 2 * i.val + (if b then 1 else 0))
    (i : Fin 4) :
    pairFinset i = {cf i false, cf i true} := by
  have hf0 : (cf i false).val = 2 * i.val := by simp [hcfval]
  have hf1 : (cf i true).val = 2 * i.val + 1 := by simp [hcfval]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, mem_pairFinset]
  constructor <;> rintro (rfl | rfl)
  · exact Or.inl (Fin.ext hf0.symm)
  · exact Or.inr (Fin.ext hf1.symm)
  · exact Or.inl (Fin.ext hf0)
  · exact Or.inr (Fin.ext hf1)

/-- The complement relation for all frame components of a primitive form satisfying
the squared derivation relation. -/
private theorem compl_relation_mixed [FiniteDimensional ℝ V] (B : OrthonormalBasis (Fin 8) ℝ V)
    (a : V [⋀^Fin 4]→L[ℝ] ℝ) (cf : Fin 4 → Bool → Fin 8)
    (hcfval : ∀ (i : Fin 4) (b : Bool), (cf i b).val = 2 * i.val + (if b then 1 else 0))
    (hcfdiv : ∀ (i : Fin 4) (b : Bool), (cf i b).val / 2 = i.val)
    (hpartner_cf : ∀ (i : Fin 4) (b : Bool), partnerFin8 (cf i b) = cf i (!b))
    (hslotcf : ∀ (i : Fin 4) (b : Bool), slotSignFin8 (cf i b) = (if b then -1 else 1))
    (hdiv : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i → x.val / 2 = i.val)
    (hpairdisj : ∀ {i j : Fin 4}, i ≠ j → Disjoint (pairFinset i) (pairFinset j))
    (hmem_pair : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i ↔ x.val / 2 = i.val)
    (hcompl_pair : ∀ {i j k l : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      k ≠ l → (pairFinset i ∪ pairFinset j)ᶜ = pairFinset k ∪ pairFinset l)
    (hPb : ∀ {p q r s' : Fin 4}, p ≠ q → p ≠ r → p ≠ s' → q ≠ r → q ≠ s' → r ≠ s' →
      ∀ α β : Bool, (B.alternatingFormCoeffs 4) a (pairFinset q ∪ {cf r α, cf s' β}) +
        (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) = 0)
    (hSumP2pair : ∀ i : Fin 4, (∑ x ∈ pairFinset i, x.val) = 4 * i.val + 1)
    (hflip1 : ∀ {p r s' : Fin 4}, p ≠ r → p ≠ s' → r ≠ s' → ∀ α β : Bool,
      (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r (!α), cf s' (!β)}) =
        -slotSignFin8 (cf r α) * slotSignFin8 (cf s' β) *
          (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}))
    (hE2 : ∀ γ : Fin 4 → Bool, bool4E2 (fun i b => slotSignFin8 (cf i b))
      (fun δ => (B.alternatingFormCoeffs 4) a (Finset.univ.image (fun j => cf j (δ j)))) γ = 0)
    (hzero2 : ∀ {i j : Fin 4}, i ≠ j → (B.alternatingFormCoeffs 4) a (pairFinset i ∪ pairFinset j) = 0)
    (s : Finset (Fin 8)) (hs : s.card = 4) :
    (B.alternatingFormCoeffs 4) a sᶜ =
      -(((Set.powersetCard.sign ⟨s, hs⟩).val : ℝ)) * (B.alternatingFormCoeffs 4) a s := by
  set T := Finset.univ.filter (fun i => pairFinset i ⊆ s) with hTdef
  have hTmem : ∀ i : Fin 4, i ∈ T ↔ pairFinset i ⊆ s := by
    intro i
    rw [hTdef]
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))
  have hTcard_le : T.card ≤ 2 := by
    by_contra hgt
    push_neg at hgt
    obtain ⟨i, hiT, j, hjT, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    have hjT' : j ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hjT⟩
    have hcardpos : 0 < ((T.erase i).erase j).card := by
      rw [Finset.card_erase_of_mem hjT', Finset.card_erase_of_mem hiT]
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hcardpos
    have hkT : k ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
    have hik : i ≠ k := Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hjk : j ≠ k := Ne.symm (Finset.mem_erase.mp hk).1
    have hisub : pairFinset i ⊆ s := (hTmem i).mp hiT
    have hjsub : pairFinset j ⊆ s := (hTmem j).mp hjT
    have hksub : pairFinset k ⊆ s := (hTmem k).mp hkT
    have hsub : pairFinset i ∪ pairFinset j ∪ pairFinset k ⊆ s :=
      Finset.union_subset (Finset.union_subset hisub hjsub) hksub
    have hcard6 : (pairFinset i ∪ pairFinset j ∪ pairFinset k).card = 6 := by
      have hd1 : Disjoint (pairFinset i ∪ pairFinset j) (pairFinset k) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_union.mp hx1 with h | h
        · exact hik (Fin.ext ((div_pairFinset h).symm.trans (div_pairFinset hx2)))
        · exact hjk (Fin.ext ((div_pairFinset h).symm.trans (div_pairFinset hx2)))
      rw [Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint (hpairdisj hij)]
      simp only [card_pairFinset]
    have hle := Finset.card_le_card hsub
    rw [hcard6, hs] at hle
    omega
  rcases (by omega : T.card = 0 ∨ T.card = 1 ∨ T.card = 2) with hT0 | hT1 | hT2
  · -- No pair is contained in `s`: `s` is a transversal.
    have hnotpair : ∀ i, ¬ pairFinset i ⊆ s := by
      intro i hi
      have hiT : i ∈ T := (hTmem i).mpr hi
      rw [Finset.card_eq_zero] at hT0
      rw [hT0] at hiT
      exact Finset.notMem_empty i hiT
    have hex : ∀ j : Fin 4, ∃ b, cf j b ∈ s := by
      have hinj : Set.InjOn (fun x : Fin 8 => (⟨x.val / 2, by have h := x.isLt; omega⟩ : Fin 4)) s := by
        intro x hx y hy hxy
        have hxy : x.val / 2 = y.val / 2 := congrArg Fin.val hxy
        by_contra hne
        obtain ⟨i, bx, hbx⟩ := exists_cf_eq cf hcfval x
        obtain ⟨j, byy, hby⟩ := exists_cf_eq cf hcfval y
        have hi : i = ⟨x.val / 2, by have h := x.isLt; omega⟩ := Fin.ext (by
          have h2 := congrArg (fun x : Fin 8 => x.val / 2) hbx
          rw [hcfdiv] at h2
          exact h2.symm)
        have hj : j = ⟨x.val / 2, by have h := x.isLt; omega⟩ := Fin.ext (by
          have h2 := congrArg (fun x : Fin 8 => x.val / 2) hby
          rw [hcfdiv] at h2
          exact h2.symm.trans hxy.symm)
        have hbne : bx ≠ byy := by
          intro hbb
          apply hne
          rw [hbx, hby, hbb, hi, hj]
        have hpairsub : pairFinset ⟨x.val / 2, by have h := x.isLt; omega⟩ ⊆ s := by
          rw [pairFinset_eq_cf_pair cf hcfval, Finset.insert_subset_iff,
            Finset.singleton_subset_iff]
          cases bx <;> cases byy
          · exact absurd rfl hbne
          · exact ⟨(congrArg (fun k => cf k false) hi) ▸ (hbx ▸ hx),
              (congrArg (fun k => cf k true) hj) ▸ (hby ▸ hy)⟩
          · exact ⟨(congrArg (fun k => cf k false) hj) ▸ (hby ▸ hy),
              (congrArg (fun k => cf k true) hi) ▸ (hbx ▸ hx)⟩
          · exact absurd rfl hbne
        exact hnotpair _ hpairsub
      have himg : s.image (fun x : Fin 8 => (⟨x.val / 2, by have h := x.isLt; omega⟩ : Fin 4)) =
          Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injOn hinj, hs, Fintype.card_fin]
      intro j
      have hjmem : j ∈ s.image (fun x : Fin 8 => (⟨x.val / 2, by have h := x.isLt; omega⟩ : Fin 4)) := by
        rw [himg]
        exact Finset.mem_univ _
      obtain ⟨x, hx, hdiv⟩ := Finset.mem_image.mp hjmem
      have hdiv : x.val / 2 = j.val := congrArg Fin.val hdiv
      obtain ⟨i, b, rfl⟩ := exists_cf_eq cf hcfval x
      refine ⟨b, ?_⟩
      have hij : i = j := Fin.ext (by rw [hcfdiv] at hdiv; exact hdiv)
      subst hij
      exact hx
    set γ : Fin 4 → Bool := fun j => Classical.choose (hex j) with hγdef
    have hγspec : ∀ j, cf j (γ j) ∈ s := fun j => Classical.choose_spec (hex j)
    have hseq : s = Finset.univ.image (fun j => cf j (γ j)) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hx
        obtain ⟨i, b, rfl⟩ := exists_cf_eq cf hcfval x
        refine ⟨i, ?_⟩
        by_cases hγb : γ i = b
        · rw [hγb]
        · exfalso
          have hpairsub : pairFinset i ⊆ s := by
            rw [pairFinset_eq_cf_pair cf hcfval]
            rw [Finset.insert_subset_iff]
            constructor
            · cases hγi : γ i <;> cases b
              · exact (hγb hγi).elim
              · have hsp := hγspec i
                rw [hγi] at hsp
                exact hsp
              · exact hx
              · exact (hγb hγi).elim
            · rw [Finset.singleton_subset_iff]
              cases hγi : γ i <;> cases b
              · exact (hγb hγi).elim
              · exact hx
              · have hsp := hγspec i
                rw [hγi] at hsp
                exact hsp
              · exact (hγb hγi).elim
          exact hnotpair i hpairsub
      · rintro ⟨j, rfl⟩
        exact hγspec j
    have hs' : (Finset.univ.image (fun j => cf j (γ j))).card = 4 := hseq.symm ▸ hs
    have hsub : (⟨s, hs⟩ : Set.powersetCard (Fin 8) 4) =
        ⟨Finset.univ.image (fun j => cf j (γ j)), hs'⟩ := Subtype.ext hseq
    rw [hsub, hseq]
    exact compl_transversal_mixed B a cf hcfval hcfdiv hpartner_cf hslotcf hE2 γ hs'
  · -- Exactly one pair is contained in `s`.
    obtain ⟨p, hpT⟩ := Finset.card_eq_one.mp hT1
    have hpTmem : p ∈ T := by rw [hpT]; exact Finset.mem_singleton_self p
    have hpairs : pairFinset p ⊆ s := (hTmem p).mp hpTmem
    have hcard_sd : (s \ pairFinset p).card = 2 := by
      rw [Finset.card_sdiff_of_subset hpairs, hs, card_pairFinset]
    obtain ⟨u, v, huv, hTsd⟩ := Finset.card_eq_two.mp hcard_sd
    have hu_s : u ∈ s := by
      have h : u ∈ s \ pairFinset p := by rw [hTsd]; simp
      exact (Finset.mem_sdiff.mp h).1
    have hv_s : v ∈ s := by
      have h : v ∈ s \ pairFinset p := by rw [hTsd]; simp
      exact (Finset.mem_sdiff.mp h).1
    have hu_notpair : u ∉ pairFinset p := by
      have h : u ∈ s \ pairFinset p := by rw [hTsd]; simp
      exact (Finset.mem_sdiff.mp h).2
    have hv_notpair : v ∉ pairFinset p := by
      have h : v ∈ s \ pairFinset p := by rw [hTsd]; simp
      exact (Finset.mem_sdiff.mp h).2
    obtain ⟨r, α, hu⟩ := exists_cf_eq cf hcfval u
    obtain ⟨s', β, hv⟩ := exists_cf_eq cf hcfval v
    have hrp : r ≠ p := by
      intro h
      apply hu_notpair
      rw [hu, h, pairFinset_eq_cf_pair cf hcfval]
      cases α <;> simp
    have hsp : s' ≠ p := by
      intro h
      apply hv_notpair
      rw [hv, h, pairFinset_eq_cf_pair cf hcfval]
      cases β <;> simp
    have hrs : r ≠ s' := by
      intro h
      have hαβ : α ≠ β := by
        intro hαβ
        apply huv
        rw [hu, hv, h, hαβ]
      have hsub : pairFinset r ⊆ s := by
        rw [pairFinset_eq_cf_pair cf hcfval, Finset.insert_subset_iff]
        constructor
        · cases α <;> cases β
          · exact absurd rfl hαβ
          · rw [← hu]
            exact hu_s
          · rw [h, ← hv]
            exact hv_s
          · exact absurd rfl hαβ
        · rw [Finset.singleton_subset_iff]
          cases α <;> cases β
          · exact absurd rfl hαβ
          · rw [h, ← hv]
            exact hv_s
          · rw [← hu]
            exact hu_s
          · exact absurd rfl hαβ
      have hrT : r ∈ T := (hTmem r).mpr hsub
      rw [hpT] at hrT
      exact hrp (Finset.mem_singleton.mp hrT)
    have hseq : s = pairFinset p ∪ {cf r α, cf s' β} := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases hxpair : x ∈ pairFinset p
        · exact Or.inl hxpair
        · have hxsd : x ∈ s \ pairFinset p := Finset.mem_sdiff.mpr ⟨hx, hxpair⟩
          rw [hTsd] at hxsd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxsd
          rcases hxsd with rfl | rfl
          · exact Or.inr (Or.inl hu)
          · exact Or.inr (Or.inr hv)
      · rintro (h | rfl | rfl)
        · exact hpairs h
        · rw [← hu]
          exact hu_s
        · rw [← hv]
          exact hv_s
    have hs' : (pairFinset p ∪ {cf r α, cf s' β}).card = 4 := hseq.symm ▸ hs
    have hsub : (⟨s, hs⟩ : Set.powersetCard (Fin 8) 4) =
        ⟨pairFinset p ∪ {cf r α, cf s' β}, hs'⟩ := Subtype.ext hseq
    rw [hsub, hseq]
    exact compl1_mixed B a cf hcfval hcfdiv hpartner_cf hslotcf hdiv hmem_pair
      hpairdisj hSumP2pair hPb hflip1 (Ne.symm hrp) (Ne.symm hsp) hrs α β hs'
  · -- Two pairs are contained in `s`: `s` is their union.
    obtain ⟨i, j, hij, hTeq⟩ := Finset.card_eq_two.mp hT2
    have hiT : i ∈ T := by rw [hTeq]; simp
    have hjT : j ∈ T := by rw [hTeq]; simp
    have hisub : pairFinset i ⊆ s := (hTmem i).mp hiT
    have hjsub : pairFinset j ⊆ s := (hTmem j).mp hjT
    have hseq : s = pairFinset i ∪ pairFinset j := by
      apply Finset.Subset.antisymm
      · intro x hx
        by_contra hxnot
        have hsub : pairFinset i ∪ pairFinset j ⊆ s :=
          Finset.union_subset hisub hjsub
        have hcard4 : (pairFinset i ∪ pairFinset j).card = 4 :=
          card_pairUnion_pairFinset hij
        have hle := Finset.card_le_card hsub
        rw [hcard4, hs] at hle
        have heq : pairFinset i ∪ pairFinset j = s :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hs, hcard4])
        exact hxnot (heq ▸ hx)
      · exact Finset.union_subset hisub hjsub
    have hs' : (pairFinset i ∪ pairFinset j).card = 4 := hseq.symm ▸ hs
    have hsub : (⟨s, hs⟩ : Set.powersetCard (Fin 8) 4) =
        ⟨pairFinset i ∪ pairFinset j, hs'⟩ := Subtype.ext hseq
    rw [hsub, hseq]
    obtain ⟨k, l, hkl, hklset⟩ : ∃ k l, k ≠ l ∧
        (Finset.univ \ {i, j} : Finset (Fin 4)) = {k, l} := by
      have hcard2 : (Finset.univ \ {i, j} : Finset (Fin 4)).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_pair hij]
      obtain ⟨k, l, hkl, hklset⟩ := Finset.card_eq_two.mp hcard2
      exact ⟨k, l, hkl, hklset⟩
    have hk_mem : k ∈ Finset.univ \ {i, j} := by rw [hklset]; simp
    have hl_mem : l ∈ Finset.univ \ {i, j} := by rw [hklset]; simp
    have hk_not : k ≠ i ∧ k ≠ j := by
      have h := Finset.mem_sdiff.mp hk_mem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact ⟨h.2.1, h.2.2⟩
    have hl_not : l ≠ i ∧ l ≠ j := by
      have h := Finset.mem_sdiff.mp hl_mem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact ⟨h.2.1, h.2.2⟩
    rw [hcompl_pair hij (Ne.symm hk_not.1) (Ne.symm hl_not.1) (Ne.symm hk_not.2)
      (Ne.symm hl_not.2) hkl, hzero2 hkl, hzero2 hij]
    simp

/-- **The Hodge-Riemann identity for primitive real `(3,1)+(1,3)`-forms.** For an orthogonal
complex structure on a real inner product space of dimension `8` with Kähler form `ω`, a real
four-form `a` whose squared alternating derivation by `J` is `-4a` (the real forms of type
`(3,1)+(1,3)`) that is primitive (`ω ∧ a = 0`) satisfies `a ∧ a = -(1/24) |a|² ω^4`. -/
@[blueprint "HodgeAtoms.primitive31_weilIdentity"]
theorem primitive31_weilIdentity [FiniteDimensional ℝ V] (J : AlmostComplexStructure V)
    (hJ : ∀ u w, ⟪J u, J w⟫ = ⟪u, w⟫) (hn : Module.finrank ℝ V = 8)
    (a : V [⋀^Fin 4]→L[ℝ] ℝ)
    (hΘ2 : ∀ v : Fin 4 → V, ∑ i, ∑ j, a (Function.update (Function.update v i (J (v i))) j
        (J ((Function.update v i (J (v i))) j))) = -4 * a v)
    (hprim : pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (alternatingFormEquiv V 2 J.kahlerForm) a = 0) (v : Fin (4 + 4) → V) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a a v =
      (-(24 : ℝ)⁻¹) * alternatingFormInner V 4 a a *
        wedgePow (alternatingFormEquiv V 2 J.kahlerForm) 4 v := by
  obtain ⟨e, _lam, heorth, _⟩ :=
    exists_unitary_eigenframe (n := 4) J hJ hn (0 : V →ₗ[ℝ] V) (by simp) (by simp)
  have he : Orthonormal ℝ e := heorth.comp Sum.inl Sum.inl_injective
  have hJe : ∀ i j : Fin 4, ⟪J (e i), e j⟫ = 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp heorth (Sum.inr i) (Sum.inl j)
    simpa using h
  have hb : Orthonormal ℝ (J.complexRealFrame e) :=
    (AlmostComplexStructure.orthonormal_complexRealFrame_iff hJ).mpr ⟨he, hJe⟩
  obtain ⟨B, hB⟩ : ∃ B : OrthonormalBasis (Fin 8) ℝ V, ⇑B = J.complexRealFrame e := by
    let bas := basisOfOrthonormalOfCardEqFinrank hb (by rw [hn]; simp)
    have hortho : Orthonormal ℝ bas := by
      rw [coe_basisOfOrthonormalOfCardEqFinrank]
      exact hb
    exact ⟨bas.toOrthonormalBasis hortho, by
      rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]⟩
  have hJb : ∀ j : Fin 8, J (B j) = slotSignFin8 j • B (partnerFin8 j) := by
    intro j
    let i : Fin 4 := ⟨j.val / 2, by omega⟩
    have hi : i.val = j.val / 2 := rfl
    by_cases h : j.val % 2 = 0
    · have hj : j = ⟨2 * i.val, by omega⟩ := Fin.ext (show j.val = 2 * i.val by omega)
      rw [hj, slotSignFin8_even, partnerFin8_even, one_smul, hB,
        AlmostComplexStructure.complexRealFrame_apply_two_mul,
        AlmostComplexStructure.complexRealFrame_apply_two_mul_add_one]
    · have hj : j = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (show j.val = 2 * i.val + 1 by omega)
      have hs : slotSignFin8 j = -1 := by simp [slotSignFin8_def, h]
      rw [hs, hj, partnerFin8_odd, neg_one_smul, hB,
        AlmostComplexStructure.complexRealFrame_apply_two_mul_add_one,
        AlmostComplexStructure.complexRealFrame_apply_two_mul, J.apply_apply]
  let ω := alternatingFormEquiv V 2 J.kahlerForm
  have hFrameWedge : wedgePow ω 4 (⇑B) = 24 := by
    dsimp only [ω]
    rw [hB, AlmostComplexStructure.wedgePow_kahlerForm_apply_complexRealFrame hJ he hJe]
    norm_num [Nat.factorial]
  have hdiv : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i → x.val / 2 = i.val := by
    intro i x hx
    rw [mem_pairFinset] at hx
    rcases hx with rfl | rfl
    · show (2 * i.val) / 2 = i.val; omega
    · show (2 * i.val + 1) / 2 = i.val; omega
  have hpairdisj : ∀ {a b : Fin 4}, a ≠ b → Disjoint (pairFinset a) (pairFinset b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact hab (Fin.ext ((hdiv a x hxa).symm.trans (hdiv b x hxb)))
  have hmem_pair : ∀ (i : Fin 4) (x : Fin 8), x ∈ pairFinset i ↔ x.val / 2 = i.val := by
    intro i x
    constructor
    · exact hdiv i x
    · intro h
      rw [mem_pairFinset]
      by_cases hx2 : x.val % 2 = 0
      · refine Or.inl (Fin.ext ?_)
        show x.val = 2 * i.val
        omega
      · refine Or.inr (Fin.ext ?_)
        show x.val = 2 * i.val + 1
        omega
  set cf : Fin 4 → Bool → Fin 8 := fun i b =>
    ⟨2 * i.val + (if b then 1 else 0), by have h := i.isLt; cases b <;> simp <;> omega⟩ with hcfdef
  have hcfval : ∀ i : Fin 4, ∀ b : Bool, (cf i b).val = 2 * i.val + (if b then 1 else 0) :=
    fun i b => rfl
  have hcfdiv : ∀ (i : Fin 4) (b : Bool), (cf i b).val / 2 = i.val := by
    intro i b
    show (2 * i.val + (if b then 1 else 0)) / 2 = i.val
    cases b
    · rw [ite_eq_right (by decide : ¬ ((false : Bool) = true))]
      omega
    · rw [ite_eq_left rfl]
      omega
  have hpartner_cf : ∀ (i : Fin 4) (b : Bool), partnerFin8 (cf i b) = cf i (!b) := by
    intro i b
    apply Fin.ext
    show (partnerFin8 (cf i b)).val = (cf i (!b)).val
    rw [partnerFin8_val, hcfval, hcfval]
    cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false,
      Nat.add_zero] <;> split_ifs <;> omega
  have hslotcf : ∀ (i : Fin 4) (b : Bool), slotSignFin8 (cf i b) = (if b then -1 else 1) := by
    intro i b
    rw [slotSignFin8_def]
    show (if (2 * i.val + (if b then 1 else 0)) % 2 = 0 then (1 : ℝ) else -1) =
      (if b then -1 else 1)
    cases b
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [ite_eq_left (by omega : (2 * i.val) % 2 = 0)]
    · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega : ¬ ((2 * i.val + 1) % 2 = 0))]
  have hprimrel := prim_rel B J hJ hJb a hprim
  have hSumP2pair : ∀ i : Fin 4, (∑ x ∈ pairFinset i, x.val) = 4 * i.val + 1 := by
    intro i
    rw [pairFinset_def, Finset.sum_pair (by
      intro h
      have h' := congrArg Fin.val h
      change 2 * i.val = 2 * i.val + 1 at h'
      omega)]
    show (2 * i.val) + (2 * i.val + 1) = 4 * i.val + 1
    omega
  have hcompl_pair : ∀ {a b c d : Fin 4}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      c ≠ d → (pairFinset a ∪ pairFinset b)ᶜ = pairFinset c ∪ pairFinset d := by
    intro a b c d hab hac had hbc hbd hcd
    have hne1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hne2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
    have hne3 : a.val ≠ d.val := fun h => had (Fin.ext h)
    have hne4 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    have hne5 : b.val ≠ d.val := fun h => hbd (Fin.ext h)
    have hne6 : c.val ≠ d.val := fun h => hcd (Fin.ext h)
    ext x
    simp only [Finset.mem_compl, Finset.mem_union, hmem_pair]
    have hx4 : x.val / 2 < 4 := by have := x.isLt; omega
    omega
  have hsdiffS : ∀ {a b : Fin 4} {u v : Fin 8}, a ≠ b →
      u.val / 2 ≠ a.val → v.val / 2 ≠ a.val →
      (pairFinset a ∪ pairFinset b ∪ {u, v}) \ pairFinset a =
        pairFinset b ∪ {u, v} := by
    intro a b u v hab hu hv
    ext x
    constructor
    · intro hx
      rw [Finset.mem_sdiff] at hx
      rcases Finset.mem_union.mp hx.1 with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact absurd h hx.2
        · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    · intro hx
      rw [Finset.mem_sdiff]
      rcases Finset.mem_union.mp hx with h | h
      · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ h),
          fun hmem => (Finset.disjoint_left.mp (hpairdisj (Ne.symm hab)) h) hmem⟩
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
            fun hmem => hu (hdiv a x hmem)⟩
        · rw [Finset.mem_singleton] at h
          subst h
          exact ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _)),
            fun hmem => hv (hdiv a x hmem)⟩
  have hPb : ∀ {p q r s' : Fin 4}, p ≠ q → p ≠ r → p ≠ s' → q ≠ r → q ≠ s' → r ≠ s' →
      ∀ α β : Bool,
      (B.alternatingFormCoeffs 4) a (pairFinset q ∪ {cf r α, cf s' β}) +
        (B.alternatingFormCoeffs 4) a (pairFinset p ∪ {cf r α, cf s' β}) = 0 := by
    intro p q r s' hpq hpr hps hqr hqs hrs α β
    have hne1 : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    have hne2 : p.val ≠ r.val := fun h => hpr (Fin.ext h)
    have hne3 : p.val ≠ s'.val := fun h => hps (Fin.ext h)
    have hne4 : q.val ≠ r.val := fun h => hqr (Fin.ext h)
    have hne5 : q.val ≠ s'.val := fun h => hqs (Fin.ext h)
    have hne6 : r.val ≠ s'.val := fun h => hrs (Fin.ext h)
    have hcfne : cf r α ≠ cf s' β := by
      intro h
      have h2 := congrArg (fun x : Fin 8 => x.val / 2) h
      rw [hcfdiv, hcfdiv] at h2
      exact hne6 h2
    have hdisj_singles : Disjoint (pairFinset p ∪ pairFinset q) {cf r α, cf s' β} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_union.mp hx1 with h | h
      · have h2 := hdiv p x h
        rcases Finset.mem_insert.mp hx2 with h3 | h3
        · rw [h3, hcfdiv] at h2
          exact hne2 h2.symm
        · rw [Finset.mem_singleton] at h3
          rw [h3, hcfdiv] at h2
          exact hne3 h2.symm
      · have h2 := hdiv q x h
        rcases Finset.mem_insert.mp hx2 with h3 | h3
        · rw [h3, hcfdiv] at h2
          exact hne4 h2.symm
        · rw [Finset.mem_singleton] at h3
          rw [h3, hcfdiv] at h2
          exact hne5 h2.symm
    have hScard : (pairFinset p ∪ pairFinset q ∪ {cf r α, cf s' β}).card = 6 := by
      rw [Finset.card_union_of_disjoint hdisj_singles,
        Finset.card_union_of_disjoint (hpairdisj hpq), card_pairFinset, card_pairFinset,
        Finset.card_pair hcfne]
    have hfilterS : Finset.univ.filter (fun l => pairFinset l ⊆
        pairFinset p ∪ pairFinset q ∪ {cf r α, cf s' β}) = {p, q} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hsub
        have hmem1 : (⟨2 * l.val, by have h := l.isLt; omega⟩ : Fin 8) ∈
            pairFinset p ∪ pairFinset q ∪ {cf r α, cf s' β} :=
          hsub (mem_pairFinset.mpr (Or.inl rfl))
        have hmem2 : (⟨2 * l.val + 1, by have h := l.isLt; omega⟩ : Fin 8) ∈
            pairFinset p ∪ pairFinset q ∪ {cf r α, cf s' β} :=
          hsub (mem_pairFinset.mpr (Or.inr rfl))
        have hl2 : (⟨2 * l.val, by have h := l.isLt; omega⟩ : Fin 8).val / 2 = l.val := by
          show (2 * l.val) / 2 = l.val; omega
        have hl21 : (⟨2 * l.val + 1, by have h := l.isLt; omega⟩ : Fin 8).val / 2 = l.val := by
          show (2 * l.val + 1) / 2 = l.val; omega
        rcases Finset.mem_union.mp hmem1 with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inl (Fin.ext (by have hd := hdiv p _ h; rwa [hl2] at hd))
          · exact Or.inr (Fin.ext (by have hd := hdiv q _ h; rwa [hl2] at hd))
        · rcases Finset.mem_insert.mp h with hcf | hcf
          · have hlr : l.val = r.val := by
              have h2 := congrArg (fun x : Fin 8 => x.val / 2) hcf
              rw [hcfdiv, hl2] at h2
              exact h2
            have hv : 2 * l.val = 2 * r.val + (if α then 1 else 0) :=
              congrArg Fin.val hcf
            have hα0 : (if α then (1 : ℕ) else 0) = 0 := by
              by_cases hα : α = true
              · exfalso
                rw [ite_eq_left hα] at hv
                omega
              · rw [ite_eq_right hα]
            rcases Finset.mem_union.mp hmem2 with h2 | h2
            · rcases Finset.mem_union.mp h2 with h2 | h2
              · have hd := hdiv p _ h2
                rw [hl21] at hd
                exact absurd (hd.symm.trans hlr) hne2
              · have hd := hdiv q _ h2
                rw [hl21] at hd
                exact absurd (hd.symm.trans hlr) hne4
            · rcases Finset.mem_insert.mp h2 with h2cf | h2cf
              · have hv1 : 2 * l.val + 1 = 2 * r.val + (if α then 1 else 0) :=
                  congrArg Fin.val h2cf
                exact absurd hv1 (by omega)
              · rw [Finset.mem_singleton] at h2cf
                have hls : l.val = s'.val := by
                  have h2 := congrArg (fun x : Fin 8 => x.val / 2) h2cf
                  rw [hcfdiv, hl21] at h2
                  exact h2
                exact absurd (hlr.symm.trans hls) hne6
          · rw [Finset.mem_singleton] at hcf
            have hls : l.val = s'.val := by
              have h2 := congrArg (fun x : Fin 8 => x.val / 2) hcf
              rw [hcfdiv, hl2] at h2
              exact h2
            have hv : 2 * l.val = 2 * s'.val + (if β then 1 else 0) :=
              congrArg Fin.val hcf
            have hβ0 : (if β then (1 : ℕ) else 0) = 0 := by
              by_cases hβ : β = true
              · exfalso
                rw [ite_eq_left hβ] at hv
                omega
              · rw [ite_eq_right hβ]
            rcases Finset.mem_union.mp hmem2 with h2 | h2
            · rcases Finset.mem_union.mp h2 with h2 | h2
              · have hd := hdiv p _ h2
                rw [hl21] at hd
                exact absurd (hd.symm.trans hls) hne3
              · have hd := hdiv q _ h2
                rw [hl21] at hd
                exact absurd (hd.symm.trans hls) hne5
            · rcases Finset.mem_insert.mp h2 with h2cf | h2cf
              · have hlr : l.val = r.val := by
                  have h22 := congrArg (fun x : Fin 8 => x.val / 2) h2cf
                  rw [hcfdiv, hl21] at h22
                  exact h22
                exact absurd (hls.symm.trans hlr) (Ne.symm hne6)
              · rw [Finset.mem_singleton] at h2cf
                have hv1 : 2 * l.val + 1 = 2 * s'.val + (if β then 1 else 0) :=
                  congrArg Fin.val h2cf
                exact absurd hv1 (by omega)
      · rintro (rfl | rfl)
        · exact Finset.subset_union_left.trans Finset.subset_union_left
        · exact Finset.subset_union_right.trans Finset.subset_union_left
    have hsum := hprimrel (pairFinset p ∪ pairFinset q ∪ {cf r α, cf s' β}) hScard
    rw [hfilterS] at hsum
    rw [Finset.sum_pair (f := fun l => (B.alternatingFormCoeffs 4) a ((pairFinset p ∪ pairFinset q ∪
      {cf r α, cf s' β}) \ pairFinset l)) hpq] at hsum
    have hsd1 := hsdiffS (a := p) (b := q) (u := cf r α) (v := cf s' β) hpq
      (by rw [hcfdiv]; exact fun h => hne2 h.symm)
      (by rw [hcfdiv]; exact fun h => hne3 h.symm)
    have hsd2 := hsdiffS (a := q) (b := p) (u := cf r α) (v := cf s' β) (Ne.symm hpq)
      (by rw [hcfdiv]; exact fun h => hne4 h.symm)
      (by rw [hcfdiv]; exact fun h => hne5 h.symm)
    rw [show pairFinset q ∪ pairFinset p ∪ {cf r α, cf s' β} =
        pairFinset p ∪ pairFinset q ∪ {cf r α, cf s' β} from by
      rw [Finset.union_comm (pairFinset q) (pairFinset p)]] at hsd2
    rw [hsd1, hsd2] at hsum
    exact hsum
  have hfc_apply : ∀ (t : Finset (Fin 8)) (h : t.card = 4),
      (B.alternatingFormCoeffs 4) a t = a (B ∘ t.orderEmbOfFin h) := by
    intro t h
    exact B.alternatingFormCoeffs_apply _ ⟨t, h⟩
  have hFcCompl : ∀ (s : Finset (Fin 8)) (hs : s.card = 4),
      (B.alternatingFormCoeffs 4) a sᶜ
        = -(((Set.powersetCard.sign ⟨s, hs⟩).val : ℝ)) * (B.alternatingFormCoeffs 4) a s :=
    compl_relation_mixed B a cf hcfval hcfdiv hpartner_cf hslotcf hdiv hpairdisj
      hmem_pair hcompl_pair hPb hSumP2pair
      (fun hpr hps hrs α β => theta2_onepair_flip B J hJb a cf hcfval hpartner_cf hslotcf
        hdiv hmem_pair hΘ2 hpr hps hrs α β)
      (fun γ => theta2_transversal_E2 B J hJb a cf hpartner_cf hslotcf hcfdiv hΘ2 γ)
      (fun hij => theta2_pairpair_eq_zero B J hJb a hΘ2 hij)
  have hsignsq : ∀ s : Set.powersetCard (Fin 8) 4,
      ((Set.powersetCard.sign s).val : ℝ) * ((Set.powersetCard.sign s).val : ℝ) = 1 := by
    intro s
    rcases Int.units_eq_one_or (Set.powersetCard.sign s) with h | h <;> simp [h]
  have hcompl_val : ∀ (s : Set.powersetCard (Fin (4 + 4)) 4)
      (hm : 4 + 4 = Fintype.card (Fin (4 + 4))),
      (Set.powersetCard.compl hm s).val = s.valᶜ := by
    intro s hm
    ext x
    simp [Set.powersetCard.coe_compl]
  have hFrameAA : pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a a (⇑B)
      = -alternatingFormInner V 4 a a := by
    conv_lhs => rw [show (⇑B : Fin 8 → V) = ⇑B ∘ (id : Fin (4 + 4) → Fin (4 + 4)) from
      (Function.comp_id _).symm]
    rw [pairedWedge_apply_eq_sum (⇑B) (id : Fin (4 + 4) → Fin (4 + 4))
      a a, alternatingFormInner_eq_sum B a a, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    have hm : 4 + 4 = Fintype.card (Fin (4 + 4)) := by simp
    have hof : a (B ∘ Set.powersetCard.ofFinEmbEquiv.symm s)
        = (B.alternatingFormCoeffs 4) a s.val := by
      have he : (Set.powersetCard.ofFinEmbEquiv.symm s : Fin 4 → Fin 8)
          = s.val.orderEmbOfFin s.prop := rfl
      rw [he]
      exact (hfc_apply s.val s.prop).symm
    rw [hof]
    simp only [Function.id_comp]
    rw [← hfc_apply s.val s.prop,
      ← hfc_apply ((Set.powersetCard.compl hm s).val) ((Set.powersetCard.compl hm s).prop),
      hcompl_val s hm, hFcCompl s.val s.prop]
    have hsign_eq : ((Set.powersetCard.sign ⟨s.val, s.prop⟩).val : ℝ)
        = ((Set.powersetCard.sign s).val : ℝ) := rfl
    rw [hsign_eq]
    linear_combination (-((B.alternatingFormCoeffs 4) a s.val * (B.alternatingFormCoeffs 4) a s.val)) * hsignsq s
  have hcoe : ⇑B.toBasis = ⇑B := rfl
  rw [ContinuousAlternatingMap.apply_eq_det_mul
      (pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        a a) B.toBasis v,
    ContinuousAlternatingMap.apply_eq_det_mul (wedgePow ω 4) B.toBasis v, hcoe, hFrameAA,
    hFrameWedge]
  ring

end HodgeAtoms
