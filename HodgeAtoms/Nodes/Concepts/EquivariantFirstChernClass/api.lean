module

public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
import all HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild3
public import HodgeAtoms.Nodes.«def».«def».«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.smooth_section_identification.concept_underlying_real_smooth_vector_bundle
public import TauCeti.Topology.VectorBundle.EulerClass
import TauCeti.Topology.VectorBundle.Section
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

public noncomputable section

open Bundle

namespace HodgeAtoms

/-- If a `ℂˣ`-equivariant complex line bundle has a continuous equivariant section nowhere
zero, its equivariant first Chern class vanishes. -/
theorem equivariantFirstChernClass_eq_zero_of_equivariant_section
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L]
    (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hρ_one : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hρ_cont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (s : ∀ y, L y)
    (hs_cont : Continuous fun y => (⟨y, s y⟩ : TotalSpace ℂ L))
    (hs_equiv : ∀ (t : ℂˣ) (y : Y), ρ t y (s y) = s (t • y))
    (hs_ne : ∀ y, s y ≠ 0) :
    equivariantFirstChernClass Y L ρ hρ_one hρ_mul hρ_cont = 0 := by
  letI : MulAction ℂˣ ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) :=
    SubMulAction.mulAction (Units.nonZeroSubMul ℂ (Fin 3 → ℂ))
  letI : MulAction ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) × Y) := Prod.mulAction
  letI : Setoid (↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) × Y) :=
    MulAction.orbitRel ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) × Y)
  let uAt : Fin 3 → ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) → ℂˣ := fun i e =>
    if h : e.val i ≠ 0 then Units.mk0 (e.val i) h else 1
  have huAt_smul : ∀ (i : Fin 3) (t : ℂˣ) (e : ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ))),
      e.val i ≠ 0 → uAt i (t • e) = t * uAt i e := by
    intro i t e he
    have hte : (t : ℂ) * e.val i ≠ 0 := mul_ne_zero (Units.ne_zero t) he
    ext
    simp [uAt, he, hte, Units.smul_def]
  have hne_smul : ∀ (i : Fin 3) (t : ℂˣ) (e : ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ))),
      (t • e).val i ≠ 0 ↔ e.val i ≠ 0 := by
    intro i t e
    change (t : ℂ) * e.val i ≠ 0 ↔ e.val i ≠ 0
    exact ⟨fun h he => h (by simp [he]), fun he => mul_ne_zero (Units.ne_zero t) he⟩
  have hy_smul : ∀ (i : Fin 3) (t : ℂˣ) (e : ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ))) (y : Y),
      e.val i ≠ 0 → (uAt i (t • e))⁻¹ • (t • y) = (uAt i e)⁻¹ • y := by
    intro i t e y he
    rw [huAt_smul i t e he, mul_inv_rev, mul_smul, inv_smul_smul]
  have hnorm_inv : ∀ {p₁ p₂ : ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) × Y},
      p₁ ≈ p₂ → ∀ i, p₁.1.val i ≠ 0 →
        (uAt i p₁.1)⁻¹ • p₁.2 = (uAt i p₂.1)⁻¹ • p₂.2 := by
    intro p₁ p₂ hrel i hi
    rcases p₁ with ⟨e₁, y₁⟩
    rcases p₂ with ⟨e₂, y₂⟩
    obtain ⟨t, ht1, ht2⟩ : ∃ t : ℂˣ, t • e₂ = e₁ ∧ t • y₂ = y₁ := by
      obtain ⟨t, ht⟩ := MulAction.orbitRel_apply.mp hrel
      exact ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩
    subst ht1
    subst ht2
    exact hy_smul i t e₂ y₂ ((hne_smul i t e₂).mp hi)
  set Z := borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont 2 with hZdef
  set Zr := underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z with hZrdef
  have hunfold : equivariantFirstChernClass Y L ρ hρ_one hρ_mul hρ_cont =
      -(Complex.finrank_real_complex ▸
        (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ Zr.Fiber
          (Module.finrank ℝ ℂ)).hom
          (Classical.choose (complexCoeffOrientationThomClass_exists_unique Z).exists) :
        borelCohomology (ModuleCat.of ℂ ℂ) Y 2) := rfl
  let σ : ∀ q : borelApproximation Y 2, Zr.Fiber q := fun q =>
    ((trivializationAt ℂ L (Z.indexAt q).2) ⟨(Z.indexAt q).2, s (Z.indexAt q).2⟩).2
  have hσeq : ∀ q, σ q =
      (trivializationAt ℂ L (Z.indexAt q).2).continuousLinearMapAt ℂ (Z.indexAt q).2
        (s (Z.indexAt q).2) := by
    intro q
    have hmem : (Z.indexAt q).2 ∈ (trivializationAt ℂ L (Z.indexAt q).2).baseSet :=
      mem_baseSet_trivializationAt ℂ L _
    rw [(trivializationAt ℂ L (Z.indexAt q).2).continuousLinearMapAt_apply ℂ,
      (trivializationAt ℂ L (Z.indexAt q).2).coe_linearMapAt]
    dsimp only
    rw [if_pos hmem]
  have hσne : ∀ q, σ q ≠ 0 := by
    intro q h0
    apply hs_ne (Z.indexAt q).2
    have h : (trivializationAt ℂ L (Z.indexAt q).2).symmL ℂ (Z.indexAt q).2
        ((trivializationAt ℂ L (Z.indexAt q).2).continuousLinearMapAt ℂ (Z.indexAt q).2
          (s (Z.indexAt q).2)) = s (Z.indexAt q).2 :=
      (trivializationAt ℂ L (Z.indexAt q).2).symmL_continuousLinearMapAt
        (mem_baseSet_trivializationAt ℂ L _) (s (Z.indexAt q).2)
    rw [← h, ← hσeq q, h0]
    exact map_zero _
  have hindex : ∀ q, Z.indexAt q =
      (Classical.epsilon (fun i => (Quotient.out q).1.val i ≠ 0),
        (uAt (Classical.epsilon (fun i => (Quotient.out q).1.val i ≠ 0))
          (Quotient.out q).1)⁻¹ • (Quotient.out q).2) := fun q => rfl
  have hout : ∀ q : borelApproximation Y 2, Quotient.mk' (Quotient.out q) = q :=
    fun q => Quotient.out_eq q
  have hbase : ∀ (a : Fin 3 × Y) (p : ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) × Y),
      Quotient.mk' p ∈ Z.baseSet a →
        p.1.val a.1 ≠ 0 ∧ (uAt a.1 p.1)⁻¹ • p.2 ∈
          (trivializationAt ℂ L a.2).baseSet := by
    intro a p h
    exact h
  have hcoord : ∀ (a b : Fin 3 × Y) (p : ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) × Y)
      (v : ℂ) (ha : p.1.val a.1 ≠ 0) (hb : p.1.val b.1 ≠ 0),
      Z.coordChange a b (Quotient.mk' p) v =
        (trivializationAt ℂ L b.2).continuousLinearMapAt ℂ
            (((uAt a.1 p.1) * (uAt b.1 p.1)⁻¹) • ((uAt a.1 p.1)⁻¹ • p.2))
          (ρ ((uAt a.1 p.1) * (uAt b.1 p.1)⁻¹) ((uAt a.1 p.1)⁻¹ • p.2)
            ((trivializationAt ℂ L a.2).symmL ℂ ((uAt a.1 p.1)⁻¹ • p.2) v)) := by
    intro a b p v ha hb
    have hua : uAt a.1 p.1 = Units.mk0 _ ha := dite_eq_left ha
    have hub : uAt b.1 p.1 = Units.mk0 _ hb := dite_eq_left hb
    rw [hua, hub]
    change ((if p.1.val a.1 ≠ 0 ∧ p.1.val b.1 ≠ 0 then
        ((trivializationAt ℂ L b.2).continuousLinearMapAt ℂ
            ((((if h : p.1.val a.1 ≠ 0 then Units.mk0 _ h else 1) *
                (if h : p.1.val b.1 ≠ 0 then Units.mk0 _ h else 1)⁻¹) •
              ((if h : p.1.val a.1 ≠ 0 then Units.mk0 _ h else 1)⁻¹ • p.2))) ∘L
          ρ (((if h : p.1.val a.1 ≠ 0 then Units.mk0 _ h else 1) *
                (if h : p.1.val b.1 ≠ 0 then Units.mk0 _ h else 1)⁻¹))
            (((if h : p.1.val a.1 ≠ 0 then Units.mk0 _ h else 1)⁻¹ • p.2)) ∘L
          (trivializationAt ℂ L a.2).symmL ℂ
            (((if h : p.1.val a.1 ≠ 0 then Units.mk0 _ h else 1)⁻¹ • p.2)))
      else 0)) v = _
    rw [dite_eq_left ha, dite_eq_left hb,
      if_pos (⟨ha, hb⟩ : p.1.val a.1 ≠ 0 ∧ p.1.val b.1 ≠ 0)]
    rfl
  have hchart : ∀ (a : Fin 3 × Y) (q : borelApproximation Y 2), q ∈ Z.baseSet a →
      Z.coordChange (Z.indexAt q) a q (σ q) =
        ((trivializationAt ℂ L a.2)
          ⟨(uAt a.1 (Quotient.out q).1)⁻¹ • (Quotient.out q).2,
            s ((uAt a.1 (Quotient.out q).1)⁻¹ • (Quotient.out q).2)⟩).2 := by
    intro a q hq
    have hq' : Quotient.mk' (Quotient.out q) ∈ Z.baseSet a := by
      rwa [hout]
    obtain ⟨hpa, hnorma⟩ := hbase a (Quotient.out q) hq'
    have hex : ∃ i, (Quotient.out q).1.val i ≠ 0 := by
      by_contra h
      push Not at h
      exact (Quotient.out q).1.property (funext h)
    have hi0 : (Quotient.out q).1.val
        (Classical.epsilon (fun i => (Quotient.out q).1.val i ≠ 0)) ≠ 0 :=
      Classical.epsilon_spec hex
    have hpt : (uAt (Z.indexAt q).1 (Quotient.out q).1)⁻¹ • (Quotient.out q).2 =
        (Z.indexAt q).2 := by
      rw [hindex q]
    have hcc : Z.coordChange (Z.indexAt q) a q (σ q) =
        (trivializationAt ℂ L a.2).continuousLinearMapAt ℂ
            ((((uAt (Z.indexAt q).1 (Quotient.out q).1) *
                (uAt a.1 (Quotient.out q).1)⁻¹) •
              ((uAt (Z.indexAt q).1 (Quotient.out q).1)⁻¹ • (Quotient.out q).2)))
          (ρ ((uAt (Z.indexAt q).1 (Quotient.out q).1) *
              (uAt a.1 (Quotient.out q).1)⁻¹)
            ((uAt (Z.indexAt q).1 (Quotient.out q).1)⁻¹ • (Quotient.out q).2)
            ((trivializationAt ℂ L (Z.indexAt q).2).symmL ℂ
              ((uAt (Z.indexAt q).1 (Quotient.out q).1)⁻¹ • (Quotient.out q).2) (σ q))) := by
      have hidx1 : (Quotient.out q).1.val (Z.indexAt q).1 ≠ 0 := by
        rw [hindex q]
        exact hi0
      have h := hcoord (Z.indexAt q) a (Quotient.out q) (σ q) hidx1 hpa
      rwa [hout] at h
    rw [hcc, hpt, hσeq q,
      (trivializationAt ℂ L (Z.indexAt q).2).symmL_continuousLinearMapAt
        (mem_baseSet_trivializationAt ℂ L _) (s (Z.indexAt q).2), hs_equiv]
    have hratio : ((uAt (Z.indexAt q).1 (Quotient.out q).1) *
        (uAt a.1 (Quotient.out q).1)⁻¹) • (Z.indexAt q).2 =
        (uAt a.1 (Quotient.out q).1)⁻¹ • (Quotient.out q).2 := by
      rw [hindex q, ← mul_smul]
      congr 1
      rw [mul_comm (uAt _ (Quotient.out q).1) ((uAt a.1 (Quotient.out q).1)⁻¹),
        mul_assoc, mul_inv_cancel, mul_one]
    rw [hratio,
      (trivializationAt ℂ L a.2).continuousLinearMapAt_apply ℂ,
      (trivializationAt ℂ L a.2).coe_linearMapAt]
    dsimp only
    rw [if_pos hnorma]
  have hnorm_cont : ∀ a : Fin 3 × Y, ContinuousOn
      (fun q => (uAt a.1 (Quotient.out q).1)⁻¹ • (Quotient.out q).2) (Z.baseSet a) := by
    intro a
    have hcoord_cont : ∀ i : Fin 3,
        Continuous (fun p : ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) × Y => p.1.val i) :=
      fun i => (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    have huAt_contOn : ContinuousOn (fun p : ↥(Units.nonZeroSubMul ℂ (Fin 3 → ℂ)) × Y =>
        uAt a.1 p.1) {p | p.1.val a.1 ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      rw [Units.continuous_iff]
      constructor
      · refine ((hcoord_cont a.1).comp continuous_subtype_val).congr fun x => ?_
        have hx : x.1.1.val a.1 ≠ 0 := x.2
        simp [uAt, hx]
      · refine (((hcoord_cont a.1).comp continuous_subtype_val).inv₀
          fun x => x.2).congr fun x => ?_
        have hx : x.1.1.val a.1 ≠ 0 := x.2
        simp [uAt, hx]
    have hUsub : Quotient.mk' ⁻¹' Z.baseSet a ⊆ {p | p.1.val a.1 ≠ 0} := by
      intro p hp
      exact (hbase a p hp).1
    apply (isQuotientMap_quotient_mk'.continuousOn_isOpen_iff (Z.isOpen_baseSet a)).mpr
    refine ContinuousOn.congr ((huAt_contOn.inv.smul continuousOn_snd).mono hUsub) ?_
    intro p hp
    have hrel2 : p ≈ Quotient.out (Quotient.mk' p) := by
      obtain ⟨t, ht⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk' p))
      refine ⟨t⁻¹, ?_⟩
      dsimp only
      rw [← ht]
      dsimp only
      exact inv_smul_smul t p
    exact (hnorm_inv hrel2 a.1 (hbase a p hp).1).symm
  have hc_cont : ∀ a : Fin 3 × Y, ContinuousOn
      (fun q => ((trivializationAt ℂ L a.2)
        ⟨(uAt a.1 (Quotient.out q).1)⁻¹ • (Quotient.out q).2,
          s ((uAt a.1 (Quotient.out q).1)⁻¹ • (Quotient.out q).2)⟩).2) (Z.baseSet a) := by
    intro a
    have hcoord_s : ContinuousOn
        (fun y => ((trivializationAt ℂ L a.2) ⟨y, s y⟩).2)
        (trivializationAt ℂ L a.2).baseSet := by
      exact continuous_snd.comp_continuousOn
        ((trivializationAt ℂ L a.2).continuousOn_toFun.comp
          hs_cont.continuousOn (fun y hy => by
            rw [(trivializationAt ℂ L a.2).mem_source]
            exact hy))
    refine hcoord_s.comp (hnorm_cont a) ?_
    intro q hq
    have hq' : Quotient.mk' (Quotient.out q) ∈ Z.baseSet a := by
      rwa [hout]
    exact (hbase a (Quotient.out q) hq').2
  have hσcont : Continuous fun q => TotalSpace.mk' ℂ q (σ q) := by
    apply continuous_of_continuousOn_iUnion_of_isOpen (s := fun a => Z.baseSet a)
    · intro a
      have hsub : Z.baseSet a ⊆ (Zr.localTriv a).baseSet := le_refl _
      apply (Bundle.Trivialization.continuousOn_section_iff (Zr.localTriv a) hsub).mpr
      refine ContinuousOn.congr (hc_cont a) ?_
      intro q hq
      have h2 : ((Zr.localTriv a) ⟨q, σ q⟩).2 =
          Z.coordChange (Z.indexAt q) a q (σ q) := rfl
      dsimp only
      rw [h2, hchart a q hq]
    · intro a
      exact Z.isOpen_baseSet a
    · rw [Set.eq_univ_iff_forall]
      intro q
      exact Set.mem_iUnion.mpr ⟨Z.indexAt q, Z.mem_baseSet_at q⟩
  have heuler0 : TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ Zr.Fiber
        (Module.finrank ℝ ℂ) = 0 :=
    TauCeti.eulerClass_eq_zero_of_forall_ne_zero ℂ Zr.Fiber hσcont hσne _
  have hcast0 : ∀ {α : ℕ → Type} [∀ n, Zero (α n)] {n m : ℕ} (h : n = m) (x : α n),
      x = 0 → (h ▸ x : α m) = 0 := by
    intro α _inst n m h x hx
    subst h
    exact hx
  have h0 : (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ Zr.Fiber
        (Module.finrank ℝ ℂ)).hom
        (Classical.choose (complexCoeffOrientationThomClass_exists_unique Z).exists) = 0 := by
    rw [heuler0]
    simp
  rw [hunfold, neg_eq_zero]
  apply hcast0 (α := fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y n))
    Complex.finrank_real_complex
  rw [h0]
  apply hcast0 (α := fun n => ↥((TopCat.of (borelApproximation Y n)).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ))) _ _ rfl

/-- Unfolding equation for `equivariantFirstChernClass`: it is minus the cast along
`Module.finrank ℝ ℂ = 2` of the Euler class of the chosen complex-orientation Thom class of the
Borel associated line bundle. -/
theorem equivariantFirstChernClass_eq_neg_eulerClass_choose
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hρ_one : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hρ_cont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))) :
    equivariantFirstChernClass Y L ρ hρ_one hρ_mul hρ_cont =
      -(Complex.finrank_real_complex ▸
        (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
          (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
            (borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont 2)).Fiber
          (Module.finrank ℝ ℂ)).hom
          (Classical.choose (complexCoeffOrientationThomClass_exists_unique
            (borelAssociatedLineBundle Y L ρ hρ_one hρ_mul hρ_cont 2)).exists) :
        borelCohomology (ModuleCat.of ℂ ℂ) Y 2) := by
  rfl

end HodgeAtoms
