module

public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.split_curve.line
import TauCeti.AlgebraicGeometry.Curves.Node.Normalization
import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # The projective lines of a genus-zero prestable curve over an algebraically closed field -/

public section
open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry
universe u
namespace HodgeAtoms.Stack

/-- A point of a scheme over an algebraically closed field `K` that a finite map sends to a closed point is a
`K`-point. -/
theorem exists_section_of_isFinite_of_isClosed {K : Type u} [Field K] [IsAlgClosed K] {Y X : Scheme.{u}}
    (q : Y ⟶ Spec (.of K)) [LocallyOfFiniteType q] (f : Y ⟶ X) [IsFinite f] (y : Y) (h : IsClosed ({f y} : Set X)) :
    ∃ p : Spec (.of K) ⟶ Y, p ≫ q = 𝟙 _ ∧ y ∈ Set.range p := by
  have hc : IsClosed (f ⁻¹' {f y}) := h.preimage f.continuous
  have hd := f.isDiscrete_preimage_singleton (f y)
  have hy : IsClosed ({y} : Set Y) := by
    have := hd.to_subtype
    have h1 := hc.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete {⟨y, rfl⟩})
    simpa only [Set.image_singleton] using h1
  exact ⟨pointOfClosedPoint q y hy, pointOfClosedPoint_comp q y hy,
    IsLocalRing.closedPoint K, pointOfClosedPoint_apply q y hy _⟩

/-- **The projective lines of a genus-zero curve.** A genus-zero prestable curve `X` over an algebraically
closed field `K` has finitely many maps from the projective line that together form its normalization: each is
finite, together they are surjective, over the smooth locus of `X` they are jointly injective and open
immersions, and every point over a node is a `K`-point. -/
theorem exists_projectiveLines_of_genusZero {K : Type u} [Field K] [IsAlgClosed K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))] (hX : GenusZero (X ↘ Spec (.of K))) :
    ∃ (m : ℕ) (ν : Fin m → (projectiveLine K ⟶ X)),
      (∀ i, ν i ≫ (X ↘ Spec (.of K)) = projectiveLine K ↘ Spec (.of K)) ∧
      (∀ i, IsFinite (ν i)) ∧
      (∀ x : X, ∃ i y, ν i y = x) ∧
      (∀ i i' y y', ν i y = ν i' y' → ν i y ∈ (X ↘ Spec (.of K)).smoothLocus → i = i' ∧ y = y') ∧
      (∀ i, IsOpenImmersion ((ν i) ∣_ (X ↘ Spec (.of K)).smoothLocus)) ∧
      ∀ i y, ν i y ∉ (X ↘ Spec (.of K)).smoothLocus →
        ∃ p : Spec (.of K) ⟶ projectiveLine K,
          p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ ∧ y ∈ Set.range p := by
  classical
  have hfin : (irreducibleComponents (X.singularLocus K).blowup).Finite := by
    have : IsFinite (X.singularLocus K).blowupToBase :=
      X.isFinite_blowupToBase_singularLocus PrestableFamily.atWorstNodalOfRelativeDimensionOne
    have : CompactSpace (X.singularLocus K).blowup :=
      (quasiCompact_iff_compactSpace
        ((X.singularLocus K).blowupToBase ≫ X ↘ Spec (.of K))).mp inferInstance
    have : IsNoetherian (X.singularLocus K).blowup := {}
    exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let : Fintype (irreducibleComponents (X.singularLocus K).blowup) := hfin.fintype
  let m : ℕ := Fintype.card (irreducibleComponents (X.singularLocus K).blowup)
  let w : Fin m ≃ irreducibleComponents (X.singularLocus K).blowup := (Fintype.equivFin _).symm
  have hiso := fun i => exists_iso_projectiveLine_blowupComponent X hX (w i)
  choose iso hiso_over using hiso
  let π := (X.singularLocus K).blowupToBase
  have : IsFinite π :=
    X.isFinite_blowupToBase_singularLocus PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have : Surjective π :=
    X.surjective_blowupToBase_singularLocus PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have : IsRegular (X.singularLocus K).blowup :=
    X.isRegular_blowup_singularLocus_of_prestableFamily
  let ν : Fin m → (projectiveLine K ⟶ X) :=
    fun i => (iso i).inv ≫ (X.blowupComponent (w i)).ι ≫ π
  refine ⟨m, ν, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (0) Over `Spec K`
    intro i
    have := hiso_over i
    calc ν i ≫ (X ↘ Spec (.of K))
        = (iso i).inv ≫ ((X.blowupComponent (w i)).toScheme ↘ Spec (.of K)) := by
          simp only [ν, π, Category.assoc, Scheme.blowupComponent_over]
      _ = projectiveLine K ↘ Spec (.of K) := by
          rw [← (hiso_over i).comp_over, Iso.inv_hom_id_assoc]
  · -- (1) Each `ν i` is finite
    intro i
    have : IsClosedImmersion (X.blowupComponent (w i)).ι :=
      .of_isPreimmersion _ (by
        rw [Scheme.Opens.range_ι, Scheme.coe_blowupComponent]
        exact isClosed_of_mem_irreducibleComponents _ (w i).property)
    dsimp only [ν]
    infer_instance
  · -- (2) Jointly surjective
    intro x
    obtain ⟨b, rfl⟩ := π.surjective x
    let i := w.symm (TauCeti.irreducibleComponentOf b)
    have hwi : (w i).val = (TauCeti.irreducibleComponentOf b).val := by
      simp only [i, Equiv.apply_symm_apply]
    have hb : b ∈ X.blowupComponent (w i) := by
      change b ∈ (X.blowupComponent (w i) : Set _)
      rw [Scheme.coe_blowupComponent, hwi]
      exact TauCeti.mem_irreducibleComponentOf b
    refine ⟨i, (iso i).hom ⟨b, hb⟩, ?_⟩
    simp only [ν, Scheme.Hom.comp_apply]
    have hinv : (iso i).inv ((iso i).hom ⟨b, hb⟩) = ⟨b, hb⟩ := by
      change ((iso i).hom ≫ (iso i).inv) ⟨b, hb⟩ = ⟨b, hb⟩
      rw [Iso.hom_inv_id]; rfl
    rw [hinv]
    rfl
  · -- (3) Jointly injective on `(X ↘ Spec (.of K)).smoothLocus`
    intro i i' y y' heq hsm
    have hsm' : ν i y ∈ (X ↘ Spec (.of K)).smoothLocus := hsm
    have hb : (X.blowupComponent (w i)).ι ((iso i).inv y) =
        (X.blowupComponent (w i')).ι ((iso i').inv y') := by
      apply X.eq_of_blowupToBase_singularLocus_eq_of_mem_smoothLocus
      · simpa only [ν, π, Scheme.Hom.comp_apply] using heq
      · simpa only [ν, π, Scheme.Hom.comp_apply] using hsm'
    have hwi : w i = w i' := by
      have hm1 : (X.blowupComponent (w i)).ι ((iso i).inv y) ∈ (w i : Set _) := by
        rw [← Scheme.coe_blowupComponent]; exact ((iso i).inv y).property
      have hm2 : (X.blowupComponent (w i)).ι ((iso i).inv y) ∈ (w i' : Set _) := by
        rw [hb, ← Scheme.coe_blowupComponent]; exact ((iso i').inv y').property
      exact (irreducibleComponentOf_eq_iff.mpr hm1).symm.trans
        (irreducibleComponentOf_eq_iff.mpr hm2)
    have hii' : i = i' := w.injective hwi
    subst hii'
    refine ⟨rfl, ?_⟩
    have hy' : (iso i).inv y = (iso i).inv y' := (X.blowupComponent (w i)).ι.isOpenEmbedding.injective hb
    have h1 : (iso i).hom ((iso i).inv y) = y := by
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
    have h2 : (iso i).hom ((iso i).inv y') = y' := by
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
    rw [← h1, ← h2, hy']
  · -- (4) Each `ν i ∣_ (X ↘ Spec (.of K)).smoothLocus` is an open immersion
    intro i
    have h1 : IsOpenImmersion (((iso i).inv ≫ (X.blowupComponent (w i)).ι) ∣_
        (π ⁻¹ᵁ (X ↘ Spec (.of K)).smoothLocus)) := inferInstance
    have : IsIso (π ∣_ (X ↘ Spec (.of K)).smoothLocus) :=
      X.isIso_blowupToBase_singularLocus_restrict_smoothLocus
    have h2 : IsOpenImmersion (π ∣_ (X ↘ Spec (.of K)).smoothLocus) :=
      inferInstance
    have hν : ν i = ((iso i).inv ≫ (X.blowupComponent (w i)).ι) ≫ π := by
      simp only [ν, Category.assoc]
    rw [hν, morphismRestrict_comp]
    exact MorphismProperty.comp_mem @IsOpenImmersion _ _ h1 h2
  · -- (5) Every point over a node is a `K`-point
    intro i y hns
    have : IsClosedImmersion (X.blowupComponent (w i)).ι :=
      .of_isPreimmersion _ (by
        rw [Scheme.Opens.range_ι, Scheme.coe_blowupComponent]
        exact isClosed_of_mem_irreducibleComponents _ (w i).property)
    have : IsFinite (ν i) := by
      dsimp only [ν]
      infer_instance
    exact exists_section_of_isFinite_of_isClosed (projectiveLine K ↘ Spec (.of K)) (ν i) y
      (by
        have hn := (inferInstance : PrestableFamily (X ↘ Spec (.of K))).atWorstNodalOfRelativeDimensionOne
        have := hn.syntomic
        exact Scheme.isClosed_singleton_of_mem_compl_smoothLocus (K := K) X hn hns)

end HodgeAtoms.Stack
