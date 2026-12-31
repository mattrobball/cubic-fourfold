module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.FinTrdeg
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import HodgeAtoms.Nodes.Concepts.FiniteFunctionFieldExtensionAlongMorphism
public import Other.AlgebraicGeometry.ComplexPoint.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- A dominant morphism over `ℂ` between integral schemes smooth of the same relative dimension
`k` over `ℂ` induces a finite extension of function fields. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.equal_dimension_function_field_finite"]
theorem functionField_finite_of_isDominant
    (k : ℕ)
    (A B : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral A.left] [IsIntegral B.left]
    [SmoothOfRelativeDimension k A.hom] [SmoothOfRelativeDimension k B.hom]
    (g : A ⟶ B) [IsDominant g.left] :
    ∃ e : ℕ, finiteFunctionFieldExtensionAlongMorphism ℂ g.left = some e := by
  classical
  letI : Algebra B.left.functionField A.left.functionField :=
    (g.left.functionFieldAlgHom ℂ).toRingHom.toAlgebra
  letI : A.left.Over (Spec (.of ℂ)) := ⟨A.hom⟩
  letI : B.left.Over (Spec (.of ℂ)) := ⟨B.hom⟩
  haveI : LocallyOfFiniteType A.hom := by
    have hsmooth : Smooth A.hom := SmoothOfRelativeDimension.smooth k _
    have hpres : LocallyOfFinitePresentation A.hom :=
      instLocallyOfFinitePresentationOfSmooth _
    exact (LocallyOfFinitePresentation.iff_locallyOfFiniteType).mp hpres
  haveI : LocallyOfFiniteType B.hom := by
    have hsmooth : Smooth B.hom := SmoothOfRelativeDimension.smooth k _
    have hpres : LocallyOfFinitePresentation B.hom :=
      instLocallyOfFinitePresentationOfSmooth _
    exact (LocallyOfFinitePresentation.iff_locallyOfFiniteType).mp hpres
  haveI : LocallyOfFiniteType (A.left ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType A.hom)
  haveI : LocallyOfFiniteType (B.left ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType B.hom)
  have hdimA : topologicalKrullDim A.left = k := by
    have : Nonempty ↥A.left := inferInstance
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension A.hom
  have hdimB : topologicalKrullDim B.left = k := by
    have : Nonempty ↥B.left := inferInstance
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension B.hom
  haveI hTower : IsScalarTower ℂ B.left.functionField A.left.functionField :=
    IsScalarTower.of_algebraMap_eq fun c =>
      ((g.left.functionFieldAlgHom ℂ).commutes c).symm
  have htrA : topologicalKrullDim A.left = (Algebra.trdeg ℂ A.left.functionField).toNat :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField ℂ
  have htrB : topologicalKrullDim B.left = (Algebra.trdeg ℂ B.left.functionField).toNat :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField ℂ
  have hfinA : Algebra.trdeg ℂ A.left.functionField < Cardinal.aleph0 :=
    trdeg_lt_aleph0 ℂ A.left.functionField
  have hfinB : Algebra.trdeg ℂ B.left.functionField < Cardinal.aleph0 :=
    trdeg_lt_aleph0 ℂ B.left.functionField
  have htrdeg_eq : Algebra.trdeg ℂ A.left.functionField = Algebra.trdeg ℂ B.left.functionField := by
    have hnat : (Algebra.trdeg ℂ A.left.functionField).toNat =
        (Algebra.trdeg ℂ B.left.functionField).toNat := by
      have h3 : (((Algebra.trdeg ℂ A.left.functionField).toNat : ℕ) : WithBot ℕ∞) =
          (((Algebra.trdeg ℂ B.left.functionField).toNat : ℕ) : WithBot ℕ∞) := by
        rw [← htrA, ← htrB, hdimA, hdimB]
      exact_mod_cast h3
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hfinA, ← Cardinal.cast_toNat_of_lt_aleph0 hfinB, hnat]
  have halg : Algebra.IsAlgebraic B.left.functionField A.left.functionField := by
    have hadd : Algebra.trdeg ℂ B.left.functionField +
        Algebra.trdeg B.left.functionField A.left.functionField =
        Algebra.trdeg ℂ A.left.functionField :=
      trdeg_add_eq ℂ B.left.functionField
    rw [htrdeg_eq] at hadd
    have hzero : Algebra.trdeg B.left.functionField A.left.functionField = 0 := by
      have hadd' : Algebra.trdeg B.left.functionField A.left.functionField +
          Algebra.trdeg ℂ B.left.functionField = 0 + Algebra.trdeg ℂ B.left.functionField := by
        rw [add_comm, hadd, zero_add]
      exact (Cardinal.add_right_inj_of_lt_aleph0 hfinB).mp hadd'
    exact trdeg_eq_zero_iff.mp hzero
  have hfin : Module.Finite B.left.functionField A.left.functionField := by
    obtain ⟨U, hU, hUne, hAlgS, htowerS, hfracS, heq⟩ :=
      TauCeti.AlgebraicGeometry.exists_affineOpen_isFractionRing (k := ℂ) (X := A.left)
    letI : Algebra ℂ Γ(A.left, U) := hAlgS
    haveI : IsScalarTower ℂ Γ(A.left, U) A.left.functionField := htowerS
    haveI : IsFractionRing Γ(A.left, U) A.left.functionField := hfracS
    have hFT : Algebra.FiniteType ℂ Γ(A.left, U) := by
      have hImm : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
      have hc : LocallyOfFiniteType (hU.fromSpec ≫ (A.left ↘ Spec (.of ℂ))) := inferInstance
      rw [heq] at hc
      exact RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hc)
    obtain ⟨T₀, hT₀⟩ := hFT.out
    obtain ⟨T, hT⟩ : ∃ T : Finset A.left.functionField,
        IntermediateField.adjoin B.left.functionField (T : Set A.left.functionField) = ⊤ := by
      refine ⟨T₀.image (algebraMap Γ(A.left, U) A.left.functionField), ?_⟩
      rw [eq_top_iff]
      intro x _
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(A.left, U)) x
      have hmem : ∀ s : Γ(A.left, U), algebraMap Γ(A.left, U) A.left.functionField s ∈
          IntermediateField.adjoin B.left.functionField
            ((T₀.image (algebraMap Γ(A.left, U) A.left.functionField) : Finset A.left.functionField) :
              Set A.left.functionField) := by
        intro s
        have hs : s ∈ Algebra.adjoin ℂ (T₀ : Set Γ(A.left, U)) := by rw [hT₀]; trivial
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hs
        · intro y hy
          exact IntermediateField.subset_adjoin B.left.functionField _
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
        · intro c
          rw [← IsScalarTower.algebraMap_apply ℂ Γ(A.left, U) A.left.functionField,
            IsScalarTower.algebraMap_apply ℂ B.left.functionField A.left.functionField]
          exact IntermediateField.algebraMap_mem _ _
        · intro y z _ _ hy hz
          rw [map_add]
          exact add_mem hy hz
        · intro y z _ _ hy hz
          rw [map_mul]
          exact mul_mem hy hz
      exact div_mem (hmem a) (hmem b)
    haveI : Algebra.IsIntegral B.left.functionField A.left.functionField :=
      halg.isIntegral
    have hfdim : FiniteDimensional B.left.functionField
        (IntermediateField.adjoin B.left.functionField (T : Set A.left.functionField)) :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
    exact Module.Finite.equiv
      ((IntermediateField.equivOfEq hT).trans IntermediateField.topEquiv).toLinearEquiv
  refine ⟨Module.finrank B.left.functionField A.left.functionField, ?_⟩
  unfold finiteFunctionFieldExtensionAlongMorphism
  rw [if_pos hfin]

end HodgeAtoms
