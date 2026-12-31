module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.total_right_derived_unit_single_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_computation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_k_injective_replacement

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- For a morphism `φ` of ringed topoi and a module `N` whose derived direct image
`Rφ N[0]` is concentrated in degree zero, the degree-zero comparison
`φ_* N[0] ≅ Rφ (N[0])` is an isomorphism. -/
noncomputable def singleDegreeZeroIsoOfVanishing (φ : RingedToposMorphism R S)
    [hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (N : SheafOfModules.{w} (ringCatSheaf S))
    (hv : ∀ q : ℤ, q ≠ 0 → Limits.IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
        (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj N)))) :
    (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0).obj
        ((Sheaf.moduleDirectImage φ).obj N) ≅
      (unboundedTotalDirectImage φ).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj N) := by
  let ModS := SheafOfModules.{w} (ringCatSheaf S)
  let ModR := SheafOfModules.{w} (ringCatSheaf R)
  let Gc := Functor.mapHomologicalComplex (Sheaf.moduleDirectImage φ) (ComplexShape.up ℤ)
  let QR := DerivedCategory.Q (C := ModR)
  let QS := DerivedCategory.Q (C := ModS)
  let WS := HomologicalComplex.quasiIso ModS (ComplexShape.up ℤ)
  let hReplace : ∀ X : CochainComplex ModS ℤ,
      ∃ (I : CochainComplex ModS ℤ) (i : X ⟶ I), QuasiIso i ∧ I.IsKInjective :=
    fun X => unbounded_k_injective_replacement _ _ _ X
  have _ : (Gc ⋙ QR).HasRightDerivedFunctor WS :=
    (hasRightDerived_of_kInjectiveReplacement φ hReplace).choose_spec
  let β : Gc ⋙ QR ⟶ QS ⋙ unboundedTotalDirectImage φ :=
    (Gc ⋙ QR).totalRightDerivedUnit QS WS
  have hβiso : IsIso (β.app ((HomologicalComplex.single ModS (ComplexShape.up ℤ) 0).obj N)) :=
    CategoryTheory.Sheaf.isIso_totalRightDerivedUnit_single_zero φ N hv
  exact (QR.mapIso ((HomologicalComplex.singleMapHomologicalComplex
    (Sheaf.moduleDirectImage φ) (ComplexShape.up ℤ) 0).app N)).symm ≪≫
    asIso (β.app ((HomologicalComplex.single ModS (ComplexShape.up ℤ) 0).obj N))

end HodgeAtoms.Stack
