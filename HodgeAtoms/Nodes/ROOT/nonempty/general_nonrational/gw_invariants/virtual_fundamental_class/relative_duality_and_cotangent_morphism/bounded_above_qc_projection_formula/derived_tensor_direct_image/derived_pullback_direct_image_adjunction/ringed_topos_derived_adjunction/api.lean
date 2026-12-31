module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_derived_adjunction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_derived_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_absolute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.absolute_right_derived_of_k_injective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
variable (φ : RingedToposMorphism R S)
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
attribute [local instance] _root_.Child1

local notation "cochain" => ComplexShape.up ℤ
local notation "Lφ" => ringedToposTotalLeftPullback R S φ
local notation "Rφ" => unboundedTotalDirectImage φ
local notation "Fc" => Functor.mapHomologicalComplex (modulePullback R S φ) cochain
local notation "Gc" => Functor.mapHomologicalComplex (moduleDirectImage φ) cochain

/-- The unit and counit of `ringedToposDerivedAdjunction` satisfy the two squares relating them
to the unit and counit of the ordinary adjunction on cochain complexes. -/
@[blueprint "ringed_topos_derived_adjunction_squares"]
theorem ringedToposDerivedAdjunction_squares
    (ordinary : modulePullback R S φ ⊣ moduleDirectImage φ) :
    let ModR := SheafOfModules.{w} (ringCatSheaf R)
    let ModS := SheafOfModules.{w} (ringCatSheaf S)
    let QR := DerivedCategory.Q (C := ModR)
    let QS := DerivedCategory.Q (C := ModS)
    let WS := HomologicalComplex.quasiIso ModS cochain
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    let α := ringedToposPullbackCochainComparison R S φ
    let hReplace : ∀ X : CochainComplex ModS ℤ,
        ∃ (I : CochainComplex ModS ℤ) (i : X ⟶ I), QuasiIso i ∧ I.IsKInjective :=
      fun X => unbounded_k_injective_replacement D K (ringCatSheaf S) X
    letI : (Gc ⋙ QR).HasRightDerivedFunctor WS :=
      (hasRightDerived_of_kInjectiveReplacement φ hReplace).choose_spec
    let β : Gc ⋙ QR ⟶ QS ⋙ Rφ := (Gc ⋙ QR).totalRightDerivedUnit QS WS
    (∀ X : CochainComplex ModR ℤ,
      (ringedToposDerivedAdjunction R S φ ordinary).unit.app (QR.obj X) ≫ (Rφ).map (α.app X) =
        QR.map (((Adjunction.mapHomologicalComplex ordinary) cochain).unit.app X) ≫
          β.app ((Fc).obj X)) ∧
    (∀ Y : CochainComplex ModS ℤ,
      (Lφ).map (β.app Y) ≫ (ringedToposDerivedAdjunction R S φ ordinary).counit.app (QS.obj Y) =
        α.app ((Gc).obj Y) ≫ QS.map (((Adjunction.mapHomologicalComplex ordinary) cochain).counit.app Y))
            := by
  letI : (modulePullback R S φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  intro ModR ModS QR QS WS α hReplace β
  let WR := HomologicalComplex.quasiIso ModR cochain
  let ordinaryChain := (Adjunction.mapHomologicalComplex ordinary) cochain
  haveI : (Lφ).IsLeftDerivedFunctor α WR := by
    have h := ringedToposPullbackAbsolute R S φ (𝟭 (DerivedCategory ModS))
    have hEq : (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight α (𝟭 (DerivedCategory ModS)) = α := by
      ext X
      simp
    exact hEq ▸ h
  haveI : (Rφ).IsRightDerivedFunctor β WS := by
    dsimp [β, unboundedTotalDirectImage]
    infer_instance
  haveI : (Lφ ⋙ Rφ).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α Rφ) WR :=
    ringedToposPullbackAbsolute R S φ Rφ
  haveI : (Rφ ⋙ Lφ).IsRightDerivedFunctor
      (Functor.whiskerRight β Lφ ≫ (Functor.associator _ _ _).hom) WS :=
    (HodgeAtoms.absoluteRightDerivedOfKInjective (moduleDirectImage φ) hReplace).choose_spec Lφ
  exact ⟨ordinaryChain.derivedη_fac_app WR α β, ordinaryChain.derivedε_fac_app WS α β⟩

end CategoryTheory.Sheaf
