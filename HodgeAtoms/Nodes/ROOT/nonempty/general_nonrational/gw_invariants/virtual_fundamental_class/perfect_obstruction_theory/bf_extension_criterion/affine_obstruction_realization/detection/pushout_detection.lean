module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.ringed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pushout_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.quasicoherent

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)
set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (schemeStack_isDeligneMumford _)
    (schemeStack_isDeligneMumford _)
set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

/-- In a pushout the actual conormal map detects degree-one classes. -/
theorem pushout_coefficient_detection
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ U} {b : T' ⟶ U'} {j : U ⟶ U'}
    [IsAffineHom a] (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (h : IsPushout i a b j)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(T)))]
    [IsAffine U] [IsAffine T]
    (L : DerivedCategory (SheafOfModules.{u + 1} (O(U)))) [L.IsLE 0] :
    let P := ringedToposTotalLeftPullback _ _ (Morph a)
    let k := squareZeroEtaleCoefficientMap hj hi h.w.symm
    Function.Injective (fun ξ : L ⟶ (DerivedCategory.singleFunctor _ (-1)).obj (comparisonIdeal j) =>
      P.map ξ ≫ ringedToposSinglePullbackComparison (Morph a) (-1) (comparisonIdeal j) ≫
        (DerivedCategory.singleFunctor _ (-1)).map k) :=
  affine_conormal_evaluation_injective a L
    (comparisonIdeal_isQuasicoherent_of_affine j hj)
    (comparisonIdeal_isQuasicoherent_of_affine i hi)
    (squareZeroEtaleCoefficientMap hj hi h.w.symm)
    (pushout_coefficient_sections_bijective hi hj h)

end HodgeAtoms.Stack
