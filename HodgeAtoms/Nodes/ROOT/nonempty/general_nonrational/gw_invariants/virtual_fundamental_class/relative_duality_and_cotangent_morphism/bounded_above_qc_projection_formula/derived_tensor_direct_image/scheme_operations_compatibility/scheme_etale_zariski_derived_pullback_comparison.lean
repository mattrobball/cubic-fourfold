module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_ringed_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- For a scheme in universe `u`, the sheaves of modules over the underlying ring sheaf
of `zariskiLiftedCommRingSheaf.{u, u + 1}` admit a quasi-isomorphism localization
whose morphism types lie in `Type (u + 1)`. -/
scoped instance zariskiHasDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) := by
  let R := ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let A := SheafOfModules.{u + 1} R
  letI := HasDerivedCategory.standard A
  letI := derivedSheafLocallySmall R
  exact MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) (DerivedCategory.Q (C := A))

/-- For a scheme in universe `u`, choose the derived category on its small étale site
with localized morphism types in `Type (u + 1)`, as needed for the scheme comparisons. -/
scoped instance etaleHasDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))) := by
  let R := ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
  let A := SheafOfModules.{u + 1} R
  letI := HasDerivedCategory.standard A
  letI := derivedSheafLocallySmall R
  exact MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) (DerivedCategory.Q (C := A))

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

/-- The canonical comparison of the two routes from the Zariski derived category of S
to the étale derived category of X. -/
@[blueprint "scheme_etale_zariski_derived_pullback_comparison"]
def schemeEtaleZariskiDerivedPullbackComparison {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let fZ := zariskiLiftedRingedToposMorphism.{u,u + 1} f
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let εX := etaleZariskiRingedToposMorphism X
    let εS := etaleZariskiRingedToposMorphism S
    L(fZ) ⋙ L(εX) ≅ L(εS) ⋙ L(fE) := by
  intro hX hS fZ fE εX εS
  let a : RingedToposMorphism.Iso (RingedToposMorphism.comp fZ εX)
      (RingedToposMorphism.comp εS fE) := (schemeEtaleZariskiRingedSquare f).choose
  letI : (modulePullback _ _ fZ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ fZ).choose
  letI : (modulePullback _ _ fE).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ fE).choose
  letI : (modulePullback _ _ εX).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ εX).choose
  letI : (modulePullback _ _ εS).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ εS).choose
  letI : (modulePullback _ _ (RingedToposMorphism.comp fZ εX)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp fZ εX)).choose
  letI : (modulePullback _ _ (RingedToposMorphism.comp εS fE)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp εS fE)).choose
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ fZ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ fZ).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ fE).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ fE).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ εX).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ εX).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ εS).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ εS).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ (RingedToposMorphism.comp fZ εX)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp fZ εX)).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ (RingedToposMorphism.comp εS fE)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp εS fE)).choose_spec.2
  exact (totalPullbackCompositionComparison fZ εX).symm ≪≫
    totalPullbackTwoMorphismComparison.{u + 1} a ≪≫ totalPullbackCompositionComparison εS fE

end HodgeAtoms.SchemeEtaleZariski
