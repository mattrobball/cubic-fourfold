module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_direct_image_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.pullback.api
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedPullback
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.mate_iso_pointwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.flat.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.qc_qs.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_iso
import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.TorIndependentBaseChangeIsIso
import StacksFrontier.AlgebraicGeometry.Perfect.TorIndependence

import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.lifted_native_mate

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] _root_.Child1
attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Flat base change on the lifted Zariski site for any pullback square
comparison compatible with the native ringed-space square. -/
theorem zariskiMate_isIso_of_native
    {X S Y T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) (p : Y ⟶ X) (q : Y ⟶ T)
    [QuasiCompact f] [QuasiSeparated f] [AlgebraicGeometry.Flat g]
    (sq : IsPullback p q f g) :
    let fZ := zariskiLiftedRingedToposMorphism.{u, u + 1} f
    let qZ := zariskiLiftedRingedToposMorphism.{u, u + 1} q
    let Lf := ringedToposTotalLeftPullback _ _ fZ
    let Lq := ringedToposTotalLeftPullback _ _ qZ
    let Lg := ringedToposTotalLeftPullback _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
    let Lp := ringedToposTotalLeftPullback _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} p)
    let β := (Stacks.Duality.derivedPullbackCompIso (schemeULiftMap q) (schemeULiftMap g)).hom ≫
      (Stacks.Duality.derivedPullbackCompIso (schemeULiftMap p) (schemeULiftMap f) ≪≫
        eqToIso (congrArg (fun m => Stacks.Duality.derivedPullback m)
          (schemeULiftMap_isPullback sq).w)).inv
    ∀ (α : Lg ⋙ Lq ⟶ Lf ⋙ Lp),
      (∀ x, (schemeULiftModuleEquiv Y).functor.mapDerivedCategory.map (α.app x) ≫
          (zariskiULiftPullbackIso p).inv.app (Lf.obj x) ≫
          (Stacks.Duality.derivedPullback (schemeULiftMap p)).map
            ((zariskiULiftPullbackIso f).inv.app x) =
        (zariskiULiftPullbackIso q).inv.app (Lg.obj x) ≫
          (Stacks.Duality.derivedPullback (schemeULiftMap q)).map
            ((zariskiULiftPullbackIso g).inv.app x) ≫
          β.app ((schemeULiftModuleEquiv S).functor.mapDerivedCategory.obj x)) →
      ∀ K, (∀ i : ℤ, SheafOfModules.isQuasicoherent
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
        ((DerivedCategory.homologyFunctor _ i).obj K)) →
      IsIso ((mateEquiv (derivedPullbackDirectImageAdjunction _ _ fZ).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _ qZ).derivedAdj α).app K) := by
  intro fZ qZ Lf Lq Lg Lp β α cube K hK
  have : QuasiCompact (schemeULiftMap f) := quasiCompact_schemeULiftMap f
  have : QuasiSeparated (schemeULiftMap f) := quasiSeparated_schemeULiftMap f
  have : AlgebraicGeometry.Flat (schemeULiftMap g) := flat_schemeULiftMap g
  have he (Z : Scheme.{u}) :
      (schemeULiftModuleEquiv Z).functor.mapDerivedCategory.IsEquivalence :=
    Stacks.Injectives.mapDerivedCategory_isEquivalence _
  exact mateIso_of_pointwise_equivalence_square
    (schemeULiftModuleEquiv S).functor.mapDerivedCategory (schemeULiftModuleEquiv X).functor.mapDerivedCategory
    (schemeULiftModuleEquiv T).functor.mapDerivedCategory (schemeULiftModuleEquiv Y).functor.mapDerivedCategory
    (derivedPullbackDirectImageAdjunction _ _ fZ).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _ qZ).derivedAdj
    (Stacks.Duality.derivedAdjunction (schemeULiftMap f))
    (Stacks.Duality.derivedAdjunction (schemeULiftMap q))
    (zariskiULiftPullbackIso g).symm (zariskiULiftPullbackIso p).symm
    (zariskiULiftPullbackIso f).symm (zariskiULiftPullbackIso q).symm α β cube K
    (liftedNativeMate_isIso _ _ _ _ (schemeULiftMap_isPullback sq)
      ((schemeULiftModuleEquiv X).functor.mapDerivedCategory.obj K)
      (isQuasicoherent_homology_schemeULiftModuleEquiv X K hK))

end HodgeAtoms.SchemeEtaleZariski
