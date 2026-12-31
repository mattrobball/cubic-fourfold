module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism_comp_iso

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
  _root_.AlgebraicGeometry.Scheme.Modules.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

local notation "cochain" => ComplexShape.up ℤ
local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)
local notation "J[" X "]" => nativeZariskiDerivedLift X ⋙
  L(etaleZariskiRingedToposMorphism X)
local notation "DM[" X "]" =>
  (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X) : IsDeligneMumford (schemeStack X))

/-- Composition coherence for the native-to-étale derived pullback comparison:
for composable scheme morphisms `a : X ⟶ Y` and `b : Y ⟶ Z` and every object `K` in
the derived category of modules on `Z`, the étale derived triangle comparison for
`schemeStackMap (a ≫ b) = (schemeStackMap a).vcomp (schemeStackMap b)` followed by
`nativeEtaleDerivedPullbackComparison (a ≫ b)` equals the composite of the comparisons
for `b` and `a` followed by the native-to-étale image of the scheme derived pullback
composition isomorphism. -/
theorem nativeEtaleDerivedPullbackComparison_comp {X Y Z : Scheme.{u}}
    (a : X ⟶ Y) (b : Y ⟶ Z) (K : DerivedCategory Z.Modules) :
    let cell_ab : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack X).toSchPseudofunctor) (G := (schemeStack Z).toSchPseudofunctor))
        ((schemeStackMap a).vcomp (schemeStackMap b)) (schemeStackMap (a ≫ b)) :=
      eqToIso (schemeStackMap_comp_eq a b).symm
    let aE := inducedEtaleRingedToposMorphism (schemeStackMap a) (DM[Y]) (DM[X])
    (dmEtaleDerivedTriangleComparison (schemeStackMap b) (schemeStackMap a)
        (schemeStackMap (a ≫ b)) cell_ab (DM[Y]) (DM[Z]) (DM[X])).hom.app ((J[Z]).obj K) ≫
      (nativeEtaleDerivedPullbackComparison (a ≫ b)).app K =
    L(aE).map ((nativeEtaleDerivedPullbackComparison b).app K) ≫
      (nativeEtaleDerivedPullbackComparison a).app (L[b].obj K) ≫
      (J[X]).map ((Scheme.Modules.derivedPullbackComp a b).hom.app K) := by
  intro cell_ab aE
  let z := (zariskiLiftedRingedToposMorphism_comp_iso_nonempty a b).some
  let bZ := zariskiLiftedRingedToposMorphism.{u, u + 1} b
  let aZ := zariskiLiftedRingedToposMorphism.{u, u + 1} a
  let abZ := zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b)
  let εX := etaleZariskiRingedToposMorphism X
  let εY := etaleZariskiRingedToposMorphism Y
  let εZ := etaleZariskiRingedToposMorphism Z
  letI : (modulePullback _ _ bZ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ bZ).choose
  letI : (modulePullback _ _ aZ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ aZ).choose
  letI : (modulePullback _ _ abZ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ abZ).choose
  letI : (modulePullback _ _ (RingedToposMorphism.comp bZ aZ)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp bZ aZ)).choose
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ bZ).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ bZ).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ aZ).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ aZ).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ abZ).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ abZ).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ (RingedToposMorphism.comp bZ aZ)).mapHomotopyCategory cochain ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp bZ aZ)).choose_spec.2
  -- Layer 2: inverse of `schemeEtaleZariskiDerivedPullbackComparison_comp` at `Lift[Z].obj K`.
  have hEt := schemeEtaleZariskiDerivedPullbackComparison_comp a b z
  have hEtInv := congr_app (congrArg Iso.inv hEt) ((nativeZariskiDerivedLift Z).obj K)
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.assoc] at hEtInv
  erw [Category.id_comp, Category.id_comp, Category.id_comp] at hEtInv
  -- Layer 1: `nativeZariskiDerivedPullbackComparison_comp` at `K`.
  have hZar := nativeZariskiDerivedPullbackComparison_comp a b z K
  -- Unfold `nativeEtaleDerivedPullbackComparison` on both sides.
  rw [nativeEtaleDerivedPullbackComparison_app (a ≫ b) K,
    nativeEtaleDerivedPullbackComparison_app b K,
    nativeEtaleDerivedPullbackComparison_app a (L[b].obj K)]
  simp only [Functor.comp_obj, Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((dmEtaleDerivedTriangleComparison _ _ _ _ _ _ _).hom.app _),
    hEtInv, hZar]
  simp only [Functor.map_comp, Category.assoc]
  -- Cancel `(TPC z).inv ≫ (TPC z).hom` and `(TCC bZ aZ).inv ≫ (TCC bZ aZ).hom` inside `L(εX)`.
  rw [← Functor.map_comp_assoc (F := L(εX))
      ((totalPullbackTwoMorphismComparison.{u + 1} z).inv.app ((nativeZariskiDerivedLift Z).obj K))
      ((totalPullbackTwoMorphismComparison.{u + 1} z).hom.app ((nativeZariskiDerivedLift Z).obj K)),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    ← Functor.map_comp_assoc (F := L(εX))
      ((totalPullbackCompositionComparison.{u + 1} bZ aZ).inv.app
        ((nativeZariskiDerivedLift Z).obj K))
      ((totalPullbackCompositionComparison.{u + 1} bZ aZ).hom.app
        ((nativeZariskiDerivedLift Z).obj K)),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  -- Slide `L(εX).map (L(aZ).map (pull_Z b K))` left across `(χ a).inv`.
  have hnat := (schemeEtaleZariskiDerivedPullbackComparison a).inv.naturality
    ((nativeZariskiDerivedPullbackComparison b).app K)
  simp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [← Category.assoc ((schemeEtaleZariskiDerivedPullbackComparison a).inv.app _),
    ← hnat, Category.assoc]
  rfl

end HodgeAtoms.SchemeEtaleZariski
