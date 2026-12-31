module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.monoidal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.pullback.api
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_pullback_iso
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Unconditional
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.lifted_zariski_triangle
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.lifted_zariski_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
import TauCeti.Algebra.Homology.HomotopyCategory.Functor

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Sheaf TopologicalSpace Opposite
set_option quotPrecheck false in
local notation "Z[" f "]" => zariskiLiftedRingedToposMorphism f

set_option quotPrecheck false in
local notation "E[" X "]" => (schemeULiftModuleEquiv X).functor
set_option quotPrecheck false in
local notation "P[" f "]" => Stacks.RingedSpaceModuleAdjunction.modulePushforward (f).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "L[" f "]" => Stacks.RingedSpaceModuleAdjunction.modulePullback (f).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "Adj[" f "]" => Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction (f).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "J[" f "]" => modulePullbackDirectImageAdjunction _ _ Z[f]
set_option quotPrecheck false in
local notation "I[" f "]" => (schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv

set_option quotPrecheck false in
local notation "K[" F "]" => (F).mapHomotopyCategory (ComplexShape.up ℤ)
set_option quotPrecheck false in
local notation "Q[" f "]" => (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (f)
set_option quotPrecheck false in
local notation "ZP[" f "]" => modulePullback _ _ Z[f]
set_option quotPrecheck false in
local notation "S[" f "]" => NatIso.mapHomologicalComplex (schemeULiftPullbackIso f) (ComplexShape.up ℤ)
set_option quotPrecheck false in
local notation "N[" a "," b "]" => Stacks.DerivedPullback.Composition.modulePullbackComp (schemeULiftMap a).toLRSHom.toShHom (schemeULiftMap b).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "TR[" a "," b "]" => eqToIso (congrArg (fun m => Stacks.RingedSpaceModuleAdjunction.modulePullback (Scheme.Hom.toLRSHom m).toShHom) (schemeULiftMap_comp a b).symm)
set_option quotPrecheck false in
local notation "MC[" s "]" => NatTrans.mapHomologicalComplex (s) (ComplexShape.up ℤ)

attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
set_option quotPrecheck false in
local notation "D[" f "]" => Stacks.Duality.derivedPullback (f)
set_option quotPrecheck false in
local notation "Gm[" f "]" => Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison (f).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "QD[" g "]" => DerivedCategory.Qh.map (g)
set_option quotPrecheck false in
local notation "cD[" a "," b "]" => Stacks.Duality.derivedPullbackCompIso (a) (b)

attribute [local instance] _root_.Child1
set_option quotPrecheck false in
local notation "ZL[" f "]" => ringedToposTotalLeftPullback _ _ Z[f]
set_option quotPrecheck false in
local notation "FC[" f "]" => totalLeftPullbackFlatKFlatComparison _ _ Z[f]
set_option quotPrecheck false in
local notation "V[" X "]" => E[X].mapDerivedCategory
set_option quotPrecheck false in
local notation "H[" X "]" => E[X].mapDerivedCategoryFactorsh
set_option quotPrecheck false in
local notation "q[" X "]" => (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj (X)
set_option quotPrecheck false in
local notation "s[" f "]" => (zariskiULiftPullbackIso f).hom

theorem liftedZariskiTriangle_flat
    {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (X : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1)) ℤ)
    (hx : X.IsKFlat) (hf : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} C).1 (X.X n)) :
    letI : (modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} a)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ Z[a]).choose
    letI : (modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ Z[b]).choose
    letI : (modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ Z[a ≫ b]).choose

    let z := (zariskiLiftedRingedToposMorphism_comp_iso_nonempty a b).some
    let Zt := (modulePullbackTwoIso z).hom ≫ (modulePullbackCompIso Z[b] Z[a]).hom
    let x := (flatKFlatCochainPullback _ _ Z[b]).obj ⟨X, hx, hf⟩

    (liftedZariskiTriangle a b _ rfl).hom.app (DerivedCategory.Qh.obj q[X]) ≫
      ZL[a].map (FC[b].app ⟨X, hx, hf⟩) ≫ FC[a].app x =
    FC[a ≫ b].app ⟨X, hx, hf⟩ ≫ QD[Q[MC[Zt].app X]] := by
  intro z Zt x
  letI : (ZP[a]).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ Z[a]).choose
  letI : (ZP[b]).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ Z[b]).choose
  letI : (ZP[a ≫ b]).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ Z[a ≫ b]).choose
  let ab := RingedToposMorphism.comp Z[b] Z[a]
  letI : (modulePullback _ _ ab).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ ab).choose
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ Z[a]).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ Z[a]).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ Z[b]).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ Z[b]).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ Z[a ≫ b]).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ Z[a ≫ b]).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ ab).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ ab).choose_spec.2
  have ht := totalPullbackTwoMorphismComparison_hom_app_counit z X
  have hc := totalPullbackCompositionComparison_counit Z[b] Z[a] X
  simp only [Functor.mapHomologicalComplexCompIso, NatIso.mapHomologicalComplex,
    Iso.symm_inv] at ht hc
  simp only [Zt, NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app]
  rw [Functor.map_comp, Functor.map_comp]
  simp only [liftedZariskiTriangle, Iso.trans_hom, NatTrans.comp_app, Category.assoc,
    totalLeftPullbackFlatKFlatComparison, Functor.mapHomotopyCategoryFactors_inv_app]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  erw [Category.comp_id, Category.comp_id, Category.id_comp]
  erw [hc, ← Category.assoc, ht, Category.assoc]

end HodgeAtoms.SchemeEtaleZariski
