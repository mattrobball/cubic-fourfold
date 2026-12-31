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
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.CompositionCoherence

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Sheaf TopologicalSpace Opposite
set_option quotPrecheck false in
local notation "Z[" f "]" => zariskiLiftedRingedToposMorphism.{u, u + 1} f

set_option quotPrecheck false in
local notation "E[" X "]" => (schemeULiftModuleEquiv X).functor
set_option quotPrecheck false in
local notation "P[" f "]" => Stacks.RingedSpaceModuleAdjunction.modulePushforward (f).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "L[" f "]" => Stacks.RingedSpaceModuleAdjunction.modulePullback (f).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "Adj[" f "]" => Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction (f).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "J[" f "]" => modulePullbackDirectImageAdjunction.{u + 1} _ _ Z[f]
set_option quotPrecheck false in
local notation "I[" f "]" => (schemeULiftModuleEquiv_comp_modulePushforward_iso f).inv

set_option quotPrecheck false in
local notation "K[" F "]" => (F).mapHomotopyCategory (ComplexShape.up ℤ)
set_option quotPrecheck false in
local notation "Q[" f "]" => (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (f)
set_option quotPrecheck false in
local notation "ZP[" f "]" => modulePullback.{u + 1} _ _ Z[f]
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

theorem nativeTriangle_comparison {A B C : Scheme.{u + 1}} (a : A ⟶ B) (b : B ⟶ C)
    (r : A ⟶ C) (h : r = a ≫ b)
    (X : DerivedCategory C.Modules) (Y : HomotopyCategory C.Modules (ComplexShape.up ℤ))
    (s : X ⟶ DerivedCategory.Qh.obj Y) :
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Stacks.structureSheafRing A.toRingedSpace)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory A
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Stacks.structureSheafRing B.toRingedSpace)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory B
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Stacks.structureSheafRing C.toRingedSpace)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory C
    let Nt := Iso.trans (Y := L[a ≫ b])
      (Stacks.DerivedPullback.Composition.modulePullbackComp a.toLRSHom.toShHom
        b.toLRSHom.toShHom) (eqToIso (congrArg (fun m : A ⟶ C => L[m]) h.symm))
    cD[a,b].hom.app X ≫ eqToHom (congrArg (fun m : A ⟶ C => D[m].obj X) h.symm) ≫
      D[r].map s ≫ Gm[r].app Y =
    D[a].map (D[b].map s ≫ Gm[b].app Y) ≫
      Gm[a].app (K[L[b]].obj Y) ≫ QD[(Functor.mapHomotopyCategoryCompIso Nt (ComplexShape.up ℤ)).hom.app Y] := by
  intro Nt
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Stacks.structureSheafRing A.toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory A
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Stacks.structureSheafRing B.toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory B
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Stacks.structureSheafRing C.toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory C
  subst r
  have hn : cD[a,b].hom.app X ≫ D[a ≫ b].map s =
      D[a].map (D[b].map s) ≫ cD[a,b].hom.app (DerivedCategory.Qh.obj Y) :=
    (cD[a,b].hom.naturality s).symm
  rw [eqToHom_refl, Category.id_comp, ← Category.assoc, hn, Category.assoc, Functor.map_comp]
  simp only [Category.assoc]
  refine congrArg (D[a].map (D[b].map s) ≫ ·) ?_
  have ht := Stacks.DerivedPullback.Composition.derivedPullbackCompIsoCanonical_hom_app_Qh_comp
    a.toLRSHom.toShHom b.toLRSHom.toShHom Y
  simp only [Nt, eqToIso_refl, Iso.trans_refl]
  exact ht

end HodgeAtoms.SchemeEtaleZariski
