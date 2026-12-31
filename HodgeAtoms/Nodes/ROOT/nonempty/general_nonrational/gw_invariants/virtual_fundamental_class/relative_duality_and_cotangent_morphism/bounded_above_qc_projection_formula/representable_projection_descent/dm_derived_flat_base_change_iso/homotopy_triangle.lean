module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.monoidal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.pullback.api
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
public import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace
public import StacksFrontier.Homology.DerivedCategory.LocallySmall
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.ordinary_triangle

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Stacks.SheafOfModules.hasDerivedCategory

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
local notation "MC[" s "]" => NatTrans.mapHomologicalComplex (s) (ComplexShape.up ℤ)

local instance schemeULiftPullback_left_preservesZeroMorphisms {X S : Scheme.{u}} (f : X ⟶ S) :
    ((schemeULiftModuleEquiv S).functor ⋙
      Stacks.RingedSpaceModuleAdjunction.modulePullback
        (schemeULiftMap f).toLRSHom.toShHom).PreservesZeroMorphisms :=
  @CategoryTheory.Functor.preservesZeroMorphisms_comp _ _ _ _ _ _ _ _ _
    (schemeULiftModuleEquiv S).functor
    (Stacks.RingedSpaceModuleAdjunction.modulePullback
      (schemeULiftMap f).toLRSHom.toShHom)
    (CategoryTheory.Functor.preservesZeroMorphisms_of_additive
      (schemeULiftModuleEquiv S).functor)
    (CategoryTheory.Functor.preservesZeroMorphisms_of_additive
      (Stacks.RingedSpaceModuleAdjunction.modulePullback
        (schemeULiftMap f).toLRSHom.toShHom))

local instance schemeULiftPullback_right_preservesZeroMorphisms {X S : Scheme.{u}} (f : X ⟶ S) :
    ((CategoryTheory.Sheaf.modulePullback.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ⋙
      (schemeULiftModuleEquiv X).functor).PreservesZeroMorphisms := by
  haveI hAdd : (CategoryTheory.Sheaf.modulePullback.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
  exact @CategoryTheory.Functor.preservesZeroMorphisms_comp _ _ _ _ _ _ _ _ _
    (CategoryTheory.Sheaf.modulePullback.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f))
    (schemeULiftModuleEquiv X).functor
    (CategoryTheory.Functor.preservesZeroMorphisms_of_additive _)
    (CategoryTheory.Functor.preservesZeroMorphisms_of_additive
      (schemeULiftModuleEquiv X).functor)

theorem schemeULiftPullbackIso_comp_homotopy
    {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (z : RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))
      (RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} b)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a)))
    (X : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1)) ℤ) :
    letI : (modulePullback.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} A).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso
        (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} A).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a)).choose
    letI : (modulePullback.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso
        (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).choose
    letI : (modulePullback.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} A).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso
        (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} A).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))).choose
    (Functor.mapHomotopyCategoryCompIso
      (N[a,b] ≪≫ Stacks.RingedSpaceModuleAdjunction.modulePullbackCongr
        (congrArg (fun m : schemeULift A ⟶ schemeULift C => m.toLRSHom.toShHom)
          (schemeULiftMap_comp a b).symm))
      (ComplexShape.up ℤ)).hom.app
        (K[E[C]].obj ((HomotopyCategory.quotient _ _).obj X)) ≫
      Q[S[a ≫ b].hom.app X] ≫
        K[E[A]].map Q[MC[(modulePullbackTwoIso z).hom ≫
          (modulePullbackCompIso Z[b] Z[a]).hom].app X] =
    K[L[schemeULiftMap a]].map Q[S[b].hom.app X] ≫
      Q[S[a].hom.app
        (((modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj X)] := by
  haveI hZa : (modulePullback.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} A).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} a)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso
      (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} A).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} a)).choose
  haveI hZb : (modulePullback.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso
      (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).choose
  haveI hZab : (modulePullback.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} A).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso
      (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} A).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))).choose
  let Xb := (((modulePullback.{u + 1}
    (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
    (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
    (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj X)
  let Zt := (modulePullbackTwoIso z).hom ≫ (modulePullbackCompIso Z[b] Z[a]).hom
  let Nt := N[a,b] ≪≫ Stacks.RingedSpaceModuleAdjunction.modulePullbackCongr
    (congrArg (fun m : schemeULift A ⟶ schemeULift C => m.toLRSHom.toShHom)
      (schemeULiftMap_comp a b).symm)
  change (Functor.mapHomotopyCategoryCompIso Nt (ComplexShape.up ℤ)).hom.app
      (K[E[C]].obj ((HomotopyCategory.quotient _ _).obj X)) ≫
      Q[S[a ≫ b].hom.app X] ≫ K[E[A]].map Q[MC[Zt].app X] =
    K[L[schemeULiftMap a]].map Q[S[b].hom.app X] ≫ Q[S[a].hom.app Xb]
  rw [Functor.mapHomotopyCategory_map, Functor.mapHomotopyCategory_map]
  let t := (MC[Nt.hom]).app ((E[C].mapHomologicalComplex (ComplexShape.up ℤ)).obj X)
  have h : t ≫ S[a ≫ b].hom.app X ≫
      (E[A].mapHomologicalComplex (ComplexShape.up ℤ)).map (MC[Zt].app X) =
      (L[schemeULiftMap a].mapHomologicalComplex (ComplexShape.up ℤ)).map (S[b].hom.app X) ≫
        S[a].hom.app Xb := by
    apply HomologicalComplex.hom_ext
    intro i
    simp only [t, Nt, Zt, Xb, HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
      Iso.trans_hom, NatTrans.comp_app, Stacks.RingedSpaceModuleAdjunction.modulePullbackCongr,
      eqToIso.hom, CategoryTheory.eqToHom_app,
      Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_map_f]
    exact schemeULiftPullbackIso_comp a b z (X.X i)
  have h' := congrArg (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map h
  simp only [Functor.map_comp] at h'
  exact h'

end HodgeAtoms.SchemeEtaleZariski
