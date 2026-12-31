module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api

public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.fork
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.condition
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.mate.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.edge
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.transport
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.extension.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.module_unit_face
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.face.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
/-- Precomposing a comparison square commutes with its inverse module comparison. -/
theorem dmModuleSquare_precomp_inv {P W Z T D : StackInGroupoids.{0}}
    (hP : IsDeligneMumford P) (hW : IsDeligneMumford W) (hZ : IsDeligneMumford Z)
    (hT : IsDeligneMumford T) (hD : IsDeligneMumford D)
    (c : StackInGroupoids.Hom P Z) (u : StackInGroupoids.Hom W Z)
    (d : StackInGroupoids.Hom T P) (q : StackInGroupoids.Hom T W) (g : StackInGroupoids.Hom D T)
    (z : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := T.toSchPseudofunctor)
      (G := Z.toSchPseudofunctor)) (d.vcomp c) (q.vcomp u))
    (X : DifferentialStackModules Z) :
    let z' := (associator (B := SchPseudofunctor.{0}) g d c) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{0}) g z ≪≫
      (associator (B := SchPseudofunctor.{0}) g q u).symm
    let δ := dmModuleSquareOfCell c d u q z hZ hP hW hT
    let δ' := dmModuleSquareOfCell c (g.vcomp d) u (g.vcomp q) z' hZ hP hW hD
    δ'.inv.app X ≫ (dmModulePullbackComp g d hD hT hP).inv.app ((dmModulePullback c hZ hP).obj X) =
      (dmModulePullbackComp g q hD hT hW).inv.app ((dmModulePullback u hZ hW).obj X) ≫
        (dmModulePullback g hT hD).map (δ.inv.app X) := by
  intro z' δ δ'
  have hw := dmModulePullbackComp_inv_whiskerLeft hZ hT hD z.symm g X
  rw [whiskerLeftIso_symm] at hw
  have hflip := dmModuleFaceEtaleTwoIsoSymmInvApp hZ hD
    (whiskerLeftIso (B := SchPseudofunctor.{0}) g z).symm X
  have hflip' := dmModuleFaceEtaleTwoIsoSymmInvApp hZ hT z.symm X
  change (etalePullbackTwoIso hZ hD (whiskerLeftIso (B := SchPseudofunctor.{0}) g z)).inv.app X =
    (etalePullbackTwoIso hZ hD (whiskerLeftIso (B := SchPseudofunctor.{0}) g z).symm).hom.app X at hflip
  change (etalePullbackTwoIso hZ hT z).inv.app X =
    (etalePullbackTwoIso hZ hT z.symm).hom.app X at hflip'
  rw [← hflip, ← hflip'] at hw
  have he : z' = (Pseudofunctor.StrongTrans.associator g d c) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{0}) g z ≪≫
      (Pseudofunctor.StrongTrans.associator g q u).symm := rfl
  apply (cancel_epi ((dmModulePullbackComp (g.vcomp q) u hD hW hZ).inv.app X)).mp
  dsimp only [δ', δ]
  rw [dmModuleSquareOfCell_inv_app, dmModuleSquareOfCell_inv_app, he,
    etalePullbackTwoIso_trans, etalePullbackTwoIso_trans]
  simp only [Iso.trans_inv, NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app_assoc,
    Functor.map_comp]
  rw [dmModulePullbackComp_inv_associator, dmModuleFaceEtaleTwoIsoSymmInvApp,
    reassoc_of% (dmModulePullbackComp_inv_associator hZ hW hT hD u q g X)]
  simp only [Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% hw]
  have cancel : (dmModulePullback g hT hD).map ((dmModulePullbackComp q u hT hW hZ).inv.app X) ≫
      (dmModulePullback g hT hD).map ((dmModulePullbackComp q u hT hW hZ).hom.app X) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rw [reassoc_of% cancel]

/-- Evaluation of an extension by the counit is natural in the test stack. -/
theorem dmLiftEvaluation_precomp {P W Z T D : StackInGroupoids.{0}}
    (hP : IsDeligneMumford P) (hW : IsDeligneMumford W) (hZ : IsDeligneMumford Z)
    (hT : IsDeligneMumford T) (hD : IsDeligneMumford D)
    (c : StackInGroupoids.Hom P Z) (u : StackInGroupoids.Hom W Z)
    (d : StackInGroupoids.Hom T P) (q : StackInGroupoids.Hom T W) (g : StackInGroupoids.Hom D T)
    (z : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := T.toSchPseudofunctor)
      (G := Z.toSchPseudofunctor)) (d.vcomp c) (q.vcomp u))
    (X : DifferentialStackModules Z) (M : DifferentialStackModules P) (N : DifferentialStackModules W)
    (t : N ⟶ (dmModulePullback u hZ hW).obj X)
    (ε : (dmModulePullback c hZ hP).obj X ⟶ M) :
    let z' := (associator (B := SchPseudofunctor.{0}) g d c) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{0}) g z ≪≫
      (associator (B := SchPseudofunctor.{0}) g q u).symm
    let δ := dmModuleSquareOfCell c d u q z hZ hP hW hT
    let δ' := dmModuleSquareOfCell c (g.vcomp d) u (g.vcomp q) z' hZ hP hW hD
    (dmModulePullback (g.vcomp q) hW hD).map t ≫ δ'.inv.app X ≫
        (dmModulePullback (g.vcomp d) hP hD).map ε ≫ (dmModulePullbackComp g d hD hT hP).inv.app M =
      (dmModulePullbackComp g q hD hT hW).inv.app N ≫ (dmModulePullback g hT hD).map
        ((dmModulePullback q hW hT).map t ≫ δ.inv.app X ≫ (dmModulePullback d hP hT).map ε) := by
  intro z' δ δ'
  have hn := (dmModulePullbackComp g d hD hT hP).inv.naturality ε
  have ht := (dmModulePullbackComp g q hD hT hW).inv.naturality t
  dsimp only [Functor.comp_map] at hn ht
  have hs := dmModuleSquare_precomp_inv hP hW hZ hT hD c u d q g z X
  dsimp only at hs
  dsimp only [δ', δ, z']
  simp only [Functor.map_comp]
  rw [hn, reassoc_of% hs, reassoc_of% ht]

end HodgeAtoms
