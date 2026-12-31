module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.flf_dual_pullback_helpers
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
/-- Third dual step of the scheme tautological line base-change computation:
dualizing the inverse pullback-composition isomorphism and composing with the
inverse dual pullback comparison for the composite gives the inverse dual
pullback comparison, the pulled-back inverse dual pullback comparison, and
the pullback-composition map on duals. -/
@[blueprint "scheme_tautological_line_basechange_alpha_step_c"]
theorem schemeTautologicalLineBaseChange_alphaStepC
    {P Q R : Scheme.{u}} (π' : P ⟶ Q) (g : Q ⟶ R) (E : FiniteLocallyFreeSheaf R) :
    FiniteLocallyFreeSheaf.dualFunctor.map
          (((FiniteLocallyFreeSheaf.pullbackComp π' g).app E).symm).hom.op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv =
      (FiniteLocallyFreeSheaf.pullbackDualIso π'
          ((FiniteLocallyFreeSheaf.pullback g).obj E)).inv ≫
        (FiniteLocallyFreeSheaf.pullback π').map (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv ≫
        (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app (FiniteLocallyFreeSheaf.dual E) := by
  have hcomp := FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp π' g E
  have h2 : FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app E).op =
      (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
        (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
        (FiniteLocallyFreeSheaf.pullback π').map (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π'
          ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom := by
    have step1 : FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app E).op =
        (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app E).op :=
      (Iso.inv_hom_id_assoc _ _).symm
    have step2 : (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app E).op =
        (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
          (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso π'
            ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom :=
      congrArg (fun η => (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫ η) hcomp
    exact step1.trans step2
  have h3 : FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app E).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (((FiniteLocallyFreeSheaf.pullbackComp π' g).app E).symm).hom.op = 𝟙 _ := by
    rw [← Functor.map_comp, ← CategoryTheory.op_comp, Iso.symm_hom,
      show (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app E =
        ((FiniteLocallyFreeSheaf.pullbackComp π' g).app E).hom from rfl,
      Iso.inv_hom_id, CategoryTheory.op_id, CategoryTheory.Functor.map_id]
  have hinvapp : (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app
        (FiniteLocallyFreeSheaf.dual E) ≫
      (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app (FiniteLocallyFreeSheaf.dual E) = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app]
  refine (cancel_epi (FiniteLocallyFreeSheaf.dualFunctor.map
    ((FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app E).op)).mp ?_
  have step1 : FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app E).op ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map
            (((FiniteLocallyFreeSheaf.pullbackComp π' g).app E).symm).hom.op ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv) =
      (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv) h3)).trans
      (Category.id_comp _)
  have step2 : FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app E).op ≫
        ((FiniteLocallyFreeSheaf.pullbackDualIso π'
            ((FiniteLocallyFreeSheaf.pullback g).obj E)).inv ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv ≫
          (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app
            (FiniteLocallyFreeSheaf.dual E)) =
      (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv := by
    have e1 : FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app E).op ≫
          ((FiniteLocallyFreeSheaf.pullbackDualIso π'
              ((FiniteLocallyFreeSheaf.pullback g).obj E)).inv ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app
              (FiniteLocallyFreeSheaf.dual E)) =
        ((FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
          (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso π'
            ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom) ≫
          ((FiniteLocallyFreeSheaf.pullbackDualIso π'
              ((FiniteLocallyFreeSheaf.pullback g).obj E)).inv ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app
              (FiniteLocallyFreeSheaf.dual E)) :=
      congrArg (fun η => η ≫
        ((FiniteLocallyFreeSheaf.pullbackDualIso π'
            ((FiniteLocallyFreeSheaf.pullback g).obj E)).inv ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv ≫
          (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app
            (FiniteLocallyFreeSheaf.dual E))) h2
    have e2 : ((FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
          (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso π'
            ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom) ≫
          ((FiniteLocallyFreeSheaf.pullbackDualIso π'
              ((FiniteLocallyFreeSheaf.pullback g).obj E)).inv ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app
              (FiniteLocallyFreeSheaf.dual E)) =
        (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv := by
      have a1 : ((FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso π'
              ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom) ≫
            ((FiniteLocallyFreeSheaf.pullbackDualIso π'
                ((FiniteLocallyFreeSheaf.pullback g).obj E)).inv ≫
              (FiniteLocallyFreeSheaf.pullback π').map
                (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv ≫
              (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app
                (FiniteLocallyFreeSheaf.dual E)) =
          (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso π'
              ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso π'
              ((FiniteLocallyFreeSheaf.pullback g).obj E)).inv ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app
              (FiniteLocallyFreeSheaf.dual E) :=
        (Category.assoc _ _ _).trans
          ((congrArg (fun η => (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫ η)
            (Category.assoc _ _ _)).trans
            (congrArg (fun η => (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
              (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app
                (FiniteLocallyFreeSheaf.dual E) ≫ η) (Category.assoc _ _ _)))
      have a2 : (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso π'
              ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso π'
              ((FiniteLocallyFreeSheaf.pullback g).obj E)).inv ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app
              (FiniteLocallyFreeSheaf.dual E) =
          (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app
              (FiniteLocallyFreeSheaf.dual E) :=
        congrArg (fun η => (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
          (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫ η)
          (Iso.hom_inv_id_assoc _ _)
      have a3 : (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app
              (FiniteLocallyFreeSheaf.dual E) =
          (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app
              (FiniteLocallyFreeSheaf.dual E) := by
        have m1 : (FiniteLocallyFreeSheaf.pullback π').map
              (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app
              (FiniteLocallyFreeSheaf.dual E) =
            (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app
              (FiniteLocallyFreeSheaf.dual E) := by
          have mm : (FiniteLocallyFreeSheaf.pullback π').map
                (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
              (FiniteLocallyFreeSheaf.pullback π').map
                (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv = 𝟙 _ :=
            (Functor.map_comp _ _ _).symm.trans
              ((congrArg _ (Iso.hom_inv_id _)).trans (CategoryTheory.Functor.map_id _ _))
          exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app
              (FiniteLocallyFreeSheaf.dual E)) mm)).trans (Category.id_comp _)
        exact congrArg (fun η => (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
          (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app (FiniteLocallyFreeSheaf.dual E) ≫ η) m1
      have a4 : (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
            (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app
              (FiniteLocallyFreeSheaf.dual E) =
          (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv :=
        (congrArg (fun η => (FiniteLocallyFreeSheaf.pullbackDualIso (π' ≫ g) E).inv ≫ η)
          hinvapp).trans (Category.comp_id _)
      exact (a1.trans a2).trans (a3.trans a4)
    exact e1.trans e2
  exact step1.trans step2.symm

end HodgeAtoms.Stack
