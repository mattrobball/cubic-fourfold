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
/-- Fourth dual step of the scheme tautological line base-change computation:
dualizing the pullback of a test-module isomorphism and composing with the
two inverse dual pullback comparisons gives the inverse dual pullback
comparison followed by the pullback of the inverse composite comparison on
duals. -/
@[blueprint "scheme_tautological_line_basechange_alpha_step_d"]
theorem schemeTautologicalLineBaseChange_alphaStepD
    {P Q R : Scheme.{u}} (π' : P ⟶ Q) (g : Q ⟶ R)
    (E : FiniteLocallyFreeSheaf R) (E' : FiniteLocallyFreeSheaf Q)
    (ε : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E') :
    FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback π').map ε.hom).op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π'
          ((FiniteLocallyFreeSheaf.pullback g).obj E)).inv ≫
        (FiniteLocallyFreeSheaf.pullback π').map (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv =
      (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
        (FiniteLocallyFreeSheaf.pullback π').map
          (FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm).inv := by
  have hnat := FiniteLocallyFreeSheaf.pullbackDualIso_naturality π' ε.hom
  have h2 : FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullback π').map ε.hom).op =
      (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
        (FiniteLocallyFreeSheaf.pullback π').map
          (FiniteLocallyFreeSheaf.dualFunctor.map ε.hom.op) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π'
          ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom := by
    have step1 : FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullback π').map ε.hom).op =
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso π' E').hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullback π').map ε.hom).op :=
      (Iso.inv_hom_id_assoc _ _).symm
    have step2 : (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso π' E').hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullback π').map ε.hom).op =
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.dualFunctor.map ε.hom.op) ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso π'
            ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom :=
      (congrArg (fun η => (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫ η) hnat).symm
    exact step1.trans step2
  have key : ((FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
        (FiniteLocallyFreeSheaf.pullback π').map
          (FiniteLocallyFreeSheaf.dualFunctor.map ε.hom.op) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π'
          ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π'
          ((FiniteLocallyFreeSheaf.pullback g).obj E)).inv ≫
        (FiniteLocallyFreeSheaf.pullback π').map (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv =
      (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
        (FiniteLocallyFreeSheaf.pullback π').map
          (FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm).inv := by
    have d1 : ((FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.dualFunctor.map ε.hom.op) ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso π'
            ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom) ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso π'
            ((FiniteLocallyFreeSheaf.pullback g).obj E)).inv ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv =
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.dualFunctor.map ε.hom.op) ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso π'
            ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso π'
            ((FiniteLocallyFreeSheaf.pullback g).obj E)).inv ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv :=
      (Category.assoc _ _ _).trans
        (congrArg (fun η => (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫ η)
          (Category.assoc _ _ _))
    have d2 : (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.dualFunctor.map ε.hom.op) ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso π'
            ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso π'
            ((FiniteLocallyFreeSheaf.pullback g).obj E)).inv ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv =
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.dualFunctor.map ε.hom.op) ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv :=
      congrArg (fun η => (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
        (FiniteLocallyFreeSheaf.pullback π').map
          (FiniteLocallyFreeSheaf.dualFunctor.map ε.hom.op) ≫ η)
        (Iso.hom_inv_id_assoc _ _)
    have d3 : (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.dualFunctor.map ε.hom.op) ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv =
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm).inv := by
      have m1 : (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.dualFunctor.map ε.hom.op) ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv =
          (FiniteLocallyFreeSheaf.pullback π').map
            (FiniteLocallyFreeSheaf.dualFunctor.map ε.hom.op ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv) :=
        (Functor.map_comp _ _ _).symm
      have m2 : FiniteLocallyFreeSheaf.dualFunctor.map ε.hom.op ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv =
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).hom ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv :=
        congrArg (· ≫ (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv) (by
          rw [CategoryTheory.Functor.mapIso_hom, Iso.op_hom])
      have m3 : (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).hom ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv =
          (FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm).inv :=
        (congrArg (· ≫ (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv)
          (Iso.symm_inv (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op))).trans
            (Iso.trans_inv (FiniteLocallyFreeSheaf.pullbackDualIso g E)
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm).symm
      exact congrArg (fun η => (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫ η)
        (m1.trans (congrArg (FiniteLocallyFreeSheaf.pullback π').map (m2.trans m3)))
    exact (d1.trans d2).trans d3
  exact (congrArg (fun η => η ≫
    (FiniteLocallyFreeSheaf.pullbackDualIso π'
      ((FiniteLocallyFreeSheaf.pullback g).obj E)).inv ≫
    (FiniteLocallyFreeSheaf.pullback π').map
      (FiniteLocallyFreeSheaf.pullbackDualIso g E).inv) h2).trans key

end HodgeAtoms.Stack
