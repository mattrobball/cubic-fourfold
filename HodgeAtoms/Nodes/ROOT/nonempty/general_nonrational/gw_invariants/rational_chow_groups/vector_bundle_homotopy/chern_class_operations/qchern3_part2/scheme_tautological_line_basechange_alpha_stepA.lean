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
/-- First dual step of the scheme tautological line base-change computation:
dualizing the pullback-composition isomorphism and composing with the two
inverse dual pullback comparisons gives the inverse dual pullback comparison
for the composite followed by the inverse pullback-composition map on duals. -/
@[blueprint "scheme_tautological_line_basechange_alpha_step_a"]
theorem schemeTautologicalLineBaseChange_alphaStepA
    {P Q R : Scheme.{u}} (f : P ⟶ Q) (π : Q ⟶ R) (E : FiniteLocallyFreeSheaf R) :
    FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv ≫
        (FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv =
      (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).inv ≫
        (FiniteLocallyFreeSheaf.pullbackComp f π).inv.app (FiniteLocallyFreeSheaf.dual E) := by
  have step1 : FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv ≫
        (FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv =
      (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).inv ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv ≫
        (FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv :=
    (Iso.inv_hom_id_assoc _ _).symm
  have step1b : (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).inv ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv ≫
        (FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv =
      (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).inv ≫
        ((FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv ≫
        (FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv :=
    congrArg (fun η => (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).inv ≫ η)
      (Category.assoc _ _ _).symm
  have step2 : (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).inv ≫
        ((FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackComp f π).hom.app E).op) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv ≫
        (FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv =
      (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).inv ≫
        ((FiniteLocallyFreeSheaf.pullbackComp f π).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
          (FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso f
            ((FiniteLocallyFreeSheaf.pullback π).obj E)).hom) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv ≫
        (FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv :=
    congrArg (fun η => (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).inv ≫ η)
      (FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp_assoc f π E _)
  have step3 : (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).inv ≫
        ((FiniteLocallyFreeSheaf.pullbackComp f π).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
          (FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso f
            ((FiniteLocallyFreeSheaf.pullback π).obj E)).hom) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv ≫
        (FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv =
      (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).inv ≫
        (FiniteLocallyFreeSheaf.pullbackComp f π).inv.app (FiniteLocallyFreeSheaf.dual E) := by
    have e1 : (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).inv ≫
          ((FiniteLocallyFreeSheaf.pullbackComp f π).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
            (FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso f
              ((FiniteLocallyFreeSheaf.pullback π).obj E)).hom) ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso f
            ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv ≫
          (FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv =
        (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).inv ≫
          (FiniteLocallyFreeSheaf.pullbackComp f π).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
          (FiniteLocallyFreeSheaf.pullback f).map
            (𝟙 ((FiniteLocallyFreeSheaf.pullback π).obj E.dual)) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id]
    have e2 : (FiniteLocallyFreeSheaf.pullback f).map
          (𝟙 ((FiniteLocallyFreeSheaf.pullback π).obj E.dual)) =
        𝟙 ((FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E.dual)) :=
      CategoryTheory.Functor.map_id _ _
    exact e1.trans ((congrArg (fun η => (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).inv ≫
      (FiniteLocallyFreeSheaf.pullbackComp f π).inv.app (FiniteLocallyFreeSheaf.dual E) ≫ η)
      e2).trans (congrArg (fun η => (FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ π) E).inv ≫ η)
      (Category.comp_id _)))
  exact ((step1.trans step1b).trans step2).trans step3

end HodgeAtoms.Stack
