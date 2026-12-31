module

public meta import HodgeAtoms.Blueprint.Attr
import Hironaka.Scheme.Resolution.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.hc_projective_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_reach
public import Mathlib.AlgebraicGeometry.Birational.Birational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.Order.SuccPred.Fin
import Mathlib.Topology.ContinuousMap.Star

/-!
# Birational smooth projective varieties are connected by smooth blowups

The critical-path weak-factorization interface for the rational-fourfold induction.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Two smooth projective complex varieties that are birational over `ℂ` are connected by smooth
blowups and blowdowns through smooth projective complex varieties. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_reach"]
theorem projective_reach {X Y : SmoothProjectiveComplexVariety}
    (h : Scheme.BirationalOver X.over.hom Y.over.hom) : BlowupReach X Y := by
  classical
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨m, V, hIntegral, _, hSmooth, _, e₀, eLast, _, _, _, _, _, _, _, _,
      hSteps, _, _, _, hStages⟩ :=
    weakFactorization (X₁ := X.over) (X₂ := Y.over) φ hφ ⊥ bot_le
  let point : AlgScheme ℂ := AlgScheme.ofHom (𝟙 (Spec (CommRingCat.of ℂ))) {} inferInstance
  have hPoint : IsProjective point.hom := complexSpecIdentity_isProjective
  have hProjective (j : Fin (m + 1)) : IsProjective (V j).hom :=
    @hironakaGrothendieckProjectiveToHC point hPoint (V j).left (V j).hom
      (hStages ⟨projectiveToGrothendieckProjective X.over.hom,
        projectiveToGrothendieckProjective Y.over.hom⟩ j)
  let W (j : Fin (m + 1)) : SmoothProjectiveComplexVariety :=
    { scheme := (V j).left, structureMap := (V j).hom, isIntegral := hIntegral j,
      smooth := hSmooth j, projective := hProjective j }
  let e (j : Fin (m + 1)) : (W j).over ≅ V j :=
    Over.isoMk (Iso.refl _) (Category.id_comp _)
  have hReach (j : Fin (m + 1)) : BlowupReach X (W j) := by
    induction j using Fin.induction with
    | zero => exact Relation.ReflTransGen.single (Or.inl ⟨(eqToIso e₀).symm ≪≫ (e 0).symm⟩)
    | succ j ih =>
      apply Relation.ReflTransGen.tail ih
      rcases (hSteps j).2.2.2.2.2 with ⟨i, _, hi⟩ |
        ⟨C, b, hC, hs, _, _, _, hb, i, hi⟩ | ⟨C, b, hC, hs, _, _, _, hb, i, hi⟩
      · exact Or.inl ⟨Over.isoMk i hi⟩
      · refine Or.inr (Or.inr ⟨C, ?_, hs, ?_⟩)
        · rintro rfl
          exact hC Scheme.IdealSheafData.support_bot
        · have hw : i.hom ≫ (C.blowUpπ ≫ (V j.succ).hom) = (V j.castSucc).hom := by
            rw [← Category.assoc, hi, hb]
          exact ⟨(Over.isoMk (f := (W j.castSucc).over)
            (g := Over.mk (C.blowUpπ ≫ (V j.succ).hom)) i hw).symm⟩
      · refine Or.inr (Or.inl ⟨C, ?_, hs, ?_⟩)
        · rintro rfl
          exact hC Scheme.IdealSheafData.support_bot
        · have hw : i.hom ≫ (C.blowUpπ ≫ (V j.castSucc).hom) = (V j.succ).hom := by
            rw [← Category.assoc, hi, hb]
          exact ⟨(Over.isoMk (f := (W j.succ).over)
            (g := Over.mk (C.blowUpπ ≫ (V j.castSucc).hom)) i hw).symm⟩
  exact Relation.ReflTransGen.tail (hReach (Fin.last m))
    (Or.inl ⟨e (Fin.last m) ≪≫ eqToIso eLast⟩)

end HodgeAtoms
