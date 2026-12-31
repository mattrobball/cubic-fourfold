module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.flat_torsor
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.api

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.uniqueness.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.torsor_compat.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.mixed_dimension_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_induced.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

/-- A flat map between mixed spaces over the change of group computes homological restriction:
the value of the restricted class is the flat pullback of the value of the class. -/
theorem equivariantChowRestriction_eval_flat (ρ : T ⟶ T) (X : AffineEquivariantDMStack ℂ 1)
    (cX : X.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
      (stackActionQuotientSliceStack T X.stack X.action).val).action)
    (hcX : IsTorsorQuotientCoconeEvaluationId T X.stack
      (stackActionQuotientSliceStack T X.stack X.action) X.action cX (𝟙 _))
    (j : ℤ) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hY : Nonempty (GeometricPoint (X.restrictGroup ρ).toStackOver.X))
    (a : EdidinGrahamStablePair (K := ℂ) 1 j (X.restrictGroup ρ).toStackOver.chowDimension)
    (b : EdidinGrahamStablePair (K := ℂ) 1 j X.toStackOver.chowDimension)
    (q : StackOver.Hom (a.mixed (qMap (X.restrictGroup ρ))) (b.mixed (qMap X)))
    (hq : IsFlatMorphismDMStacks q.left) (s : ℕ) (dq : IsPureRelativeDimensionDMStacks q.left s)
    (hs : b.pair.dimension + s = a.pair.dimension)
    (cell : Nonempty ((q.left ≫ (b.toQuotient (qMap X)).left :
        (a.mixed (qMap (X.restrictGroup ρ))).X.toSchPseudofunctor ⟶
          (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor) ≅
      (a.toQuotient (qMap (X.restrictGroup ρ))).left ≫
        (stackActionQuotientChangeGroupMap T ρ X.stack X.action cX).left))
    (x : EquivariantChowGroup X j) :
    HEq (equivariantChowEval (X.restrictGroup ρ) j hY a
        (equivariantChowHomologicalRestriction ρ X j x))
      (rationalChowFlatPullback (((X.restrictGroup ρ).comparisons j).mixedDM a)
        ((X.comparisons j).mixedDM b) q hq s dq _ (equivariantChowEval X j hX b x)) := by
  have hd : j + (a.pair.dimension : ℤ) - (1 : ℕ) =
      j + (b.pair.dimension : ℤ) - (1 : ℕ) + (s : ℤ) := by omega
  by_cases hp : 0 < a.codim
  · obtain ⟨w, hW, e, he, hi⟩ := exists_inducedTest_of_pos_codim ρ X
      (EquivariantChowTest.mk (X.restrictGroup ρ) (𝟙 (X.restrictGroup ρ).action.action)) j a hY hp
    obtain ⟨τ⟩ := equivariantChowInducedTest_triangle ρ X j cX hcX a w e hi
    let M := a.mixed (qMap (X.restrictGroup ρ))
    let hM := ((X.restrictGroup ρ).comparisons j).mixedDM a
    obtain ⟨hf, df, hflat⟩ := equivariantChowEval_flat_torsorComp X j hX b w.source hW w.hom
      hM e he q hq s dq ⟨(e.left ◁ᵢ cell.some) ≪≫ τ⟩
    obtain ⟨hg, dg, htest⟩ := bigJFixed_induced_eq ρ X j a hY w hW e he hi
    have ht := (htest x _).mp rfl
    rw [equivariantChowInducedTestComparison_eq_trans, LinearEquiv.trans_apply] at ht
    have hq' := hflat x
    have shift (r t : ℕ) (h : r = t)
        (dr : IsPureRelativeDimensionDMStacks
          (coherentActionUnderlyingMap T w.source.stack w.source.action X.stack X.action w.hom).left r)
        (dt : IsPureRelativeDimensionDMStacks
          (coherentActionUnderlyingMap T w.source.stack w.source.action X.stack X.action w.hom).left t) :
        HEq (equivariantChowFlatPullback w.source X w.hom hf r dr j x)
          (equivariantChowFlatPullback w.source X w.hom hg t dt j x) := by
      subst t
      rfl
    have cancel (k l : ℤ) (h : k = l) (y : rationalChowGroup M.X k)
        (z : rationalChowGroup M.X l)
        (hy : HEq (torsorComp w.source M hM hW e he k y)
          (torsorComp w.source M hM hW e he l z)) : HEq y z := by
      subst l
      exact heq_of_eq ((torsorComp w.source M hM hW e he k).injective (eq_of_heq hy))
    exact cancel _ _ hd _ _ (ht.trans ((shift _ _ hs df dg).symm.trans hq'.symm))
  · have ha := a.stableRange
    have hsub := mixedSpace_rationalChowGroup_subsingleton_of_gt (X.restrictGroup ρ) hY a
      (j + (a.pair.dimension : ℤ) - (1 : ℕ)) (by omega)
    have uniq {k l : ℤ} (h : k = l) (u : rationalChowGroup (a.mixed (qMap (X.restrictGroup ρ))).X k)
        (v : rationalChowGroup (a.mixed (qMap (X.restrictGroup ρ))).X l)
        (hu : Subsingleton (rationalChowGroup (a.mixed (qMap (X.restrictGroup ρ))).X k)) :
        HEq u v := by
      subst l
      exact heq_of_eq (hu.elim _ _)
    exact uniq hd _ _ hsub

end HodgeAtoms.Stack
