module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- An equivariant Chow class of degree `w = v`, regarded as a class of degree `v`. -/
theorem exists_equivariantChowGroup_of_degree_eq (Z : AffineEquivariantDMStack k r) {w v : ℤ}
    (h : w = v) (y : EquivariantChowGroup Z w) :
    ∃ y' : EquivariantChowGroup Z v,
      ∀ (a : EdidinGrahamStablePair (K := k) r v Z.toStackOver.chowDimension)
        (ha : Z.toStackOver.chowDimension - w < (a.codim : ℤ)),
        y'.val a = rationalChowReindex (congrArg (fun n : ℤ => n + (a.pair.dimension : ℤ) - (r : ℤ)) h)
          (y.val ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩) := by
  subst h
  exact ⟨y, fun a ha => (rationalChowReindex_rfl _).symm⟩

/-- For an equivariant open immersion `j : Z ⟶ F` of nonempty stacks, a class `x` on `F` has a
restriction `y` to `Z`, whose value at every common stable pair is the restriction of the value
of `x`. -/
theorem exists_equivariantOpenRestriction {F Z : AffineEquivariantDMStack k r}
    (j : Z.action.action ⟶ F.action.action)
    (hj : representableOpenImmersion _ _
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action F.stack F.action j).left)
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X)) (v : ℤ) (x : EquivariantChowGroup F v) :
    ∃ y : EquivariantChowGroup Z v,
      ∀ (a : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension)
        (ha : Z.toStackOver.chowDimension - v < (a.codim : ℤ)),
        let b : EdidinGrahamStablePair (K := k) r v Z.toStackOver.chowDimension :=
          ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
        let m := stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action a.classifying
          F.stack F.action j
        ∀ hm : representableOpenImmersion _ _ m.left,
          openChowRestriction ((Z.comparisons v).mixedDM b) ((F.comparisons v).mixedDM a) m hm _
            (x.val a) = y.val b := by
  obtain ⟨hf, hd⟩ := representableOpenImmersion_flat_pure_zero _ hj
  obtain ⟨y, hy⟩ := exists_equivariantChowGroup_of_degree_eq Z (Int.add_zero v)
    (equivariantChowFlatPullback Z F j hf 0 hd v x)
  refine ⟨y, fun a ha hm => ?_⟩
  have ha' : Z.toStackOver.chowDimension - (v + ((0 : ℕ) : ℤ)) < (a.codim : ℤ) := by
    simpa using ha
  let b' : EdidinGrahamStablePair (K := k) r (v + ((0 : ℕ) : ℤ)) Z.toStackOver.chowDimension :=
    ⟨a.codim, ha', a.pair, a.classifying, a.classifies⟩
  obtain ⟨hmf, hmd⟩ := representableOpenImmersion_flat_pure_zero _ hm
  have h := equivariantChowFlatPullbackAtStablePair_eval Z F j hf 0 hd v hF hZ a ha'
    ((Z.comparisons (v + ((0 : ℕ) : ℤ))).mixedDM b') ((F.comparisons v).mixedDM a) hmf hmd x
  rw [← equivariantChowFlatPullback_atAnyStablePair Z F j hf 0 hd v hF hZ a ha',
    equivariantChowEval_apply, equivariantChowEval_apply] at h
  rw [hy ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩ ha', openChowRestriction_apply]
  exact ((congrArg (fun z => rationalChowReindex _ z) h).trans
    (rationalChowReindex_trans _ _ _)).symm

/-- For an equivariant open immersion `j : Z ⟶ F` of nonempty stacks, a class on `F` restricts to a
class on `Z` at every common stable pair as soon as it does so at one of them. -/
theorem openRestriction_val_eq_of_one_pair {F Z : AffineEquivariantDMStack k r}
    (j : Z.action.action ⟶ F.action.action)
    (hj : representableOpenImmersion _ _
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action F.stack F.action j).left)
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X)) (v : ℤ) (x : EquivariantChowGroup F v)
    (y : EquivariantChowGroup Z v)
    (a₀ : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension)
    (h₀ : Z.toStackOver.chowDimension - v < (a₀.codim : ℤ))
    (hm₀ : representableOpenImmersion _ _ (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action
      a₀.classifying F.stack F.action j).left)
    (h : openChowRestriction
        ((Z.comparisons v).mixedDM ⟨a₀.codim, h₀, a₀.pair, a₀.classifying, a₀.classifies⟩)
        ((F.comparisons v).mixedDM a₀) (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action
          a₀.classifying F.stack F.action j) hm₀ _ (x.val a₀) =
      y.val ⟨a₀.codim, h₀, a₀.pair, a₀.classifying, a₀.classifies⟩)
    (a : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension)
    (ha : Z.toStackOver.chowDimension - v < (a.codim : ℤ))
    (hm : representableOpenImmersion _ _ (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action
      a.classifying F.stack F.action j).left) :
    openChowRestriction
        ((Z.comparisons v).mixedDM ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩)
        ((F.comparisons v).mixedDM a) (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action
          a.classifying F.stack F.action j) hm _ (x.val a) =
      y.val ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩ := by
  obtain ⟨y', hy'⟩ := exists_equivariantOpenRestriction j hj hF hZ v x
  have he : y' = y := (equivariantChowEval_bijective Z v hZ
    ⟨a₀.codim, h₀, a₀.pair, a₀.classifying, a₀.classifies⟩).1 ((hy' a₀ h₀ hm₀).symm.trans h)
  exact (hy' a ha hm).trans (congrArg (fun z : EquivariantChowGroup Z v => z.val _) he)

end HodgeAtoms.Stack
