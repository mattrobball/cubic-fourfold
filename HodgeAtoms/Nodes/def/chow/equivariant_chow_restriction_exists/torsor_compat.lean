module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.chow_degree_transport
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
set_option quotPrecheck false in
local notation "Q" W:max => stackActionQuotient Tgrp (W).stack (W).action
set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget Tgrp (W).stack (W).action

/-- The comparison for a torus torsor with a chosen quotient equivalence. -/
def torsorComp (W : AffineEquivariantDMStack k r) (M : StackOver S)
    (hM : IsSeparatedDMFiniteType M) (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e : StackOver.Hom (Q W) M)
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence) (n : ℤ) :
    rationalChowGroup M.X n ≃ₗ[ℚ] EquivariantChowGroup W (n + r) :=
  Classical.choose (equivariantChowTorsorComparison_exists W M hM hW e he n)

/-- The mixed projections of a map of torsors form a Cartesian square. -/
theorem torsorComp_mixed_isTwoCartesian
    (W' W : AffineEquivariantDMStack k r) (M' M : StackOver S)
    (e' : StackOver.Hom (Q W') M') (he' : ∀ U : Scheme.{u}ᵒᵖ, (e'.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (e : StackOver.Hom (Q W) M) (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (f : W'.action.action ⟶ W.action.action) (π : StackOver.Hom M' M)
    (hsq : Nonempty (@Iso ((Q W').X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((stackActionQuotientMap Tgrp W'.stack W.stack W'.action W.action f).left.vcomp e.left)
      (e'.left.vcomp π.left)))
    {i l : ℤ} (a : EdidinGrahamStablePair (K := k) r i l) :
    IsTwoCartesian ((a.toQuotient (qMap W')).left.vcomp e'.left)
      (stackActionMixedQuotientMapAlong Tgrp W'.stack W'.action a.classifying W.stack W.action f).left
      π.left ((a.toQuotient (qMap W)).left.vcomp e.left) := by
  obtain ⟨_, _, hc, _⟩ := equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies
    W'.stack W.stack W'.action W.action W'.isDM W.isDM f
  obtain ⟨i⟩ := hsq
  have h : IsTwoCartesian e'.left
      (stackActionQuotientMap Tgrp W'.stack W.stack W'.action W.action f).left π.left e.left :=
    isTwoCartesian_of_isFiberwiseEquiv
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun U => he' (op U))
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun U => he (op U))
      i.inv.as fun U => ⟨i.hom.as.app U, congrArg (fun z => z.as.app U) i.inv_hom_id,
        congrArg (fun z => z.as.app U) i.hom_inv_id⟩
  exact isTwoCartesian_paste_left h (isTwoCartesian_swap hc) rfl rfl

/-- Evaluation of the torsor comparison at any sufficiently large pair. -/
theorem torsorComp_eval (W : AffineEquivariantDMStack k r) (M : StackOver S)
    (hM : IsSeparatedDMFiniteType M) (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e : StackOver.Hom (Q W) M)
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence) (n : ℤ)
    (a : EdidinGrahamStablePair (K := k) r (n + r) W.toStackOver.chowDimension)
    (ha : M.chowDimension - n < a.codim) :
    let p : StackOver.Hom (a.mixed (qMap W)) M := @CategoryStruct.comp (Over (schemeStack S)) _ (a.mixed (qMap W)).toOver (Q W).toOver M.toOver (a.toQuotient (qMap W)) e
    ∃ (hf : IsFlatMorphismDMStacks p.left)
      (hd : IsPureRelativeDimensionDMStacks p.left a.pair.dimension),
      ∀ x : rationalChowGroup M.X n,
        equivariantChowEval W (n + r) hW a (torsorComp W M hM hW e he n x) =
          rationalChowReindex (by omega : n + (a.pair.dimension : ℤ) = n + r + a.pair.dimension - r)
            (rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a) hM p hf
              a.pair.dimension hd n x) := by
  obtain ⟨hf, hd, H⟩ :=
    Classical.choose_spec (equivariantChowTorsorComparison_exists W M hM hW e he n) a ha
  exact ⟨hf, hd, fun x => LinearMap.congr_fun H x⟩

variable (W' W : AffineEquivariantDMStack k r) (M' M : StackOver (Spec (CommRingCat.of k)))
    (hM' : IsSeparatedDMFiniteType M') (hM : IsSeparatedDMFiniteType M)
    (hW' : Nonempty (GeometricPoint W'.toStackOver.X))
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e' : StackOver.Hom (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) W'.stack W'.action) M') (he' : ∀ U : Scheme.{u}ᵒᵖ, (e'.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (e : StackOver.Hom (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) W.stack W.action) M) (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (f : W'.action.action ⟶ W.action.action) (π : StackOver.Hom M' M)

/-- The torsor comparison commutes with proper pushforward. -/
theorem torsorComp_properPushforward
    (hf : IsProperMorphismDMStacks W'.isDM W.isDM
      (coherentActionUnderlyingMap Tgrp W'.stack W'.action W.stack W.action f))
    (hp : IsProperMorphismDMStacks hM' hM π)
    (hsq : Nonempty (@Iso ((Q W').X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((stackActionQuotientMap Tgrp W'.stack W.stack W'.action W.action f).left.vcomp e.left)
      (e'.left.vcomp π.left)))
    (n : ℤ) (x : rationalChowGroup M'.X n) :
    equivariantChowPushforward W' W f hf (n + r) (torsorComp W' M' hM' hW' e' he' n x) =
      torsorComp W M hM hW e he n (chowProperPushforward k n hM' hM π hp x) := by
  obtain ⟨a, ha⟩ := exists_stablePair_codim_gt (k := k) (r := r) (n + r)
    W'.toStackOver.chowDimension
    (max (W.toStackOver.chowDimension - (n + r)) (max (M.chowDimension - n) (M'.chowDimension - n)))
  have hb : W.toStackOver.chowDimension - (n + r) < a.codim := by omega
  let b : EdidinGrahamStablePair (K := k) r (n + r) W.toStackOver.chowDimension :=
    ⟨a.codim, hb, a.pair, a.classifying, a.classifies⟩
  obtain ⟨hu, du, Hu⟩ := torsorComp_eval W' M' hM' hW' e' he' n a (by omega)
  obtain ⟨hv, dv, Hv⟩ := torsorComp_eval W M hM hW e he n b (by change _ < (a.codim : ℤ); omega)
  obtain ⟨hA, hB, _, hproper, _⟩ := equivariantChow_mixedFunctoriality a.pair a.classifying
    a.classifies W'.stack W.stack W'.action W.action W'.isDM W.isDM f
  have hm := hproper hA hB hf
  have hcart := torsorComp_mixed_isTwoCartesian W' W M' M e' he' e he f π hsq a
  have H := chowProperPushforward_flatPullback_of_isTwoCartesian hM' hM hB hA π hp
    (@CategoryStruct.comp (Over (schemeStack S)) _ (a.mixed (qMap W)).toOver (Q W).toOver M.toOver (a.toQuotient (qMap W)) e) hv a.pair.dimension dv (@CategoryStruct.comp (Over (schemeStack S)) _ (a.mixed (qMap W')).toOver (Q W').toOver M'.toOver (a.toQuotient (qMap W')) e')
    hu du _ hm hcart n
  apply (equivariantChowEval W (n + r) hW b).injective
  rw [equivariantChowPushforward_atAnyStablePair W' W f hf (n + r) hW' hW a hb,
    equivariantChowPushforwardAtStablePair_eval W' W f hf (n + r) hW' hW a hb hA hB hm,
    Hu, Hv]
  erw [chowProperPushforward_reindex]
  exact congrArg (rationalChowReindex (X := (b.mixed (qMap W)).X)
    (show n + (a.pair.dimension : ℤ) = n + r + a.pair.dimension - r by omega))
    (LinearMap.congr_fun H x).symm

/-- Flat pullback of pure relative dimension commutes with torsor comparison in total Chow. -/
theorem torsorComp_flatPullback
    (hf : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp W'.stack W'.action W.stack W.action f).left)
    (d : ℕ) (df : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp W'.stack W'.action W.stack W.action f).left d)
    (hp : IsFlatMorphismDMStacks π.left) (dp : IsPureRelativeDimensionDMStacks π.left d)
    (hsq : Nonempty (@Iso ((Q W').X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((stackActionQuotientMap Tgrp W'.stack W.stack W'.action W.action f).left.vcomp e.left)
      (e'.left.vcomp π.left)))
    (n : ℤ) (x : rationalChowGroup M.X n) :
    equivariantChowTotalFlat (k := k) (r := r) W' W f hf d df
      (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup W v) (n + r)
        (torsorComp W M hM hW e he n x)) =
    DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup W' v) (n + d + r)
      (torsorComp W' M' hM' hW' e' he' (n + d)
        (rationalChowFlatPullback hM' hM π hp d dp n x)) := by
  obtain ⟨a, ha⟩ := exists_stablePair_codim_gt (k := k) (r := r) (n + r)
    W.toStackOver.chowDimension (max (W'.toStackOver.chowDimension - (n + r + d))
      (max (M.chowDimension - n) (M'.chowDimension - (n + d))))
  have hb : W'.toStackOver.chowDimension - (n + r + d) < a.codim := by omega
  have hc : W'.toStackOver.chowDimension - (n + d + r) < a.codim := by omega
  let b : EdidinGrahamStablePair (K := k) r (n + d + r) W'.toStackOver.chowDimension :=
    ⟨a.codim, hc, a.pair, a.classifying, a.classifies⟩
  obtain ⟨hu, du, Hu⟩ := torsorComp_eval W' M' hM' hW' e' he' (n + d) b
    (by change _ < (a.codim : ℤ); omega)
  obtain ⟨hv, dv, Hv⟩ := torsorComp_eval W M hM hW e he n a (by omega)
  obtain ⟨hA, hB, _, _, hflat, _⟩ := equivariantChow_mixedFunctoriality a.pair a.classifying
    a.classifies W'.stack W.stack W'.action W.action W'.isDM W.isDM f
  obtain ⟨hm, dm⟩ := hflat d hf df
  have hcart := torsorComp_mixed_isTwoCartesian W' W M' M e' he' e he f π hsq a
  have hA' : IsSeparatedDMFiniteType (b.mixed (qMap W')) := hA
  have H := rationalChowFlatPullback_square_comm hA' hM' hB hM (@CategoryStruct.comp (Over (schemeStack S)) _ (b.mixed (qMap W')).toOver (Q W').toOver M'.toOver (b.toQuotient (qMap W')) e')
    _ π (@CategoryStruct.comp (Over (schemeStack S)) _ (a.mixed (qMap W)).toOver (Q W).toOver M.toOver (a.toQuotient (qMap W)) e) hcart.twoCell.some b.pair.dimension d hu du hp dp hm dm hv dv n x
  rw [equivariantChowTotalFlat_lof]
  refine (lof_eq_lof_of_eval W' hW' (by omega : n + d + r = n + r + d)
    b hb _ _ ?_).symm
  rw [equivariantChowFlatPullback_atAnyStablePair W' W f hf d df (n + r) hW hW' a hb,
    equivariantChowFlatPullbackAtStablePair_eval W' W f hf d df (n + r) hW hW' a hb hA hB hm dm,
    Hu, Hv]
  erw [rationalChowFlatPullback_reindex]
  erw [H]
  erw [rationalChowReindex_trans_apply]
  erw [rationalChowReindex_trans_apply]
  erw [rationalChowReindex_trans_apply]
  exact rationalChowReindex_eq_proof _ _ _

end HodgeAtoms.Stack
