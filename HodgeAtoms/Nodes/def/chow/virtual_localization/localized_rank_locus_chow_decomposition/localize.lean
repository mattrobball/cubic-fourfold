module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.algebra
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback_indep_aux
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap_public.equivariantChowProperCap
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum BigOperators

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "CHT" X:max => (equivariantChowTotalModule X : Type _)

/-- If total equivariant proper pushforwards admit linear splitting projections over a finite
set of ranks whose complement has no geometric points, then the character-localized direct sum
map is bijective. -/
theorem bijective_localizedPushforward_of_splitting (F : AffineEquivariantDMStack k r)
    (Z : ℕ → AffineEquivariantDMStack k r) (f : ∀ s, (Z s).action.action ⟶ F.action.action)
    (hf : ∀ s, IsProperMorphismDMStacks (Z s).isDM F.isDM
      (coherentActionUnderlyingMap Tgrp (Z s).stack (Z s).action F.stack F.action (f s)))
    (A : Finset ℕ) (hA : ∀ s ∉ A, ¬ Nonempty (GeometricPoint (Z s).toStackOver.X))
    (P : ∀ s, CHT F →ₗ[ℚ] CHT (Z s))
    (h1 : ∀ s ∈ A, ∀ z, P s (equivariantChowTotalMap (Z s) F id
      (equivariantChowPushforward (Z s) F (f s) (hf s)) z) = z)
    (h2 : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → ∀ z, P s (equivariantChowTotalMap (Z t) F id
      (equivariantChowPushforward (Z t) F (f t) (hf t)) z) = 0)
    (h3 : ∀ x, ∑ s ∈ A, equivariantChowTotalMap (Z s) F id
      (equivariantChowPushforward (Z s) F (f s) (hf s)) (P s x) = x) :
    Function.Bijective (DirectSum.toModule (Localization (equivariantChowDenominators.{u} r)) ℕ
      (LocalizedEquivariantChow F)
      (fun s => localizedEquivariantChowPushforward (Z s) F (f s) (hf s))) := by
  classical
  let push := fun s => equivariantChowTotalMap (Z s) F id
    (equivariantChowPushforward (Z s) F (f s) (hf s))
  have hcap : ∀ s (a : EquivariantChowCoefficients.{u} r) (z : CHT (Z s)),
      equivariantOpCap F (equivariantChowCoefficientMap F a) (push s z) =
        push s (equivariantOpCap (Z s) (equivariantChowCoefficientMap (Z s) a) z) := by
    intro s a z
    have h := equivariantChowProperCap (Z s) F (f s) (hf s) (equivariantChowCoefficientMap F a) z
    rw [equivariantChowCoefficientMap_pullback (Z s) F (f s) a] at h
    exact h
  have hsub : ∀ s ∉ A, Subsingleton (CHT (Z s)) := fun s hs =>
    HodgeAtoms.equivariantChowTotalModule_subsingleton (Z s) (hA s hs)
  have hP : ∀ s (a : EquivariantChowCoefficients.{u} r) (x : CHT F),
      P s (equivariantOpCap F (equivariantChowCoefficientMap F a) x) =
        equivariantOpCap (Z s) (equivariantChowCoefficientMap (Z s) a) (P s x) := by
    intro s a x
    by_cases hs : s ∈ A
    · conv_lhs => rw [← h3 x]
      rw [map_sum, map_sum, Finset.sum_eq_single s]
      · exact (congrArg (P s) (hcap s a _)).trans (h1 s hs _)
      · intro t ht hts
        exact (congrArg (P s) (hcap t a _)).trans (h2 s hs t ht (Ne.symm hts) _)
      · exact fun h => absurd hs h
    · exact @Subsingleton.elim _ (hsub s hs) _ _
  let PL : ∀ s, LocalizedEquivariantChow F →ₗ[Localization (equivariantChowDenominators.{u} r)]
      LocalizedEquivariantChow (Z s) := fun s =>
    letI := Module.compHom (CHT F)
      ((equivariantOpCap F).comp (equivariantChowCoefficientMap F)).toRingHom
    letI := Module.compHom (CHT (Z s))
      ((equivariantOpCap (Z s)).comp (equivariantChowCoefficientMap (Z s))).toRingHom
    LocalizedEquivariantChow.baseChange F (Z s)
      { toFun := P s, map_add' := (P s).map_add, map_smul' := fun a x => hP s a x }
  have hPL : ∀ s b x, PL s (LocalizedEquivariantChow.tmul F b x) =
      LocalizedEquivariantChow.tmul (Z s) b (P s x) := fun s b x =>
    LocalizedEquivariantChow.baseChange_tmul F (Z s) _ b x
  have hsum : ∀ (b : Localization (equivariantChowDenominators.{u} r)) (S : Finset ℕ)
      (g : ℕ → CHT F), ∑ s ∈ S, LocalizedEquivariantChow.tmul F b (g s) =
        LocalizedEquivariantChow.tmul F b (∑ s ∈ S, g s) := by
    intro b S g
    induction S using Finset.induction_on with
    | empty => simpa using (LocalizedEquivariantChow.tmul_zero F b).symm
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, LocalizedEquivariantChow.tmul_add]
  refine HodgeAtoms.bijective_directSum_toModule_of_finite_support A _ PL ?_ ?_ ?_ ?_
  · intro s hs
    refine LinearMap.ext fun z => ?_
    induction z using LocalizedEquivariantChow.inductionOn with
    | tmul b x =>
      rw [LinearMap.comp_apply, localizedEquivariantChowPushforward_tmul, hPL, h1 s hs]
      rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  · intro s hs t ht hst
    refine LinearMap.ext fun z => ?_
    induction z using LocalizedEquivariantChow.inductionOn with
    | tmul b x =>
      rw [LinearMap.comp_apply, localizedEquivariantChowPushforward_tmul, hPL, h2 s hs t ht hst,
        LocalizedEquivariantChow.tmul_zero]
      rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  · intro s hs
    have := hsub s hs
    have h0 : ∀ z : LocalizedEquivariantChow (Z s), z = 0 := by
      intro z
      induction z using LocalizedEquivariantChow.inductionOn with
      | tmul b x => rw [Subsingleton.elim x 0, LocalizedEquivariantChow.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩
  · intro z
    induction z using LocalizedEquivariantChow.inductionOn with
    | tmul b x =>
      simp only [hPL, localizedEquivariantChowPushforward_tmul]
      rw [hsum, h3]
    | add x y hx hy =>
      simp only [map_add, Finset.sum_add_distrib]
      rw [hx, hy]

end HodgeAtoms.Stack
