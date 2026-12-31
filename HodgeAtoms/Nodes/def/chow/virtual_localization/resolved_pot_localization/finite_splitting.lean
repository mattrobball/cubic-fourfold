module

public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.algebra
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap_public.equivariantChowProperCap
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum BigOperators

namespace HodgeAtoms.Stack

universe u v

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "CHT" X:max => (equivariantChowTotalModule X : Type _)

/-- A splitting in each degree gives a decomposition after character localization.
The projections need only be rational linear in each degree. Compatibility with the
coefficient action follows from the projection formula for the inclusions. -/
theorem bijective_localizedPushforward_of_finite_degree_splitting
    {I : Type v} [DecidableEq I] [Fintype I] (F : AffineEquivariantDMStack k r)
    (Z : I → AffineEquivariantDMStack k r) (f : ∀ s, (Z s).action.action ⟶ F.action.action)
    (hf : ∀ s, IsProperMorphismDMStacks (Z s).isDM F.isDM
      (coherentActionUnderlyingMap Tgrp (Z s).stack (Z s).action F.stack F.action (f s)))
    (split : ∀ i : ℤ, ∃ p : ∀ s, EquivariantChowGroup F i →ₗ[ℚ] EquivariantChowGroup (Z s) i,
      (∀ s z, p s (equivariantChowPushforward (Z s) F (f s) (hf s) i z) = z) ∧
      (∀ s t, s ≠ t → ∀ z, p s (equivariantChowPushforward (Z t) F (f t) (hf t) i z) = 0) ∧
      ∀ x, ∑ s, equivariantChowPushforward (Z s) F (f s) (hf s) i (p s x) = x) :
    Function.Bijective (DirectSum.toModule (Localization (equivariantChowDenominators.{u} r)) I
      (LocalizedEquivariantChow F)
      (fun s => localizedEquivariantChowPushforward (Z s) F (f s) (hf s))) := by
  classical
  choose p p1 p2 p3 using split
  let q := fun s => equivariantChowPushforward (Z s) F (f s) (hf s)
  let P := fun s => equivariantChowTotalMap F (Z s) id (fun i => p i s)
  let push := fun s => equivariantChowTotalMap (Z s) F id (q s)
  have hom_ext : ∀ (X W : AffineEquivariantDMStack k r) (g h : CHT X →ₗ[ℚ] CHT W)
      (H : ∀ (i : ℤ) (y : EquivariantChowGroup X i),
        g (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup X v) i y) =
          h (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup X v) i y))
      (x : CHT X), g x = h x := fun X W g h H x =>
    LinearMap.congr_fun (DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun y => H i y) x
  have comp_lof : ∀ (X Y W : AffineEquivariantDMStack k r)
      (g : ∀ i, EquivariantChowGroup X i →ₗ[ℚ] EquivariantChowGroup Y i)
      (h : ∀ i, EquivariantChowGroup Y i →ₗ[ℚ] EquivariantChowGroup W i)
      (i : ℤ) (y : EquivariantChowGroup X i),
      equivariantChowTotalMap Y W id h (equivariantChowTotalMap X Y id g
          (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup X v) i y)) =
        DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup W v) i (h i (g i y)) :=
    fun X Y W g h i y =>
      (congrArg (equivariantChowTotalMap Y W id h)
        (equivariantChowTotalMap_lof X Y id g i y)).trans
        (equivariantChowTotalMap_lof Y W id h i (g i y))
  have h1 : ∀ s z, P s (push s z) = z := by
    intro s z
    exact hom_ext (Z s) (Z s) ((P s).comp (push s)) LinearMap.id
      (fun i y => (comp_lof (Z s) F (Z s) (q s) (fun i => p i s) i y).trans
        (congrArg _ (p1 i s y))) z
  have h2 : ∀ s t, s ≠ t → ∀ z, P s (push t z) = 0 := by
    intro s t hst z
    exact hom_ext (Z t) (Z s) ((P s).comp (push t)) 0
      (fun i y => (comp_lof (Z t) F (Z s) (q t) (fun i => p i s) i y).trans
        ((congrArg _ (p2 i s t hst y)).trans (map_zero _))) z
  have h3 : ∀ x, ∑ s, push s (P s x) = x := by
    intro x
    have key := hom_ext F F (∑ s, (push s).comp (P s)) LinearMap.id
      (fun i y =>
        (LinearMap.sum_apply Finset.univ (fun s => (push s).comp (P s))
          (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup F v) i y)).trans
          ((Finset.sum_congr rfl fun s _ =>
              comp_lof F (Z s) F (fun i => p i s) (q s) i y).trans
            ((map_sum (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup F v) i) _
              Finset.univ).symm.trans (congrArg _ (p3 i y))))) x
    exact (LinearMap.sum_apply Finset.univ (fun s => (push s).comp (P s)) x).symm.trans key
  have hcap : ∀ s (a : EquivariantChowCoefficients.{u} r) (z : CHT (Z s)),
      equivariantOpCap F (equivariantChowCoefficientMap F a) (push s z) =
        push s (equivariantOpCap (Z s) (equivariantChowCoefficientMap (Z s) a) z) := by
    intro s a z
    have h := equivariantChowProperCap (Z s) F (f s) (hf s) (equivariantChowCoefficientMap F a) z
    rw [equivariantChowCoefficientMap_pullback (Z s) F (f s) a] at h
    exact h
  have hP : ∀ s (a : EquivariantChowCoefficients.{u} r) (x : CHT F),
      P s (equivariantOpCap F (equivariantChowCoefficientMap F a) x) =
        equivariantOpCap (Z s) (equivariantChowCoefficientMap (Z s) a) (P s x) := by
    intro s a x
    conv_lhs => rw [← h3 x]
    rw [map_sum, map_sum, Finset.sum_eq_single s]
    · exact (congrArg (P s) (hcap s a _)).trans (h1 s _)
    · intro t _ hts
      exact (congrArg (P s) (hcap t a _)).trans (h2 s t (Ne.symm hts) _)
    · exact fun h => absurd (Finset.mem_univ s) h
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
  have hsum : ∀ (b : Localization (equivariantChowDenominators.{u} r)) (S : Finset I)
      (g : I → CHT F), ∑ s ∈ S, LocalizedEquivariantChow.tmul F b (g s) =
        LocalizedEquivariantChow.tmul F b (∑ s ∈ S, g s) := by
    intro b S g
    induction S using Finset.induction_on with
    | empty => simpa using (LocalizedEquivariantChow.tmul_zero F b).symm
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, LocalizedEquivariantChow.tmul_add]
  dsimp only [push, q] at h1 h2 h3
  refine HodgeAtoms.bijective_directSum_toModule_of_finite_support Finset.univ _ PL ?_ ?_ ?_ ?_
  · intro s hs
    refine LinearMap.ext fun z => ?_
    induction z using LocalizedEquivariantChow.inductionOn with
    | tmul b x =>
      rw [LinearMap.comp_apply, localizedEquivariantChowPushforward_tmul, hPL, h1 s]
      rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  · intro s hs t ht hst
    refine LinearMap.ext fun z => ?_
    induction z using LocalizedEquivariantChow.inductionOn with
    | tmul b x =>
      rw [LinearMap.comp_apply, localizedEquivariantChowPushforward_tmul, hPL, h2 s t hst,
        LocalizedEquivariantChow.tmul_zero]
      rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  · exact fun s hs => (hs (Finset.mem_univ s)).elim
  · intro z
    induction z using LocalizedEquivariantChow.inductionOn with
    | tmul b x =>
      simp only [hPL, localizedEquivariantChowPushforward_tmul]
      rw [hsum, h3]
    | add x y hx hy =>
      simp only [map_add, Finset.sum_add_distrib]
      rw [hx, hy]

end HodgeAtoms.Stack
