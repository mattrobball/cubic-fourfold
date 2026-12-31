module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor.whitney.algebra
import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor.whitney.cap
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.cap_algebra.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "toQ[" F ", " a "]" =>
  (EdidinGrahamStablePair.toQuotient a (stackActionQuotientForget Tgrp (F).stack (F).action)).left
local notation "cls[" F ", " N ", " s "]" =>
  (⟨(equivariantChowChernClass F N s).val,
    equivariantOperationalChowClass_mem_ring F (Nat.cast s : ℤ) (equivariantChowChernClass F N s)⟩ :
    equivariantOperationalChowRing F)

/-- The localized cap depends only on the cap on total equivariant Chow homology. -/
theorem localizedEquivariantChowCap_eq_of_opCap_eq (X : AffineEquivariantDMStack k r)
    (c d : equivariantOperationalChowRing X) (h : equivariantOpCap X c = equivariantOpCap X d) :
    localizedEquivariantChowCap X c = localizedEquivariantChowCap X d := by
  refine LinearMap.ext fun z => ?_
  induction z using LocalizedEquivariantChow.inductionOn with
  | tmul b x => rw [localizedEquivariantChowCap_tmul, localizedEquivariantChowCap_tmul, h]
  | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]

/-- The localized cap of the character-weight Euler factor is multiplicative in a bundle that is,
on every mixed quotient, an extension of the two others. -/
theorem localizedEquivariantChowCap_characterWeightEulerFactor_mul
    (F : AffineEquivariantDMStack k r)
    (E' E E'' : StackFiniteLocallyFreeModule (Quo[F]).X) (a b : ℕ)
    (hE' : ∀ (x : (Quo[F]).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E'.pullback x).rank t = a)
    (hE : ∀ (x : (Quo[F]).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = a + b)
    (hE'' : ∀ (x : (Quo[F]).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E''.pullback x).rank t = b)
    (hS : ∀ (v : ℤ) (a : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension),
      ∃ (f : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback toQ[F, a] E') ⟶
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback toQ[F, a] E))
        (g : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback toQ[F, a] E) ⟶
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback toQ[F, a] E''))
        (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact)
    (χ : ULift.{u} (Fin r) →₀ ℤ) :
    localizedEquivariantChowCap F (characterWeightEulerFactor F E (a + b) χ) =
      localizedEquivariantChowCap F (characterWeightEulerFactor F E' a χ) *
        localizedEquivariantChowCap F (characterWeightEulerFactor F E'' b χ) := by
  set t := localizedEquivariantChowCap F
    (equivariantChowCoefficientMap F (equivariantChowCharacterGenerator χ)) with ht
  have hfac (V : StackFiniteLocallyFreeModule (Quo[F]).X) (d : ℕ) :
      localizedEquivariantChowCap F (characterWeightEulerFactor F V d χ) =
        ∑ j ∈ Finset.range (d + 1), localizedEquivariantChowCap F cls[F, V, j] * t ^ (d - j) := by
    have e : characterWeightEulerFactor F V d χ = ∑ j ∈ Finset.range (d + 1),
        equivariantChowHomogeneousOperation F (j : ℤ) (equivariantChowChernClass F V j) *
          (equivariantChowCoefficientMap F (equivariantChowCharacterGenerator χ)) ^ (d - j) := by
      simp only [characterWeightEulerFactor]
    rw [e, localizedEquivariantChowCap_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [localizedEquivariantChowCap_mul, localizedEquivariantChowCap_pow,
      localizedEquivariantChowCap_homogeneousOperation]
  have hzero : localizedEquivariantChowCap F 0 = 0 := by
    simpa using localizedEquivariantChowCap_finset_sum F (∅ : Finset ℕ) (fun _ => 0)
  rw [hfac, hfac, hfac]
  refine twistedTopPolynomial_mul (fun j => localizedEquivariantChowCap F cls[F, E, j])
    (fun j => localizedEquivariantChowCap F cls[F, E', j])
    (fun j => localizedEquivariantChowCap F cls[F, E'', j]) t a b ?_ ?_ ?_ ?_
  · intro j
    have e : equivariantOpCap F cls[F, E, j] = equivariantOpCap F
        (∑ p ∈ Finset.antidiagonal j, cls[F, E', p.1] * cls[F, E'', p.2]) := by
      rw [map_sum]
      simp only [map_mul]
      exact equivariantOpCap_chernClass_whitney F E' E E'' a (a + b) b hE' hE hE'' hS j
    refine (localizedEquivariantChowCap_eq_of_opCap_eq F _ _ e).trans ?_
    rw [localizedEquivariantChowCap_finset_sum]
    exact Finset.sum_congr rfl fun p _ => localizedEquivariantChowCap_mul F _ _
  · intro i hi
    refine (localizedEquivariantChowCap_eq_of_opCap_eq F _ 0 ?_).trans hzero
    rw [map_zero]
    exact equivariantOpCap_chernClass_eq_zero_of_rank_lt F E' a i hE' hi
  · intro i hi
    refine (localizedEquivariantChowCap_eq_of_opCap_eq F _ 0 ?_).trans hzero
    rw [map_zero]
    exact equivariantOpCap_chernClass_eq_zero_of_rank_lt F E'' b i hE'' hi
  · intro i
    refine LinearMap.ext fun z => ?_
    rw [ht, mul_apply_eq_comp, mul_apply_eq_comp, localizedEquivariantChowCap_coefficientMap,
      localizedEquivariantChowCap_coefficientMap, map_smul]

end HodgeAtoms.Stack
