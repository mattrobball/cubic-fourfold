module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_cap_commutes_character
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap
import HodgeAtoms.Nodes.«def».chow.equivariant_operational_chow_class_mem_ring
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

/-- The value of the coefficient map is pullback along the equivariant structure map
to the equivariant point of the value of the chosen coefficient comparison. -/
theorem equivariantChowCoefficientMap_val
    (X : AffineEquivariantDMStack k r) (a : EquivariantChowCoefficients.{u} r) :
    (equivariantChowCoefficientMap X a).val =
      equivariantChowFamilyPullback (equivariantChowToPoint X)
        ((equivariantChowCoefficientRing (k := k) (r := r)) a).val := by
  rfl

/-- The coefficient map sends a character generator to an operational class of
degree one: it lowers equivariant Chow homology degree by exactly one. -/
theorem equivariantChowCoefficientMap_characterGenerator_mem_class
    (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)).val ∈
      EquivariantOperationalChowClass X 1 := by
  rw [equivariantChowCoefficientMap_val, equivariantChowCoefficientRing_characterGenerator]
  generalize hCh : (equivariantChowChernClass (equivariantChowPoint (k := k) r)
    (stackFiniteLocallyFree_pullback
      (stackActionQuotientForget _ (equivariantChowPoint (k := k) r).stack
        (equivariantChowPoint (k := k) r).action).left
      (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)) 1).val = P'
  have hChern : P' ∈ EquivariantOperationalChowClass (equivariantChowPoint (k := k) r) 1 := by
    rw [← hCh]
    exact (equivariantChowChernClass _ _ 1).2
  refine Submodule.mem_inf.2 ⟨?_, Submodule.mem_pi.2 fun a' _ => ?_⟩
  · have hmemP : P' ∈ equivariantOperationalChowRing (equivariantChowPoint (k := k) r) := by
      rw [← hCh]
      exact equivariantOperationalChowClass_mem_ring _ _ (equivariantChowChernClass _ _ 1)
    have hring : equivariantChowFamilyPullback (equivariantChowToPoint X) P' ∈
        equivariantOperationalChowRing X :=
      equivariantChowFamilyPullback_mem _ ⟨P', hmemP⟩
    have hn := equivariantOperationalChow_isNatural X
      ⟨equivariantChowFamilyPullback (equivariantChowToPoint X) P', hring⟩
    exact (Classical.choose_spec (equivariantNaturalChowOperators_exists X) _).2 hn
  · rw [LinearMap.mem_homogeneousSubmodule, LinearMap.isHomogeneous_def]
    intro p x hx
    obtain ⟨v, rfl⟩ := hx
    have hpi := (Submodule.mem_inf.1 hChern).2
    have hpi := Submodule.mem_pi.1 hpi
      (EquivariantChowTest.mk a'.source (a'.hom ≫ equivariantChowToPoint X)) (Set.mem_univ _)
    have hHom := LinearMap.mem_homogeneousSubmodule.1 hpi
    exact LinearMap.isHomogeneous_def.1 hHom p _ (LinearMap.mem_range_self _ v)

end HodgeAtoms.Stack
