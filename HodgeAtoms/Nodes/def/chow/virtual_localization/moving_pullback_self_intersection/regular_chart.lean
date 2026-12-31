module

public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra.param_mem_nonZeroDivisors_of_saturation
public import Mathlib.AlgebraicGeometry.Scheme

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A chart of a family over the centre on which the parameter is regular annihilates
the saturated ideal. This remains true after any restriction, including to the fibre
where the parameter vanishes. -/
theorem saturation_zero_of_regular_chart {R : Type u} [CommRing R] (J K : Ideal R)
    {P Q : Scheme.{u}} (g : P ⟶ Spec (CommRingCat.of (extendedReesAlgebra J)))
    (hK : ∀ x ∈ K, g.appTop ((Scheme.ΓSpecIso _).inv
      (algebraMap R (extendedReesAlgebra J) x)) = 0)
    (ht : g.appTop ((Scheme.ΓSpecIso _).inv (extendedReesAlgebra.param J)) ∈
      nonZeroDivisors Γ(P, ⊤))
    (f : Q ⟶ P) (z : extendedReesAlgebra J)
    (hz : z ∈ (⨆ n : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) K).colon
      {extendedReesAlgebra.param J ^ n})) :
    (f ≫ g).appTop ((Scheme.ΓSpecIso _).inv z) = 0 := by
  let φ : extendedReesAlgebra J →+* Γ(P, ⊤) :=
    ((Scheme.ΓSpecIso _).inv ≫ g.appTop).hom
  have hk : Ideal.map (algebraMap R (extendedReesAlgebra J)) K ≤ RingHom.ker φ :=
    Ideal.map_le_iff_le_comap.mpr fun x hx => RingHom.mem_ker.mpr (hK x hx)
  have hsat : (⨆ n : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) K).colon
      {extendedReesAlgebra.param J ^ n}) ≤ RingHom.ker φ := by
    refine iSup_le fun n x hx => RingHom.mem_ker.mpr ?_
    have he : φ (x * extendedReesAlgebra.param J ^ n) = 0 :=
      RingHom.mem_ker.mp (hk (Submodule.mem_colon_singleton.mp hx))
    rw [map_mul, map_pow] at he
    have hr : φ (extendedReesAlgebra.param J) ∈ nonZeroDivisors Γ(P, ⊤) := ht
    exact (mem_nonZeroDivisors_iff.mp ((nonZeroDivisors _).pow_mem hr n)).2 _ he
  rw [Scheme.Hom.comp_appTop]
  change f.appTop (φ z) = 0
  rw [RingHom.mem_ker.mp (hsat hz), map_zero]

end HodgeAtoms.Stack
