module

public import TauCeti.Geometry.Toric.Algebraic.Regular
public import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive
public import TauCeti.Geometry.Toric.Algebraic.Ray.Face
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Sums of primitive generators

A cone spanned by independent primitive lattice vectors has these vectors as its primitive
generators. If the cone is regular, the sum of some of them is primitive.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {n : ι → N} {σ : PointedCone ℝ V}

/-- Independent primitive lattice vectors are the primitive generators of their cone. -/
theorem primitiveGenerator_eq_of_hull (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    (hn : ∀ j, TauCeti.IsPrimitive (n j)) (hli : LinearIndependent ℝ fun j => i (n j))
    (hσn : σ = PointedCone.hull ℝ (Set.range fun j => i (n j))) (ρ : ToricRay σ) :
    primitiveGenerator hi hσ ρ = n (toricRayEquivOfLinearIndependent _ hli hσn ρ) :=
  (IsPrimitiveGenerator.eq_primitiveGenerator (isPrimitiveGenerator_iff.2
    ⟨(apply_mem_iff_toricRayEquivOfLinearIndependent _ hli hσn ρ _).2 rfl, hn _⟩) hi hσ).symm

/-- The sum of the primitive generators of a cone spanned by independent primitive lattice
vectors is the sum of these vectors. -/
theorem sum_primitiveGenerator_eq_of_hull [Fintype ι] (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ)
    (hn : ∀ j, TauCeti.IsPrimitive (n j)) (hli : LinearIndependent ℝ fun j => i (n j))
    (hσn : σ = PointedCone.hull ℝ (Set.range fun j => i (n j))) :
    ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ) hσ.fg, primitiveGenerator hi hσ ρ =
      ∑ j, n j := by
  refine Finset.sum_bij (fun ρ _ => toricRayEquivOfLinearIndependent _ hli hσn ρ)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => (Equiv.injective _) h) (fun j _ => ?_)
    fun ρ _ => primitiveGenerator_eq_of_hull hi hσ hn hli hσn ρ
  refine ⟨(toricRayEquivOfLinearIndependent _ hli hσn).symm j, ?_, Equiv.apply_symm_apply _ _⟩
  exact (ToricRay.mem_faceFinset _ _).2 (PointedCone.Face.isFaceOf _).le

/-- The sum of some of the independent primitive lattice vectors spanning a regular cone is
primitive. -/
theorem isPrimitive_sum_of_isRegularCone (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ)
    (hn : ∀ j, TauCeti.IsPrimitive (n j)) (hli : LinearIndependent ℝ fun j => i (n j))
    (hσn : σ = PointedCone.hull ℝ (Set.range fun j => i (n j))) {A : Finset ι}
    (hA : A.Nonempty) : TauCeti.IsPrimitive (∑ j ∈ A, n j) := by
  classical
  obtain ⟨j₀, hj₀⟩ := hA
  obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
  set e := toricRayEquivOfLinearIndependent _ hli hσn with he
  have hnb : ∀ j, n j = b (Sum.inl (e.symm j)) := by
    intro j
    rw [(hb (e.symm j)).eq_primitiveGenerator hi hσ.toIsToricCone,
      primitiveGenerator_eq_of_hull hi hσ.toIsToricCone hn hli hσn, ← he, Equiv.apply_symm_apply]
  refine TauCeti.isPrimitive_def.2 ⟨b.coord (Sum.inl (e.symm j₀)), ?_⟩
  rw [map_sum, Finset.sum_eq_single j₀ ?_ fun h => absurd hj₀ h]
  · rw [hnb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  · intro j _ hj
    rw [hnb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    intro h
    exact hj (e.symm.injective (Sum.inl_injective h)).symm

end HodgeAtoms
