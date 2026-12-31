module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.iterated_projective_bundle
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.iterated_projective_bundle
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

theorem iteratedProjectiveBundleFormulaMap_single {K : Type u} [Field K]
    {Y Z : StackOver (Spec (CommRingCat.of K))}
    (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (r n : ℕ) (q : StackOver.Hom Z Y)
    (hf : IsFlatMorphismDMStacks q.left) (hd : IsPureRelativeDimensionDMStacks q.left (r*n))
    (H : Fin r → SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
    [∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) (H j)]
    (N : ℤ) (k : Fin r → Fin (n+1)) (u : ℤ)
    (hu : u = N - (r : ℤ) * ((n+1 : ℕ) : ℤ) + ∑ j, ((k j : ℕ) : ℤ))
    (x : rationalChowGroup Y.X u) :
    iteratedProjectiveBundleFormulaMap hY hZ r n q hf hd H N
        (Pi.single k (rationalChowReindex hu x)) =
      rationalChowReindex (by rw [hu]; push_cast; ring)
        (multiChernIter Z hZ H (fun j => (k j : ℕ)) (u + ((r*n : ℕ) : ℤ))
          (rationalChowFlatPullback hZ hY q hf (r*n) hd u x)) := by
  subst u
  unfold iteratedProjectiveBundleFormulaMap
  rw [rationalChowReindex_rfl, LinearMap.sum_apply, Finset.sum_eq_single k]
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
  · intro j _ hj
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hj, map_zero]
  · simp

end HodgeAtoms.Stack
