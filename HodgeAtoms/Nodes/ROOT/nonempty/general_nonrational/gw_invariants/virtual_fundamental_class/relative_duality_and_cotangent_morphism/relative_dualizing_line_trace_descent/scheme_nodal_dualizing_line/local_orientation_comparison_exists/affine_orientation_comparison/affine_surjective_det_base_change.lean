module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

public section

open CategoryTheory Module TensorProduct
open scoped ChangeOfRings

universe u

namespace HodgeAtoms

/-- Base change of a surjective module map remains surjective. -/
theorem moduleCat_extendScalars_map_surjective
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {M N : ModuleCat.{u} R} (g : M ⟶ N) (hg : Function.Surjective g.hom) :
    Function.Surjective ((ModuleCat.extendScalars (algebraMap R B)).map g).hom := by
  let φ := algebraMap R B
  intro y
  induction y using TensorProduct.inductionOn with
  | add a b ha hb =>
      obtain ⟨a', ha'⟩ := ha
      obtain ⟨b', hb'⟩ := hb
      refine ⟨a' + b', ?_⟩
      rw [map_add, ha', hb']; rfl
  | tmul s m =>
      obtain ⟨m', hm⟩ := hg m
      refine ⟨s ⊗ₜ[R, φ] m', ?_⟩
      change (ModuleCat.extendScalars φ).map g (s ⊗ₜ[R, φ] m') = s ⊗ₜ[R, φ] m
      rw [ModuleCat.ExtendScalars.map_tmul (f := φ) g s m', hm]
      rfl

/-- Degreewise, extension of scalars of a cochain-complex map preserves surjectivity. -/
theorem cochainComplex_extendScalars_map_surjective
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (g : K ⟶ L) (i : ℤ)
    (hg : Function.Surjective (g.f i).hom) :
    Function.Surjective
      ((((ModuleCat.extendScalars (algebraMap R B)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map g).f i).hom :=
  moduleCat_extendScalars_map_surjective (g.f i) hg

end HodgeAtoms
