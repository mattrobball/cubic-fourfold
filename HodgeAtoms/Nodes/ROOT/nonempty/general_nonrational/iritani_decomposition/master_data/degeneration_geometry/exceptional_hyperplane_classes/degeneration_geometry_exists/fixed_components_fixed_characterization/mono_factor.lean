module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Gluing

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- If a morphism to a scheme factors through a monomorphism on a
neighbourhood of every point, the factorization exists and is unique. -/
theorem monoFactorLocal {M W Q : Scheme.{0}} (m : M ⟶ W) [Mono m] (f : Q ⟶ W)
    (h : ∀ x : Q, ∃ (U : Scheme.{0}) (u : U ⟶ Q), IsOpenImmersion u ∧
      x ∈ Set.range u ∧ ∃ g : U ⟶ M, u ≫ f = g ≫ m) :
    ∃! g : Q ⟶ M, g ≫ m = f := by
  choose U u hu hxr g hg using h
  let 𝒰 : Q.OpenCover :=
    Scheme.Cover.mkOfCovers _ U u
      (fun x => by obtain ⟨y, hy⟩ := hxr x; exact ⟨x, y, hy⟩) (fun j => hu j)
  let g' : ∀ x : 𝒰.I₀, 𝒰.X x ⟶ M := g
  have hg' : ∀ x, 𝒰.f x ≫ f = g' x ≫ m := hg
  have hcompat : ∀ x y,
      pullback.fst (𝒰.f x) (𝒰.f y) ≫ g' x = pullback.snd (𝒰.f x) (𝒰.f y) ≫ g' y := by
    intro x y
    apply (cancel_mono m).mp
    rw [Category.assoc, Category.assoc, ← hg' x, ← hg' y, ← Category.assoc,
      ← Category.assoc, pullback.condition]
  have hGm : 𝒰.glueMorphisms g' hcompat ≫ m = f := by
    apply 𝒰.hom_ext
    intro x
    rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms]
    exact (hg' x).symm
  exact ⟨𝒰.glueMorphisms g' hcompat, hGm,
    fun G' hG' => (cancel_mono m).mp (hG'.trans hGm.symm)⟩

end HodgeAtoms
