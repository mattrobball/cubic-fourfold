module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Limits
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.TranslatedSmoothModel
public import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.ChartNerveClosed

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Descent of a morphism between affine schemes along a morphism whose pullback on global
sections is injective with image the sections equalized by two parallel morphisms: if
`ψ : P ⟶ Z` coequalizes `s, t : R ⟶ P` and the global sections of `B` are exactly the
equalizer of the pullbacks along `s` and `t` in the global sections of `P` (via `p1 : P ⟶ B`),
then `ψ` descends uniquely along `p1`. This is the affine-scheme algebra step of the scheme-level
descent in the affine base change step. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_triple_initial_base_change_affine_affine_initial_descent_affine_factor"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_affineInitial_descent_affineFactor
    {B P R Z : Scheme.{u}} [IsAffine B] [IsAffine P] [IsAffine R] [IsAffine Z]
    (s t : R ⟶ P) (p1 : P ⟶ B) (ψ : P ⟶ Z)
    (hψ : s ≫ ψ = t ≫ ψ)
    (hinj : Function.Injective p1.appTop.hom)
    (hrange : ∀ x : ↥(Γ(P, ⊤)), s.appTop.hom x = t.appTop.hom x →
      ∃ a : ↥(Γ(B, ⊤)), p1.appTop.hom a = x) :
    ∃! e : B ⟶ Z, p1 ≫ e = ψ := by
  have hex : ∀ z : ↥(Γ(Z, ⊤)), ∃ a : ↥(Γ(B, ⊤)), p1.appTop.hom a = ψ.appTop.hom z := by
    intro z
    apply hrange
    rw [Stacks.AlgebraicGeometry.appTop_appTop, Stacks.AlgebraicGeometry.appTop_appTop, hψ]
  choose f hf using hex
  have hf1 : f 1 = 1 := hinj (by rw [hf]; simp)
  have hf0 : f 0 = 0 := hinj (by rw [hf]; simp)
  have hfmul : ∀ x y : ↥(Γ(Z, ⊤)), f (x * y) = f x * f y := by
    intro x y
    apply hinj
    simp only [hf, map_mul]
  have hfadd : ∀ x y : ↥(Γ(Z, ⊤)), f (x + y) = f x + f y := by
    intro x y
    apply hinj
    simp only [hf, map_add]
  let Fhom : ↥(Γ(Z, ⊤)) →+* ↥(Γ(B, ⊤)) :=
    { toFun := f
      map_one' := hf1
      map_mul' := hfmul
      map_zero' := hf0
      map_add' := hfadd }
  let F : Γ(Z, ⊤) ⟶ Γ(B, ⊤) := CommRingCat.ofHom Fhom
  obtain ⟨e, he⟩ := Stacks.AlgebraicGeometry.exists_appTop_eq_of_isAffine F
  have he_apply : ∀ z : ↥(Γ(Z, ⊤)), e.appTop.hom z = f z := by
    intro z
    rw [he]
    rfl
  refine ⟨e, ?_, ?_⟩
  · apply ext_of_isAffine
    ext z
    rw [← Stacks.AlgebraicGeometry.appTop_appTop, he_apply]
    exact hf z
  · intro e' he'
    apply ext_of_isAffine
    ext z
    apply hinj
    rw [Stacks.AlgebraicGeometry.appTop_appTop, he', he_apply]
    exact (hf z).symm

end HodgeAtoms.Stack
