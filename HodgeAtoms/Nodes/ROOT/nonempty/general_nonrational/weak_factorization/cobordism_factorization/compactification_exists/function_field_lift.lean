module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Restrict

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

universe u

variable {A P : Scheme.{u}} [IsIntegral P]

/-- Lifting the inclusion of an open subset through an open immersion `j` and pulling back a global
function `t` gives the same element of the function field as `t` on the image of `j`. -/
theorem germToFunctionField_lift (j : A ⟶ P) [IsOpenImmersion j] (t : Γ(A, ⊤)) (W : P.Opens)
    [Nonempty W] [Nonempty (j ''ᵁ (⊤ : A.Opens))] (hW : Set.range W.ι ⊆ Set.range j) :
    P.germToFunctionField W (W.topIso.hom ((IsOpenImmersion.lift j W.ι hW).appTop t)) =
      P.germToFunctionField (j ''ᵁ ⊤) ((j.appIso ⊤).inv t) := by
  have hle : W ≤ j ''ᵁ ⊤ := by
    intro x hx
    obtain ⟨a, ha⟩ := hW ⟨⟨x, hx⟩, rfl⟩
    exact ⟨a, trivial, ha⟩
  have h : (IsOpenImmersion.lift j W.ι hW).appTop ≫ W.topIso.hom =
      (j.appIso ⊤).inv ≫ P.presheaf.map (homOfLE hle).op := by
    have h3 := IsOpenImmersion.lift_app j W.ι hW ⊤
    have h4 : (IsOpenImmersion.lift j W.ι hW).appTop = (j.appIso ⊤).inv ≫ W.ι.app (j ''ᵁ ⊤) ≫
      W.toScheme.presheaf.map (homOfLE (fun x _ => hle x.2)).op := h3
    rw [h4, Category.assoc, Category.assoc]
    refine congrArg ((j.appIso ⊤).inv ≫ ·) ?_
    rw [Scheme.Opens.ι_app, Scheme.Opens.topIso_hom]
    exact ((congrArg (_ ≫ ·) (P.presheaf.map_comp _ _).symm).trans
      (P.presheaf.map_comp _ _).symm)
  have h2 := congrArg (fun f => f t) h
  simp only [CommRingCat.comp_apply] at h2
  rw [h2]
  exact P.presheaf.germ_res_apply _ _ _ _

/-- Let two open immersions into an integral scheme `P` carry functions `t` and `t'` whose product
is one wherever both are defined. Then `t` and `t'` are inverse to each other in the function
field of `P`. -/
theorem germToFunctionField_mul_eq_one {A' : Scheme.{u}} (j : A ⟶ P) (j' : A' ⟶ P)
    [IsOpenImmersion j] [IsOpenImmersion j'] (t : Γ(A, ⊤)) (t' : Γ(A', ⊤))
    [Nonempty (j ''ᵁ (⊤ : A.Opens))] [Nonempty (j' ''ᵁ (⊤ : A'.Opens))]
    (h : ∀ (Z : Scheme.{u}) (a : Z ⟶ A) (b : Z ⟶ A'), a ≫ j = b ≫ j' →
      a.appTop t * b.appTop t' = 1) :
    P.germToFunctionField (j ''ᵁ ⊤) ((j.appIso ⊤).inv t) *
      P.germToFunctionField (j' ''ᵁ ⊤) ((j'.appIso ⊤).inv t') = 1 := by
  let W : P.Opens := j ''ᵁ ⊤ ⊓ j' ''ᵁ ⊤
  have hne : Nonempty W := by
    obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty (j ''ᵁ (⊤ : A.Opens)))
    obtain ⟨⟨y, hy⟩⟩ := (inferInstance : Nonempty (j' ''ᵁ (⊤ : A'.Opens)))
    obtain ⟨z, hz, hz'⟩ := nonempty_preirreducible_inter (j ''ᵁ (⊤ : A.Opens)).2
      (j' ''ᵁ (⊤ : A'.Opens)).2 ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨⟨z, hz, hz'⟩⟩
  have h1 : Set.range W.ι ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, -, ha⟩ := x.2.1
    exact ⟨a, ha⟩
  have h2 : Set.range W.ι ⊆ Set.range j' := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, -, ha⟩ := x.2.2
    exact ⟨a, ha⟩
  rw [← germToFunctionField_lift j t W h1, ← germToFunctionField_lift j' t' W h2, ← map_mul,
    ← map_mul, h _ _ _ (by rw [IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]), map_one,
    map_one]

end HodgeAtoms

end
