module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.degree_substack_curve_family_finite_presentation_spreadout
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.degree_substack_curve_family_proper_flat_refinement

/-! # Spread out a proper flat family with finitely many sections -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- A proper flat family with finitely many sections over an affine scheme descends to a
finitely generated subalgebra, together with the sections and their base-change comparisons. -/
@[blueprint "degree_substack_curve_family_spreadout"]
theorem degree_substack_curve_family_spreadout
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    (C : Scheme.{u}) (π : C ⟶ Spec (.of A))
    (hproper : IsProper π) (hflat : Flat π)
    (hlfp : LocallyOfFinitePresentation π) (hqc : QuasiCompact π)
    (hqs : QuasiSeparated π)
    (n : ℕ) (x : Fin n → (Spec (.of A) ⟶ C))
    (hsection : ∀ i, x i ≫ π = 𝟙 _) :
    ∃ A₀ : Subalgebra R A,
      ∃ hA₀ : A₀.FG,
        ∃ C₀ : Scheme.{u},
          ∃ π₀ : C₀ ⟶ Spec (.of A₀),
            ∃ hproper₀ : IsProper π₀,
              ∃ hflat₀ : Flat π₀,
                ∃ hlfp₀ : LocallyOfFinitePresentation π₀,
                  ∃ hqc₀ : QuasiCompact π₀,
                    ∃ hqs₀ : QuasiSeparated π₀,
                      ∃ x₀ : Fin n → (Spec (.of A₀) ⟶ C₀),
                        ∃ hsection₀ : ∀ i, x₀ i ≫ π₀ = 𝟙 _,
                          ∃ φ₀ : Spec (.of A) ⟶ Spec (.of A₀),
                            ∃ hφcanonical : φ₀ =
                              Spec.map (CommRingCat.ofHom A₀.val.toRingHom),
                              ∃ hφR : φ₀ ≫
                                Spec.map (CommRingCat.ofHom (algebraMap R A₀)) =
                                  Spec.map (CommRingCat.ofHom (algebraMap R A)),
                                ∃ e : pullback π₀ φ₀ ≅ C,
                                  ∃ hebase : e.hom ≫ π = pullback.snd π₀ φ₀,
                                    ∃ xU : Fin n → (Spec (.of A) ⟶ pullback π₀ φ₀),
                                      ∃ hxUfst : ∀ i,
                                        xU i ≫ pullback.fst π₀ φ₀ = φ₀ ≫ x₀ i,
                                          ∃ hxUsnd : ∀ i,
                                            xU i ≫ pullback.snd π₀ φ₀ = 𝟙 _,
                                            ∀ i, xU i ≫ e.hom = x i := by
  obtain ⟨A₀, hA₀, C₀, π₀, hlfp₀, hqc₀, hqs₀, x₀, hsection₀,
      φ₀, hφcanonical₀, hφR₀, e₀, hebase₀, xU₀, hxUfst₀, hxUsnd₀, hxUe₀⟩ :=
    degree_substack_curve_family_finite_presentation_spreadout R A C π
      hlfp hqc hqs n x hsection
  obtain ⟨A₁, hA₁, hA₀₁, hproper₁, hflat₁, hlfp₁, hqc₁, hqs₁,
      hsection₁, φ₁, hφcanonical₁, hφR₁, e₁, hebase₁,
      xU₁, hxUfst₁, hxUsnd₁, hxUe₁⟩ :=
    degree_substack_curve_family_proper_flat_refinement R A C π hproper hflat n x hsection
      A₀ hA₀ C₀ π₀ hlfp₀ hqc₀ hqs₀ x₀ hsection₀
      φ₀ hφcanonical₀ hφR₀ e₀ hebase₀ xU₀ hxUfst₀ hxUsnd₀ hxUe₀
  let φ₀₁ : Spec (.of A₁) ⟶ Spec (.of A₀) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom)
  let C₁ : Scheme.{u} := pullback π₀ φ₀₁
  let π₁ : C₁ ⟶ Spec (.of A₁) := pullback.snd π₀ φ₀₁
  let x₁ : Fin n → (Spec (.of A₁) ⟶ C₁) := fun i =>
    pullbackSection π₀ φ₀₁ (φ₀₁ ≫ x₀ i) (by
      rw [Category.assoc, hsection₀ i]
      simp)
  exact ⟨A₁, hA₁, C₁, π₁, hproper₁, hflat₁, hlfp₁, hqc₁, hqs₁,
    x₁, hsection₁, φ₁, hφcanonical₁, hφR₁, e₁, hebase₁,
    xU₁, hxUfst₁, hxUsnd₁, hxUe₁⟩

end HodgeAtoms.Stack
