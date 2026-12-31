module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.local_isomorphism

/-!
# Gluing the translates of an open immersion

An open immersion defined on an open subscheme `U` of `Y` extends to `Y` if the translates of `U`
under compatible automorphisms of the source and the target cover `Y`.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Let `f` be an open immersion of an open subscheme `U` of `Y` in `X`, where `X` and `Y` are
integral separated schemes. If the translates of `U` under automorphisms of `Y` cover `Y` and, on a
dominant point, these are compatible with automorphisms of `X`, then `f` extends to an open
immersion of `Y` in `X`. -/
theorem exists_isOpenImmersion_of_translates {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [X.IsSeparated] [Y.IsSeparated] {k : Type} [Field k] (γ : Spec (CommRingCat.of k) ⟶ Y)
    [IsDominant γ] (δ : Spec (CommRingCat.of k) ⟶ X) (U : Y.Opens) (f : U.toScheme ⟶ X)
    [IsOpenImmersion f] (e₀ : Spec (CommRingCat.of k) ⟶ U.toScheme) (he₀ : e₀ ≫ U.ι = γ)
    (he₀f : e₀ ≫ f = δ) {I : Type} (σ : I → (Y ⟶ Y)) (hσ : ∀ t, IsIso (σ t)) (τ : I → (X ≅ X))
    (hθ : ∀ t, ∃ θ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k),
      θ ≫ γ = γ ≫ σ t ∧ θ ≫ δ = δ ≫ (τ t).hom)
    (hcov : ∀ w, ∃ t, σ t w ∈ U) :
    ∃ h : Y ⟶ X, IsOpenImmersion h ∧ γ ≫ h = δ ∧ U.ι ≫ h = f := by
  have hlift : ∀ t, ∃ e' : Spec (CommRingCat.of k) ⟶ (σ t ⁻¹ᵁ U).toScheme,
      e' ≫ (σ t ⁻¹ᵁ U).ι = γ ∧ e' ≫ (σ t ∣_ U) ≫ f ≫ (τ t).inv = δ := by
    intro t
    obtain ⟨θ, hθγ, hθδ⟩ := hθ t
    have h2 : (θ ≫ e₀) ≫ U.ι = γ ≫ σ t := by
      rw [Category.assoc, he₀, hθγ]
    have hpb := isPullback_morphismRestrict (σ t) U
    refine ⟨hpb.lift (θ ≫ e₀) γ h2, hpb.lift_snd _ _ _, ?_⟩
    rw [hpb.lift_fst_assoc, Category.assoc, reassoc_of% he₀f, reassoc_of% hθδ,
      Iso.hom_inv_id, Category.comp_id]
  let V : Option I → Y.Opens := fun i => i.elim U fun t => σ t ⁻¹ᵁ U
  let g : ∀ i, (V i).toScheme ⟶ X := fun i =>
    match i with
    | none => f
    | some t => (σ t ∣_ U) ≫ f ≫ (τ t).inv
  obtain ⟨h, hh, hγh, hVh⟩ := exists_isOpenImmersion_of_cover γ δ V
    (fun w => (hcov w).elim fun t ht => ⟨some t, ht⟩) g
    (fun i => by
      cases i with
      | none => exact inferInstanceAs (IsOpenImmersion f)
      | some t =>
        have h1 := hσ t
        exact inferInstanceAs (IsOpenImmersion ((σ t ∣_ U) ≫ f ≫ (τ t).inv)))
    (fun i => by
      cases i with
      | none => exact ⟨e₀, he₀, he₀f⟩
      | some t => exact hlift t)
  exact ⟨h, hh, hγh, hVh none⟩

end HodgeAtoms
