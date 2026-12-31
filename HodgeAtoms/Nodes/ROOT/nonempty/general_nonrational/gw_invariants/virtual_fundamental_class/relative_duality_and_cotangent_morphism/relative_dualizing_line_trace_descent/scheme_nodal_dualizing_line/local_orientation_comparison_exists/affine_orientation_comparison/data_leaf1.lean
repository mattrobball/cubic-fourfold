module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf2

public section

open CategoryTheory
open scoped TensorProduct

universe u

/-- The comparison furnished by a common two-term roof is the right determinant map
after the inverse of the left determinant map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf1"]
noncomputable def HodgeAtoms.affineTwoTermDetIso
    {A : Type u} [CommRing A] {K L T : CochainComplex (ModuleCat.{u} A) ℤ}
    {k₀ k₁ l₀ l₁ t₀ t₁ : ℕ}
    (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁)
    (hL : HodgeAtoms.HasTwoTermProjectiveRanks L l₀ l₁)
    (hT : HodgeAtoms.HasTwoTermProjectiveRanks T t₀ t₁)
    (b : T ⟶ K) (c : T ⟶ L) [QuasiIso b] [QuasiIso c]
    (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
    (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom) :
    (⋀[A]^k₀ (K.X 0)) ⊗[A] Module.Dual A (⋀[A]^k₁ (K.X (-1))) ≃ₗ[A]
      (⋀[A]^l₀ (L.X 0)) ⊗[A] Module.Dual A (⋀[A]^l₁ (L.X (-1))) :=
  (HodgeAtoms.affineSurjectiveTwoTermDetIso hT hK b hb₀ hb₁).symm ≪≫ₗ
    HodgeAtoms.affineSurjectiveTwoTermDetIso hT hL c hc₀ hc₁

theorem HodgeAtoms.affineTwoTermDetIso_eq
    {A : Type u} [CommRing A] {K L T : CochainComplex (ModuleCat.{u} A) ℤ}
    {k₀ k₁ l₀ l₁ t₀ t₁ : ℕ}
    (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁)
    (hL : HodgeAtoms.HasTwoTermProjectiveRanks L l₀ l₁)
    (hT : HodgeAtoms.HasTwoTermProjectiveRanks T t₀ t₁)
    (b : T ⟶ K) (c : T ⟶ L) [QuasiIso b] [QuasiIso c]
    (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
    (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom) :
    HodgeAtoms.affineTwoTermDetIso hK hL hT b c hb₀ hb₁ hc₀ hc₁ =
      (HodgeAtoms.affineSurjectiveTwoTermDetIso hT hK b hb₀ hb₁).symm ≪≫ₗ
        HodgeAtoms.affineSurjectiveTwoTermDetIso hT hL c hc₀ hc₁ := by rfl
