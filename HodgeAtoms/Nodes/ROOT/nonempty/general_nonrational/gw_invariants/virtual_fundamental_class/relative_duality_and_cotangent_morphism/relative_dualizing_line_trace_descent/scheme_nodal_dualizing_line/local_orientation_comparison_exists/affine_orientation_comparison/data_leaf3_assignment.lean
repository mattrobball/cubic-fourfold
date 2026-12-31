module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf1
public import Mathlib.Algebra.Homology.Homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf3_stacks_bridge

public section

open CategoryTheory
open scoped TensorProduct

universe u

/-- A determinant assignment on quasi-isomorphisms agrees with the explicit comparison
whenever a common termwise-surjective roof is supplied. -/
@[blueprint "data_leaf3_assignment"]
theorem HodgeAtoms.affineTwoTermDetIso_assignment (A : Type u) [CommRing A] :
    let C := CochainComplex (ModuleCat.{u} A) ℤ
    let det (K : C) (r₀ r₁ : ℕ) :=
      (⋀[A]^r₀ (K.X 0)) ⊗[A] Module.Dual A (⋀[A]^r₁ (K.X (-1)))
    let ranks := @HodgeAtoms.HasTwoTermProjectiveRanks A _
    ∃ D : ∀ {K L : C} {k₀ k₁ l₀ l₁ : ℕ},
      ranks K k₀ k₁ → ranks L l₀ l₁ → (f : K ⟶ L) → QuasiIso f →
      det K k₀ k₁ ≃ₗ[A] det L l₀ l₁,
      (∀ {K L T : C} {k₀ k₁ l₀ l₁ t₀ t₁ : ℕ}
        (hK : ranks K k₀ k₁) (hL : ranks L l₀ l₁) (hT : ranks T t₀ t₁)
        (f : K ⟶ L) (hf : QuasiIso f)
        (b : T ⟶ K) (c : T ⟶ L) [QuasiIso b] [QuasiIso c]
        (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
        (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom),
        Homotopy (b ≫ f) c →
        D hK hL f hf = HodgeAtoms.affineTwoTermDetIso hK hL hT b c hb₀ hb₁ hc₀ hc₁) := by
  obtain ⟨D, hRoof, -, -, -⟩ := HodgeAtoms.DataLeaf3Bridge.affineTwoTermDetIso_stacks_coherence A
  exact ⟨D, hRoof⟩
