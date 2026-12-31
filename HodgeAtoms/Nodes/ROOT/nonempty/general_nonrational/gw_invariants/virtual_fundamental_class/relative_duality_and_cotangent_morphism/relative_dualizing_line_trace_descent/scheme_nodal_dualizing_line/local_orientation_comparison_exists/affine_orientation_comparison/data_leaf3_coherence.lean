module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf1
public import Mathlib.Algebra.Homology.Homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf3_roof_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf3_stacks_bridge

public section

open CategoryTheory
open scoped TensorProduct

universe u

/-- A roof-compatible determinant assignment is homotopy invariant, normalized on
identities, and multiplicative under composition. -/
@[blueprint "data_leaf3_coherence"]
theorem HodgeAtoms.affineTwoTermDetIso_coherenceLaws (A : Type u) [CommRing A] :
    let C := CochainComplex (ModuleCat.{u} A) ℤ
    let det (K : C) (r₀ r₁ : ℕ) :=
      (⋀[A]^r₀ (K.X 0)) ⊗[A] Module.Dual A (⋀[A]^r₁ (K.X (-1)))
    let ranks := @HodgeAtoms.HasTwoTermProjectiveRanks A _
    ∀ (D : ∀ {K L : C} {k₀ k₁ l₀ l₁ : ℕ},
      ranks K k₀ k₁ → ranks L l₀ l₁ → (f : K ⟶ L) → QuasiIso f →
      det K k₀ k₁ ≃ₗ[A] det L l₀ l₁),
      (∀ {K L T : C} {k₀ k₁ l₀ l₁ t₀ t₁ : ℕ}
        (hK : ranks K k₀ k₁) (hL : ranks L l₀ l₁) (hT : ranks T t₀ t₁)
        (f : K ⟶ L) (hf : QuasiIso f)
        (b : T ⟶ K) (c : T ⟶ L) [QuasiIso b] [QuasiIso c]
        (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
        (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom),
        Homotopy (b ≫ f) c →
        D hK hL f hf = HodgeAtoms.affineTwoTermDetIso hK hL hT b c hb₀ hb₁ hc₀ hc₁) →
      (∀ {K L : C} {k₀ k₁ l₀ l₁ : ℕ}
        (hK : ranks K k₀ k₁) (hL : ranks L l₀ l₁)
        (f g : K ⟶ L) (hf : QuasiIso f) (hg : QuasiIso g),
        Homotopy f g → D hK hL f hf = D hK hL g hg) ∧
      (∀ {K : C} {k₀ k₁ : ℕ} (hK : ranks K k₀ k₁),
        D hK hK (𝟙 K) inferInstance = LinearEquiv.refl A (det K k₀ k₁)) ∧
      (∀ {K L M : C} {k₀ k₁ l₀ l₁ m₀ m₁ : ℕ}
        (hK : ranks K k₀ k₁) (hL : ranks L l₀ l₁) (hM : ranks M m₀ m₁)
        (f : K ⟶ L) (g : L ⟶ M) [hf : QuasiIso f] [hg : QuasiIso g],
        D hK hM (f ≫ g) inferInstance = (D hK hL f hf).trans (D hL hM g hg)) := by
  dsimp only
  intro D hRoof
  obtain ⟨D₀, hRoof₀, hHom₀, hId₀, hComp₀⟩ :=
    HodgeAtoms.DataLeaf3Bridge.affineTwoTermDetIso_stacks_coherence A
  have hEq : ∀ {K L : CochainComplex (ModuleCat.{u} A) ℤ} {k₀ k₁ l₀ l₁ : ℕ}
      (hK : HodgeAtoms.HasTwoTermProjectiveRanks K k₀ k₁)
      (hL : HodgeAtoms.HasTwoTermProjectiveRanks L l₀ l₁)
      (f : K ⟶ L) (hf : QuasiIso f),
      D hK hL f hf = D₀ hK hL f hf := by
    intro K L k₀ k₁ l₀ l₁ hK hL f hf
    let := hf
    obtain ⟨T, t₀, t₁, hT, b, c, hb, hc, hb₀, hb₁, hc₀, hc₁, ⟨H⟩⟩ :=
      HodgeAtoms.affineTwoTermDetIso_roof_exists A hK hL f
    exact (hRoof hK hL hT f hf b c hb₀ hb₁ hc₀ hc₁ H).trans
      (hRoof₀ hK hL hT f hf b c hb₀ hb₁ hc₀ hc₁ H).symm
  refine ⟨?_, ?_, ?_⟩
  · intro K L k₀ k₁ l₀ l₁ hK hL f g hf hg H
    rw [hEq hK hL f hf, hEq hK hL g hg]
    exact hHom₀ hK hL f g hf hg H
  · intro K k₀ k₁ hK
    rw [hEq hK hK (𝟙 K) inferInstance]
    exact hId₀ hK
  · intro K L M k₀ k₁ l₀ l₁ m₀ m₁ hK hL hM f g hf hg
    rw [hEq hK hM (f ≫ g) inferInstance, hEq hK hL f hf, hEq hL hM g hg]
    exact hComp₀ hK hL hM f g
