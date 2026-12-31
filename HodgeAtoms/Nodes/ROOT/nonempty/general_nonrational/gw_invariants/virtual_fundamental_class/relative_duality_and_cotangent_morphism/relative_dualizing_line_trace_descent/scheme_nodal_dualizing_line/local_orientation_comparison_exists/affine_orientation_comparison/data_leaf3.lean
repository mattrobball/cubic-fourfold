module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf1
public import Mathlib.Algebra.Homology.Homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf3_roof_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf3_assignment
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf3_coherence

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

/-- The explicit determinant comparison of a common surjective roof defines a map
on homotopy classes of quasi-isomorphisms, compatible with identity and composition. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf3"]
theorem HodgeAtoms.affineTwoTermDetIso_coherence (A : Type u) [CommRing A] :
    let C := CochainComplex (ModuleCat.{u} A) ℤ
    let det (K : C) (r₀ r₁ : ℕ) :=
      (⋀[A]^r₀ (K.X 0)) ⊗[A] Module.Dual A (⋀[A]^r₁ (K.X (-1)))
    let ranks := @HodgeAtoms.HasTwoTermProjectiveRanks A _
    ∃ D : ∀ {K L : C} {k₀ k₁ l₀ l₁ : ℕ},
      ranks K k₀ k₁ → ranks L l₀ l₁ → (f : K ⟶ L) → QuasiIso f →
      det K k₀ k₁ ≃ₗ[A] det L l₀ l₁,
      (∀ {K L : C} {k₀ k₁ l₀ l₁ : ℕ} (hK : ranks K k₀ k₁) (hL : ranks L l₀ l₁)
        (f : K ⟶ L) [QuasiIso f],
        ∃ (T : C) (t₀ t₁ : ℕ) (_ : ranks T t₀ t₁) (b : T ⟶ K) (c : T ⟶ L),
          QuasiIso b ∧ QuasiIso c ∧
          Function.Surjective (b.f 0).hom ∧ Function.Surjective (b.f (-1)).hom ∧
          Function.Surjective (c.f 0).hom ∧ Function.Surjective (c.f (-1)).hom ∧
          Nonempty (Homotopy (b ≫ f) c)) ∧
      (∀ {K L T : C} {k₀ k₁ l₀ l₁ t₀ t₁ : ℕ}
        (hK : ranks K k₀ k₁) (hL : ranks L l₀ l₁) (hT : ranks T t₀ t₁)
        (f : K ⟶ L) (hf : QuasiIso f)
        (b : T ⟶ K) (c : T ⟶ L) [QuasiIso b] [QuasiIso c]
        (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
        (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom),
        Homotopy (b ≫ f) c →
        D hK hL f hf = HodgeAtoms.affineTwoTermDetIso hK hL hT b c hb₀ hb₁ hc₀ hc₁) ∧
      (∀ {K L : C} {k₀ k₁ l₀ l₁ : ℕ} (hK : ranks K k₀ k₁) (hL : ranks L l₀ l₁)
        (f g : K ⟶ L) (hf : QuasiIso f) (hg : QuasiIso g),
        Homotopy f g → D hK hL f hf = D hK hL g hg) ∧
      (∀ {K : C} {k₀ k₁ : ℕ} (hK : ranks K k₀ k₁),
        D hK hK (𝟙 K) inferInstance = LinearEquiv.refl A (det K k₀ k₁)) ∧
      (∀ {K L M : C} {k₀ k₁ l₀ l₁ m₀ m₁ : ℕ}
        (hK : ranks K k₀ k₁) (hL : ranks L l₀ l₁) (hM : ranks M m₀ m₁)
        (f : K ⟶ L) (g : L ⟶ M) [hf : QuasiIso f] [hg : QuasiIso g],
        D hK hM (f ≫ g) inferInstance = (D hK hL f hf).trans (D hL hM g hg)) := by
  dsimp only
  obtain ⟨D, hRoof⟩ := HodgeAtoms.affineTwoTermDetIso_assignment A
  obtain ⟨hHomotopy, hIdentity, hComposition⟩ :=
    HodgeAtoms.affineTwoTermDetIso_coherenceLaws A D hRoof
  exact ⟨D, HodgeAtoms.affineTwoTermDetIso_roof_exists A, hRoof,
    hHomotopy, hIdentity, hComposition⟩
