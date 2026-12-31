module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.transport_algebra

/-! Transport of the multiplication comparison at three points, for arbitrary functors. -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe v₁ u₁ v₂ u₂

/-- The multiplication comparison at three points transports along isomorphisms of the points,
for arbitrary projection and action functors. -/
theorem exists_pasting_transport {D : Type u₁} [Category.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    (S A : D ⥤ B) {i₁ i₂ n₁ n₂ p₁ p₂ t₁ t₂ : B}
    (a₁ : ScalarActionComparisonAt S A i₁ n₁) (a₂ : ScalarActionComparisonAt S A i₂ n₂)
    (b₁ : ScalarActionComparisonAt S A i₁ p₁) (b₂ : ScalarActionComparisonAt S A i₂ p₂)
    (c₁ : ScalarActionComparisonAt S A n₁ t₁) (c₂ : ScalarActionComparisonAt S A n₂ t₂)
    (s₁ : p₁ ⟶ t₁) (s₂ : p₂ ⟶ t₂)
    (σ : i₂ ⟶ i₁) (ν : n₂ ⟶ n₁) (ρ : p₂ ⟶ p₁) (τ : t₂ ⟶ t₁) (hs : s₂ ≫ τ = ρ ≫ s₁)
    (e : a₂.point ≅ a₁.point) (f : b₂.point ≅ b₁.point) (g : c₂.point ≅ c₁.point)
    (he : a₂.projection.hom ≫ S.map e.hom = σ ≫ a₁.projection.hom)
    (he' : a₂.action.hom ≫ A.map e.hom = ν ≫ a₁.action.hom)
    (hf : b₂.projection.hom ≫ S.map f.hom = σ ≫ b₁.projection.hom)
    (hf' : b₂.action.hom ≫ A.map f.hom = ρ ≫ b₁.action.hom)
    (hg : c₂.projection.hom ≫ S.map g.hom = ν ≫ c₁.projection.hom)
    (hg' : c₂.action.hom ≫ A.map g.hom = τ ≫ c₁.action.hom)
    {P₁ P₂ I₁ I₂ : D} (q₁ : S.obj a₁.point ⟶ S.obj P₁) (q₂ : S.obj a₂.point ⟶ S.obj P₂)
    (r₁ : A.obj a₁.point ⟶ S.obj I₁) (r₂ : A.obj a₂.point ⟶ S.obj I₂)
    (k₁ : A.obj P₁ ⟶ A.obj I₁) (k₂ : A.obj P₂ ⟶ A.obj I₂) (V : P₂ ≅ P₁) (I : I₂ ≅ I₁)
    (h1 : S.map e.hom ≫ q₁ = q₂ ≫ S.map V.hom) (h2 : A.map e.hom ≫ r₁ = r₂ ≫ S.map I.hom)
    (h3 : A.map V.hom ≫ k₁ = k₂ ≫ A.map I.hom)
    (h : ∃ (v : b₁.point ≅ P₁) (u : c₁.point ≅ I₁),
      S.map v.hom = b₁.projection.inv ≫ a₁.projection.hom ≫ q₁ ∧
      S.map u.hom = c₁.projection.inv ≫ a₁.action.hom ≫ r₁ ∧
      s₁ ≫ c₁.action.hom ≫ A.map u.hom = b₁.action.hom ≫ A.map v.hom ≫ k₁) :
    ∃ (v : b₂.point ≅ P₂) (u : c₂.point ≅ I₂),
      S.map v.hom = b₂.projection.inv ≫ a₂.projection.hom ≫ q₂ ∧
      S.map u.hom = c₂.projection.inv ≫ a₂.action.hom ≫ r₂ ∧
      s₂ ≫ c₂.action.hom ≫ A.map u.hom = b₂.action.hom ≫ A.map v.hom ≫ k₂ := by
  obtain ⟨v, u, hv, hu, hc⟩ := h
  refine ⟨f ≪≫ v ≪≫ V.symm, g ≪≫ u ≪≫ I.symm, ?_, ?_, ?_⟩
  · simp only [Iso.trans_hom, Iso.symm_hom, S.map_comp]
    exact transport_act b₂.projection b₁.projection hf hv he (S.mapIso V) h1
  · simp only [Iso.trans_hom, Iso.symm_hom, S.map_comp]
    exact transport_act c₂.projection c₁.projection hg hu he' (S.mapIso I) h2
  · have hN : k₁ ≫ (A.mapIso I).inv = (A.mapIso V).inv ≫ k₂ := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact h3
    have hiter : s₂ ≫ c₂.action.hom ≫ A.map g.hom = ρ ≫ s₁ ≫ c₁.action.hom := by
      rw [hg', ← Category.assoc, hs, Category.assoc]
    simp only [Iso.trans_hom, Iso.symm_hom, A.map_comp]
    exact transport_cell hiter hc hf' hN

end HodgeAtoms
