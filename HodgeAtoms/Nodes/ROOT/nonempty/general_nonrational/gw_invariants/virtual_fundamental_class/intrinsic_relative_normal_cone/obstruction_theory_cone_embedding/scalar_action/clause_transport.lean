module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.pasting_transport.api

/-! The multiplication clause transports along isomorphisms of its comparison points. -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

variable {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}

set_option hygiene false in
set_option quotPrecheck false in
local notation "RR" => (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj

set_option hygiene false in
set_option quotPrecheck false in
local notation "SND" => Pseudofunctor.CoGrothendieck.map
  (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd RR Fbig) (totalStackProj Pic))

set_option hygiene false in
set_option quotPrecheck false in
local notation "ACT" => Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)

/-- Pulling a global section back along an equality of schemes is transport. -/
theorem globalSections_transport {U V T : Scheme.{0}} (h₂ : V = T) (h₁ : U = T) (x : Γ(U, ⊤)) :
    (h₂ ▸ (eqToHom (h₂.trans h₁.symm)).appTop x : Γ(T, ⊤)) = h₁ ▸ x := by
  subst h₁ h₂
  simp

/-- A ring section pulled back along a transport has the transported global function. -/
theorem ringSection_transport {U V : Over Base} (k : V ⟶ U) {T : Scheme.{0}} (h₂ : V.left = T) (h₁ : U.left = T)
    (hk : k.left = eqToHom (h₂.trans h₁.symm)) (r : (RR).obj (op U)) (s : Γ(T, ⊤)) (hr : (h₁ ▸ r.down) = s) :
    (h₂ ▸ ((RR).map k.op r).down) = s := by
  have h : ((RR).map k.op r).down = k.left.appTop r.down := by
    simp [commRingSheafUniverseLift]
    rfl
  rw [h, hk]
  exact (globalSections_transport h₂ h₁ _).trans hr

variable (L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic)

/-- The multiplication clause at three points transports along isomorphisms of the points that
respect the projection and action comparisons. -/
theorem mulClauseAt_transport
    {i₁ i₂ n₁ n₂ p₁ p₂ t₁ t₂ : (totalStack Pic).CoGrothendieck}
    (a₁ : ScalarActionComparisonAt (SND) (ACT) i₁ n₁) (a₂ : ScalarActionComparisonAt (SND) (ACT) i₂ n₂)
    (b₁ : ScalarActionComparisonAt (SND) (ACT) i₁ p₁) (b₂ : ScalarActionComparisonAt (SND) (ACT) i₂ p₂)
    (c₁ : ScalarActionComparisonAt (SND) (ACT) n₁ t₁) (c₂ : ScalarActionComparisonAt (SND) (ACT) n₂ t₂)
    (s₁ : p₁ ⟶ t₁) (s₂ : p₂ ⟶ t₂)
    (σ : i₂ ⟶ i₁) (ν : n₂ ⟶ n₁) (ρ : p₂ ⟶ p₁) (τ : t₂ ⟶ t₁) (hs : s₂ ≫ τ = ρ ≫ s₁)
    (e : a₂.point ≅ a₁.point) (f : b₂.point ≅ b₁.point) (g : c₂.point ≅ c₁.point)
    (he : a₂.projection.hom ≫ (SND).map e.hom = σ ≫ a₁.projection.hom)
    (he' : a₂.action.hom ≫ (ACT).map e.hom = ν ≫ a₁.action.hom)
    (hf : b₂.projection.hom ≫ (SND).map f.hom = σ ≫ b₁.projection.hom)
    (hf' : b₂.action.hom ≫ (ACT).map f.hom = ρ ≫ b₁.action.hom)
    (hg : c₂.projection.hom ≫ (SND).map g.hom = ν ≫ c₁.projection.hom)
    (hg' : c₂.action.hom ≫ (ACT).map g.hom = τ ≫ c₁.action.hom)
    (T : Scheme.{0}) (s : Γ(T, ⊤))
    (hb₁ : a₂.point.base.left = T → a₁.point.base.left = T)
    (hb : ∀ (h₂ : a₂.point.base.left = T) (h₁ : a₁.point.base.left = T),
      e.hom.base.left = eqToHom (h₂.trans h₁.symm))
    (h : MulClauseAt L a₁ b₁ c₁ s₁ T s) : MulClauseAt L a₂ b₂ c₂ s₂ T s  := by
  refine ⟨fun hT => ?_⟩
  obtain ⟨r, hr, hp⟩ := h.out (hb₁ hT)
  exact ⟨(RR).map e.hom.base.op r, ringSection_transport e.hom.base hT (hb₁ hT) (hb hT (hb₁ hT)) r s hr,
    scalarMultiplicationComparisonPasting_transport L a₁ a₂ b₁ b₂ c₁ c₂ s₁ s₂ σ ν ρ τ hs e f g he he'
      hf hf' hg hg' r hp⟩

end HodgeAtoms
