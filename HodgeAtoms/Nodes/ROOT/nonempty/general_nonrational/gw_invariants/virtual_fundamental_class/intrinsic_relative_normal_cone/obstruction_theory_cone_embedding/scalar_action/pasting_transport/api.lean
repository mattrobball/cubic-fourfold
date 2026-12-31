module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.pasting_transport
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.native_transport

/-! The multiplication comparison of the native scalar action transports along isomorphisms. -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe vc uc w

variable {C : Type uc} [Category.{vc} C] {R : Cᵒᵖ ⥤ CommRingCat.{w}}
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)

set_option hygiene false in
set_option quotPrecheck false in
local notation "SND" => Pseudofunctor.CoGrothendieck.map
  (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P))

set_option hygiene false in
set_option quotPrecheck false in
local notation "ACT" => Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)

set_option hygiene false in
set_option quotPrecheck false in
local notation "NAT(" d ", " r ")" => nativeScalarMultiplicationAt L d r

section sealed

attribute [local irreducible] CategoryTheory.Pseudofunctor.CoGrothendieck.map

/-- The multiplication comparison at three points transports along isomorphisms of the points
that respect the projection and action comparisons. -/
theorem pasting_transport_of_native_sealed
    {i₁ i₂ n₁ n₂ p₁ p₂ t₁ t₂ : (totalStack P).CoGrothendieck}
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
    {r₁ : R.obj (op a₁.point.base)} {r₂ : R.obj (op a₂.point.base)}
    (N₁ : ScalarMultiplicationAt L a₁.point r₁) (N₂ : ScalarMultiplicationAt L a₂.point r₂)
    (V : N₂.product ≅ N₁.product) (I : N₂.iterated ≅ N₁.iterated)
    (h1 : (SND).map e.hom ≫ eqToHom N₁.productProjection = eqToHom N₂.productProjection ≫ (SND).map V.hom)
    (h2 : (ACT).map e.hom ≫ eqToHom N₁.iteratedProjection = eqToHom N₂.iteratedProjection ≫ (SND).map I.hom)
    (h3 : (ACT).map V.hom ≫ N₁.cell = N₂.cell ≫ (ACT).map I.hom)
    (h : scalarMultiplicationComparisonPasting a₁ b₁ c₁ s₁ N₁) :
    scalarMultiplicationComparisonPasting a₂ b₂ c₂ s₂ N₂ := by
  exact exists_pasting_transport (SND) (ACT) a₁ a₂ b₁ b₂ c₁ c₂ s₁ s₂ σ ν ρ τ hs e f g
    he he' hf hf' hg hg' _ _ _ _ _ _ V I h1 h2 h3 h

end sealed

/-- The multiplication comparison at three points transports along isomorphisms of the points
that respect the projection and action comparisons. -/
theorem scalarMultiplicationComparisonPasting_transport
    {i₁ i₂ n₁ n₂ p₁ p₂ t₁ t₂ : (totalStack P).CoGrothendieck}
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
    (r : R.obj (op a₁.point.base))
    (h : scalarMultiplicationComparisonPasting a₁ b₁ c₁ s₁ (NAT(a₁.point, r))) :
    scalarMultiplicationComparisonPasting a₂ b₂ c₂ s₂ (NAT(a₂.point, R.map e.hom.base.op r)) := by
  obtain ⟨V, I, h1, h2, h3⟩ := exists_nativeScalarMultiplication_transport L a₁.point a₂.point e r
  exact pasting_transport_of_native_sealed L a₁ a₂ b₁ b₂ c₁ c₂ s₁ s₂ σ ν ρ τ hs e f g
    he he' hf hf' hg hg' _ _ V I h1 h2 h3 h

end HodgeAtoms
