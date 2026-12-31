module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.projection_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change.api

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.roof_faces
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

namespace Stack
set_option cleanup.letToHave false
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

universe u

/-- The mixed and original universal arrows agree along the isomorphism obtained
by taking the direct image of the tensor comparison. Retain both mate equations
to compare this isomorphism over the two projections from the overlap. -/
theorem universalCotangentMarkedRoof
    {U₁ M₁ : StackInGroupoids.{u}} (π₁ : StackInGroupoids.Hom U₁ M₁)
    (hU₁ : IsDeligneMumford U₁) (hM₁ : IsDeligneMumford M₁)
    {B₁ C₁ : StackInGroupoids.{u}} (p₁ : StackInGroupoids.Hom M₁ B₁)
    (q₁ : StackInGroupoids.Hom C₁ B₁) (pρ₁ : StackInGroupoids.Hom U₁ C₁)
    (eρ₁ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U₁.toSchPseudofunctor) (G := B₁.toSchPseudofunctor)) (π₁.vcomp p₁) (pρ₁.vcomp q₁))
    (hB₁ : IsAlgebraicStack B₁) (hC₁ : IsAlgebraicStack C₁)
    (P₁ : RelativeDmCotangentPresentation p₁) (Pρ₁ : RelativeDmCotangentPresentation pρ₁)
    {tr₁ : SchemeNodalTraceFamily.{u}} (system₁ : NodalTraceDescentSystem tr₁)
    (hc₁ : hasAffineNodalSchemeCharts π₁)
    (A₁ : Der[U₁]) (d₁ : A₁ ⟶ Pρ₁.cotangentObject hU₁ hC₁)
    (c₁ : (dmStackDerivedPullback π₁ hM₁ hU₁).obj (P₁.cotangentObject hM₁ hB₁) ⟶
      Pρ₁.cotangentObject hU₁ hC₁)
    (φ₁ : (unboundedTotalDirectImage E[π₁,hM₁,hU₁]).obj
      (A₁ ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U₁) (-1)).obj
        (system₁.descent π₁ hU₁ hM₁ hc₁).data.line) ⟶ P₁.cotangentObject hM₁ hB₁)
    (hφ₁ : UniversalCotangentMorphismBaseChange π₁ hU₁ hM₁ p₁ q₁ pρ₁ eρ₁ hB₁ hC₁ P₁ Pρ₁ system₁ hc₁ A₁ d₁ c₁ φ₁)
    {U₂ M₂ : StackInGroupoids.{u}} (π₂ : StackInGroupoids.Hom U₂ M₂)
    (hU₂ : IsDeligneMumford U₂) (hM₂ : IsDeligneMumford M₂)
    {B₂ C₂ : StackInGroupoids.{u}} (p₂ : StackInGroupoids.Hom M₂ B₂)
    (q₂ : StackInGroupoids.Hom C₂ B₂) (pρ₂ : StackInGroupoids.Hom U₂ C₂)
    (eρ₂ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U₂.toSchPseudofunctor) (G := B₂.toSchPseudofunctor)) (π₂.vcomp p₂) (pρ₂.vcomp q₂))
    (hB₂ : IsAlgebraicStack B₂) (hC₂ : IsAlgebraicStack C₂)
    (P₂ : RelativeDmCotangentPresentation p₂) (Pρ₂ : RelativeDmCotangentPresentation pρ₂)
    {tr₂ : SchemeNodalTraceFamily.{u}} (system₂ : NodalTraceDescentSystem tr₂)
    (hc₂ : hasAffineNodalSchemeCharts π₂)
    (A₂ : Der[U₂]) (d₂ : A₂ ⟶ Pρ₂.cotangentObject hU₂ hC₂)
    (c₂ : (dmStackDerivedPullback π₂ hM₂ hU₂).obj (P₂.cotangentObject hM₂ hB₂) ⟶
      Pρ₂.cotangentObject hU₂ hC₂)
    (φ₂ : (unboundedTotalDirectImage E[π₂,hM₂,hU₂]).obj
      (A₂ ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U₂) (-1)).obj
        (system₂.descent π₂ hU₂ hM₂ hc₂).data.line) ⟶ P₂.cotangentObject hM₂ hB₂)
    (hφ₂ : UniversalCotangentMorphismBaseChange π₂ hU₂ hM₂ p₂ q₂ pρ₂ eρ₂ hB₂ hC₂ P₂ Pρ₂ system₂ hc₂ A₂ d₂ c₂ φ₂)
    {T V : StackInGroupoids.{u}}
    (g₁ : StackInGroupoids.Hom T M₁) (g₂ : StackInGroupoids.Hom T M₂)
    (k₁ : StackInGroupoids.Hom V U₁) (k₂ : StackInGroupoids.Hom V U₂)
    (π' : StackInGroupoids.Hom V T)
    (s₁ : Square[V.toSchPseudofunctor; k₁, π'; π₁, g₁])
    (s₂ : Square[V.toSchPseudofunctor; k₂, π'; π₂, g₂])
    (hT : IsDeligneMumford T) (hV : IsDeligneMumford V)
    (hp : hasAffineNodalSchemeCharts π') :
    let R := unboundedTotalDirectImage E[π',hT,hV]
    let L := dmStackDerivedPullback π' hT hV
    let F₁ := dmStackDerivedPullback g₁ hM₁ hT
    let J₁ := dmStackDerivedPullback k₁ hU₁ hV
    letI : J₁.Braided := pullback_symmetric_monoidal _ _ E[k₁,hU₁,hV]
    let K₁ := P₁.cotangentObject hM₁ hB₁
    let H₁ := (DerivedCategory.singleFunctor (DifferentialStackModules U₁) (-1)).obj
      (system₁.descent π₁ hU₁ hM₁ hc₁).data.line
    let D₁ := (system₁.descent π' hV hT hp).data
    let W₁ := (DerivedCategory.singleFunctor (DifferentialStackModules V) (-1)).obj D₁.line
    let trace₁ := @NodalTraceData.trace _ _ π' hV hT tr₁ D₁ ≫ (etaleDerivedTensorUnitIso T).inv
    let face₁ : L.obj (F₁.obj K₁) ⟶ J₁.obj (Pρ₁.cotangentObject hU₁ hC₁) :=
      ((dmDerivedPullbackCompIso g₁ π' hM₁ hT hV).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM₁ hV (cartesianSquareCell s₁)).symm ≪≫
      dmDerivedPullbackCompIso π₁ k₁ hM₁ hU₁ hV).hom.app K₁ ≫ J₁.map c₁
    let ℓ₁ := shiftedLinePullback E[k₁,hU₁,hV] _ _
      (system₁.lineBaseChange s₁ hU₁ hM₁ hV hT hc₁ hp).hom
    let t₁ := δ J₁ A₁ H₁ ≫ (J₁.obj A₁ ◁ ℓ₁)
    let b₁ := nodalCartesianDerivedComparison s₁ hU₁ hM₁ hV hT (A₁ ⊗ H₁)
    let F₂ := dmStackDerivedPullback g₂ hM₂ hT
    let J₂ := dmStackDerivedPullback k₂ hU₂ hV
    letI : J₂.Braided := pullback_symmetric_monoidal _ _ E[k₂,hU₂,hV]
    let K₂ := P₂.cotangentObject hM₂ hB₂
    let H₂ := (DerivedCategory.singleFunctor (DifferentialStackModules U₂) (-1)).obj
      (system₂.descent π₂ hU₂ hM₂ hc₂).data.line
    let D₂ := (system₂.descent π' hV hT hp).data
    let W₂ := (DerivedCategory.singleFunctor (DifferentialStackModules V) (-1)).obj D₂.line
    let trace₂ := @NodalTraceData.trace _ _ π' hV hT tr₂ D₂ ≫ (etaleDerivedTensorUnitIso T).inv
    let face₂ : L.obj (F₂.obj K₂) ⟶ J₂.obj (Pρ₂.cotangentObject hU₂ hC₂) :=
      ((dmDerivedPullbackCompIso g₂ π' hM₂ hT hV).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM₂ hV (cartesianSquareCell s₂)).symm ≪≫
      dmDerivedPullbackCompIso π₂ k₂ hM₂ hU₂ hV).hom.app K₂ ≫ J₂.map c₂
    let ℓ₂ := shiftedLinePullback E[k₂,hU₂,hV] _ _
      (system₂.lineBaseChange s₂ hU₂ hM₂ hV hT hc₂ hp).hom
    let t₂ := δ J₂ A₂ H₂ ≫ (J₂.obj A₂ ◁ ℓ₂)
    let b₂ := nodalCartesianDerivedComparison s₂ hU₂ hM₂ hV hT (A₂ ⊗ H₂)
    ∀ (α : J₁.obj A₁ ≅ J₂.obj A₂) (β : W₁ ≅ W₂)
      (l : J₁.obj (Pρ₁.cotangentObject hU₁ hC₁) ≅ J₂.obj (Pρ₂.cotangentObject hU₂ hC₂))
      (m : F₁.obj K₁ ≅ F₂.obj K₂),
      α.hom ≫ J₂.map d₂ = J₁.map d₁ ≫ l.hom →
      R.map β.hom ≫ trace₂ = trace₁ →
      L.map m.hom ≫ face₂ = face₁ ≫ l.hom →
      ∃ (w : J₁.obj (A₁ ⊗ H₁) ≅ J₂.obj (A₂ ⊗ H₂))
        (z : F₁.obj ((unboundedTotalDirectImage E[π₁,hM₁,hU₁]).obj (A₁ ⊗ H₁)) ≅
          F₂.obj ((unboundedTotalDirectImage E[π₂,hM₂,hU₂]).obj (A₂ ⊗ H₂))),
        w.hom ≫ t₂ = t₁ ≫ (α.hom ⊗ₘ β.hom) ∧
        z.hom ≫ b₂ = b₁ ≫ R.map w.hom ∧
        F₁.map φ₁ ≫ m.hom = z.hom ≫ F₂.map φ₂ := by
  intro R L F₁ J₁ K₁ H₁ D₁ W₁ trace₁ face₁ ℓ₁ t₁ b₁
    F₂ J₂ K₂ H₂ D₂ W₂ trace₂ face₂ ℓ₂ t₂ b₂ α β l m hd ht hcomp
  have base₁ := (universalCotangentMorphismBaseChange_iff π₁ hU₁ hM₁ p₁ q₁ pρ₁ eρ₁ hB₁ hC₁
    P₁ Pρ₁ system₁ hc₁ A₁ d₁ c₁ φ₁).mp hφ₁ (T := T) (V := V)
  obtain ⟨_, _, _, hb₁, ht₁, _⟩ := base₁ g₁ k₁ π' s₁ hT hV
  have base₂ := (universalCotangentMorphismBaseChange_iff π₂ hU₂ hM₂ p₂ q₂ pρ₂ eρ₂ hB₂ hC₂
    P₂ Pρ₂ system₂ hc₂ A₂ d₂ c₂ φ₂).mp hφ₂ (T := T) (V := V)
  obtain ⟨_, _, _, hb₂, ht₂, _⟩ := base₂ g₂ k₂ π' s₂ hT hV

  have : IsIso t₁ := ht₁
  have : IsIso t₂ := ht₂
  have : IsIso b₁ := hb₁
  have : IsIso b₂ := hb₂
  let w := asIso t₁ ≪≫ (α ⊗ᵢ β) ≪≫ (asIso t₂).symm
  let z := asIso b₁ ≪≫ R.mapIso w ≪≫ (asIso b₂).symm
  have hw : w.hom ≫ t₂ = t₁ ≫ (α.hom ⊗ₘ β.hom) := by
    change (t₁ ≫ (α.hom ⊗ₘ β.hom) ≫ inv t₂) ≫ t₂ = _
    rw [Category.assoc t₁, Category.assoc (α.hom ⊗ₘ β.hom), IsIso.inv_hom_id, Category.comp_id]
  have hz : z.hom ≫ b₂ = b₁ ≫ R.map w.hom := by
    change (b₁ ≫ R.map w.hom ≫ inv b₂) ≫ b₂ = _
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨w, z, hw, hz, universalCotangentRoofFaces π₁ hU₁ hM₁ p₁ q₁ pρ₁ eρ₁ hB₁ hC₁
    P₁ Pρ₁ system₁ hc₁ A₁ d₁ c₁ φ₁ hφ₁ π₂ hU₂ hM₂ p₂ q₂ pρ₂ eρ₂ hB₂ hC₂
    P₂ Pρ₂ system₂ hc₂ A₂ d₂ c₂ φ₂ hφ₂ g₁ g₂ k₁ k₂ π' s₁ s₂ hT hV hp α β l m
    z.hom hd ht hcomp ?_⟩
  rw [← Category.assoc, hz, Category.assoc, ← R.map_comp, hw, R.map_comp]

end Stack
end HodgeAtoms
