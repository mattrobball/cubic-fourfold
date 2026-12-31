module

public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Biequivalence
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_lift
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor

section RestrictionCoherence

universe u

open Bicategory

set_option quotPrecheck false in
local notation "OverPull" r:arg =>
  Pseudofunctor.precomp Cat (OverMap r)

set_option quotPrecheck false in
local notation "OverPullId" T:arg =>
  eqToHom (congrArg (fun f : Over T ⥤ Over T =>
    Pseudofunctor.precomp Cat f.op.toPseudofunctor) (Over.mapId_eq T)) ≫
    Pseudofunctor.precompIdHom Cat (Over T)ᵒᵖ

set_option quotPrecheck false in
local notation "OverPullComp" r₂:arg r₁:arg =>
  eqToHom (congrArg (fun f => Pseudofunctor.precomp Cat f.op.toPseudofunctor)
    (Over.mapComp_eq r₂ r₁)) ≫
    Pseudofunctor.precompCompHom Cat (Over.map r₂).op (Over.map r₁).op

/-- Invertible restriction modifications for a chart comparison, with unit and
successive-refinement laws relative to the specified lift identifications. -/
structure RelativeConeRestrictionCoherenceWitness
    {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
    (F : ∀ {T' : Scheme.{u}} {t' : StackInGroupoids.Hom (schemeStack T') X},
      RelativeConeChartLift (p := p) t' →
        LocallyDiscrete (Over T')ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1})
    (pullLift : ∀ {T T' : Scheme.{u}}
      {t : StackInGroupoids.Hom (schemeStack T) X}
      (r : T' ⟶ T) (_hr : Etale r)
      (_b : RelativeConeChartLift (p := p) t),
      let schemeMap : (schemeStack T').toSchPseudofunctor ⟶
          (schemeStack T).toSchPseudofunctor :=
        HodgeAtoms.schemeStackMap r
      RelativeConeChartLift (p := p) (schemeMap ≫ t))
    (κ : ∀ {T T' : Scheme.{u}}
      {t : StackInGroupoids.Hom (schemeStack T) X}
      (r : T' ⟶ T) (hr : Etale r)
      (b : RelativeConeChartLift (p := p) t),
      F (pullLift r hr b) ⟶ (OverMap r).comp (F b))
    (comparison : ∀ {T' : Scheme.{u}}
      {t' : StackInGroupoids.Hom (schemeStack T') X}
      (b₀ b₁ : RelativeConeChartLift (p := p) t'),
      F b₀ ⟶ F b₁)
    (identityLift : ∀ {T : Scheme.{u}} {t : StackInGroupoids.Hom (schemeStack T) X}
      (b : RelativeConeChartLift (p := p) t),
      Bicategory.Equivalence (F (pullLift (𝟙 T) inferInstance b)) (F b))
    (successiveLift : ∀ {T T₁ T₂ : Scheme.{u}}
      {t : StackInGroupoids.Hom (schemeStack T) X} (r₁ : T₁ ⟶ T) (hr₁ : Etale r₁)
      (r₂ : T₂ ⟶ T₁) (hr₂ : Etale r₂) (b : RelativeConeChartLift (p := p) t),
      letI := hr₁
      letI := hr₂
      Bicategory.Equivalence (F (pullLift (r₂ ≫ r₁) inferInstance b))
        (F (pullLift r₂ hr₂ (pullLift r₁ hr₁ b))))
    (identityKappa : ∀ {T : Scheme.{u}} {t : StackInGroupoids.Hom (schemeStack T) X}
      (b : RelativeConeChartLift (p := p) t),
      let unit : OverPull (𝟙 T) ⟶ Pseudofunctor.id _ := OverPullId T
      κ (𝟙 T) inferInstance b ≫ unit.app (F b) ≅ (identityLift b).hom)
    (successiveKappa : ∀ {T T₁ T₂ : Scheme.{u}}
      {t : StackInGroupoids.Hom (schemeStack T) X} (r₁ : T₁ ⟶ T) (hr₁ : Etale r₁)
      (r₂ : T₂ ⟶ T₁) (hr₂ : Etale r₂) (b : RelativeConeChartLift (p := p) t),
      letI := hr₁
      letI := hr₂
      let compositor : OverPull (r₂ ≫ r₁) ⟶ (OverPull r₁).comp (OverPull r₂) :=
        OverPullComp r₂ r₁
      κ (r₂ ≫ r₁) inferInstance b ≫ compositor.app (F b) ≅
        (successiveLift r₁ hr₁ r₂ hr₂ b).hom ≫
          (κ r₂ hr₂ (pullLift r₁ hr₁ b) ≫ (OverPull r₂).map (κ r₁ hr₁ b)))
    (identityComparison : ∀ {T : Scheme.{u}} {t : StackInGroupoids.Hom (schemeStack T) X}
      (b₀ b₁ : RelativeConeChartLift (p := p) t),
      (identityLift b₀).hom ≫ comparison b₀ b₁ ≅
        comparison (pullLift (𝟙 T) inferInstance b₀) (pullLift (𝟙 T) inferInstance b₁) ≫
          (identityLift b₁).hom)
    (successiveComparison : ∀ {T T₁ T₂ : Scheme.{u}}
      {t : StackInGroupoids.Hom (schemeStack T) X} (r₁ : T₁ ⟶ T) (hr₁ : Etale r₁)
      (r₂ : T₂ ⟶ T₁) (hr₂ : Etale r₂) (b₀ b₁ : RelativeConeChartLift (p := p) t),
      letI := hr₁
      letI := hr₂
      (successiveLift r₁ hr₁ r₂ hr₂ b₀).hom ≫
        comparison (pullLift r₂ hr₂ (pullLift r₁ hr₁ b₀))
          (pullLift r₂ hr₂ (pullLift r₁ hr₁ b₁)) ≅
        comparison (pullLift (r₂ ≫ r₁) inferInstance b₀)
          (pullLift (r₂ ≫ r₁) inferInstance b₁) ≫
          (successiveLift r₁ hr₁ r₂ hr₂ b₁).hom)
    (restrictionCells : ∀ {T T' : Scheme.{u}} {t : StackInGroupoids.Hom (schemeStack T) X}
      (r : T' ⟶ T) (hr : Etale r) (b₀ b₁ : RelativeConeChartLift (p := p) t),
      κ r hr b₀ ≫ (OverMap r).whiskerLeft (comparison b₀ b₁) ≅
        comparison (pullLift r hr b₀) (pullLift r hr b₁) ≫ κ r hr b₁) : Prop where
  /-- The identity restriction modification transports to the identity. -/
  identityRestriction :
    ∀ {T : Scheme.{u}} {t : StackInGroupoids.Hom (schemeStack T) X}
      (b₀ b₁ : RelativeConeChartLift (p := p) t),
      let r := 𝟙 T
      let hr : Etale r := inferInstanceAs (Etale (𝟙 T))
      let unit : OverPull r ⟶ Pseudofunctor.id _ := OverPullId T
      let u₀ := unit.app (F b₀)
      let u₁ := unit.app (F b₁)
      let c := comparison b₀ b₁
      let c' := comparison (pullLift r hr b₀) (pullLift r hr b₁)
      let rc := (OverPull r).map c
      let k₀ := κ r hr b₀
      let k₁ := κ r hr b₁
      whiskerRightIso (identityKappa b₀).symm c ≪≫
        associator k₀ u₀ c ≪≫
        whiskerLeftIso k₀ (unit.naturality c).symm ≪≫
        (associator k₀ rc u₁).symm ≪≫
        whiskerRightIso (restrictionCells r hr b₀ b₁) u₁ ≪≫
        associator c' k₁ u₁ ≪≫
        whiskerLeftIso c' (identityKappa b₁) ≪≫
        (identityComparison b₀ b₁).symm = Iso.refl _
  /-- Restriction along a composite is the pasting of the successive restriction modifications. -/
  successiveRestriction :
    ∀ {T T₁ T₂ : Scheme.{u}} {t : StackInGroupoids.Hom (schemeStack T) X}
      (r₁ : T₁ ⟶ T) (hr₁ : Etale r₁) (r₂ : T₂ ⟶ T₁) (hr₂ : Etale r₂)
      (b₀ b₁ : RelativeConeChartLift (p := p) t),
      letI := hr₁
      letI := hr₂
      let r := r₂ ≫ r₁
      let hr : Etale r := inferInstanceAs (Etale (r₂ ≫ r₁))
      let compositor : OverPull r ⟶ (OverPull r₁).comp (OverPull r₂) :=
        OverPullComp r₂ r₁
      let b₀' := pullLift r₁ hr₁ b₀
      let b₁' := pullLift r₁ hr₁ b₁
      let c := comparison b₀ b₁
      let c' := comparison b₀' b₁'
      let c'' := comparison (pullLift r₂ hr₂ b₀') (pullLift r₂ hr₂ b₁')
      let cc := comparison (pullLift r hr b₀) (pullLift r hr b₁)
      let rc := (OverPull r).map c
      let r₁c := (OverPull r₁).map c
      let r₂r₁c := (OverPull r₂).map r₁c
      let r₂c' := (OverPull r₂).map c'
      let k₀ := κ r hr b₀
      let k₁ := κ r hr b₁
      let k₂₀ := κ r₂ hr₂ b₀'
      let k₂₁ := κ r₂ hr₂ b₁'
      let r₂k₁₀ := (OverPull r₂).map (κ r₁ hr₁ b₀)
      let r₂k₁₁ := (OverPull r₂).map (κ r₁ hr₁ b₁)
      let χ₀ := compositor.app (F b₀)
      let χ₁ := compositor.app (F b₁)
      let d₀ := (successiveLift r₁ hr₁ r₂ hr₂ b₀).hom
      let d₁ := (successiveLift r₁ hr₁ r₂ hr₂ b₁).hom
      let first := ((OverPull r₂).mapComp (κ r₁ hr₁ b₀) r₁c).symm ≪≫
        ((OverPull r₂).toPrelaxFunctor.mapFunctor _ _).mapIso
          (restrictionCells r₁ hr₁ b₀ b₁) ≪≫
        (OverPull r₂).mapComp c' (κ r₁ hr₁ b₁)
      let pasted := associator k₂₀ r₂k₁₀ r₂r₁c ≪≫
        whiskerLeftIso k₂₀ first ≪≫
        (associator k₂₀ r₂c' r₂k₁₁).symm ≪≫
        whiskerRightIso (restrictionCells r₂ hr₂ b₀' b₁') r₂k₁₁ ≪≫
        associator c'' k₂₁ r₂k₁₁
      whiskerRightIso (restrictionCells r hr b₀ b₁) χ₁ =
        associator k₀ rc χ₁ ≪≫
          whiskerLeftIso k₀ (compositor.naturality c) ≪≫
          (associator k₀ χ₀ r₂r₁c).symm ≪≫
          whiskerRightIso (successiveKappa r₁ hr₁ r₂ hr₂ b₀) r₂r₁c ≪≫
          associator d₀ (k₂₀ ≫ r₂k₁₀) r₂r₁c ≪≫
          whiskerLeftIso d₀ pasted ≪≫
          (associator d₀ c'' (k₂₁ ≫ r₂k₁₁)).symm ≪≫
          whiskerRightIso (successiveComparison r₁ hr₁ r₂ hr₂ b₀ b₁) (k₂₁ ≫ r₂k₁₁) ≪≫
          associator cc d₁ (k₂₁ ≫ r₂k₁₁) ≪≫
          whiskerLeftIso cc (successiveKappa r₁ hr₁ r₂ hr₂ b₁).symm ≪≫
          (associator cc k₁ χ₁).symm

end RestrictionCoherence


end HodgeAtoms.Stack
