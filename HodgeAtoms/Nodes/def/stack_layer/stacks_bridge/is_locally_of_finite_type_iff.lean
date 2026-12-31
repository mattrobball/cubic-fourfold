module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import StacksFrontier.AlgebraicGeometry.Stacks.FiniteTypeAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.StructureMorphism
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import StacksFrontier.AlgebraicGeometry.Stacks.VersalSituationBaseChange
import StacksFrontier.AlgebraicGeometry.Stacks.SchemeStackPropertyBridges
import StacksFrontier.AlgebraicGeometry.Stacks.FiniteTypeFppfDescent
import StacksFrontier.AlgebraicGeometry.Stacks.FinitenessComposition
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothAlgebraicStack

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u w

open _root_.Stacks.AlgebraicGeometry.Stack in
/-- A morphism of the site whose induced 1-morphism of algebraic stacks is locally of finite type
is itself locally of finite type (converse of `isLocallyOfFiniteType_schemeStackMap`). -/
private theorem locallyOfFiniteType_of_isLocallyOfFiniteType_schemeStackMap
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U V : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : U ⟶ V)
    (h : AlgebraicStacks.IsLocallyOfFiniteType B S hS (schemeStackMap.{u, w} B S hS g)) :
    LocallyOfFiniteType ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g) := by
  have hsome := (hasPropertyOnEverySmoothDiagram_iff_some.{u, w} B S hS
      (fun _ _ h => Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType B S hS h)
      (Stacks.AlgebraicGeometry.Space.isSmoothLocalOnSourceAndTarget_locallyOfFiniteType B S hS)
      (isAlgebraicStack_schemeFibredCategory.{u, w} B S hS U)
      (isAlgebraicStack_schemeFibredCategory.{u, w} B S hS V) _).1 h
  have hrep := (hasPropertyOnSomeSmoothDiagram_iff_represented.{u, w} B S hS
      (fun _ _ k => Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType B S hS k)
      (Stacks.AlgebraicGeometry.Space.isSmoothLocalOnSourceAndTarget_locallyOfFiniteType B S hS)
      (isAlgebraicStack_schemeFibredCategory.{u, w} B S hS U)
      (isAlgebraicStack_schemeFibredCategory.{u, w} B S hS V)
      (yoneda.obj U) (yoneda.obj V)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V)
      (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U)
      (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver V)
      (schemeFibredCategoryMap B S hS g)).1 hsome
  rw [representingMap_schemeFibredCategoryMap] at hrep
  exact (Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_yoneda_map_iff B S hS g).1 hrep

/-- Locally of finite type is preserved and reflected by the bridge `toAlgebraicStack`. -/
@[blueprint "def.stack_layer.stacks_bridge.is_locally_of_finite_type_iff"]
theorem isLocallyOfFiniteType_iff
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U) :
    dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack 𝒳 ↔
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsLocallyOfFiniteType B S hS
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA)) := by
  obtain ⟨A, R, π, hAU, hπU⟩ := id hA
  rw [toAlgebraicStack_eq]
  obtain ⟨f₀, hrep, hsurj, hsmooth⟩ := exists_atlasPresentation B S hS 𝒳 h𝒳 hA A hAU
  set 𝒴 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS :=
    ⟨toCatFiberedInGroupoids B S hS 𝒳,
      isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ with h𝒴
  let c : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS
      (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)) ⟶ 𝒴 :=
    Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom f₀)
  have hcsm : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B S hS c :=
    Stacks.AlgebraicGeometry.Stack.hasPropertyOnSomeSmoothDiagram_of_hasRelativeProperty.{u, w, u}
      B S hS (fun _ _ k => Stacks.AlgebraicGeometry.Space.IsSmooth B S hS k)
      𝒴.property _ hrep hsmooth
  constructor
  · intro h
    have hlft : LocallyOfFiniteType (𝒳.atlasStr A) :=
      ((finite_type_atlas_criterion 𝒳 h𝒳).1.2 h) A
    have hfg : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsLocallyOfFiniteType B S hS
        (c ≫ Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          𝒴) := by
      rw [Stacks.AlgebraicGeometry.Stack.comp_structureMorphism]
      exact Stacks.AlgebraicGeometry.Stack.isLocallyOfFiniteType_structureMorphism_schemeStack
        B S hS _ hlft
    exact Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isLocallyOfFiniteType_of_comp_of_fppf
      B S hS c _ hfg hrep
      ((Stacks.AlgebraicGeometry.Stack.pointsMap_surjective_iff_isRelativelySurjective.{u, w, u}
        B S hS c hrep).mpr hsurj)
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isFlat_of_isSmooth B S hS c hcsm)
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isLocallyOfFinitePresentation_of_isSmooth
        B S hS c hcsm)
  · intro h
    have hc : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsLocallyOfFiniteType B S hS c :=
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isLocallyOfFiniteType_of_isLocallyOfFinitePresentation
        B S hS
        (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isLocallyOfFinitePresentation_of_isSmooth
          B S hS c hcsm)
    have hcomp := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isLocallyOfFiniteType_comp
      B S hS c _ hc h
    rw [Stacks.AlgebraicGeometry.Stack.comp_structureMorphism,
      Stacks.AlgebraicGeometry.Stack.structureMorphism_schemeStack_eq] at hcomp
    have hlft := locallyOfFiniteType_of_isLocallyOfFiniteType_schemeStackMap.{u, w}
      B S hS _ hcomp
    exact ⟨h𝒳, A, hlft⟩

end HodgeAtoms.Stack.StacksBridge
