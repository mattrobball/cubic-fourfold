module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import StacksFrontier.AlgebraicGeometry.Stacks.FiniteTypeAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.StructureMorphism
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_locally_of_finite_type_iff
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactStructureMorphism
import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactMorphismPermanence
import StacksFrontier.AlgebraicGeometry.Size.Cutoff

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- The product in the big fppf site of `S` of an object with compact underlying scheme and an
object quasi-compact over `S` has compact underlying scheme. -/
private theorem compactSpace_prod_of_quasiCompact
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (W V : Stacks.AlgebraicGeometry.BigFppfOver B S hS) [CompactSpace ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)]
    (hV : QuasiCompact ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
      (Over.mkIdTerminal.from V : V ⟶ Over.mk (𝟙 (B.obj hS))))) :
    CompactSpace ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (W ⨯ V)) := by
  have hpres : Limits.PreservesLimitsOfShape Limits.WalkingCospan (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS) :=
    Stacks.AlgebraicGeometry.Space.preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have hPB : IsPullback (Limits.prod.fst : W ⨯ V ⟶ W) Limits.prod.snd
      (Over.mkIdTerminal.from W) (Over.mkIdTerminal.from V) :=
    IsPullback.of_is_product (Limits.prodIsProd W V) Over.mkIdTerminal
  have hqcfst : QuasiCompact ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
      (Limits.prod.fst : W ⨯ V ⟶ W)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (hPB.flip.map (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) hV
  exact QuasiCompact.compactSpace_of_compactSpace
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Limits.prod.fst : W ⨯ V ⟶ W))

/-- Finite type in `dmFiniteTypeProperStacks` implies finite type of the structure morphism of
`toAlgebraicStack`. -/
theorem isFiniteType_toStacks
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFiniteType B S hS
      (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
        (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA)) := by
  have hft' : StackOver.IsFiniteType 𝒳 := hft
  obtain ⟨A, hqc, hlft⟩ := hft'.exists_atlas
  refine ⟨(isLocallyOfFiniteType_iff.{u, w} B S hS 𝒳 h𝒳 hA).mp ⟨h𝒳, A, hlft⟩, ?_⟩
  have hAU : B.Contains A.U :=
    Stacks.AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (κ := B.cutoff) (𝒳.atlasStr A) hS
  rw [toAlgebraicStack_eq]
  obtain ⟨f₀, hrep, hsurj, -⟩ := exists_atlasPresentation B S hS 𝒳 h𝒳 hA A hAU
  let 𝒴 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS :=
    ⟨toCatFiberedInGroupoids B S hS 𝒳,
      isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩
  let c : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS
      (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)) ⟶ 𝒴 :=
    Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom f₀)
  have hcsurj : Stacks.AlgebraicGeometry.Stack.IsSurjective B S hS c :=
    (Stacks.AlgebraicGeometry.Stack.pointsMap_surjective_iff_isRelativelySurjective.{u, w, u}
      B S hS c hrep).mpr hsurj
  have hp := Stacks.AlgebraicGeometry.Stack.isQuasiCompactMorphism_structureMorphism_schemeStack.{u, w}
    B S hS (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))
    (fun W _ => compactSpace_prod_of_quasiCompact B S hS W _ (by
      have h := Over.mkIdTerminal_from_left (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))
      simp only [Stacks.AlgebraicGeometry.BigFppfOver.toScheme, Stacks.AlgebraicGeometry.BigFppfOver.forget, Functor.comp_map, Over.forget_map, h]
      exact hqc))
  exact Stacks.AlgebraicGeometry.Stack.isQuasiCompactMorphism_of_comp_of_isSurjective
    B S hS c _ _ (eqToIso (Stacks.AlgebraicGeometry.Stack.comp_structureMorphism B S hS c)) hcsurj hp

end HodgeAtoms.Stack.StacksBridge
