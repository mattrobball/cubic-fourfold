module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import StacksFrontier.AlgebraicGeometry.Stacks.ProperAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.StructureMorphism
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.base_change_points
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_finite_type_iff
import StacksFrontier.AlgebraicGeometry.Stacks.UniversallyClosedSmoothLocal
import StacksFrontier.AlgebraicGeometry.Stacks.UniversallyClosedSmoothLocalQuasiCompact
import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactStructureMorphism
import StacksFrontier.AlgebraicGeometry.Stacks.GerbeSmooth
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Universal closedness in `dmFiniteTypeProperStacks` implies `AlgebraicStacks.UniversallyClosed`
for the structure morphism of `toAlgebraicStack`. -/
@[blueprint "def.stack_layer.stacks_bridge.is_universally_closed"]
theorem isUniversallyClosed_toStacks
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (huc : dmFiniteTypeProperStacks.IsUniversallyClosedStack 𝒳) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.UniversallyClosed B S hS
      (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
        (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA)) := by
  -- Stacks 0CL3: universal closedness is tested on base changes to schemes of the site
  refine ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.universallyClosed_tfae B S hS _).out 1 2).mpr
    fun U g => ?_
  exact (isClosed_baseChange_iff_isClosedMap_baseChangePointsProjection.{u, w}
    B S hS 𝒳 h𝒳 hA U g).mpr (huc (Over.mk U.hom.hom))

/-- Conversely, `AlgebraicStacks.UniversallyClosed` for the structure morphism of
`toAlgebraicStack` implies that the base-change points projection is a closed map for every scheme
`T : Over S` contained in `B`. -/
theorem isClosed_baseChange_of_universallyClosed
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (huc : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.UniversallyClosed B S hS
      (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
        (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA)))
    (T : Over S) (hT : B.Contains T.left) :
    @IsClosedMap
      (dmFiniteTypeProperStacks.baseChangePoints 𝒳 T)
      (Points (yoneda.obj T.left))
      (dmFiniteTypeProperStacks.baseChangePointsTopology 𝒳 T)
      inferInstance
      (dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 T) := by
  let U : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hT T.hom
  have h2 : ∀ (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      (g : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U ⟶
        Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS (Over.mk (𝟙 (B.obj hS)))),
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsClosed B S hS
        (Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS g
          (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
            (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA))).fst :=
    ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.universallyClosed_tfae B S hS
      (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
        (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA))).out 1 2).mp huc
  have h1 := h2 U
    (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U))
  exact (isClosed_baseChange_iff_isClosedMap_baseChangePointsProjection.{u, w}
    B S hS 𝒳 h𝒳 hA U _).mp h1

/-- For a finite-type algebraic stack over `S`, universal closedness is both preserved and
reflected at any single big fppf site `B` containing `S` and a smooth atlas of `𝒳`. -/
theorem isUniversallyClosed_iff_of_isFiniteType
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U) :
    dmFiniteTypeProperStacks.IsUniversallyClosedStack 𝒳 ↔
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.UniversallyClosed B S hS
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          (toAlgebraicStack.{u, w} B S hS 𝒳 hft.isAlgebraicStack hA)) :=
  ⟨isUniversallyClosed_toStacks.{u, w} B S hS 𝒳 hft.isAlgebraicStack hA, by
    intro huc T
    obtain ⟨A, R, π, -, -⟩ := id hA
    -- a larger site containing `T`
    let S₀ : Set Scheme.{u} :=
      Set.range (fun i : Fin 4 => match i with | 0 => S | 1 => A.U | 2 => T.left | 3 => π.U)
    obtain ⟨B', hB'⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing S₀
    have hS' : B'.Contains S := hB' S ⟨0, rfl⟩
    have hT' : B'.Contains T.left := hB' T.left ⟨2, rfl⟩
    have hA' : ∃ (A' : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R' : SpaceRep A'.map A'.map)
        (π' : EtalePresentation R'.space), B'.Contains A'.U ∧ B'.Contains π'.U :=
      ⟨A, R, π, hB' A.U ⟨1, rfl⟩, hB' π.U ⟨3, rfl⟩⟩
    have hft' := isFiniteType_toStacks.{u, w} B' S hS' 𝒳 hft.isAlgebraicStack hA' hft
    -- Stacks 0H2A (3) ⇒ (1) at `B'`, with the chart the identity of `S`: the affine spaces
    -- over `S` lie in `B` as well
    have huc' : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.UniversallyClosed B' S hS'
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B' S hS'
          (toAlgebraicStack.{u, w} B' S hS' 𝒳 hft.isAlgebraicStack hA')) := by
      have h3 : ∃ (V : Stacks.AlgebraicGeometry.BigFppfOver B' S hS')
          (a : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B' S hS' V ⟶
            Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B' S hS' (Over.mk (𝟙 (B'.obj hS')))),
          Stacks.AlgebraicGeometry.Stack.IsSurjective B' S hS' a ∧
            Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B' S hS' a ∧
            ∀ n : ℕ, Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsClosed B' S hS'
              (Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B' S hS'
                (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B' S hS'
                  (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.affineSpaceChartHom B' S hS' V n) ≫ a)
                (Stacks.AlgebraicGeometry.Stack.structureMorphism B' S hS'
                  (toAlgebraicStack.{u, w} B' S hS' 𝒳 hft.isAlgebraicStack hA'))).fst := by
        refine ⟨Over.mk (𝟙 (B'.obj hS')), 𝟙 _,
          Stacks.AlgebraicGeometry.Stack.isSurjective_id B' S hS' _,
          Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isSmooth_id B' S hS' _, fun n => ?_⟩
        refine (isClosed_baseChange_iff_isClosedMap_baseChangePointsProjection.{u, w}
          B' S hS' 𝒳 hft.isAlgebraicStack hA'
          (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.affineSpaceChart B' S hS'
            (Over.mk (𝟙 (B'.obj hS'))) n) _).mpr ?_
        have h2 : ∀ (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
            (g : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U ⟶
              Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS (Over.mk (𝟙 (B.obj hS)))),
            Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsClosed B S hS
              (Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS g
                (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
                  (toAlgebraicStack.{u, w} B S hS 𝒳 hft.isAlgebraicStack hA))).fst :=
          ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.universallyClosed_tfae B S hS
            (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
              (toAlgebraicStack.{u, w} B S hS 𝒳 hft.isAlgebraicStack hA))).out 1 2).mp huc
        have h1 := h2
          (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.affineSpaceChart B S hS
            (Over.mk (𝟙 (B.obj hS))) n)
          (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS
              (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.affineSpaceChart B S hS
                (Over.mk (𝟙 (B.obj hS))) n)))
        exact (isClosed_baseChange_iff_isClosedMap_baseChangePointsProjection.{u, w}
          B S hS 𝒳 hft.isAlgebraicStack hA
          (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.affineSpaceChart B S hS
            (Over.mk (𝟙 (B.obj hS))) n) _).mp h1
      exact ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.universallyClosed_tfae_of_isQuasiCompactMorphism
        B' S hS'
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B' S hS'
          (toAlgebraicStack.{u, w} B' S hS' 𝒳 hft.isAlgebraicStack hA')) hft'.2).out 1 3).mpr h3
    exact isClosed_baseChange_of_universallyClosed.{u, w} B' S hS' 𝒳 hft.isAlgebraicStack hA'
      huc' T hT'⟩

end HodgeAtoms.Stack.StacksBridge
