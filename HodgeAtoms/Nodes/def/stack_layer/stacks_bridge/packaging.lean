module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilies
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.marked_curve_base_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.marked_base
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import StacksFrontier.AlgebraicGeometry.Quot.PolarizedFamiliesForget
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Packaging of the marked prestable curve stack as a stack over the integers
having an atlas in some big fppf site: there is a big fppf site `B` (containing the
integers), a stack `𝒳` over `Spec ℤ` which is an algebraic stack in the project
sense, an atlas of `𝒳` contained in `B`, and the pseudofunctor of `𝒳` is the marked
prestable curve pseudofunctor. -/
@[blueprint "def.stack_layer.stacks_bridge.packaging_marked"]
theorem exists_markedCurveStack_packaging (n : ℕ) :
    ∃ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hZ : B.Contains Stacks.AlgebraicGeometry.integerBase)
      (𝒳 : StackOver Stacks.AlgebraicGeometry.integerBase)
      (h𝒳 : IsAlgebraicStack 𝒳.X)
      (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
        (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U),
      𝒳.X.toSchPseudofunctor = markedCurveStack.{u} n := by
  -- The atlas and the diagonal of the marked curve stack are known.
  obtain ⟨A⟩ := markedCurveStack_nonempty_smoothAtlas.{u} n
  have hΔ := markedCurveStack_absoluteDiagonal.{u} n A.U A.map
  let X : StackInGroupoids.{u} :=
    ⟨markedCurveStack.{u} n, hΔ.2.1, markedCurveStack_isStack.{u} n⟩
  obtain ⟨R, -⟩ := hΔ.2.2 A.U A.map
  obtain ⟨V, a, ha⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  -- Its structure map to the terminal scheme `Spec ℤ` is the unique one.
  have hZ : Limits.IsTerminal Stacks.AlgebraicGeometry.integerBase.{u} := specULiftZIsTerminal
  let toBase : StackInGroupoids.Hom X (schemeStack Stacks.AlgebraicGeometry.integerBase.{u}) :=
    strongTransToOfPresheaf (P := yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u})
      (fun T _ => hZ.from T.as.unop) (fun _ _ _ _ => rfl) (fun _ _ => hZ.hom_ext _ _)
  -- A site containing the atlas and the étale presentation of its self-overlap.
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing.{u} {A.U, V}
  exact ⟨B, B.contains_integerBase, ⟨X, toBase⟩,
    ⟨markedCurveStack_absoluteDiagonal.{u} n, ⟨A⟩⟩,
    ⟨A, R, ⟨V, a, ha⟩, hB _ (Set.mem_insert _ _),
      hB _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩, rfl⟩

end HodgeAtoms.Stack.StacksBridge
