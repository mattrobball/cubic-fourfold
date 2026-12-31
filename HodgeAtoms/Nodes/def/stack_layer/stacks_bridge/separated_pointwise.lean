module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparationAxioms
public import StacksFrontier.AlgebraicGeometry.Stacks.StructureMorphism
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_proper
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.isom_space_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u w

attribute [local instance] CategoryTheory.uliftCategory

/-- The structure morphism of the restriction `toAlgebraicStack B S hS 𝒳` is separated in the
sense of StacksFrontier exactly when, for every scheme `T` of `B`, every two objects `a`, `b` of
`𝒳` over `T` with the same structure map to `S`, and every `R : SpaceRep a b` (a representation
of the full 2-fibre product `h_T ×_{a, 𝒳, b} h_T`), the attached morphism
`R.isomToBase : Isom_T(a, b) ⟶ h_T` is proper. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_pointwise"]
theorem isSeparated_toAlgebraicStack_iff_forall_contains
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSeparated B S hS
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA)) ↔
      ∀ (T : Scheme.{u}), B.Contains T →
        ∀ (a b : StackInGroupoids.Hom (schemeStack T) 𝒳.X),
          𝒳.str ((a.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
            𝒳.str ((b.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) →
          ∀ R : SpaceRep a b, IsProperHom R.isomToBase := by
  rw [isSeparated_toAlgebraicStack_iff_isProper_isomRestriction.{u, w} B S hS 𝒳 h𝒳 hA]
  constructor
  · intro h T hT a b hab R
    obtain ⟨π, hπ⟩ := exists_etalePresentation_isomSpace_contains B 𝒳 hA hT a b R
    let U : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hT
      (𝒳.str ((a.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))
    have hR := relativeDiagonalTest_isomSpace_algebraic R
    have hG := isAlgebraicSpace_spaceRestriction B U.left.obj U.left.property R.isomSpace hR
      R.isomToBase π hπ
    exact (isProperHom_iff_isProper_spaceRestriction B S hS U R.isomSpace hR R.isomToBase π hπ
      hG).2 (h U a b rfl hab.symm R hG)
  · intro h U a b ha hb R hG
    obtain ⟨π, hπ⟩ := exists_etalePresentation_isomSpace_contains B 𝒳 hA U.left.property a b R
    have hR := relativeDiagonalTest_isomSpace_algebraic R
    exact (isProperHom_iff_isProper_spaceRestriction B S hS U R.isomSpace hR R.isomToBase π hπ
      hG).1 (h U.left.obj U.left.property a b (ha.trans hb.symm) R)

end HodgeAtoms.Stack.StacksBridge
