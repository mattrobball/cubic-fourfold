module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

/-- A torsor over a test scheme gives the classifying map to BG by the
stack-valued Yoneda construction. -/
@[blueprint "torsor_classifying_map"]
theorem torsor_classifyingMap_exists {S : Scheme.{u}} (G B : Over S) [GrpObj G]
    [IsAffineHom G.hom] (P : QuotientStackObj G (Over.mk (𝟙 S)) B) :
    ∃ b : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom)))
        (quotientStackOver G (Over.mk (𝟙 S))),
      Nonempty ((b.left.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
        (show (quotientStackOver G (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩ from
          SliceExtension.mk B.hom P)) := by
  let Z := quotientStackOver G (Over.mk (𝟙 S))
  let x : Z.X.toSchPseudofunctor.CoGrothendieck := ⟨B.left, SliceExtension.mk B.hom P⟩
  let a := projectiveBundlePoint x
  have overBase : ∀ (T : Scheme.{u})
      (y : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))).X.toSchPseudofunctor.obj
        ⟨op T⟩),
      Z.str ((a.app ⟨op T⟩).toFunctor.obj y) =
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))).str y := by
    intro T y
    rfl
  refine ⟨StackOver.Hom.mk' a overBase, ⟨?_⟩⟩
  exact (Cat.Hom.toNatIso (Z.X.toSchPseudofunctor.mapId ⟨op B.left⟩)).app x.fiber

end HodgeAtoms.Stack
