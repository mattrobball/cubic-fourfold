module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.coarse_lift.api
import all HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion

import all HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- A scheme map into the stack over a closed inclusion induces a section
of the coarse evaluation with codomain restricted to that inclusion. -/
theorem bigJFixed_coarse_section {G : StackOver S} (hG : IsSeparatedDMFiniteType G)
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom G (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack G hG.1 hG.2.1 hG.2.2 M.left π.left)
    {F Y : Over S} (i : F ⟶ Y) [IsClosedImmersion i.left]
    (f : StackOver.Hom G (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Y))) :
    let R : StackOver S := ⟨schemeStack F.left, schemeStackMap F.hom⟩
    let b := (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
    let cmp := IsHomeomorph.homeomorph b (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)
    let ev := cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hG π hc f).val).hom
    ∀ (r : C(complexAlgebraicSpaceRealization.obj M, ComplexPoint F)),
      ev = (Point.continuousMap i).comp r →
    ∀ (p : StackOver.Hom R G),
      (∀ (Z : Scheme.{0}) (k : Z ⟶ F.left),
        (((p.left.vcomp f.left).app ⟨op Z⟩).toFunctor.obj ⟨⟨k⟩⟩).down.as = k ≫ i.left) →
    ∀ (g : (Over.post AlgSpace.ofScheme).obj F ⟶ M),
      Nonempty (Pseudofunctor.StrongTrans.Modification (p.left.vcomp π.left)
        (HodgeAtoms.Stack.ofPresheafHom g.left.hom)) →
      complexAlgebraicSpaceSchemeMap F g ≫ TopCat.ofHom r = 𝟙 _ := by
  intro R b cmp ev r hr p hp g hg
  obtain ⟨β⟩ := hg
  let a := coarseModuliFactorOver hG π hc f
  obtain ⟨α⟩ := a.property
  ext x : 1
  let z := (complexAlgebraicSpaceSchemeMap F g) x
  have hz : z.val = g.left.hom.app (op S) x.left := by
    have e := ConcreteCategory.congr_hom (g.left.hom.naturality x.left.op) (𝟙 F.left)
    change g.left.hom.app (op S) (x.left ≫ 𝟙 F.left) =
      M.left.obj.map x.left.op (g.left.hom.app (op F.left) (𝟙 _)) at e
    rw [Category.comp_id] at e
    exact e.symm
  let t := (p.left.app ⟨op S⟩).toFunctor.obj ⟨⟨x.left⟩⟩
  have ht := hom_eq M.left.obj ((β.app ⟨op S⟩).toNatTrans.app ⟨⟨x.left⟩⟩)
  have he := hom_eq (yoneda.obj Y.left) ((α.app ⟨op S⟩).toNatTrans.app t)
  change r z = x
  apply (ComplexPoint.isEmbedding_map_of_closedImmersion i).injective
  change ((Point.continuousMap i).comp r) z = _
  rw [← hr]
  apply cmp.injective
  change cmp (cmp.symm ((complexAlgebraicSpaceRealization.map a.val) z)) = _
  rw [cmp.apply_symm_apply]
  apply Subtype.ext
  change a.val.left.hom.app (op S) z.val = (x.left ≫ i.left) ≫ 𝟙 Y.left
  rw [Category.comp_id, hz]
  exact (congrArg (a.val.left.hom.app (op S)) ht.symm).trans (he.trans (hp S x.left))

end HodgeAtoms
