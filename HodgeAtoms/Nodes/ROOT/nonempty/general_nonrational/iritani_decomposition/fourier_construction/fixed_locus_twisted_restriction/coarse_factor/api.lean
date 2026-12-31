module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.coarse_lift.api
import all HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion

public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Factor coarse evaluation continuously through a closed subscheme
whenever every evaluated complex stack object lifts to that subscheme. -/
theorem bigJFixed_coarse_factor {X : StackOver S} (hX : IsSeparatedDMFiniteType X)
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom X (StackOver.ofAlgSpace M))
    (hπ : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M.left π.left)
    {F Y : Over S} (i : F ⟶ Y) [IsClosedImmersion i.left]
    (f : StackOver.Hom X (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Y)))
    (h : ∀ t, ∃ b : S ⟶ F.left, b ≫ i.left =
      ((f.left.app ⟨op S⟩).toFunctor.obj t).down.as) :
    let p := (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
    let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)
    let ev := cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hX π hπ f).val).hom
    ∃ r : C(complexAlgebraicSpaceRealization.obj M, ComplexPoint F),
      ev = (Point.continuousMap i).comp r := by
  intro p cmp ev
  have lift (u : complexAlgebraicSpaceRealization.obj M) :
      ∃ v : ComplexPoint F, Point.map i v = ev u := by
    obtain ⟨t,ht⟩ := coarseModuliFactorOver_lift hX π hπ Y f (ev u)
      ⟨u,(cmp.apply_symm_apply _).symm⟩
    obtain ⟨b,hb⟩ := h t
    have e : b ≫ i.left = (ev u).left := hb.trans ht
    have hw : b ≫ F.hom = 𝟙 S := by
      rw [← Over.w i, ← Category.assoc, e]
      exact Over.w (ev u)
    exact ⟨Over.homMk b hw, by apply Over.OverMorphism.ext; exact e⟩
  choose r hr using lift
  have hc : Continuous r := (ComplexPoint.isEmbedding_map_of_closedImmersion i).continuous_iff.mpr
    (show Continuous (Point.map i ∘ r) from (funext hr : Point.map i ∘ r = ev).symm ▸ ev.continuous)
  exact ⟨⟨r,hc⟩,ContinuousMap.ext fun u => (hr u).symm⟩

end HodgeAtoms
