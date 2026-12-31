module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.chart_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_fibre_essentially_small
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck
import StacksFrontier.CategoryTheory.FiberedCategory.FibreProducts
open CategoryTheory.Limits
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Chartwise essential smallness implies essential smallness on all big flat tests. -/
theorem normalSmallOnTests {S : Scheme.{0}} {I : Type*}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (Y : StackOver S)
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X Y.X)
    (charts : I → RelativeConeEmbeddingChart p)
    (joint : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T)
        (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (j : I) (R : SpaceRep (charts j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (Q : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (hQ : Q.IsPrestack ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
      site.siteTopology))
    (hlocal : ∀ (c : RelativeConeEmbeddingChart p)
      (Z : Over ((schemeChartToBigFlat F ⋙ AsSmall.up.{0, 1, 1}).obj
        (normalSheafChartEtaleObject c))), EssentiallySmall.{0} (Q.obj ⟨op Z.left⟩))
    (W : AsSmall.{1} F.CoGrothendieck) : EssentiallySmall.{0} (Q.obj ⟨op W⟩) := by
  have : ∀ V : Over S, IsGroupoid (F.obj ⟨op V⟩) := fun V => hF (op V)
  have : HasPullbacks F.CoGrothendieck := by
    refine @hasPullbacks_of_hasLimit_cospan F.CoGrothendieck _ ?_
    intro X Y Z f g
    let p := Pseudofunctor.CoGrothendieck.forget F
    have : p.IsStronglyCartesian (p.map f) f :=
      Functor.IsFiberedInGroupoids.isStronglyCartesian
        (p := Pseudofunctor.CoGrothendieck.forget F) _ f
    exact Stacks.CategoryTheory.Functor.IsFibered.hasPullback_of_isStronglyCartesian p f g
  refine normalSmallDescent Q (J := (AsSmall.down :
    AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology) ?_ W
  intro B
  obtain ⟨A, V, f, hf, h⟩ := normalSmallChartCover F hF hStk site Y p charts joint B
  refine ⟨A, V, f, hf, fun i => ?_⟩
  obtain ⟨j, ⟨g⟩⟩ := h i
  exact hlocal (charts j) (Over.mk g)

end HodgeAtoms.Stack
