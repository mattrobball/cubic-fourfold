module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marked.project
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.chain
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
/-- Project the comparison with the marked point and transport its vertical translation to the neutral torsor. -/
theorem fixedLabelFibre {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (hc : ∀ (U : Over S) (g h : (yonedaGrp.obj G).obj (op U)), g * h = h * g)
    (L : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (W : L.CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    {J : (sliceExtension L).CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (e : J ≅ sliceExtensionTotalComparison L ⋙ W)
    {V : Scheme.{0}} {x : (totalProj L).Fiber V} {y : L.CoGrothendieck} (d : x.val ≅ y)
    {B : Over S} (k : (trivialTorsorFunctor G).obj B ≅ J.obj ⟨V,x⟩)
    (hk : ∃ h, k.hom.base.left = eqToHom h)
    (he : ∃ h, (e.hom.app ⟨V,x⟩).base.left = eqToHom h)
    (hd : ∃ h, (W.map d.hom).base.left = eqToHom h)
    (s : (W.obj y).base ⟶ (W.obj y).fiber.E) (hs : s ≫ (W.obj y).fiber.π = 𝟙 _)
    (U : Over S) (hy : (W.obj y).base = U) (g : U ⟶ G.X) (t : y ⟶ y)
    (ht : W.map t = verticalBaseAt G (W.obj y).fiber
      (pointedTorsorTranslation G (W.obj y).fiber s hs (eqToHom hy ≫ g⁻¹)))
    (u : x ≅ x) (hu : u.hom.val ≫ d.hom = d.hom ≫ t) :
    ∃ p : B = U, k.hom ≫ J.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension L) V).map u.inv) ≫ k.inv =
      trivialTorsorRightTranslation G (eqToHom p ≫ g) := by
  refine fixedLabelConjugate G hc (sliceExtensionTotalComparison L) W (J := J) e
    (x := ⟨V,x⟩) (y := y) d k hk he hd s hs U hy g t ht
    ((Pseudofunctor.CoGrothendieck.ι (sliceExtension L) V).mapIso u) ?_
  exact (congrArg (· ≫ d.hom) (sliceExtensionTotalComparison_map_vertical L u.hom)).trans hu
end HodgeAtoms.Stack
