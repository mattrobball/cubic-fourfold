module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_cone
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.total.api

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The comparison with the chart family on the slice is natural on
test arrows and on projected vertical arrows over the same atlas map. -/
theorem bigJFixed_slice_chart_cone {S U : Scheme.{0}} {W : SchPseudofunctor.{0}}
    {X M : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (α : X ⟶ M)
    (z : W ⟶ (schemeStack U).toSchPseudofunctor)
    (p : (schemeStack U).toSchPseudofunctor ⟶ sliceExtension M)
    (j : W ⟶ sliceExtension X) (e : j ≫ sliceExtensionMap α ≅ z ≫ p) :
    let o : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U,⟨⟨𝟙 U⟩⟩⟩
    let t := (map p).obj o
    let R := map j ⋙ sliceExtensionTotalComparison X
    let G := map α
    let g := j ≫ sliceExtensionMap α
    ∃ a : ∀ x, G.obj (R.obj x) ⟶ t.fiber.1,
      (∀ x, eqToHom ((map j).obj x).fiber.2.symm ≫ (a x).base.left ≫ eqToHom t.fiber.2 =
        ((map z).obj x).fiber.down.as) ∧
      (∀ {x y} (f : x ⟶ y), G.map (R.map f) ≫ a y = a x) ∧
      ∀ (V : Scheme.{0}) (x y : W.obj ⟨op V⟩)
        (r : (z.app ⟨op V⟩).toFunctor.obj x ⟶ (z.app ⟨op V⟩).toFunctor.obj y)
        (l : (g.app ⟨op V⟩).toFunctor.obj x ⟶ (g.app ⟨op V⟩).toFunctor.obj y),
        l ≫ (e.hom.as.app ⟨op V⟩).toNatTrans.app y =
          (e.hom.as.app ⟨op V⟩).toNatTrans.app x ≫ (p.app ⟨op V⟩).toFunctor.map r →
        ∀ h : G.obj (R.obj ⟨V,x⟩) ⟶ G.obj (R.obj ⟨V,y⟩), HEq h l.1 →
          h ≫ a ⟨V,y⟩ = a ⟨V,x⟩ := by
  intro o t R G g
  obtain ⟨b,hb,hn,hv⟩ := bigJFixed_chart_cone z p g e
  let L := sliceExtensionTotalComparison M
  refine ⟨fun x => L.map (b x),fun x =>
    (sliceExtensionTotalComparison_map_base_left M (b x)).trans (hb x),?_,?_⟩
  · intro x y f
    have eq : map g ⋙ L = R ⋙ G := by
      unfold g L R G
      rw [Pseudofunctor.CoGrothendieck.map_comp_eq,Functor.assoc,mixedSwap_total,Functor.assoc]
    have h : L.map ((map g).map f) = G.map (R.map f) :=
      (Functor.congr_hom eq f).trans (by erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]; rfl)
    rw [← h,← Functor.map_comp,hn]
  · intro V x y r l hl h hh
    have eq : L.map ((ι (sliceExtension M) V).map l) = h :=
      (sliceExtensionTotalComparison_map_vertical M l).trans (eq_of_heq hh.symm)
    rw [← eq,← Functor.map_comp,hv V x y r l hl]
end HodgeAtoms
