module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

/-- Moving an identification of objects to the other side of an equation of arrows. -/
theorem eq_eqToHom_comp_of_comp_eqToHom {C : Type*} [Category C] {a b a' b' : C} (ha : a = a')
    (hb : b = b') {f : a ⟶ b} {k : a' ⟶ b'} (h : f ≫ eqToHom hb = eqToHom ha ≫ k) :
    f = eqToHom ha ≫ k ≫ eqToHom hb.symm := by
  subst ha
  subst hb
  simpa using h

/-- The base scheme of the big flat point of a scheme chart is the scheme of the chart, and the base
map of the image of an arrow of charts is the map of schemes that the arrow induces. -/
theorem schemeChartToBigFlat_base_map {S : Scheme.{u}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1}) :
    ∃ h : ∀ A : SchemeCharts(sliceExtension F),
        (totalProj F).obj ((schemeChartToBigFlat F).obj A) = A.U,
      ∀ {A B : SchemeCharts(sliceExtension F)} (f : A ⟶ B),
        (totalProj F).map ((schemeChartToBigFlat F).map f) =
          eqToHom (h A) ≫ AlgSpace.ofScheme.preimage (A.chart.inv ≫ f.hom.φ ≫ B.chart.hom) ≫
            eqToHom (h B).symm := by
  let q := schemeChartToBigFlatPrefunctor (sliceExtension F)
  refine ⟨fun A => (q.obj A).fiber.2, ?_⟩
  intro A B f
  have hc := (sliceExtensionTotalComparisonProjection F).hom.naturality (q.map f)
  exact eq_eqToHom_comp_of_comp_eqToHom ((q.obj A).fiber.2) ((q.obj B).fiber.2) hc

/-- An isomorphism in the fibre of the slice extension over a scheme gives an isomorphism of the
underlying points of the total category whose base map is the identification of the bases. -/
theorem exists_point_iso_of_fibre_iso {S : Scheme.{u}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1}) {W : Scheme.{u}}
    (cW : W ⟶ S) (y : F.obj ⟨op (Over.mk cW)⟩) (a : (totalProj F).Fiber W)
    (i : a ≅ (inclFibre (F := F) W cW).obj y) :
    ∃ γ : a.1 ≅ (⟨Over.mk cW, y⟩ : Pseudofunctor.CoGrothendieck F),
      (totalProj F).map γ.hom = eqToHom a.2 := by
  refine ⟨Functor.Fiber.fiberInclusion.mapIso i, ?_⟩
  have hl : (totalProj F).IsHomLift (𝟙 W) (i.hom.1) := i.hom.2
  have := IsHomLift.fac' (totalProj F) (𝟙 W) (i.hom.1)
  refine this.trans ?_
  rw [Category.id_comp, eqToHom_trans]
  rfl

end HodgeAtoms.Stack
