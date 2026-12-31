module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat_prefunctor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.«def».stack_layer.points.map

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

set_option backward.isDefEq.respectTransparency false in
/-- An etale covering family of scheme charts becomes an fppf covering family over `S`
after mapping to the total category and projecting to schemes over `S`. Step of
`big_flat_small_chart_continuous`. -/
@[blueprint "big_flat_small_etale_family_fppf"]
theorem bigFlatSmallEtaleFamilyFppf
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (X : SchemeCharts(sliceExtension F)) (R : Presieve X)
    (hEt : ∀ {A : SchemeCharts(sliceExtension F)} (f : A ⟶ X), R f →
      IsEtaleSpaceHom f.hom.φ)
    (hSurj : ∀ x : HodgeAtoms.Stack.Points X.object.V.obj,
      ∃ (A : SchemeCharts(sliceExtension F)) (f : A ⟶ X), R f ∧
        ∃ y : HodgeAtoms.Stack.Points A.object.V.obj,
          HodgeAtoms.Stack.Points.map f.hom.φ.hom y = x) :
    (Sieve.generate R).functorPushforward
        (schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F) ∈
      (Scheme.fppfTopology.over S)
        ((schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F).obj X) := by
  let G := schemeChartToBigFlat F ⋙ Pseudofunctor.CoGrothendieck.forget F
  let q := schemeChartToBigFlatPrefunctor (sliceExtension F)
  obtain ⟨d, hd⟩ := schemeChartToBigFlatPrefunctor_charts (sliceExtension F)
  -- Transport the chart isomorphisms along the comparison of the two projections.
  let i (A : SchemeCharts(sliceExtension F)) : (q.obj A).base ≅ (G.obj A).left :=
    (sliceExtensionTotalComparisonProjection F).symm.app (q.obj A)
  let e (A : SchemeCharts(sliceExtension F)) : A.object.V ≅ AlgSpace.ofScheme.obj (G.obj A).left :=
    d A ≪≫ AlgSpace.ofScheme.mapIso (i A)
  have he : ∀ {A : SchemeCharts(sliceExtension F)} (f : A ⟶ X),
      (e A).hom ≫ AlgSpace.ofScheme.map (G.map f).left = f.hom.φ ≫ (e X).hom := by
    intro A f
    have hn : (q.map f).base ≫ (i X).hom = (i A).hom ≫ (G.map f).left :=
      (sliceExtensionTotalComparisonProjection F).inv.naturality (q.map f)
    dsimp only [e, Iso.trans_hom, Functor.mapIso_hom]
    rw [Category.assoc, ← Functor.map_comp, ← hn, Functor.map_comp, ← Category.assoc,
      hd f, Category.assoc]
  have hEt' : ∀ {A : SchemeCharts(sliceExtension F)} (f : A ⟶ X), R f →
      Etale (G.map f).left := by
    intro A f hf
    have h : AlgSpace.ofScheme.map (G.map f).left ≫ (e X).inv =
        (e A).inv ≫ f.hom.φ := by
      rw [← cancel_epi (e A).hom, ← Category.assoc, he f]
      simp
    apply (schemeYoneda_morphism_isEtale_iff _ _ _).2
    refine isEtaleSpaceHom_of_isPullback_fst _ (e A).inv (e X).inv f.hom.φ ?_ (hEt f hf)
    exact IsPullback.of_vert_isIso
      ⟨congrArg (fun g : AlgSpace.ofScheme.obj (G.obj A).left ⟶ X.object.V => g.hom) h⟩
  have hSurj' : ∀ x : (G.obj X).left, ∃ (A : SchemeCharts(sliceExtension F)) (f : A ⟶ X),
      R f ∧ ∃ y : (G.obj A).left, (G.map f).left y = x := by
    intro x
    obtain ⟨A, f, hf, z, hz⟩ := hSurj (Points.map (e X).inv.hom (schemePoint _ x))
    have hn : (e A).hom.hom ≫ yoneda.map (G.map f).left = f.hom.φ.hom ≫ (e X).hom.hom :=
      congrArg (fun g : A.object.V ⟶ AlgSpace.ofScheme.obj (G.obj X).left => g.hom) (he f)
    have hi : (e X).inv.hom ≫ (e X).hom.hom = 𝟙 _ :=
      congrArg (fun g : AlgSpace.ofScheme.obj (G.obj X).left ⟶
        AlgSpace.ofScheme.obj (G.obj X).left => g.hom) (e X).inv_hom_id
    obtain ⟨a, ha⟩ := Points.exists_rep (F := yoneda.obj (G.obj A).left)
      (Points.map (e A).hom.hom z)
    have hp : Points.map (yoneda.map (G.map f).left) (Points.mk a) =
        schemePoint _ x := by
      rw [ha, ← pointsMap_comp, hn, pointsMap_comp, hz, ← pointsMap_comp, hi, pointsMap_id]
    rw [Points.map_mk, schemePoint_eq] at hp
    -- Evaluate the agreement over a common field at its unique point.
    obtain ⟨L, hL, i, j, h⟩ := points_mk_eq_iff.mp hp
    obtain ⟨t⟩ := (isSpecOfField_subsingleton hL).2
    let u : a.S ⟶ (G.obj A).left := a.x
    have hw : i ≫ u ≫ (G.map f).left = j ≫ (G.obj X).left.fromSpecResidueField x := h
    refine ⟨A, f, hf, (i ≫ u) t, ?_⟩
    rw [← Scheme.Hom.comp_apply, Category.assoc, hw, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  rw [Scheme.fppfTopology.mem_over_iff, Sieve.overEquiv_apply,
    ← Sieve.functorPushforward_comp, ← Sieve.generate_map_eq_functorPushforward]
  apply Precoverage.generate_mem_toGrothendieck (J := Scheme.fppfPrecoverage)
  constructor
  · intro x
    obtain ⟨A, f, hf, y, hy⟩ := hSurj' x
    exact ⟨_, _, Presieve.map.of (Presieve.map.of hf), y, hy⟩
  · rintro _ _ ⟨hf⟩
    have h := Etale.iff_flat_and_formallyUnramified.mp (hEt' _ hf)
    exact ⟨h.1, h.2.2⟩

end HodgeAtoms.Stack
