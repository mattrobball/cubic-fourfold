module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object.over_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleGlobalFunctions

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

open CategoryTheory.Limits

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

set_option backward.isDefEq.respectTransparency false in
/-- The scheme-chart inclusion is compatible-preserving for the big fppf site topology.
Step of `big_flat_small_chart_continuous`. -/
@[blueprint "big_flat_small_chart_compatible_preserving"]
theorem bigFlatSmallChartCompatiblePreserving
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (_hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T))) :
    CompatiblePreserving.{1} site.siteTopology (schemeChartToBigFlat F) := by
  apply Stacks.Sites.compatiblePreserving_of_lift
  intro Y₁ Y₂ Z g₁ g₂ X f₁ f₂ e
  let G := schemeChartToBigFlat F
  let P := Pseudofunctor.CoGrothendieck.forget F
  let B := G ⋙ P
  have hp : ∃ W, ∃ (p : W ⟶ Y₁) (q : W ⟶ Y₂), p ≫ g₁ = q ≫ g₂ ∧
      IsPullback (B.map p) (B.map q) (B.map g₁) (B.map g₂) := by
    -- Use the actual scheme pullback for the new chart. Its first projection
    -- is étale by base change, and the second lifts over the common target.
    let H := G ⋙ totalProj F
    obtain ⟨d, hd⟩ := schemeChartToBigFlat_projection F
    let R := pullback (H.map g₁) (H.map g₂)
    let a : AlgSpace.ofScheme.obj R ⟶ Y₁.object.V :=
      ⟨yoneda.map (pullback.fst (H.map g₁) (H.map g₂)) ≫ (d Y₁).hom⟩
    let b : AlgSpace.ofScheme.obj R ⟶ Y₂.object.V :=
      ⟨yoneda.map (pullback.snd (H.map g₁) (H.map g₂)) ≫ (d Y₂).hom⟩
    have h : IsPullback a.hom b.hom g₁.hom.φ.hom g₂.hom.φ.hom := by
      refine ((IsPullback.of_hasPullback (H.map g₁) (H.map g₂)).map yoneda).of_iso
        (Iso.refl _) (d Y₁) (d Y₂) (d Z) ?_ ?_ (hd g₁) (hd g₂)
      · exact (Category.id_comp a.hom).symm
      · exact (Category.id_comp b.hom).symm
    have hb : IsEtaleSpaceHom g₂.hom.φ :=
      isEtaleSpaceHom_of_stackMaps_repEtale g₂.hom.φ Y₂.object.v Z.object.v
        g₂.hom.iso Y₂.object.isEtale Z.object.isEtale
    have ha := isEtaleSpaceHom_of_isPullback_fst a b g₁.hom.φ g₂.hom.φ h hb
    let V : AlgebraicSpaceEtaleObject (sliceExtension F) :=
      { V := AlgSpace.ofScheme.obj R
        v := (HodgeAtoms.Stack.ofPresheafHom a.hom).vcomp Y₁.object.v
        isEtale := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff a).mp ha)
          Y₁.object.isEtale }
    let W : SchemeCharts(sliceExtension F) :=
      { object := V, U := R, chart := Iso.refl _ }
    let p : W ⟶ Y₁ := ⟨⟨a, by open scoped Pseudofunctor.StrongTrans in exact Iso.refl _⟩⟩
    have hab : b ≫ g₂.hom.φ = EtaleSiteHom.φ (p.hom ≫ g₁.hom) := by
      ext1
      exact h.w.symm
    obtain ⟨r, hr, hcomp⟩ := etaleSite_overLift (p.hom ≫ g₁.hom) g₂.hom b hab
    let q : W ⟶ Y₂ := ⟨r⟩
    have he : p ≫ g₁ = q ≫ g₂ := by
      ext1
      exact hcomp.symm
    refine ⟨W, p, q, he, ?_⟩
    -- Reflect the square from presheaves back through Yoneda and the slice.
    apply IsPullback.of_map (Over.forget S) (by rw [← B.map_comp, he, B.map_comp])
    apply IsPullback.of_map yoneda (by
      rw [← Functor.map_comp, ← B.map_comp, he, B.map_comp, Functor.map_comp])
    have hs : IsPullback p.hom.φ.hom q.hom.φ.hom g₁.hom.φ.hom g₂.hom.φ.hom := by
      rw [show q.hom.φ = b from hr]
      exact h
    have hi : ∀ {A C : SchemeCharts(sliceExtension F)} (t : A ⟶ C),
        t.hom.φ.hom ≫ (d C).inv = (d A).inv ≫ yoneda.map (H.map t) := by
      intro A C t
      rw [Iso.eq_inv_comp, ← Category.assoc, ← hd t, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    exact hs.of_iso (d W).symm (d Y₁).symm (d Y₂).symm (d Z).symm
      (hi p) (hi q) (hi g₁) (hi g₂)
  obtain ⟨W, p, q, he, hpb⟩ := hp
  have hc : P.map f₁ ≫ B.map g₁ = P.map f₂ ≫ B.map g₂ := by
    exact (P.map_comp f₁ (G.map g₁)).symm.trans ((congrArg P.map e).trans
      (P.map_comp f₂ (G.map g₂)))
  let l := hpb.lift (P.map f₁) (P.map f₂) hc
  -- Over a groupoid-valued pseudofunctor every arrow is strongly Cartesian.
  have cart {U V : Pseudofunctor.CoGrothendieck F} (f : U ⟶ V) :
      P.IsStronglyCartesian (P.map f) f := by
    let := hF (op U.base)
    exact Pseudofunctor.CoGrothendieck.isStronglyCartesian_of_isIso_fiber f
  let hpCart := cart (G.map p)
  let hgCart := cart (G.map g₂)
  obtain ⟨k, ⟨hk, h₁⟩, _⟩ := Functor.IsStronglyCartesian.universal_property
    P (P.map (G.map p)) (G.map p) l (P.map f₁) (hpb.lift_fst _ _ hc).symm f₁
  refine ⟨W, p, q, k, he, h₁, ?_⟩
  have h₂ : P.IsHomLift (P.map f₂) (k ≫ G.map q) := by
    have e₂ : l ≫ P.map (G.map q) = P.map f₂ := hpb.lift_snd _ _ hc
    rw [← e₂]
    infer_instance
  have ht : (k ≫ G.map q) ≫ G.map g₂ = f₂ ≫ G.map g₂ := by
    rw [Category.assoc, ← G.map_comp, ← he, G.map_comp, ← Category.assoc, h₁]
    exact e
  exact Functor.IsStronglyCartesian.ext P (P.map (G.map g₂)) (G.map g₂) (P.map f₂) ht

end HodgeAtoms.Stack
