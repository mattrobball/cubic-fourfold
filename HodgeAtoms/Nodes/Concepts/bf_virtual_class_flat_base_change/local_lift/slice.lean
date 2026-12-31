module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import Mathlib.Algebra.Category.Grp.Ulift
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.local_lift.cover
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.local_lift.section_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_cover

public section

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false in
local notation "Xₛ" => (StackOver.ofSlice F hF hStk).X
set_option quotPrecheck false in
local notation "bC" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} (Pseudofunctor.CoGrothendieck F))

/-- A comparison of presheaf maps over a slice extension identifies lifts locally
on the big flat site with lifts along an fppf covering sieve of the base scheme. -/
theorem slice_local_lift_iff
    {A₀ A₁ : (Xₛ).toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ AddCommGrpCat.{0}}
    {B₀ B₁ : (AsSmall.{1} F.CoGrothendieck)ᵒᵖ ⥤ AddCommGrpCat.{1}}
    (δ : A₀ ⟶ A₁) (d : B₀ ⟶ B₁)
    (e₀ : A₀ ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (bC).op ⋙ B₀)
    (e₁ : A₁ ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (bC).op ⋙ B₁)
    (hδ : Functor.whiskerRight δ AddCommGrpCat.uliftFunctor.{1} ≫ e₁.hom =
      e₀.hom ≫ Functor.whiskerLeft (bC).op d)
    {x : (Xₛ).toSchPseudofunctor.CoGrothendieck} {W : AsSmall.{1} F.CoGrothendieck}
    (κ : W ≅ (bC).obj x) (m : A₁.obj (op x)) :
    (∃ R ∈ (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology W,
      ∀ ⦃Z : AsSmall.{1} F.CoGrothendieck⦄ (r : Z ⟶ W), R r →
        ∃ a : B₀.obj (op Z), d.app (op Z) a =
          B₁.map r.op (B₁.map κ.hom.op (e₁.hom.app (op x) (ULift.up m)))) ↔
      ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
        ∃ a : A₀.obj (op (restrictPoint x f)),
          δ.app (op (restrictPoint x f)) a = A₁.map (restrictPointMap x f).op m := by
  let G : (Xₛ).toSchPseudofunctor.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck := bC
  let p := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
    Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S
  have hG : G.IsEquivalence := sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence F
  let e : G ⋙ p ≅ Pseudofunctor.CoGrothendieck.forget (Xₛ).toSchPseudofunctor := by
    refine NatIso.ofComponents (fun z => eqToIso z.fiber.2) ?_
    intro z z' f
    exact (Iso.inv_comp_eq (eqToIso z.fiber.2)).mp
      (HodgeAtoms.sliceExtensionTotalComparison_map_base_left F f)
  let t := B₁.map κ.hom.op (e₁.hom.app (op x) (ULift.up m))
  let R := Presheaf.imageSieve d t
  have h := (@bigFlat_mem_iff_pushforward_scheme S F (fun T => hF (op T)) site W R).trans (@pushforward_cover_iff_restrictPoint Xₛ _ _ G hG p e W x κ R)
  constructor
  · rintro ⟨U, hU, hu⟩
    obtain ⟨V, hV, hv⟩ := h.mp (GrothendieckTopology.superset_covering _ (show U ≤ R from hu) hU)
    exact ⟨V, hV, fun _ f hf =>
      (imageSieve_iff_of_section_comparison G δ d e₀ e₁ hδ κ (restrictPointMap x f) m).mp (hv f hf)⟩
  · rintro ⟨V, hV, hv⟩
    refine ⟨R, h.mpr ⟨V, hV, ?_⟩, fun _ _ hr => hr⟩
    intro T f hf
    exact (imageSieve_iff_of_section_comparison G δ d e₀ e₁ hδ κ (restrictPointMap x f) m).mpr (hv f hf)

end HodgeAtoms.Stack
