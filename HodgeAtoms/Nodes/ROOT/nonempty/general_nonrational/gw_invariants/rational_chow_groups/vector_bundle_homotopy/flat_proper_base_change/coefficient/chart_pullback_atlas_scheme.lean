module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.space_rep_presentation_hit_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.repEtale_to_repSmooth
import StacksFrontier.AlgebraicGeometry.Descent.SurjectiveEtaleDescent
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Noetherian
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_lift_rep_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Compatibility of the two composites to `Y` from a 2-fibre-product cone: if `E` is a cone
over `aV` and `p0 ≫ snd` with projections to the two schemes isomorphic to `smu` and `sms`, and
`(fst, g)` is isomorphic to `(snd, incl)` on the product, then the composite through `p0` and the
first projection to `Y` is isomorphic to the composite through `sms`, `aV` and the inclusion. -/
private def compatIsoAux {P X M Uu N Q Vv Rr : SchPseudofunctor.{u}}
    {E : P ⟶ M} {S0 : M ⟶ X} {F0 : M ⟶ Uu} {smu : P ⟶ X} {sms : P ⟶ Uu}
    {p0 : X ⟶ N} {F1 : N ⟶ Q} {S1 : N ⟶ Vv} {gL : Q ⟶ Rr} {iL : Vv ⟶ Rr} {aV : Uu ⟶ Vv}
    (isoU : E ≫ S0 ≅ smu) (isoS : E ≫ F0 ≅ sms)
    (isoGi : F1 ≫ gL ≅ S1 ≫ iL) (isoProd : F0 ≫ aV ≅ S0 ≫ (p0 ≫ S1)) :
    ((smu ≫ p0) ≫ F1) ≫ gL ≅ ((sms ≫ aV) ≫ iL) :=
  Bicategory.whiskerRightIso (α_ smu p0 F1) gL ≪≫
    (α_ smu (p0 ≫ F1) gL) ≪≫
    Bicategory.whiskerLeftIso smu (α_ p0 F1 gL) ≪≫
    Bicategory.whiskerRightIso isoU.symm (p0 ≫ (F1 ≫ gL)) ≪≫
    (α_ (E ≫ S0) p0 (F1 ≫ gL)).symm ≪≫
    Bicategory.whiskerLeftIso ((E ≫ S0) ≫ p0) isoGi ≪≫
    (α_ ((E ≫ S0) ≫ p0) S1 iL).symm ≪≫
    Bicategory.whiskerRightIso (α_ (E ≫ S0) p0 S1) iL ≪≫
    Bicategory.whiskerRightIso (α_ E S0 (p0 ≫ S1)) iL ≪≫
    Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso E isoProd.symm) iL ≪≫
    Bicategory.whiskerRightIso (α_ E F0 aV).symm iL ≪≫
    Bicategory.whiskerRightIso (Bicategory.whiskerRightIso isoS aV) iL

/-- The second projection of a composite cone through a swap and a lifted map is isomorphic to
the first projection of the original cone, given the projection isomorphisms for the lift, the
swap, and the cone. -/
private def sndCompIsoAux {P M N X Y : SchPseudofunctor.{u}}
    {E : P ⟶ M} {sw : M ⟶ N} {m : N ⟶ X} {sndT : X ⟶ Y} {sndN : N ⟶ Y} {fstM : M ⟶ Y}
    {sms : P ⟶ Y} (hmsnd : m ≫ sndT ≅ sndN) (hswapSnd : sw ≫ sndN ≅ fstM)
    (isoS : E ≫ fstM ≅ sms) :
    ((E ≫ sw) ≫ m) ≫ sndT ≅ sms :=
  (α_ (E ≫ sw) m sndT) ≪≫
    Bicategory.whiskerLeftIso (E ≫ sw) hmsnd ≪≫
    (α_ E sw sndN) ≪≫
    Bicategory.whiskerLeftIso E hswapSnd ≪≫
    isoS

/-- `HoldsViaSome P` is unchanged by precomposition with an isomorphism of presheaves. -/
private theorem holdsViaSome_comp_iso_iff {P : MorphismProperty Scheme.{u}}
    {X Y : SchemePresheaf.{u}} {T : Scheme.{u}} (φ : X ≅ Y) (q : Y ⟶ yoneda.obj T) :
    HoldsViaSome P (φ.hom ≫ q) ↔ HoldsViaSome P q := by
  constructor
  · rintro ⟨π, hπ⟩
    let π' : EtalePresentation Y := ⟨π.U, π.a ≫ φ.hom, π.isEtaleAtlas.comp_iso φ⟩
    refine ⟨π', ?_⟩
    have hπ' : π'.a ≫ q = π.a ≫ (φ.hom ≫ q) := by
      simp only [π', Category.assoc]
    rw [hπ']
    exact hπ
  · rintro ⟨π, hπ⟩
    let π' : EtalePresentation X := ⟨π.U, π.a ≫ φ.inv, π.isEtaleAtlas.comp_iso φ.symm⟩
    refine ⟨π', ?_⟩
    have hπ' : π'.a ≫ (φ.hom ≫ q) = π.a ≫ q := by
      show (π.a ≫ φ.inv) ≫ (φ.hom ≫ q) = π.a ≫ q
      rw [Category.assoc π.a φ.inv (φ.hom ≫ q), ← Category.assoc φ.inv φ.hom q,
        Iso.inv_hom_id, Category.id_comp]
    rw [hπ']
    exact hπ

/-- Common étale surjective cover of two scheme maps to a stack, the first only assumed
representable étale, the second also representable surjective, compatible over a scheme-valued
projection of the stack. Adapted from `common_cover_over_base` in
`flat_and_pure_rel_dim_comp`. -/
private theorem commonCoverEtaleSurjective {G : StackInGroupoids.{u}} {T U₁ U₂ : Scheme.{u}}
    (πT : G.toSchPseudofunctor.StrongTrans (schemeStack T).toSchPseudofunctor)
    (p₁ : (schemeStack U₁).toSchPseudofunctor.StrongTrans G.toSchPseudofunctor)
    (p₂ : (schemeStack U₂).toSchPseudofunctor.StrongTrans G.toSchPseudofunctor)
    (hp₁E : IsRepresentableWith (HoldsViaSome @Etale) p₁)
    (hp₂E : IsRepresentableWith (HoldsViaSome @Etale) p₂)
    (hp₂S : IsRepresentableWith (HoldsViaSome @Surjective) p₂) :
    ∃ (C : Scheme.{u}) (c₁ : C ⟶ U₁) (c₂ : C ⟶ U₂),
      Etale c₁ ∧ Surjective c₁ ∧ Etale c₂ ∧
      c₁ ≫ yoneda.preimage (homOfStrongTrans (p₁.vcomp πT)) =
      c₂ ≫ yoneda.preimage (homOfStrongTrans (p₂.vcomp πT)) := by
  have exists_etale_surj_rep : ∀ {S : Scheme.{u}}
      (t : (schemeStack S).toSchPseudofunctor.StrongTrans G.toSchPseudofunctor),
      ∃ (R : SpaceRep p₂ t) (π : EtalePresentation R.space),
        Etale (yoneda.preimage (π.a ≫ R.toBase)) ∧
          Surjective (yoneda.preimage (π.a ≫ R.toBase)) := by
    intro S t
    obtain ⟨R₁, π₁, hπ₁⟩ := hp₂E.2.2 S t
    obtain ⟨R₂, π₂, hπ₂⟩ := hp₂S.2.2 S t
    have hRS : HoldsViaSome @Surjective R₁.toBase :=
      (representation_invariance (P := HoldsViaSome @Surjective) (Or.inr (Or.inl rfl))
        R₂ R₁).mp ⟨π₂, hπ₂⟩
    exact ⟨R₁, π₁, hπ₁,
      (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
        R₁.isAlgebraicSpace R₁.toBase).mp hRS π₁⟩
  obtain ⟨R₂, π₂, h₂E, h₂S⟩ := exists_etale_surj_rep p₁
  obtain ⟨R₁, h₁E⟩ := hp₁E.2.2 U₂ p₂
  obtain ⟨π₁, h₁E'⟩ := (holdsViaSome_iff_exists R₁.toBase).mp h₁E
  obtain ⟨R₂', hspace, hswap⟩ :=
    atlas_pair_common_smooth_refinement_chart_projection_swapped_representation p₂ p₁ R₂
  obtain ⟨e', he'⟩ := space_representation_iso_over_base R₂' R₁
  let e : R₂.space ≅ R₁.space := eqToIso hspace.symm ≪≫ e'
  let τ : yoneda.obj π₂.U ⟶ R₁.space := π₂.a ≫ e.hom
  have hτ : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas τ := π₂.isEtaleAtlas.comp_iso e
  let hr := π₁.isEtaleAtlas.relativelyRepresentable
  let C : Scheme.{u} := hr.pullback τ
  let q₁ : C ⟶ π₁.U := hr.fst' τ
  let q₂ : C ⟶ π₂.U := hr.snd τ
  have hq₂E : Etale q₂ := π₁.isEtaleAtlas.etale_snd τ
  have hq₂S : Surjective q₂ := π₁.isEtaleAtlas.surjective_snd τ
  have hpb_flip : IsPullback (yoneda.map q₂) (yoneda.map q₁) τ π₁.a :=
    (hr.isPullback' τ).flip
  have hq₁E : Etale q₁ := hτ.etale.2 π₁.a (yoneda.map q₂) q₁ hpb_flip
  have hq₁S : Surjective q₁ := hτ.surjective.2 π₁.a (yoneda.map q₂) q₁ hpb_flip
  let c₁ : C ⟶ U₁ := q₂ ≫ yoneda.preimage (π₂.a ≫ R₂.toBase)
  let c₂ : C ⟶ U₂ := q₁ ≫ yoneda.preimage (π₁.a ≫ R₁.toBase)
  have hc₁E : Etale c₁ := by
    haveI : Etale q₂ := hq₂E
    haveI : Etale (yoneda.preimage (π₂.a ≫ R₂.toBase)) := h₂E
    infer_instance
  have hc₁S : Surjective c₁ := by
    haveI : Surjective q₂ := hq₂S
    haveI : Surjective (yoneda.preimage (π₂.a ≫ R₂.toBase)) := h₂S
    infer_instance
  have hc₂E : Etale c₂ := by
    haveI : Etale q₁ := hq₁E
    haveI : Etale (yoneda.preimage (π₁.a ≫ R₁.toBase)) := h₁E'
    infer_instance
  refine ⟨C, c₁, c₂, hc₁E, hc₁S, hc₂E, ?_⟩
  let u₁ : U₁ ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U₁) (Y := yoneda.obj T)
    (p₁.vcomp πT))
  let u₂ : U₂ ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U₂) (Y := yoneda.obj T)
    (p₂.vcomp πT))
  let x₂ : R₂.space.obj (op C) := π₂.a.app (op C) q₂
  let x₂' : R₂'.space.obj (op C) := (eqToIso hspace.symm).hom.app (op C) x₂
  have hx₂_eq : hspace ▸ x₂' = x₂ := by
    have hcast : ∀ {F₁ F₂ : SchemePresheaf.{u}} (h : F₁ = F₂) (z : F₂.obj (op C)),
        h ▸ ((eqToIso h.symm).hom.app (op C) z) = z := by
      rintro F₁ _ rfl z
      rfl
    exact hcast hspace x₂
  let obj := (R₂.equiv (op C)).obj (show ULift.{u + 1} (Discrete (R₂.space.obj (op C)))
    from ⟨⟨x₂⟩⟩)
  have hc₁_eq : pt (yoneda.obj U₁) obj.snd = c₁ := by
    have h := congrArg (fun φ : yoneda.obj π₂.U ⟶ yoneda.obj U₁ => φ.app (op C) q₂)
      (yoneda.map_preimage (π₂.a ≫ R₂.toBase))
    change q₂ ≫ yoneda.preimage (π₂.a ≫ R₂.toBase) = R₂.toBase.app (op C) x₂ at h
    exact h.symm
  have hc₂_eq : pt (yoneda.obj U₂) obj.fst = c₂ := by
    have h1 : pt (yoneda.obj U₂) obj.fst =
        pt (yoneda.obj U₂) ((R₂'.equiv (op C)).obj ⟨⟨x₂'⟩⟩).snd := by
      have hs := hswap (op C) x₂'
      rw [hx₂_eq] at hs
      exact hs
    have h2 : pt (yoneda.obj U₂) ((R₂'.equiv (op C)).obj ⟨⟨x₂'⟩⟩).snd =
        R₂'.toBase.app (op C) x₂' := rfl
    have h3 : R₂'.toBase.app (op C) x₂' = R₁.toBase.app (op C) (e'.hom.app (op C) x₂') := by
      exact (congrArg (fun φ : R₂'.space ⟶ yoneda.obj U₂ => φ.app (op C) x₂') he').symm
    have h4 : e'.hom.app (op C) x₂' = π₁.a.app (op C) q₁ := by
      have hw := congrArg (fun φ : yoneda.obj C ⟶ R₁.space => φ.app (op C) (𝟙 C)) hpb_flip.w
      change e'.hom.app (op C) ((eqToIso hspace.symm).hom.app (op C)
          (π₂.a.app (op C) (𝟙 C ≫ q₂))) = π₁.a.app (op C) (𝟙 C ≫ q₁) at hw
      rw [Category.id_comp, Category.id_comp] at hw
      exact hw
    have h5 : R₁.toBase.app (op C) (π₁.a.app (op C) q₁) = c₂ := by
      have h := congrArg (fun φ : yoneda.obj π₁.U ⟶ yoneda.obj U₂ => φ.app (op C) q₁)
        (yoneda.map_preimage (π₁.a ≫ R₁.toBase))
      change q₁ ≫ yoneda.preimage (π₁.a ≫ R₁.toBase) =
        R₁.toBase.app (op C) (π₁.a.app (op C) q₁) at h
      exact h.symm
    exact h1.trans (h2.trans (h3.trans ((congrArg (R₁.toBase.app (op C)) h4).trans h5)))
  have hIsoT := (πT.app ⟨op C⟩).toFunctor.mapIso obj.iso
  have hpt1 : pt (yoneda.obj T) ((πT.app ⟨op C⟩).toFunctor.obj
      ((p₁.app ⟨op C⟩).toFunctor.obj obj.snd)) = c₁ ≫ u₁ := by
    have hu₁ : yoneda.map u₁ = homOfStrongTrans (X := yoneda.obj U₁) (Y := yoneda.obj T)
        (p₁.vcomp πT) := yoneda.map_preimage _
    have h := congrArg (fun τ : yoneda.obj U₁ ⟶ yoneda.obj T => τ.app (op C) c₁) hu₁
    change c₁ ≫ u₁ = pt (yoneda.obj T) (((p₁.vcomp πT).app ⟨op C⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (C ⟶ U₁)) from ⟨⟨c₁⟩⟩)) at h
    have hsnd : obj.snd = (show ULift.{u + 1} (Discrete (C ⟶ U₁)) from ⟨⟨c₁⟩⟩) := by
      rcases hs₀ : obj.snd with ⟨⟨m⟩⟩
      rw [hs₀] at hc₁_eq
      exact ULift.ext (Discrete.ext hc₁_eq)
    rw [hsnd]
    exact h.symm
  have hpt2 : pt (yoneda.obj T) ((πT.app ⟨op C⟩).toFunctor.obj
      ((p₂.app ⟨op C⟩).toFunctor.obj obj.fst)) = c₂ ≫ u₂ := by
    have hu₂ : yoneda.map u₂ = homOfStrongTrans (X := yoneda.obj U₂) (Y := yoneda.obj T)
        (p₂.vcomp πT) := yoneda.map_preimage _
    have h := congrArg (fun τ : yoneda.obj U₂ ⟶ yoneda.obj T => τ.app (op C) c₂) hu₂
    change c₂ ≫ u₂ = pt (yoneda.obj T) (((p₂.vcomp πT).app ⟨op C⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (C ⟶ U₂)) from ⟨⟨c₂⟩⟩)) at h
    have hfst : obj.fst = (show ULift.{u + 1} (Discrete (C ⟶ U₂)) from ⟨⟨c₂⟩⟩) := by
      rcases hf₀ : obj.fst with ⟨⟨m⟩⟩
      rw [hf₀] at hc₂_eq
      exact ULift.ext (Discrete.ext hc₂_eq)
    rw [hfst]
    exact h.symm
  exact hpt1.symm.trans ((hom_eq (yoneda.obj T) hIsoT.inv).trans hpt2)

open Classical in
/-- Pullback of the etale atlas `p0 : A0 -> Y' x_Y V` along the representable
etale chart `aV : U_V -> V`, as a scheme, in the flat base-change setup over a
field `K` with `Y` and `Y'` separated finite-type Deligne-Mumford stacks over
`K` and `g : Y' -> Y` flat: a locally Noetherian scheme `A` with
a flat map `s : A -> U_V`, an etale map `u : A -> A0`, the composite to the
inverse image representable etale and compatible over `Y`, hitting every pair
of points of `U_V` and `A0` that become isomorphic in `V` over a common test
scheme. Step of `flatProperChartPullbackAtlas`. -/
@[blueprint "stack_flat_proper_chart_pullback_atlas_scheme"]
theorem flatProperChartPullbackAtlasScheme {K : Type u} [Field K]
    {Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (V : IntegralClosedSubstack Y)
    (U_V : Scheme.{u})
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (A0 : Scheme.{u})
    (p0 : (schemeStack A0).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left))
    (hp0E : IsRepresentableWith (HoldsViaSome @Etale) p0) :
    ∃ (A : Scheme.{u}) (hA : IsLocallyNoetherian A)
      (s : A ⟶ U_V) (u : A ⟶ A0) (_ : Etale u) (_ : Flat s)
      (_ : IsRepresentableWith (HoldsViaSome @Etale)
        ((HodgeAtoms.schemeStackMap u).vcomp p0))
      (_ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack A).toSchPseudofunctor)
          (G := Y.X.toSchPseudofunctor))
        ((((HodgeAtoms.schemeStackMap u).vcomp p0).vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
              (V.W.inclusionOver Y).left)).vcomp g.left)
        (((HodgeAtoms.schemeStackMap s).vcomp aV).vcomp
          (V.W.inclusionOver Y).left)))
      , ∀ (L : Scheme.{u}) (f : L ⟶ U_V)
        (e : L ⟶ A0),
        Nonempty ((aV.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk f)) ≅
          ((p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
            (V.W.inclusionOver Y).left)).app ⟨op L⟩).toFunctor.obj
            (ULift.up (Discrete.mk e))) →
        ∀ l0 : L, ∃ a : A, s a = f l0 ∧ u a = e l0 := by
  obtain ⟨R, hR⟩ := haV.2.2 A0
    (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
      (V.W.inclusionOver Y).left))
  obtain ⟨π, hπE⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
  refine ⟨π.U, ?_, yoneda.preimage (π.a ≫ R.toSource),
    yoneda.preimage (π.a ≫ R.toBase), hπE, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hYdm, hYsep, hYft⟩ := hY
    obtain ⟨hY'dm, hY'sep, hY'ft⟩ := hY'
    obtain ⟨hVdm, hVsep, hVft⟩ := closedSubstack_inherits_stack_properties Y V
    let W : StackOver (Spec (CommRingCat.of K)) :=
      StackOver.twoFibreProduct g (V.W.inclusionOver Y)
    have hWft : dmFiniteTypeProperStacks.IsFiniteTypeStack W :=
      twoFibreProduct_finiteType g (V.W.inclusionOver Y) hY'dm hYdm hVdm
        hY'sep hYsep hVsep hY'ft hYft hVft
    have hWdm : IsDeligneMumford W.X :=
      dmStackFibreProduct_isDeligneMumford g.left (V.W.inclusionOver Y).left
        hY'dm hYdm hVdm
    obtain ⟨B0, pb, hpbE, hpbS⟩ := hWdm.exists_etale_atlas
    let pb' : (schemeStack B0).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left) := pb
    have hpb'E : IsRepresentableWith (HoldsViaSome @Etale) pb' := hpbE
    have hpb'S : IsRepresentableWith (HoldsViaSome @Surjective) pb' := hpbS
    obtain ⟨hWalg, A1, _hqc, hlft1⟩ := hWft
    let AU : SmoothAtlas W.X.toSchPseudofunctor :=
      { U := B0
        map := pb'
        isSmooth := repEtale_to_repSmooth pb' hpb'E
        isSurjective := hpb'S }
    have hlftB0 : LocallyOfFiniteType
        (W.str ((pb'.app (.mk (op B0))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (B0 ⟶ B0)) from ⟨⟨𝟙 B0⟩⟩))) :=
      finite_type_atlas_lft_transfer W hWalg A1 AU hlft1
    haveI : LocallyOfFiniteType
        (W.str ((pb'.app (.mk (op B0))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (B0 ⟶ B0)) from ⟨⟨𝟙 B0⟩⟩))) := hlftB0
    have hB0noeth : IsLocallyNoetherian B0 := LocallyOfFiniteType.isLocallyNoetherian
      (W.str ((pb'.app (.mk (op B0))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (B0 ⟶ B0)) from ⟨⟨𝟙 B0⟩⟩)))
    obtain ⟨Rp, hRpE⟩ := hp0E.2.2 B0 pb'
    obtain ⟨πp, hπpE⟩ := (holdsViaSome_iff_exists Rp.toBase).mp hRpE
    haveI : Etale (yoneda.preimage (πp.a ≫ Rp.toBase)) := hπpE
    haveI : IsLocallyNoetherian B0 := hB0noeth
    have hπpUnoeth : IsLocallyNoetherian πp.U :=
      LocallyOfFiniteType.isLocallyNoetherian (yoneda.preimage (πp.a ≫ Rp.toBase))
    obtain ⟨R', hspace, hswap⟩ :=
      atlas_pair_common_smooth_refinement_chart_projection_swapped_representation p0 pb' Rp
    obtain ⟨R'', hR''⟩ := hpb'E.2.2 A0 p0
    obtain ⟨φ, hφ⟩ := spaceRep_space_iso R' R''
    have hR' : HoldsViaSome @Etale R'.toBase := by
      rw [← hφ]
      exact (holdsViaSome_comp_iso_iff φ R''.toBase).mpr hR''
    have htoBaseEq : (eqToIso hspace).hom ≫ Rp.toSource = R'.toBase := by
      ext b x'
      show Rp.toSource.app b ((eqToIso hspace).hom.app b x') = R'.toBase.app b x'
      have hcast : ∀ {F₁ F₂ : SchemePresheaf.{u}} (h : F₁ = F₂) (b : Scheme.{u}ᵒᵖ)
          (x : F₁.obj b), (eqToIso h).hom.app b x = h ▸ x := by
        intro F₁ F₂ h
        cases h
        intro b x
        rfl
      rw [SpaceRep.toSource_app, SpaceRep.toBase_app, hcast hspace b x']
      exact hswap b x'
    have hRpSrc : HoldsViaSome @Etale Rp.toSource := by
      rw [← htoBaseEq] at hR'
      exact (holdsViaSome_comp_iso_iff (eqToIso hspace) Rp.toSource).mp hR'
    obtain ⟨πsrc, hπsrcE⟩ := (holdsViaSome_iff_exists Rp.toSource).mp hRpSrc
    let u0 : πp.U ⟶ A0 := yoneda.preimage (πp.a ≫ Rp.toSource)
    let usrc : πsrc.U ⟶ A0 := yoneda.preimage (πsrc.a ≫ Rp.toSource)
    let hrp := πp.isEtaleAtlas.relativelyRepresentable
    let C := hrp.pullback πsrc.a
    let c1 : C ⟶ πp.U := hrp.fst' πsrc.a
    let c2 : C ⟶ πsrc.U := hrp.snd πsrc.a
    have hPB : IsPullback (yoneda.map c1) (yoneda.map c2) πp.a πsrc.a :=
      hrp.isPullback' πsrc.a
    have hc2E : Etale c2 := πp.isEtaleAtlas.etale_snd πsrc.a
    have hc2S : Surjective c2 := πp.isEtaleAtlas.surjective_snd πsrc.a
    have hPBflip : IsPullback (yoneda.map c2) (yoneda.map c1) πsrc.a πp.a := hPB.flip
    have hc1E : Etale c1 := πsrc.isEtaleAtlas.etale.2 πp.a (yoneda.map c2) c1 hPBflip
    have hc1S : Surjective c1 := πsrc.isEtaleAtlas.surjective.2 πp.a (yoneda.map c2) c1 hPBflip
    have hcompat : c1 ≫ u0 = c2 ≫ usrc := by
      have key : yoneda.map (c1 ≫ u0) = yoneda.map (c2 ≫ usrc) := by
        show yoneda.map c1 ≫ yoneda.map u0 = yoneda.map c2 ≫ yoneda.map usrc
        rw [show yoneda.map u0 = πp.a ≫ Rp.toSource from yoneda.map_preimage _,
          show yoneda.map usrc = πsrc.a ≫ Rp.toSource from yoneda.map_preimage _,
          ← Category.assoc, ← Category.assoc, hPB.w]
      have h3 := congrArg yonedaEquiv key
      rwa [yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map] at h3
    haveI : Etale c1 := hc1E
    haveI : Surjective c1 := hc1S
    haveI : Etale c2 := hc2E
    haveI : Etale usrc := hπsrcE
    haveI : Etale (c1 ≫ u0) := by rw [hcompat]; infer_instance
    have hu0E : Etale u0 := Stacks.Etale.etale_of_comp_surjective_etale c1 u0
    have hu0S : Surjective u0 := by
      refine ⟨fun x0 => ?_⟩
      obtain ⟨ub, hub⟩ := smoothAtlas_pointOfScheme_surjective W.X AU
        (dmFiniteTypeProperStacks.pointOfScheme W.X A0 p0 x0)
      change dmFiniteTypeProperStacks.pointOfScheme W.X B0 pb' ub =
        dmFiniteTypeProperStacks.pointOfScheme W.X A0 p0 x0 at hub
      have hub' : @StackPoints.ofScheme B0 W.X
            (pb' : StackInGroupoids.Hom (schemeStack B0) W.X) ub =
          @StackPoints.ofScheme A0 W.X
            (p0 : StackInGroupoids.Hom (schemeStack A0) W.X) x0 :=
        (@dmFiniteTypeProperStacks_pointOfScheme W.X B0
          (pb' : StackInGroupoids.Hom (schemeStack B0) W.X) ub).symm.trans
          (hub.trans (@dmFiniteTypeProperStacks_pointOfScheme W.X A0
            (p0 : StackInGroupoids.Hom (schemeStack A0) W.X) x0))
      obtain ⟨L, hL, iB, i0, _hiB, hi0, ⟨e⟩⟩ :=
        @pointedEtaleChartRefinementCommonFieldPoint W.X B0 A0
          (pb' : StackInGroupoids.Hom (schemeStack B0) W.X)
          (p0 : StackInGroupoids.Hom (schemeStack A0) W.X) ub x0 hub'
      obtain ⟨l0⟩ : Nonempty L := by
        rcases hL with ⟨K', hK', ⟨eL⟩⟩
        letI : Field K' := hK'.toField
        exact ⟨eL.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
      obtain ⟨w, hw1, -⟩ := spaceRep_presentation_hit_of_iso Rp πp i0 iB ⟨e.symm⟩ l0
      exact ⟨w, hw1.trans (hi0 l0)⟩
    haveI : Etale u0 := hu0E
    haveI : IsLocallyNoetherian πp.U := hπpUnoeth
    have hA0noeth : IsLocallyNoetherian A0 :=
      Stacks.AlgebraicGeometry.isLocallyNoetherian_of_etale_jointlySurjective
        (fun _ : PUnit.{u + 1} => u0) (fun y => by
          obtain ⟨w, hw⟩ := @Scheme.Hom.surjective _ _ u0 hu0S y
          exact ⟨PUnit.unit, w, hw⟩)
    haveI : IsLocallyNoetherian A0 := hA0noeth
    haveI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπE
    exact LocallyOfFiniteType.isLocallyNoetherian (yoneda.preimage (π.a ≫ R.toBase))
  · obtain ⟨hYdm, hYsep, hYft⟩ := hY
    obtain ⟨hY'dm, hY'sep, hY'ft⟩ := hY'
    obtain ⟨hVdm, hVsep, hVft⟩ := closedSubstack_inherits_stack_properties Y V
    have hW2dm : IsDeligneMumford
        (twoFibreProductStack g.left (aV.vcomp (V.W.inclusionOver Y).left)) :=
      dmStackFibreProduct_isDeligneMumford g.left (aV.vcomp (V.W.inclusionOver Y).left)
        hY'dm hYdm (schemeStack_isDeligneMumford U_V)
    obtain ⟨B0, pb, hpbE, hpbS⟩ := hW2dm.exists_etale_atlas
    let pb' : (schemeStack B0).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left
          (aV.vcomp (V.W.inclusionOver Y).left)) := pb
    have hpb'E : IsRepresentableWith (HoldsViaSome @Etale) pb' := hpbE
    have hpb'S : IsRepresentableWith (HoldsViaSome @Surjective) pb' := hpbS
    have hbflat : Flat (yoneda.preimage (homOfStrongTrans
        (pb'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
          (aV.vcomp (V.W.inclusionOver Y).left))))) :=
      hg U_V (aV.vcomp (V.W.inclusionOver Y).left) B0 pb' hpb'E hpb'S
    obtain ⟨m, -, hmE, ⟨hmfst⟩, ⟨hmsnd⟩⟩ :=
      repEtale_twoFiberProduct_lift aV p0 hp0E (Iso.refl _)
        (fun T => Y'.X.isGroupoid T) (schemeStack U_V).isGroupoid
    let q0 : (schemeStack A0).toSchPseudofunctor.StrongTrans
        V.W.toStack.toSchPseudofunctor :=
      p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left (V.W.inclusionOver Y).left)
    let E' : (schemeStack π.U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} aV q0) :=
      (HodgeAtoms.Stack.ofPresheafHom π.a).vcomp R.bicategoricalEquivalence.hom
    have hE' : IsRepresentableWith (HoldsViaSome @Etale) E' :=
      (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale)
        R.bicategoricalEquivalence (HodgeAtoms.Stack.ofPresheafHom π.a)).mp
        (etalePresentation_representable π).1
    let swap0 := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} aV q0
    have hswapE : IsRepresentableWith (HoldsViaSome @Etale) (E'.vcomp swap0) := by
      have h := (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale)
        swap0.equivalenceOfIsEquivalence E').mp hE'
      rwa [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h
    let pA := (E'.vcomp swap0).vcomp m
    have hpAE : IsRepresentableWith (HoldsViaSome @Etale) pA :=
      compositionRepresentableEtale _ _ hswapE hmE
    have isoS : @CategoryTheory.Iso _ (CategoryTheory.Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack π.U).toSchPseudofunctor)
        (G := (schemeStack U_V).toSchPseudofunctor))
        (E'.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} aV q0))
        (HodgeAtoms.schemeStackMap (yoneda.preimage (π.a ≫ R.toSource))) :=
      (α_ (HodgeAtoms.Stack.ofPresheafHom π.a) R.bicategoricalEquivalence.hom _) ≪≫
        Bicategory.whiskerLeftIso _ (SpaceRep.bicategoricalEquivalenceToSource R) ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp π.a R.toSource).symm ≪≫
        eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap
          (yoneda.map_preimage _).symm) ≪≫
        eqToIso (HodgeAtoms.schemeStackMap_def _).symm
    have hisoSnd : @CategoryTheory.Iso _ (CategoryTheory.Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack π.U).toSchPseudofunctor)
        (G := (schemeStack U_V).toSchPseudofunctor))
        (pA.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
          (aV.vcomp (V.W.inclusionOver Y).left)))
        (HodgeAtoms.schemeStackMap (yoneda.preimage (π.a ≫ R.toSource))) :=
      sndCompIsoAux hmsnd
        (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} (α := aV) (β := q0)) isoS
    have hs_eq : yoneda.preimage (π.a ≫ R.toSource) =
        yoneda.preimage (homOfStrongTrans
          (pA.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
            (aV.vcomp (V.W.inclusionOver Y).left)))) := by
      have h1 : homOfStrongTrans
            (pA.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
              (aV.vcomp (V.W.inclusionOver Y).left))) =
          homOfStrongTrans (HodgeAtoms.schemeStackMap
            (yoneda.preimage (π.a ≫ R.toSource))) :=
        homOfStrongTrans_functorial.2.2 hisoSnd
      have h2 : homOfStrongTrans (HodgeAtoms.schemeStackMap
            (yoneda.preimage (π.a ≫ R.toSource))) =
          yoneda.map (yoneda.preimage (π.a ≫ R.toSource)) := by
        ext b x
        rfl
      rw [h1, h2, yoneda.map_preimage]
    obtain ⟨C, cA, cB, hcAE, hcAS, hcBE, hcompat⟩ :=
      @commonCoverEtaleSurjective
        (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.{u} g.left
          (aV.vcomp (V.W.inclusionOver Y).left)) U_V π.U B0
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
          (aV.vcomp (V.W.inclusionOver Y).left)) pA pb' hpAE hpb'E hpb'S
    rw [hs_eq]
    haveI : Etale cA := hcAE
    haveI : Surjective cA := hcAS
    haveI : Etale cB := hcBE
    haveI : Flat (yoneda.preimage (homOfStrongTrans
        (pb'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
          (aV.vcomp (V.W.inclusionOver Y).left))))) := hbflat
    have hcompFlat : Flat (cA ≫ yoneda.preimage (homOfStrongTrans
        (pA.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
          (aV.vcomp (V.W.inclusionOver Y).left))))) := by
      have h : Flat (cB ≫ yoneda.preimage (homOfStrongTrans
          (pb'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
            (aV.vcomp (V.W.inclusionOver Y).left))))) := inferInstance
      exact hcompat.symm ▸ h
    apply Flat.of_stalkMap
    intro x
    obtain ⟨y, rfl⟩ := (‹Surjective cA›).surj x
    exact Scheme.Hom.flat_stalkMap_of_comp cA _ y
      (Flat.stalkMap cA y) (Flat.stalkMap (cA ≫ _) y)
  · exact compositionRepresentableEtale _ _ (schemeMap_isRepresentableWith _ hπE) hp0E
  · let E : (schemeStack π.U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} aV
          (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
            (V.W.inclusionOver Y).left))) :=
      (HodgeAtoms.Stack.ofPresheafHom π.a).vcomp R.bicategoricalEquivalence.hom
    have isoU : @CategoryTheory.Iso _ (CategoryTheory.Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack π.U).toSchPseudofunctor)
        (G := (schemeStack A0).toSchPseudofunctor))
        (E.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} aV
          (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
            (V.W.inclusionOver Y).left))))
        (HodgeAtoms.schemeStackMap (yoneda.preimage (π.a ≫ R.toBase))) :=
      (α_ (HodgeAtoms.Stack.ofPresheafHom π.a) R.bicategoricalEquivalence.hom _) ≪≫
        Bicategory.whiskerLeftIso _ R.bicategoricalEquivalenceToBase ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp π.a R.toBase).symm ≪≫
        eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap
          (yoneda.map_preimage _).symm) ≪≫
        eqToIso (HodgeAtoms.schemeStackMap_def _).symm
    have isoS : @CategoryTheory.Iso _ (CategoryTheory.Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack π.U).toSchPseudofunctor)
        (G := (schemeStack U_V).toSchPseudofunctor))
        (E.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} aV
          (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
            (V.W.inclusionOver Y).left))))
        (HodgeAtoms.schemeStackMap (yoneda.preimage (π.a ≫ R.toSource))) :=
      (α_ (HodgeAtoms.Stack.ofPresheafHom π.a) R.bicategoricalEquivalence.hom _) ≪≫
        Bicategory.whiskerLeftIso _ (SpaceRep.bicategoricalEquivalenceToSource R) ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp π.a R.toSource).symm ≪≫
        eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap
          (yoneda.map_preimage _).symm) ≪≫
        eqToIso (HodgeAtoms.schemeStackMap_def _).symm
    refine ⟨compatIsoAux isoU isoS
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g.left (V.W.inclusionOver Y).left)
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} aV
        (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left
          (V.W.inclusionOver Y).left)))⟩
  · intro L f e hiso l0
    exact spaceRep_presentation_hit_of_iso R π f e hiso l0

end HodgeAtoms.Stack
