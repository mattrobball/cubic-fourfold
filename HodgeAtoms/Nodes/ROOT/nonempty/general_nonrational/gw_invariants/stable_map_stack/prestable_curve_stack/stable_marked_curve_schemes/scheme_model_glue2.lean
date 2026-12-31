module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.curve_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.scheme_model_chart
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.prestack
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.stable_family_iso
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family».api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointed_genusZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.scheme_model_trivial

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility on overlaps of the local isomorphisms used in `exists_iso_of_local_isos`:
transporting a local isomorphism along a morphism of test schemes by the pullback-homomorphism
construction gives the local isomorphism over the composite, because isomorphisms in the
fibre over the smaller test scheme are unique by triviality of automorphisms of a stable
curve classified by the universal family. -/
private theorem pullHom_isoMk_choice_eq {B : Scheme.{u}} {r : ℕ} {M : Over B}
    (U : universalStableMarkedCurve M r) {T : Over B} (X : MarkedCurveFamily T.left r)
    (hXg : X.GenusZero)
    {𝒰 : Scheme.Cover Scheme.etalePrecoverage T.left}
    (xsm : (stableMapSlicePseudofunctor (𝟙 B) r).obj ⟨op T⟩)
    (hlocg : ∀ {W : Scheme.{u}} (g : W ⟶ T.left) (hg : 𝒰.sieve₀ g),
      Nonempty ((MarkedCurveFamily.ofPointed xsm.obj.of.obj.curve).pullback g ≅
        X.pullback g))
    {W : Scheme.{u}} (g : W ⟶ T.left) (hg : 𝒰.sieve₀ g)
    {W' : Scheme.{u}} (h : W' ⟶ W) (g' : W' ⟶ T.left) (hg' : 𝒰.sieve₀ g')
    (e : h ≫ g = g') :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      ((ObjectProperty.isoMk _ (Core.isoMk (Classical.choice (hlocg g hg) : (MarkedCurveFamily.ofPointed xsm.obj.of.obj.curve).pullback g ≅ X.pullback g)) : ((markedCurveFamilies r).map g.op.toLoc).toFunctor.obj ⟨Core.mk (MarkedCurveFamily.ofPointed xsm.obj.of.obj.curve),
      MarkedCurveFamily.ofPointed_genusZero xsm.obj.of.property⟩ ≅ ((markedCurveFamilies r).map g.op.toLoc).toFunctor.obj ⟨Core.mk X, hXg⟩)).hom
      h g' g' e e =
    ((ObjectProperty.isoMk _ (Core.isoMk (Classical.choice (hlocg g' hg') : (MarkedCurveFamily.ofPointed xsm.obj.of.obj.curve).pullback g' ≅ X.pullback g')) : ((markedCurveFamilies r).map g'.op.toLoc).toFunctor.obj ⟨Core.mk (MarkedCurveFamily.ofPointed xsm.obj.of.obj.curve),
      MarkedCurveFamily.ofPointed_genusZero xsm.obj.of.property⟩ ≅ ((markedCurveFamilies r).map g'.op.toLoc).toFunctor.obj ⟨Core.mk X, hXg⟩)).hom := by
  let M₀ : (markedCurveFamilies r).obj (LocallyDiscrete.mk (op T.left)) :=
    ⟨Core.mk (MarkedCurveFamily.ofPointed xsm.obj.of.obj.curve),
      MarkedCurveFamily.ofPointed_genusZero xsm.obj.of.property⟩
  let N₀ : (markedCurveFamilies r).obj (LocallyDiscrete.mk (op T.left)) :=
    ⟨Core.mk X, hXg⟩
  let fOver : Over.mk (g' ≫ T.hom) ⟶ T := Over.homMk g' rfl
  let x' := ((stableMapSlicePseudofunctor (𝟙 B) r).map fOver.op.toLoc).toFunctor.obj xsm
  have hx'curve : x'.obj.of.obj.curve = xsm.obj.of.obj.curve.pullback g' :=
    stableMapSlice_map_obj_curve fOver xsm
  have hsub : Subsingleton (((markedCurveFamilies r).map g'.op.toLoc).toFunctor.obj M₀ ≅
      ((markedCurveFamilies r).map g'.op.toLoc).toFunctor.obj N₀) := by
    refine ⟨fun α β => ?_⟩
    let τ : MarkedCurveFamily.ofPointed x'.obj.of.obj.curve ≅
        (MarkedCurveFamily.ofPointed xsm.obj.of.obj.curve).pullback g' :=
      eqToIso (congrArg MarkedCurveFamily.ofPointed hx'curve) ≪≫
        MarkedCurveFamily.ofPointedPullbackIso g' xsm.obj.of.obj.curve
    have heq : τ ≪≫ α.hom.hom.iso = τ ≪≫ β.hom.hom.iso :=
      (subsingleton_iso_ofPointed_curve U x' (X.pullback g')).elim _ _
    have hiso_hom : α.hom.hom.iso.hom = β.hom.hom.iso.hom :=
      (cancel_epi τ.hom).mp (congrArg Iso.hom heq)
    exact Iso.ext (ObjectProperty.hom_ext _ (Core.hom_ext hiso_hom))
  let rhsIso : ((markedCurveFamilies r).map g'.op.toLoc).toFunctor.obj M₀ ≅
      ((markedCurveFamilies r).map g'.op.toLoc).toFunctor.obj N₀ :=
    ObjectProperty.isoMk _ (Core.isoMk (Classical.choice (hlocg g' hg') :
      (MarkedCurveFamily.ofPointed xsm.obj.of.obj.curve).pullback g' ≅ X.pullback g'))
  let φ : ((markedCurveFamilies r).map g.op.toLoc).toFunctor.obj M₀ ⟶
      ((markedCurveFamilies r).map g.op.toLoc).toFunctor.obj N₀ :=
    ((ObjectProperty.isoMk _ (Core.isoMk (Classical.choice (hlocg g hg) :
      (MarkedCurveFamily.ofPointed xsm.obj.of.obj.curve).pullback g ≅ X.pullback g)) :
      ((markedCurveFamilies r).map g.op.toLoc).toFunctor.obj M₀ ≅
        ((markedCurveFamilies r).map g.op.toLoc).toFunctor.obj N₀)).hom
  haveI : IsIso (Pseudofunctor.LocallyDiscreteOpToCat.pullHom φ h g' g' e e) :=
    Pseudofunctor.LocallyDiscreteOpToCat.isIso_pullHom φ h g' g' e e
  exact congrArg Iso.hom (hsub.elim
    (asIso (Pseudofunctor.LocallyDiscreteOpToCat.pullHom φ h g' g' e e)) rhsIso)

set_option backward.isDefEq.respectTransparency false in
/-- Descent for the final gluing step: given local isomorphisms from the pullback of a stable
scheme family to a stable algebraic-space family over a covering sieve, compatible on
overlaps because isomorphisms from the functor of points of a stable curve are unique, the
prestack property of marked curve families glues them to a global isomorphism. -/
theorem exists_iso_of_local_isos {B : Scheme.{u}} {r : ℕ} {M : Over B}
    (U : universalStableMarkedCurve M r) {T : Over B} (X : MarkedCurveFamily T.left r)
    (hXg : X.GenusZero)
    {𝒰 : Scheme.Cover Scheme.etalePrecoverage T.left}
    (hS : 𝒰.sieve₀ ∈ Scheme.fppfTopology T.left)
    (xsm : (stableMapSlicePseudofunctor (𝟙 B) r).obj ⟨op T⟩)
    (hlocg : ∀ {W : Scheme.{u}} (g : W ⟶ T.left) (hg : 𝒰.sieve₀ g),
      Nonempty ((MarkedCurveFamily.ofPointed xsm.obj.of.obj.curve).pullback g ≅
        X.pullback g)) :
    Nonempty (MarkedCurveFamily.ofPointed xsm.obj.of.obj.curve ≅ X) := by
  haveI : (markedCurveFamilies r).IsPrestack Scheme.fppfTopology :=
    markedCurveFamilies_isPrestack r
  let M₀ : (markedCurveFamilies r).obj (LocallyDiscrete.mk (op T.left)) :=
    ⟨Core.mk (MarkedCurveFamily.ofPointed xsm.obj.of.obj.curve),
      MarkedCurveFamily.ofPointed_genusZero xsm.obj.of.property⟩
  let N₀ : (markedCurveFamilies r).obj (LocallyDiscrete.mk (op T.left)) :=
    ⟨Core.mk X, hXg⟩
  let isoAt : ∀ {W : Scheme.{u}} (g : W ⟶ T.left) (hg : 𝒰.sieve₀ g),
      ((markedCurveFamilies r).map g.op.toLoc).toFunctor.obj M₀ ≅
        ((markedCurveFamilies r).map g.op.toLoc).toFunctor.obj N₀ :=
    fun {W} g hg => ObjectProperty.isoMk _ (Core.isoMk (Classical.choice (hlocg g hg) :
      (MarkedCurveFamily.ofPointed xsm.obj.of.obj.curve).pullback g ≅ X.pullback g))
  obtain ⟨φ, hφ⟩ := Pseudofunctor.IsPrestack.exists_map_eq (F := markedCurveFamilies r) hS
    (fun {W} g hg => (isoAt g hg).hom) (by
      intro W g hg W' h g' hg' e
      exact pullHom_isoMk_choice_eq U X hXg xsm hlocg g hg h g' hg' e)
  haveI : IsIso φ := Pseudofunctor.IsPrestack.isIso_of_isIso_map hS φ (fun {W} g hg => by
    rw [hφ g hg]
    exact ⟨(isoAt g hg).inv, (isoAt g hg).hom_inv_id, (isoAt g hg).inv_hom_id⟩)
  exact ⟨(asIso φ).hom.hom.iso⟩



end HodgeAtoms.Stack
