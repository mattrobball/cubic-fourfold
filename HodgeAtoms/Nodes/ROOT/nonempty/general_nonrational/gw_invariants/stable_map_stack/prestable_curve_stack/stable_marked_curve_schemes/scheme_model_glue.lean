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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.scheme_model_glue2

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The final gluing step of `exists_schemeModel_of_stable`: given etale-local scheme models
of a stable genus-zero family `X`, their classifying morphisms to the moduli scheme `M`, and
a morphism `a : T ⟶ M` restricting to those classifying morphisms on the cover, the pullback
of the universal family along `a` is isomorphic to `X` as an algebraic-space family. The
local isomorphisms glue by the prestack property of marked curve families; they agree on
overlaps because isomorphisms from the functor of points of a stable curve are unique. -/
theorem exists_iso_ofPointed_pullback_of_classifying {B : Scheme.{u}} {r : ℕ} {M : Over B}
    (U : universalStableMarkedCurve M r) {T : Over B} (X : MarkedCurveFamily T.left r)
    (hXg : X.GenusZero)
    {𝒰 : Scheme.Cover Scheme.etalePrecoverage T.left}
    {Pp : (i : 𝒰.I₀) → PointedPrestableFamily (𝒰.X i) r}
    (hloc : ∀ i, Nonempty (MarkedCurveFamily.ofPointed (Pp i) ≅ X.pullback (𝒰.f i)))
    {ai : ∀ i, Over.mk (𝒰.f i ≫ T.hom) ⟶ M}
    (ecurve : ∀ i, Pp i ≅ U.family.obj.of.obj.curve.pullback (ai i).left)
    (a : T ⟶ M) (ha : ∀ i, 𝒰.f i ≫ a.left = (ai i).left)
    (hS : 𝒰.sieve₀ ∈ Scheme.fppfTopology T.left) :
    ∃ x : (stableMapSlicePseudofunctor (𝟙 B) r).obj ⟨op T⟩,
      Nonempty (MarkedCurveFamily.ofPointed x.obj.of.obj.curve ≅ X) := by
  let xsm : (stableMapSlicePseudofunctor (𝟙 B) r).obj (LocallyDiscrete.mk (op T)) :=
    ((stableMapSlicePseudofunctor (𝟙 B) r).map a.op.toLoc).toFunctor.obj U.family
  have hxcurve : xsm.obj.of.obj.curve = U.family.obj.of.obj.curve.pullback a.left :=
    stableMapSlice_map_obj_curve a U.family
  have hcurvepull : ∀ i {W : Scheme.{u}} (g : W ⟶ 𝒰.X i),
      Nonempty (MarkedCurveFamily.ofPointed ((Pp i).pullback g) ≅
        MarkedCurveFamily.ofPointed (U.family.obj.of.obj.curve.pullback (g ≫ (ai i).left))) := by
    intro i W g
    exact ⟨(MarkedCurveFamily.ofPointedFunctor _ _).mapIso
      ((PointedPrestableFamily.pullbackFunctor g).mapIso (ecurve i) ≪≫
        PointedPrestableFamily.pullbackCompIso _ (ai i).left g)⟩
  have hlocg : ∀ {W : Scheme.{u}} (g : W ⟶ T.left) (hg : 𝒰.sieve₀ g),
      Nonempty ((MarkedCurveFamily.ofPointed xsm.obj.of.obj.curve).pullback g ≅
        X.pullback g) := by
    intro W g hg
    obtain ⟨i, gi, hgi⟩ := Sieve.ofArrows.exists hg
    refine ⟨(MarkedCurveFamily.pullbackFunctor g r).mapIso
        (eqToIso (congrArg MarkedCurveFamily.ofPointed hxcurve)) ≪≫
      (MarkedCurveFamily.ofPointedPullbackIso g (U.family.obj.of.obj.curve.pullback a.left)).symm ≪≫
      (MarkedCurveFamily.ofPointedFunctor _ _).mapIso
        (PointedPrestableFamily.pullbackCompIso _ a.left g) ≪≫
      eqToIso (congrArg (fun f => MarkedCurveFamily.ofPointed
        (U.family.obj.of.obj.curve.pullback f))
        (by rw [hgi, Category.assoc, ha i] : g ≫ a.left = gi ≫ (ai i).left)) ≪≫
      (hcurvepull i gi).some.symm ≪≫
      MarkedCurveFamily.ofPointedPullbackIso gi (Pp i) ≪≫
      (MarkedCurveFamily.pullbackFunctor gi r).mapIso (hloc i).some ≪≫
      ((MarkedCurveFamily.pullbackCompIso (𝒰.f i) gi r).app X).symm ≪≫
      eqToIso (congrArg (fun f => X.pullback f) hgi.symm)⟩
  exact ⟨xsm, exists_iso_of_local_isos U X hXg hS xsm hlocg⟩

end HodgeAtoms.Stack
