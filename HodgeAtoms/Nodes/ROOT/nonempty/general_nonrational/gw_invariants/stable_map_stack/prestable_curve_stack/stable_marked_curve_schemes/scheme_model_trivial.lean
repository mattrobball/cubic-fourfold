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

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- A self-isomorphism of the source curve of a stable marked map over any test scheme is
trivial: transport it along the classification by a universal family, where it becomes an
isomorphism to a pullback of the universal family, and such isomorphisms are unique. -/
theorem pointedIso_eq_refl_of_classified {B : Scheme.{u}} {r : ℕ} {M : Over B}
    (U : universalStableMarkedCurve M r) {T : Over B}
    (x : (stableMapSlicePseudofunctor (𝟙 B) r).obj ⟨op T⟩)
    (e : x.obj.of.obj.curve ≅ x.obj.of.obj.curve) : e = Iso.refl _ := by
  obtain ⟨a, ha, -⟩ := U.existsUnique_classifyingMap T x
  let φ : x ≅ x := ObjectProperty.isoMk _ (Core.isoMk (ObjectProperty.isoMk _
    (prestableMap_isoMk_of_mono e)))
  have hsub := U.subsingleton_pullbackIso T x a
  have h : φ ≪≫ ha.some = ha.some := hsub.elim _ _
  have hφ : φ = Iso.refl x := by
    apply Iso.ext
    have hh := congrArg Iso.hom h
    rw [Iso.trans_hom] at hh
    exact (cancel_mono ha.some.hom).mp (by rw [Iso.refl_hom, Category.id_comp]; exact hh)
  have hcurve : e.hom.hom = 𝟙 _ := by
    have hh := congrArg (fun t : x ≅ x => t.hom.hom.iso.hom.hom.curve.hom) hφ
    have hφhom : φ.hom.hom.iso.hom.hom.curve.hom = e.hom.hom :=
      congrArg PointedPrestableFamily.Hom.hom (prestableMap_isoMk_of_mono_hom_curve e)
    exact hφhom.symm.trans hh
  exact Iso.ext (PointedPrestableFamily.hom_ext hcurve)

/-- Isomorphisms from the algebraic-space family of a stable marked curve to any marked
curve family are unique: any two differ by a self-isomorphism of the pointed curve, which
is trivial by `pointedIso_eq_refl_of_classified`. -/
theorem subsingleton_iso_ofPointed_curve {B : Scheme.{u}} {r : ℕ} {M : Over B}
    (U : universalStableMarkedCurve M r) {T : Over B}
    (x : (stableMapSlicePseudofunctor (𝟙 B) r).obj ⟨op T⟩)
    (X' : MarkedCurveFamily T.left r) :
    Subsingleton (MarkedCurveFamily.ofPointed x.obj.of.obj.curve ≅ X') := by
  refine ⟨fun α β => ?_⟩
  let γ := α ≪≫ β.symm
  let ψ : x.obj.of.obj.curve.total ≅ x.obj.of.obj.curve.total :=
    yoneda.preimageIso
      { hom := γ.hom.1.left.hom
        inv := γ.inv.1.left.hom
        hom_inv_id := by
          have h := congrArg (fun t => t.1.left.hom) γ.hom_inv_id
          simp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
          exact h
        inv_hom_id := by
          have h := congrArg (fun t => t.1.left.hom) γ.inv_hom_id
          simp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
          exact h }
  have hψ : yoneda.map ψ.hom = γ.hom.1.left.hom := yoneda.map_preimage _
  let eC : x.obj.of.obj.curve ≅ x.obj.of.obj.curve :=
    PointedPrestableFamily.isoMk ψ (by
      apply Functor.map_injective yoneda
      rw [Functor.map_comp, hψ]
      have h := congrArg InducedCategory.Hom.hom (Over.w γ.hom.1)
      exact h) (fun j => by
      apply Functor.map_injective yoneda
      rw [Functor.map_comp, hψ]
      have h := congrArg InducedCategory.Hom.hom (γ.hom.2 j)
      exact h)
  have hγ : γ.hom.1.left.hom = 𝟙 _ := by
    have h1 := pointedIso_eq_refl_of_classified U x eC
    have h2 : eC.hom.hom = 𝟙 _ := by
      rw [h1]
      rfl
    rw [PointedPrestableFamily.isoMk_hom_hom] at h2
    have h3 : yoneda.map ψ.hom = 𝟙 (yoneda.obj x.obj.of.obj.curve.total) := by
      rw [h2, yoneda.map_id]
    rw [hψ] at h3
    exact h3
  have hγhom : γ.hom = 𝟙 _ := by
    apply MarkedCurveFamily.hom_ext
    rw [MarkedCurveFamily.id_left_hom]
    exact hγ
  apply Iso.ext
  have hcomp : α.hom ≫ β.inv = 𝟙 _ := hγhom
  calc α.hom = (α.hom ≫ β.inv) ≫ β.hom := by
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = β.hom := by rw [hcomp, Category.id_comp]



end HodgeAtoms.Stack
