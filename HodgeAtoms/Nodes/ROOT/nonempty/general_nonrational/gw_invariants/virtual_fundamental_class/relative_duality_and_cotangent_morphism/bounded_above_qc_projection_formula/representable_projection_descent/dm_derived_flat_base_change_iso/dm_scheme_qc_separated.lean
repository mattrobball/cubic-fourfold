module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_simultaneous_subproduct_refinement.etale_fibre_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_etale_chart_generic_fiber_quasi_compact.api
import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.mono_comp_separated

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Recover the two geometric properties on schemes from their affine tests
and the representable diagonal of the stack morphism. -/
theorem schemeStackMap_quasiCompact_isSeparated {X S : Scheme.{u}} (a : X ⟶ S)
    (h : IsRepresentableWith (fun _ _ q => IsQuasiCompactHom q ∧ IsSeparatedHom q)
      (schemeStackMap a)) : QuasiCompact a ∧ IsSeparated a := by
  obtain ⟨R, hqc, hsep⟩ := h.2.2 S (schemeStackMap (𝟙 S))
  have sq := spaceRep_isPullback (A := AlgSpace.ofScheme.obj X) (B := AlgSpace.ofScheme.obj S)
    (schemeStackMap a) (schemeStackMap (𝟙 S)) R
  have hm : ∀ {A B : Scheme.{u}} (b : A ⟶ B),
      homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj B) (schemeStackMap b) =
        yoneda.map b := by
    intro A B b
    ext c x
    rfl
  erw [hm a, hm (𝟙 S), yoneda.map_id S] at sq
  have aux {m : R.space ⟶ yoneda.obj X} (hm : IsIso m)
      (hw : m ≫ yoneda.map a = R.toBase ≫ 𝟙 _) :
      ∃ e : yoneda.obj X ≅ R.space, e.hom ≫ R.toBase = yoneda.map a := by
    refine ⟨(asIso m).symm, ?_⟩
    rw [Iso.symm_hom, asIso_inv, ← Category.comp_id R.toBase, ← hw, ← Category.assoc,
      IsIso.inv_hom_id, Category.id_comp]
  obtain ⟨e, he⟩ := aux (sq.isIso_fst_of_isIso (Iso.isIso_hom (Iso.refl (yoneda.obj S)))) sq.w
  obtain ⟨-, -, -, -, -, hs, hc, -, -⟩ := scheme_agreement a
  refine ⟨hc.mp ?_, hs.mp ?_⟩
  · apply (isQuasiCompactHom_iff _).mpr
    intro V hV v
    let i := asIso (pullback.map (yoneda.map a) (yoneda.map v) R.toBase (yoneda.map v)
      e.hom (𝟙 _) (𝟙 _) (by rw [he, Category.comp_id]) (by rw [Category.id_comp, Category.comp_id]))
    exact compactSpace_points_of_presheafIso i.symm ((isQuasiCompactHom_iff _).mp hqc V hV v)
  · rw [← he]
    exact isSeparatedHom_comp_of_mono e.hom R.toBase hsep

end HodgeAtoms.Stack
