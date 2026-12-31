module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import Mathlib.AlgebraicGeometry.AffineScheme

import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_etale_chart_generic_fiber_quasi_compact.api

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Over an affine test scheme, any scheme representing the fibre of a representably proper
morphism is quasi-compact. -/
@[blueprint "space_rep_proper_affine_compact"]
theorem spaceRep_proper_affine_compact
    {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    (hproper : IsRepresentableWith IsProperHom f)
    {T : Scheme.{u}} [IsAffine T]
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (R : SpaceRep f t) {A : Scheme.{u}} (e : R.space ≅ yoneda.obj A) :
    CompactSpace A := by
  obtain ⟨R₀, hR₀⟩ :=
    ((isRepresentableWith_iff (P := IsProperHom) f).mp hproper).2.2 T t
  obtain ⟨φ, hφ⟩ := spaceRep_space_iso R R₀
  have hR : IsProperHom R.toBase := (isProperHom_iff_of_iso φ hφ).mpr hR₀
  have hqc : IsQuasiCompactHom R.toBase :=
    ((isProperHom_iff R.toBase).mp hR).2.1.1
  have hcptPull :
      CompactSpace (Points (pullback R.toBase (yoneda.map (𝟙 T)))) :=
    (isQuasiCompactHom_iff R.toBase).mp hqc T inferInstance (𝟙 T)
  have eId : pullback R.toBase (yoneda.map (𝟙 T)) ≅ R.space :=
    (pullback.congrHom (rfl : R.toBase = R.toBase) (yoneda.map_id T)).trans
      (IsPullback.of_id_fst (f := R.toBase)).isoPullback.symm
  have hcptR : CompactSpace (Points R.space) :=
    compactSpace_points_of_presheafIso eId hcptPull
  have hcptY : CompactSpace (Points (yoneda.obj A)) :=
    compactSpace_points_of_presheafIso e hcptR
  exact compactSpace_scheme_of_compactSpace_points A hcptY

end HodgeAtoms.Stack
