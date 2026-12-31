module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.smooth_from_lifts.etale_cover
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.etale_local_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_scheme_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.smooth_cover_lfp

/-! # Smoothness of a representable map of stacks is checked on one smooth atlas of the target -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If the pullback of a map of stacks to one smooth atlas of the target is smooth over the atlas,
then so is its pullback to every scheme. -/
theorem spaceRep_smooth_of_smoothAtlas {M B : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom M B) (V : SmoothAtlas B.toSchPseudofunctor)
    (R : SpaceRep f V.map) (hR : HoldsViaSome @Smooth R.toBase) {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) B) (RT : SpaceRep f t) :
    HoldsViaSome @Smooth RT.toBase := by
  obtain ⟨W, w, s, het, hcov, -, -, hcell⟩ := SmoothAtlas.etaleLocalAtlasLiftEta B V t
  refine holdsViaSome_smooth_of_etale_cover RT.isAlgebraicSpace RT.toBase W w het
    (fun z => ⟨z, hcov z⟩) fun i => ?_
  obtain ⟨e⟩ := hcell i
  obtain ⟨R₁, ⟨ψ₁⟩⟩ := exists_spaceRep_schemeStackMap_vcomp f V.map R (s i)
  obtain ⟨R₂, ⟨ψ₂⟩⟩ := exists_spaceRep_schemeStackMap_vcomp f t RT (w i)
  have h₁ : HoldsViaSome @Smooth R₁.toBase :=
    holdsViaSome_of_iso_over ((Over.forget _).mapIso ψ₁.symm) (Over.w ψ₁.inv)
      (holdsViaSome_smooth_pullback hR (s i))
  obtain ⟨R₃, h₃⟩ := SpaceRep.iso_congr_point (P := HoldsViaSome @Smooth) e R₁ h₁
  obtain ⟨ε, hε⟩ := space_representation_iso_over_base R₃ R₂
  exact holdsViaSome_of_iso_over (ε ≪≫ (Over.forget _).mapIso ψ₂)
    ((Category.assoc _ _ _).trans ((congrArg (ε.hom ≫ ·) (Over.w ψ₂.hom)).trans hε)) h₃

end HodgeAtoms.Stack
