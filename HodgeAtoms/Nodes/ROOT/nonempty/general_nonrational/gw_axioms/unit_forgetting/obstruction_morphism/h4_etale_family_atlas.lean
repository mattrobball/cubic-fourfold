module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- The smooth atlas of the stable-map realization supplies a locally Noetherian base
and a lifted family identifying the atlas point with the slice inclusion. -/
theorem forgettingEtaleFamilyAtlas
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hX : IsDeligneMumford (stableMapDMRealization Y n β).X) :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let M := (degreeStableMapProperty Y n β).fullsubcategory
    let X := (stableMapDMRealization Y n β).X
    let abs := (Over.forget S).op.toPseudofunctor
    (iM : M ⟶ abs.comp (sliceExtension M)) →
    IsSliceInclusion.{1, 0, 0, 1} M iM →
    ∃ (T : Over S) (η : M.obj ⟨op T⟩)
      (a : StackInGroupoids.Hom (schemeStack T.left) X),
      IsLocallyNoetherian T.left ∧
      IsRepresentableWith (HoldsViaSome @Etale) a ∧
      IsRepresentableWith (HoldsViaSome @Surjective) a ∧
      Nonempty ((iM.app ⟨op T⟩).toFunctor.obj η ≅
        (a.app ⟨op T.left⟩).toFunctor.obj ⟨⟨𝟙 T.left⟩⟩) := by
  intro S M X abs iM hiM
  obtain ⟨U, p, hp_etale, hp_surj⟩ := hX.exists_etale_atlas
  have hp_smooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    refine ⟨hp_etale.1, hp_etale.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hp_etale.2.2 T t
    have hE : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let A : SmoothAtlas X.toSchPseudofunctor :=
    { U := U
      map := p
      isSmooth := hp_smooth
      isSurjective := hp_surj }
  have hft : dmFiniteTypeProperStacks.IsFiniteTypeStack (stableMapDMRealization Y n β) :=
    (stableMapDMRealization_properties.{0} Y n β).2.2.1
  have hLN : IsLocallyNoetherian U :=
    isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack hft A
  let y : (sliceExtension M).obj ⟨op U⟩ :=
    (p.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩
  obtain ⟨k, η, hη⟩ := exists_sliceLift (S := S) (M₀ := M) iM hiM y
  refine ⟨Over.mk k, η, p, ?_, ?_, ?_, ?_⟩
  · exact hLN
  · exact hp_etale
  · exact hp_surj
  · obtain ⟨e⟩ := hη
    exact ⟨e⟩

end HodgeAtoms.Stack
