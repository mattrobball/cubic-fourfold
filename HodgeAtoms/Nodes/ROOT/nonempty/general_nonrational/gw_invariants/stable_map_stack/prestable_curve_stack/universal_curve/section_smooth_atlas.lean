module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.test_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.marked_curve_base_atlas
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The total stack of marked families with an arbitrary extra section has a smooth
atlas, given that the total pseudofunctor is an fppf stack. -/
@[blueprint "prestable_curve_section_smooth_atlas"]
theorem markedCurveSectionData_smoothAtlas (n : ℕ)
    (h : (markedCurveSectionData.{u} n).curve.IsStack Scheme.fppfTopology) :
    Nonempty (SmoothAtlas (markedCurveSectionData.{u} n).curve) := by
  obtain ⟨A⟩ := markedCurveStack_nonempty_smoothAtlas.{u} n
  obtain ⟨R, _⟩ := markedCurveSectionData_hasUniversalFibres n A.U A.map
  let c := R.bicategoricalEquivalence.hom.vcomp
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (markedCurveSectionData n).projection A.map)
  have hcSmooth : IsRepresentableWith (HoldsViaSome @Smooth) c :=
    R.firstProjection_isRepresentableWith (markedCurveSectionData n).isGroupoid A.isSmooth
  have hcSurjective : IsRepresentableWith (HoldsViaSome @Surjective) c :=
    R.firstProjection_isRepresentableWith (markedCurveSectionData n).isGroupoid A.isSurjective
  obtain ⟨W, w, hwEtale, hwSurjective⟩ :=
    algebraicSpace_hasEtaleAtlas (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u})
  exact ⟨⟨W, w.vcomp c, compositionRepresentableEtaleSmooth w c hwEtale hcSmooth,
    compositionRepresentableSurjective w c hwEtale hwSurjective hcSurjective⟩⟩

end HodgeAtoms.Stack
