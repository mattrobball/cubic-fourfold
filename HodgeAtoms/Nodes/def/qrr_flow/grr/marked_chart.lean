module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.curve_cartesian_comparison
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.universal_atlas
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
  {hM : IsDeligneMumford M(Y,n,β).X}

/-- The base change of the marked universal curve by any scheme is a prestable family. -/
theorem qrrMarkedSchemeModel (W : StableMapMarkedCotangentPresentation Y n β hM)
    (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M(Y,n,β).X) :
    ∃ (C : Scheme.{0}) (f : C ⟶ T) (a : StackInGroupoids.Hom (schemeStack C) W.U),
      PrestableFamily f ∧ IsTwoCartesian a (schemeStackMap f) W.π t := by
  let := degreeStableMapProperty_isClosed Y n β
  let F := (degreeStableMapProperty Y n β).fullsubcategory
  let z : (totalProj F).Fiber T := (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let S := Over.mk (SliceExtension.g z)
  let η : F.obj ⟨op (Over.mk (SliceExtension.g z))⟩ := (SliceExtension.base_eq z).symm ▸ z.1.fiber
  obtain ⟨a, cart, _⟩ := stableMap_curve_twoCartesian_and_section Y n β S hM W t η
    ⟨eqToIso (SliceExtension.mk_eta z).symm⟩
  exact ⟨_, _, a, η.obj.of.obj.curve.prestableFamily, cart⟩

/-- A single surjective étale scheme chart for the marked universal curve. -/
theorem qrrMarkedChart (W : StableMapMarkedCotangentPresentation Y n β hM) :
    ∃ A : NodalSchemeChart W.π, IsRepresentableWith (HoldsViaSome @Etale) A.toBase ∧
      IsRepresentableWith (HoldsViaSome @Surjective) A.toBase := by
  obtain ⟨_, B, et, sur⟩ := qrrFlowGRRUniversalAtlas Y n β
  obtain ⟨C, f, a, h, Q, h₁, h₂, h₃⟩ := qrrMarkedSchemeModel W B.base B.toBase
  exact ⟨⟨B.base, B.baseCompact, B.baseQuasiSeparated, C, B.toBase, a, f, h,
    TwoCartesianSquareAt.mk Q h₁ h₂ h₃⟩, et, sur⟩
end HodgeAtoms
