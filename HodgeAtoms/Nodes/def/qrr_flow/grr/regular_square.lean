module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_regular_immersion
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».stack_layer.regular_immersion_fppf_descent
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- Regularity and codimension descend to any closed immersion presenting the
flat pullback square, including a scheme chart of the centre. -/
@[blueprint "HodgeAtoms.Stack.regularClosedImmersion_flat_square"]
theorem regularClosedImmersion_flat_square
    {T S Q : StackOver S₀} (hT : IsDeligneMumford T.X) (hQ : IsSeparatedDMFiniteType Q)
    (j : StackOver.Hom S T) {d : ℕ} (hj : IsStackRegularClosedImmersionOfCodimension d j.left)
    (v : StackOver.Hom Q T) (hv : IsFlatMorphismDMStacks v.left)
    {D : StackInGroupoids.{0}} (i : StackInGroupoids.Hom D Q.X) (hci₁ : IsClosedImmersion i)
    (u : StackInGroupoids.Hom D S.X) (sq : IsTwoCartesian u i j.left v.left) :
    IsStackRegularClosedImmersionOfCodimension d i := by
  obtain ⟨c, t, V, v₁, w, hE, hS, hw, ⟨e⟩⟩ := exists_flat_charts_of_isFlatMorphismDMStacks hQ.1 hT v.left hv
  obtain ⟨Uc, jc, qc, hjc, hsqc⟩ :=
    exists_scheme_closed_chart i hci₁ c.map
  have : AlgebraicGeometry.IsClosedImmersion jc := hjc
  have hA : IsTwoCartesian (schemeStackMap (pullback.snd jc v₁)) (schemeStackMap (pullback.fst jc v₁))
      (schemeStackMap v₁) (schemeStackMap jc) :=
    schemePullbackIsTwoCartesian (IsPullback.of_hasPullback jc v₁).flip
  have hB : IsTwoCartesian ((schemeStackMap (pullback.fst jc v₁)).vcomp qc)
      (schemeStackMap (pullback.snd jc v₁)) i
      ((schemeStackMap v₁).vcomp c.map) :=
    isTwoCartesian_paste_left hsqc (isTwoCartesian_swap hA) rfl rfl
  have hC := isTwoCartesian_paste_left sq hB rfl rfl
  have hreg := isRegularImmersion_of_flat_over_smoothAtlas hj t w (pullback.snd jc v₁) _ (isTwoCartesian_of_iso_bottom e hC)
  have hker := (Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion).mp hreg
  have hcomap : (jc.ker.comap v₁).IsLocallyRegular d := by
    rw [← Stacks.IdealSheaf.ker_pullback_snd]
    exact hker
  have : IsLocallyNoetherian c.U :=
    isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack hQ.2.2 c
  exact isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square c jc qc hsqc
    (HodgeAtoms.isLocallyRegular_of_comap_of_flat v₁ jc.ker d hcomap)
    (fun a => isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack hQ.2.2 a)

end HodgeAtoms.Stack
