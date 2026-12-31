module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover

import HodgeAtoms.Nodes.«def».qrr_flow.grr.ambient_node_open
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_mono
import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_full
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.cartesian_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_chart_str
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1

/-- A smooth morphism from a scheme to a smooth algebraic stack over the complex numbers has smooth source over the complex numbers. -/
theorem qrrSchemeSmooth {B : StackOver B₀} (hB : IsAlgebraicStack B.X) (sm : IsSmoothOver B)
    {U : Over B₀} (q : StackOver.Hom (schemeOverStack U) B)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q.left) : Smooth U.hom := by
  have h := smooth_str_of_smooth_chart B hB sm q.left hq
  have hw : q.left.vcomp B.toBase = schemeStackMap U.hom := Over.w q
  have he : B.str ((q.left.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩) = U.hom := by
    have happ := congrArg (fun k : (schemeStack U.left).toSchPseudofunctor ⟶
        (schemeStack B₀).toSchPseudofunctor =>
        ((k.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩).down.as) hw
    refine happ.trans ?_
    rw [schemeStackMap_def]
    exact Category.id_comp U.hom
  rw [he] at h
  exact h

/-- A scheme model of the universal curve over a smooth approximation is smooth when the total stack is smooth, and maps flatly to that stack. -/
theorem qrrCoverSmooth {B T : StackOver B₀} (hB : IsSeparatedDMFiniteType B)
    (hT : IsSeparatedDMFiniteType T) (sm : IsSmoothOver T) (ρ : StackOver.Hom T B)
    {P R : Over B₀} (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (v : R ⟶ P) (q : StackOver.Hom (schemeOverStack P) B)
    (u : StackOver.Hom (schemeOverStack R) T)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q.left) (n : ℕ)
    (fq : IsFlatMorphismDMStacks q.left) (dq : IsPureRelativeDimensionDMStacks q.left n)
    (su : IsTwoCartesian u.left (schemeStackMap v.left) ρ.left q.left) :
    IsSeparatedDMFiniteType (schemeOverStack R) ∧ Smooth R.hom ∧ IsFlatMorphismDMStacks u.left := by
  have sq : IsTwoCartesian u.left (schemeOverStackMap v).left ρ.left q.left := by
    rw [schemeOverStackMap_left]
    exact su
  exact ⟨isSeparatedDM_of_cartesian hT hP hB (a := u) (l := schemeOverStackMap v) (r := ρ) (b := q) sq,
    qrrSchemeSmooth hT.1.isAlgebraicStack sm u (isRepresentableWith_fst_of_isTwoCartesian su hq),
    (isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap su) fq dq).1⟩

end HodgeAtoms
