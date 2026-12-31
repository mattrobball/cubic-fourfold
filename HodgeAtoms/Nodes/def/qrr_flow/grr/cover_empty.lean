module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover

import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_base
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_curve
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_smooth
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.actual_chart.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.represented_family
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.etale_flat
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.of_is_empty
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks.of_representable
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_diagram_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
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

set_option quotPrecheck false in
local notation "h(" U ")" => schemeOverStack U

/-- Every map from the stack of an empty scheme is flat. -/
theorem qrrEmptyFlat {X : Scheme.{0}} [IsEmpty X] {Y : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom (schemeStack X) Y) : IsFlatMorphismDMStacks f :=
  isFlatMorphismDMStacks_of_isRepresentableWith f (isRepresentableWith_flat_of_smooth
    (isRepresentableWith_smooth_of_isEmpty X Y.toSchPseudofunctor (fun T => Y.isGroupoid T) f))

/-- Outside the stable range of the ambient degree, both bases and curves may be taken empty, since postcomposition would otherwise produce a forbidden stable map. -/
theorem qrrCoverEmpty {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} [AlgebraicGeometry.IsClosedImmersion j.left] {n : ℕ} {β : H₂(F)}
    (s : β ≠ 0 ∨ 3 ≤ n + 1) (t : ¬ (pf(j,β) ≠ 0 ∨ 3 ≤ n + 1)) :
    Nonempty (QrrFlowGRRCover F A j n β s pf(j,β)) := by
  obtain ⟨g, _⟩ := qrrFlowGRRPostcomp_exists F A j (n+1) β
  obtain ⟨p, hp⟩ := qrrFlowGRRPostcomp_exists F A j (n+2) β
  have hem : IsEmpty (StackPoints M(F,n+1,β).X) := by
    constructor
    intro z
    obtain ⟨a,_⟩ := StackPoints.exists_rep z
    obtain ⟨_,hn⟩ := isSpecOfField_subsingleton a.isSpecOfField
    exact t (qrrRepresentedFamily ((g.left.app ⟨op a.S⟩).toFunctor.obj a.x)).1
  obtain ⟨_, _, D, et, _⟩ := qrrActualChart F (n+1) β s
  obtain ⟨b,⟨e⟩⟩ := exists_schemeStackMap_iso (D.toBase.vcomp M(F,n+1,β).toBase)
  let X : Over B₀ := Over.mk b
  let a : StackOver.Hom h(X) M(F,n+1,β) := Over.homMk D.toBase (hom_schemeStack_eq_of_iso e)
  let C : Over B₀ := Over.mk (D.family ≫ b)
  let π : C ⟶ X := Over.homMk D.family rfl
  have sq : IsTwoCartesian D.toCurve (schemeOverStackMap π).left fg(F,n+1,β,s).left a.left := by
    rw [schemeOverStackMap_left]
    exact ⟨D.cartesian.square,D.cartesian.apex_eq,D.cartesian.fst_heq,D.cartesian.snd_heq⟩
  obtain ⟨w, hw⟩ := exists_over_hom fg(F,n+1,β,s) (schemeOverStackMap π) a D.toCurve
    (nonempty_iso_of_isTwoCartesian sq)
  have sw : IsTwoCartesian w.left (schemeStackMap π.left) fg(F,n+1,β,s).left a.left := by
    rw [hw, ← schemeOverStackMap_left]
    exact sq
  have hx : IsEmpty X.left := ⟨fun x => hem.false (StackPoints.ofObj (X := M(F,n+1,β).X)
    ((a.left.app ⟨op X.left⟩).toFunctor.obj ⟨⟨𝟙 X.left⟩⟩) x)⟩
  have hc : IsEmpty C.left := Function.isEmpty π.left
  have hX : IsSeparatedDMFiniteType h(X) := schemeStackOver_dm_ft X
  obtain ⟨hC, f, hf, ff, df, pr⟩ := qrrCoverProjection s hX π a w sw
  obtain ⟨fa,da⟩ := flat_pure_zero_of_representableEtale a.left et
  have inj : Function.Injective (qrrFlowGRRPull hX hM(F,n+1,β) a fa 0 da) := by
    intro x y _
    apply DirectSum.ext_component ℚ
    intro i
    have := rationalChowGroup_subsingleton_of_isEmpty M(F,n+1,β).X i
    exact Subsingleton.elim _ _
  let q : StackOver.Hom h(X) M(A,n+1,pf(j,β)) := show h(X).toOver ⟶ M(A,n+1,pf(j,β)).toOver from a ≫ g
  let u : StackOver.Hom h(C) M(A,n+2,pf(j,β)) := show h(C).toOver ⟶ M(A,n+2,pf(j,β)).toOver from w ≫ p
  let embed := (isInitialOfIsEmpty (X := C.left)).to
    (Stacks.AlgebraicGeometry.projectiveSpaceOver (0+1) X.left)
  refine ⟨⟨X,C,X,C,hX,hC,hX,hC,by infer_instance,by infer_instance,π,π,𝟙 X,𝟙 C,
    inferInstanceAs (AlgebraicGeometry.IsClosedImmersion (𝟙 X.left)), IsPullback.id_horiz π.left,
    a,0,fa,da,inj,w,f,hf,ff,df,pr,by rw [hf]; exact sw,
    q,qrrEmptyFlat q.left,u,qrrEmptyFlat u.left,fun h => (t h).elim,p,hp,?_,0,embed,
    by infer_instance,(isInitialOfIsEmpty (X := C.left)).hom_ext _ _⟩⟩
  rw [Over.id_left, Stack.schemeStackMap_id_eq]
  exact ⟨(Bicategory.leftUnitor (B := SchPseudofunctor.{0}) u.left).symm⟩

end HodgeAtoms
