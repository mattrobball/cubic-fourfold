module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover

import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_base
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_curve
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_smooth
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_point_equiv
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.curve_cartesian_comparison
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_embedding
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_slice
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_stable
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

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

/-- The family with the specified value of the chart at the identity presents its stabilization square. -/
theorem qrrCoverFamily {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    (s : β ≠ 0 ∨ 3 ≤ n) (P : Over B₀) (q : StackOver.Hom h(P) M(Y,n,β)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∃ η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op P⟩,
      (q.left.app ⟨op P.left⟩).toFunctor.obj ⟨⟨𝟙 P.left⟩⟩ =
        SliceExtension.mk (F := (degreeStableMapProperty Y n β).fullsubcategory) P.hom η ∧
      let π := η.obj.of.obj.curve.toBase
      ∃ u : StackOver.Hom h(Over.mk (π ≫ P.hom)) M(Y,n+1,β),
        IsTwoCartesian u.left (schemeStackMap π) fg(Y,n,β,s).left q.left := by
  have := degreeStableMapProperty_isClosed Y n β
  let M := M(Y,n,β)
  let W := chosenStableMapMarkedCotangentPresentation Y n β hM(Y,n,β).1
  let z := (q.left.app ⟨op P.left⟩).toFunctor.obj ⟨⟨𝟙 P.left⟩⟩
  obtain ⟨g,η,hη⟩ := exists_inclFibre_obj_eq (F := (degreeStableMapProperty Y n β).fullsubcategory) z
  have hg : g = P.hom := by
    refine (congrArg (fun u => M.str u) hη).trans ?_
    have hw : q.left.vcomp M.toBase = schemeStackMap P.hom := Over.w q
    have happ := congrArg (fun k : (schemeStack P.left).toSchPseudofunctor ⟶
        (schemeStack B₀).toSchPseudofunctor =>
        ((k.app ⟨op P.left⟩).toFunctor.obj ⟨⟨𝟙 P.left⟩⟩).down.as) hw
    refine happ.trans ?_
    rw [schemeStackMap_def]
    exact Category.id_comp P.hom
  subst g
  refine ⟨η, hη.symm, ?_⟩
  obtain ⟨a, cart, _⟩ := stableMap_curve_twoCartesian_and_section Y n β P hM(Y,n,β).1 W q.left η
    ⟨eqToIso hη.symm⟩
  obtain ⟨e,he,⟨c⟩,_⟩ := qrrMarkedPointEquiv Y n β s W
  let v := c ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) fg(Y,n,β,s).left).symm
  have sq : IsTwoCartesian e.left fg(Y,n,β,s).left W.π
      (Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor) :=
    isTwoCartesian_of_isFiberwiseEquiv he (StackInGroupoids.Hom.isFiberwiseEquiv_id M.X)
      v.hom.as (fun T => by rw [← Pseudofunctor.StrongTrans.isoApp_hom]; infer_instance)
  obtain ⟨w, hw, _⟩ := exists_isTwoCartesian_of_paste sq
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q.left) cart
  let π := η.obj.of.obj.curve.toBase
  let R : Over B₀ := Over.mk (π ≫ P.hom)
  let b : R ⟶ P := Over.homMk π rfl
  have hb : IsTwoCartesian w (schemeOverStackMap b).left fg(Y,n,β,s).left q.left := by
    rw [schemeOverStackMap_left]
    exact hw
  obtain ⟨u, hu⟩ := exists_over_hom fg(Y,n,β,s) (schemeOverStackMap b) q w
    (nonempty_iso_of_isTwoCartesian hb)
  exact ⟨u, by rw [hu]; exact hw⟩

/-- The scheme family classified by a chart of stable maps represents the base change of actual stabilization, with its original domain scheme. -/
theorem qrrCoverModel {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    (s : β ≠ 0 ∨ 3 ≤ n) (P : Over B₀) (q : StackOver.Hom h(P) M(Y,n,β)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∃ η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op P⟩,
      let π := η.obj.of.obj.curve.toBase
      ∃ u : StackOver.Hom h(Over.mk (π ≫ P.hom)) M(Y,n+1,β),
        IsTwoCartesian u.left (schemeStackMap π) fg(Y,n,β,s).left q.left := by
  obtain ⟨η, _, h⟩ := qrrCoverFamily s P q
  exact ⟨η, h⟩

/-- A smooth approximation detecting Chow after the closed base change suffices when the polarizing bundle of sections is generated on the approximation. -/
theorem qrrGeneratedCover {F A : SmoothProjectiveComplexVariety} (m : ℕ)
    (hA : Nonempty (A.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (m+1)) (Spec (CommRingCat.of ℂ)))))
    {j : F.over ⟶ A.over} [AlgebraicGeometry.IsClosedImmersion j.left] {n : ℕ} {β : H₂(F)}
    (s : β ≠ 0 ∨ 3 ≤ n + 1) (t : pf(j,β) ≠ 0 ∨ 3 ≤ n + 1)
    {g : StackOver.Hom M(F,n+1,β) M(A,n+1,pf(j,β))} (hg : QrrFlowGRRPostcomp j g)
    {P : Over B₀} (prop : Smooth P.hom ∧ IsSeparated P.hom ∧ QuasiCompact P.hom)
    (q : StackOver.Hom h(P) M(A,n+1,pf(j,β))) (l : ℕ)
    (fq : IsFlatMorphismDMStacks q.left) (dq : IsPureRelativeDimensionDMStacks q.left l)
    (sq : IsRepresentableWith (HoldsViaSome @Smooth) q.left)
    (inj : ∃ (hD : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g q))
      (flat : IsFlatMorphismDMStacks (StackOver.twoFibreProductFst g q).left)
      (rel : IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst g q).left l),
      ∀ i : ℤ, Function.Injective
      (rationalChowFlatPullback hD hM(F,n+1,β) (StackOver.twoFibreProductFst g q) flat l rel i))
    (N : ℕ) (i : A.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left]
    (E : StackFiniteLocallyFreeModule M(A,n+1,pf(j,β)).X)
    (eq : letI := degreeStableMapProperty_isClosed A (n+1) pf(j,β)
      ∀ η : (degreeStableMapProperty A (n+1) pf(j,β)).fullsubcategory.obj ⟨op P⟩,
        let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
        let π := η.obj.of.obj.curve.toBase
        let f := η.obj.of.obj.map ≫ pullback.fst A.structureMap P.hom
        let L := stableMapPolarization η.obj.of.obj.curve f H
        Nonempty ((E.pullback ⟨P.left, SliceExtension.mk
          (F := (degreeStableMapProperty A (n+1) pf(j,β)).fullsubcategory) P.hom η⟩).obj ≅
          (Scheme.Modules.pushforward π).obj L.obj))
    (gen : ∃ (I : Type) (_ : Finite I) (φ : SheafOfModules.free I ⟶
      (E.pullback ⟨P.left,(q.left.app ⟨op P.left⟩).toFunctor.obj ⟨⟨𝟙 P.left⟩⟩⟩).obj), Epi φ) :
    Nonempty (QrrFlowGRRCover F A j n β s pf(j,β)) := by
  have := degreeStableMapProperty_isClosed A (n+1) pf(j,β)
  obtain ⟨η, hη, u, hu⟩ := qrrCoverFamily t P q
  rw [hη] at gen
  obtain ⟨I, _, φ, hφ⟩ := gen
  obtain ⟨e⟩ := eq η
  obtain ⟨c,b,hb,pr⟩ := qrrCoverEmbedding N i P η (φ ≫ e.hom)
  let π := η.obj.of.obj.curve.toBase
  let R : Over B₀ := Over.mk (π ≫ P.hom)
  let v : R ⟶ P := Over.homMk π rfl
  exact qrrCoverStable m hA s t hg prop q l fq dq sq inj v u hu c b hb pr

end HodgeAtoms
