module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover

import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_empty
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_frames
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.gen_approx
import HodgeAtoms.Nodes.«def».qrr_flow.grr.gen_all
import HodgeAtoms.Nodes.«def».qrr_flow.grr.expected_dimension
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.frame_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.fine_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.common_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.polar_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.exists_fineModuli_iso_hilbertGraphFrameScheme

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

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

/-- Universal frames of the prescribed sheaves on absolute tests give a stack bundle with a spanning scheme open. -/
theorem qrrFrameAbsolute {B : StackOver B₀} (hB : IsSeparatedDMFiniteType B)
    {r : ℕ} (hr : 0 < r)
    (W : ∀ x : B.X.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf x.base)
    (hW : QrrFrames (Pseudofunctor.CoGrothendieck.forget B.X.toSchPseudofunctor) r W) :
    ∃ E : StackFiniteLocallyFreeModule B.X, QrrSpanningOpen B hB E 1 ∧
      ∀ x, Nonempty ((E.pullback x).obj ≅ (W x).obj) := by
  obtain ⟨E,cmp,rk,R,x,hx⟩ := frameScheme_of_qrrFrames (B := B) W hW
  refine ⟨E,qrrFrameOpen hB E hr rk R x hx,?_⟩
  intro y
  obtain ⟨e⟩ := cmp y
  exact ⟨⟨e.hom.hom,e.inv.hom,congrArg (fun f => f.hom) e.hom_inv_id,
    congrArg (fun f => f.hom) e.inv_hom_id⟩⟩

/-- A universal frame on the slice yields a bundle with a spanning scheme open and the prescribed values on every slice family. -/
theorem qrrFrameRealization (K : LocallyDiscrete (Over B₀)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hG : ∀ U : (Over B₀)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
    (hS : K.IsStack (Scheme.fppfTopology.over B₀))
    (hB : IsSeparatedDMFiniteType (StackOver.ofSlice K hG hS))
    {r : ℕ} (hr : 0 < r)
    (V : ∀ x : K.CoGrothendieck, FiniteLocallyFreeSheaf x.base.left)
    (hV : QrrFrames (Pseudofunctor.CoGrothendieck.forget K ⋙ Over.forget B₀) r V) :
    ∃ E : StackFiniteLocallyFreeModule (StackOver.ofSlice K hG hS).X,
      QrrSpanningOpen (StackOver.ofSlice K hG hS) hB E 1 ∧
      ∀ (U : Over B₀) (η : K.obj ⟨op U⟩),
        Nonempty ((E.pullback ⟨U.left, SliceExtension.mk (F := K) U.hom η⟩).obj ≅
          (V ⟨U,η⟩).obj) := by
  obtain ⟨W,hW,w⟩ := qrrFramesSlice (F := K) hV
  obtain ⟨E,h,cmp⟩ := qrrFrameAbsolute (B := StackOver.ofSlice K hG hS) hB hr W hW
  refine ⟨E,h,?_⟩
  intro U η
  obtain ⟨e⟩ := cmp ⟨U.left, SliceExtension.mk (F := K) U.hom η⟩
  exact ⟨e ≪≫ eqToIso (congrArg (fun Z : FiniteLocallyFreeSheaf U.left => Z.obj) (w U η))⟩

/-- The direct image of the stable map polarization is realized by a bundle with a scheme open of generating frames. -/
theorem qrrPolarSpanning (A : SmoothProjectiveComplexVariety) (k : ℕ) (δ : H₂(A))
    (N : ℕ) (i : A.over ⟶ (standardProjectiveO1 N).1) [AlgebraicGeometry.IsClosedImmersion i.left] :
    letI := degreeStableMapProperty_isClosed A k δ
    ∃ E : StackFiniteLocallyFreeModule M(A,k,δ).X, QrrSpanningOpen M(A,k,δ) hM(A,k,δ) E 1 ∧
      ∀ (U : Over B₀) (η : (degreeStableMapProperty A k δ).fullsubcategory.obj ⟨op U⟩),
        let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
        let π := η.obj.of.obj.curve.toBase
        let f := η.obj.of.obj.map ≫ pullback.fst A.structureMap U.hom
        let L := stableMapPolarization η.obj.of.obj.curve f H
        Nonempty ((E.pullback ⟨U.left, SliceExtension.mk
          (F := (degreeStableMapProperty A k δ).fullsubcategory) U.hom η⟩).obj ≅
          (Scheme.Modules.pushforward π).obj L.obj) := by
  let := degreeStableMapProperty_isClosed A k δ
  obtain ⟨d,hd,num⟩ := stableMap_commonPolarizationDegree A k δ N i
  obtain ⟨hH,pol,D,hpol,-⟩ :=
    HilbertGraph.exists_fineModuli_iso_hilbertGraphFrameScheme A N i k d hd
  obtain ⟨V,eq,hV⟩ := stableMap_polarizedFrames A N i k d hd pol hpol D δ num
  obtain ⟨E,h,cmp⟩ := qrrFrameRealization (degreeStableMapProperty A k δ).fullsubcategory
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} A k δ)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} A k δ) hM(A,k,δ) (r := 3*d+k-1) (by omega) V hV
  refine ⟨E,h,?_⟩
  intro U η
  obtain ⟨e⟩ := cmp U η
  have he := eq ⟨U,η⟩
  dsimp only at he
  rw [hpol] at he
  exact ⟨e ≪≫ eqToIso he⟩

/-- The stable maps to `F` have a scheme cover which detects rational Chow classes, inside a smooth
cover of the stable maps to the ambient projective space. -/
theorem qrrFlowGRRCover_exists (F A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hA : Nonempty (A.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (m+1)) (Spec (CommRingCat.of ℂ)))))
    (j : F.over ⟶ A.over) [AlgebraicGeometry.IsClosedImmersion j.left] (n : ℕ) (β : H₂(F))
    (stable : β ≠ 0 ∨ 3 ≤ n + 1) :
    Nonempty (QrrFlowGRRCover F A j n β stable pf(j,β)) := by
  by_cases t : pf(j,β) ≠ 0 ∨ 3 ≤ n + 1
  case neg => exact qrrCoverEmpty stable t
  obtain ⟨g,hg⟩ := qrrFlowGRRPostcomp_exists F A j (n+1) β
  let δ := pf(j,β)
  obtain ⟨P⟩ := A.projective.nonempty_presentation
  let N := P.ambientDimension
  let i : A.over ⟶ (standardProjectiveO1 N).1 :=
    Over.homMk (P.immersion ≫ (standardProjectiveComparison N).inv) (by
      rw [Category.assoc, standardProjectiveComparison_inv_toBase]
      exact P.immersion_toBase)
  have : AlgebraicGeometry.IsClosedImmersion P.immersion := P.isClosedImmersion
  have : AlgebraicGeometry.IsClosedImmersion i.left := inferInstanceAs
    (AlgebraicGeometry.IsClosedImmersion (P.immersion ≫ (standardProjectiveComparison N).inv))
  have hB := hM(A,n+1,δ)
  obtain ⟨E,h,eq⟩ := qrrPolarSpanning A (n+1) δ N i
  have sm := qrrFlowGRRProjectiveAmbient_smooth A m hA (n+1) δ
  have dim : SmoothAlgebraicStackOfDimension M(A,n+1,δ) (gwVirtualDimension A (n+1) δ) :=
    ⟨hB.1.isAlgebraicStack, sm, qrrExpectedDimension A m hA (n+1) δ sm⟩
  obtain ⟨U,l,q,prop,⟨fq,dq⟩,sq,gen,inj⟩ :=
    qrrGeneratedApproximation hB dim E (qrrSpanningAll h) _ hM(F,n+1,β) g
  exact qrrGeneratedCover m hA stable t hg prop q l fq dq sq inj N i E (eq U) gen

end HodgeAtoms
