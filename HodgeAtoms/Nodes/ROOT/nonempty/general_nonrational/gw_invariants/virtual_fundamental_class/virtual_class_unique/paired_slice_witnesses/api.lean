module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_slice_clauses
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_slice_clauses

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.square_witness_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans



universe u₁ u₂

open CategoryTheory.Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option backward.isDefEq.respectTransparency false in
/-- Both virtual classes admit slice witnesses on the same stacks, with isomorphic
comparison maps. The two slice predicates hold on the very maps being compared. -/
theorem stableMapVirtualClassWithDegree_iso_squares
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (z z' : RationalChowDegreeFamily (stableMapDMRealization Y n β).X)
    (hz : StableMapVirtualClassWithDegree.{u₁, u₂} Y d n β z)
    (hz' : StableMapVirtualClassWithDegree.{u₁, u₂} Y d n β z') :
    ∃ (B C : StackInGroupoids.{0})
      (p p' : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q q' : StackInGroupoids.Hom C B),
      StableMapSliceClauses Y d n β z p q ∧
      StableMapSliceClauses Y d n β z' p' q' ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (stableMapDMRealization Y n β).X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p') ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := C.toSchPseudofunctor) (G := B.toSchPseudofunctor)) q q') := by
  rw [StableMapVirtualClassWithDegree_eq] at hz hz'
  have hP := (isVirtualFundamentalClass_iff_of_dimension Y d n β z).mp hz
  have hQ := (isVirtualFundamentalClass_iff_of_dimension Y d n β z').mp hz'
  rw [stableMapUniversalSquareWith_eq] at hP hQ
  obtain ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq,
    hiM, hiB, hiC, hDM, hB, hC, hFaith, hRepP, hRepQ, hFamily, hComp, hPprop⟩ := hP
  obtain ⟨p₀', mp', hBG', hBS', hCG', hCS', iM', iB', iC', p', q', bCurve', ib', ip', iq',
    hiM', hiB', hiC', hDM', hB', hC', hFaith', hRepP', hRepQ', hFamily', hComp', hQprop⟩ := hQ
  have eM : iM ≅ iM' := isoOfIsSliceInclusion hiM hiM'
  have eB : iB ≅ iB' := isoOfIsSliceInclusion hiB hiB'
  have eC : iC ≅ iC' := isoOfIsSliceInclusion hiC hiC'
  obtain ⟨ep0⟩ := nonempty_iso_p0_of_mp (Y := Y) (n := n) (β := β) mp mp'
  have e1 : iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p ≅
      iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p' :=
    ip ≪≫ Bicategory.whiskerRightIso ep0 iB ≪≫ Bicategory.whiskerLeftIso p₀' eB ≪≫
      ip'.symm ≪≫ Bicategory.whiskerRightIso eM.symm
        ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p')
  have ep : p ≅ p' := strongTransIsoOfSliceRestriction hiM e1
  have h2 : ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫ iB ≅
      ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫ iB' :=
    Bicategory.whiskerLeftIso _ eB
  have h12 := iq ≪≫ h2
  have h3 := h12 ≪≫ iq'.symm
  have h4 := h3 ≪≫ Bicategory.whiskerRightIso eC.symm
    ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft q')
  have eq : q ≅ q' := strongTransIsoOfSliceRestriction hiC h4
  exact ⟨(StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X,
    (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X,
    p, p', q, q', hPprop, hQprop, ⟨ep⟩, ⟨eq⟩⟩

end HodgeAtoms.Stack
