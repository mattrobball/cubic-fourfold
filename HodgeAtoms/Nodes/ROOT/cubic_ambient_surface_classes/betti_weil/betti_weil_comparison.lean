module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_weil_trace
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionCycleClass
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.ClassicalDiagonalSelfIntersection
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.ZeroCycleTraceDegree
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.fourfold_chern_degree
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_diagonal_self_intersection
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration.api.rationalIntegration_degreeComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.rational_hodge_tau_ceti_kronecker_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.projective_resolution_of_integral_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_integral
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionRegularImmersionProduct
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.EquidimensionalCorrespondence
import StacksFrontier.AlgebraicGeometry.WeilDeRham.DiagonalGysinPoint
import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChernShrink
import StacksFrontier.AlgebraicGeometry.Chow.GysinAtInfinity.FundamentalClass
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.IteratedCap
import StacksFrontier.AlgebraicGeometry.Chow.DiagonalVirtualNormalBundle
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DerivedStalkModel
import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DirectSum MonoidalCategory
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme Stacks.Chow
open scoped TensorProduct

namespace HodgeAtoms.BettiWeil

/-- Every element of `bettiGrade X n` (for `n : ℕ`) equals `DirectSum.of (bettiNatPiece X) n` of
its degree-`n` component. -/
theorem bettiGrade_eq_of (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (n : ℕ)
    (a : bettiCohomology X) (ha : a ∈ bettiGrade X (n : ℤ)) :
    a = DirectSum.of (bettiNatPiece X) n (a n) := by
  classical
  let : DirectSum.Decomposition (bettiGrade X) := (bettiGradedAlgebra X).toDecomposition
  have hdec1 : DirectSum.decompose (bettiGrade X) a =
      DirectSum.of (fun z : ℤ => bettiGrade X z) (n : ℤ) ⟨a, ha⟩ :=
    DirectSum.decompose_of_mem (bettiGrade X) ha
  have hdec2 : DirectSum.decompose (bettiGrade X) a =
      ∑ k ∈ a.support, DirectSum.of (fun z : ℤ => bettiGrade X z) (k : ℤ)
        ⟨DirectSum.of (bettiNatPiece X) k (a k), of_mem_bettiGrade X k (a k)⟩ := by
    rw [← DirectSum.decomposeAddEquiv_apply]
    conv_lhs => rw [← DirectSum.sum_support_of a]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ =>
      (DirectSum.decomposeAddEquiv_apply (bettiGrade X) _).trans
        (DirectSum.decompose_of_mem (bettiGrade X) (of_mem_bettiGrade X k (a k)))
  have hval := congrArg (fun s : ⨁ z : ℤ, bettiGrade X z => (s (n : ℤ) : bettiCohomology X))
    (hdec1.symm.trans hdec2)
  rw [DirectSum.of_eq_same] at hval
  have happ : ∀ (S : Finset ℕ),
      ((∑ k ∈ S, DirectSum.of (fun z : ℤ => bettiGrade X z) (k : ℤ)
        ⟨DirectSum.of (bettiNatPiece X) k (a k), of_mem_bettiGrade X k (a k)⟩)
        (n : ℤ) : bettiCohomology X) =
      if n ∈ S then DirectSum.of (bettiNatPiece X) n (a n) else 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert m S hm ih =>
      rw [Finset.sum_insert hm, DirectSum.add_apply, Submodule.coe_add, ih]
      by_cases hmn : m = n
      · subst hmn
        have h1 : m ∈ insert m S := Finset.mem_insert_self _ _
        simp only [h1, hm, ↓reduceIte, add_zero, DirectSum.of_eq_same]
      · have hne : (m : ℤ) ≠ (n : ℤ) := by omega
        rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne), ZeroMemClass.coe_zero, zero_add]
        simp only [Finset.mem_insert, Ne.symm hmn, false_or]
  rw [happ a.support] at hval
  by_cases hmem : n ∈ a.support
  · simpa [hmem] using hval
  · simp only [hmem, ↓reduceIte] at hval
    have h0 : a n = 0 := DFinsupp.notMem_support_iff.mp hmem
    rw [h0, map_zero]
    exact hval

/-- A morphism `r : Y ⟶ W` between integral schemes which restricts to an isomorphism between
dense open subschemes (`Scheme.PartialIso`) is birational in the StacksFrontier sense. -/
theorem isBirational_of_partialIso {Y W : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral W]
    (r : Y ⟶ W) (p : Scheme.PartialIso Y W)
    (hp : p.iso.hom ≫ p.target.ι = p.source.ι ≫ r) :
    Stacks.AlgebraicGeometry.IsBirational r := by
  have hgenY : genericPoints Y = {genericPoint Y} := genericPoints_eq_singleton
  have hgenW : genericPoints W = {genericPoint W} := genericPoints_eq_singleton
  have hsrc_ne : (p.source : Set Y).Nonempty := p.dense_source.nonempty
  have htgt_ne : (p.target : Set W).Nonempty := p.dense_target.nonempty
  obtain ⟨y0, hy0⟩ := hsrc_ne
  have hgenY_mem : genericPoint Y ∈ p.source := by
    by_contra hnot
    have hcl : closure ({genericPoint Y} : Set Y) ⊆ (p.source : Set Y)ᶜ :=
      p.source.isOpen.isClosed_compl.closure_subset_iff.2 (Set.singleton_subset_iff.2 hnot)
    exact hcl (by rw [genericPoint_spec Y]; trivial) hy0
  obtain ⟨w0, hw0⟩ := htgt_ne
  have hgenW_mem : genericPoint W ∈ p.target := by
    by_contra hnot
    have hcl : closure ({genericPoint W} : Set W) ⊆ (p.target : Set W)ᶜ :=
      p.target.isOpen.isClosed_compl.closure_subset_iff.2 (Set.singleton_subset_iff.2 hnot)
    exact hcl (by rw [genericPoint_spec W]; trivial) hw0
  let uY : p.source.toScheme := ⟨genericPoint Y, hgenY_mem⟩
  let uW : p.target.toScheme := ⟨genericPoint W, hgenW_mem⟩
  have hr_gen : r (genericPoint Y) = genericPoint W := by
    let u' : p.source.toScheme := p.iso.inv uW
    have hsp1 : genericPoint Y ⤳ p.source.ι u' := genericPoint_specializes _
    have hsp2 : r (genericPoint Y) ⤳ r (p.source.ι u') := hsp1.map r.continuous
    have heval : r (p.source.ι u') = genericPoint W := by
      have h1 := congrArg (fun φ : p.source.toScheme ⟶ W => φ u') hp
      change p.target.ι (p.iso.hom (p.iso.inv uW)) = r (p.source.ι u') at h1
      rw [← h1]
      have hinv : p.iso.hom (p.iso.inv uW) = uW := by
        change (p.iso.inv ≫ p.iso.hom) uW = uW
        rw [p.iso.inv_hom_id]; rfl
      rw [hinv]; rfl
    rw [heval] at hsp2
    exact (hsp2.antisymm (genericPoint_specializes (r (genericPoint Y)))).eq
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rw [hgenY, Set.mem_singleton_iff] at hx; subst hx
    rw [hgenW, Set.mem_singleton_iff]; exact hr_gen
  · intro x hx y hy _
    rw [hgenY, Set.mem_singleton_iff] at hx hy
    exact hx.trans hy.symm
  · intro z hz
    rw [hgenW, Set.mem_singleton_iff] at hz; subst hz
    exact ⟨genericPoint Y, by rw [hgenY]; exact Set.mem_singleton _, hr_gen⟩
  · intro x hx
    rw [hgenY, Set.mem_singleton_iff] at hx; subst hx
    have hcomp := Scheme.Hom.stalkMap_congr_hom _ _ hp uY
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at hcomp
    have : IsIso (p.source.ι.stalkMap uY) :=
      Stacks.Duality.isIso_stalkMap_of_isOpenImmersion p.source.ι uY
    have : IsIso (p.target.ι.stalkMap (p.iso.hom uY)) :=
      Stacks.Duality.isIso_stalkMap_of_isOpenImmersion p.target.ι (p.iso.hom uY)
    have : IsIso (p.iso.hom.stalkMap uY) :=
      ((AlgebraicGeometry.isIso_iff_isIso_stalkMap p.iso.hom).1 inferInstance).2 uY
    have hiso_lhs : IsIso (p.target.ι.stalkMap (p.iso.hom uY) ≫ p.iso.hom.stalkMap uY) :=
      inferInstance
    rw [hcomp] at hiso_lhs
    have he_pt : p.target.ι (p.iso.hom uY) = r (p.source.ι uY) :=
      congrArg (fun φ : p.source.toScheme ⟶ W => φ uY) hp
    have he_ins : Inseparable (p.target.ι (p.iso.hom uY)) (r (p.source.ι uY)) :=
      he_pt ▸ Inseparable.refl _
    have : IsIso ((W.presheaf.stalkCongr he_ins).hom ≫
        (r.stalkMap (p.source.ι uY) ≫ p.source.ι.stalkMap uY)) := hiso_lhs
    have : IsIso (r.stalkMap (p.source.ι uY) ≫ p.source.ι.stalkMap uY) :=
      IsIso.of_isIso_comp_left (W.presheaf.stalkCongr he_ins).hom _
    exact IsIso.of_isIso_comp_right (r.stalkMap (p.source.ι uY)) (p.source.ι.stalkMap uY)

/-- For a closed integral surface `j : W_sub ↪ X` in a smooth projective fourfold `X` and a proper
birational resolution `r : Y ⟶ W_sub` with `f = r ≫ j`, the Stacks codimension-2 cycle class
`[W_sub]` equals `equidimensionalPushforward f 2 4 0 2 _ [Y]`. -/
theorem closedSubschemeClass_eq_equidimensionalPushforward_resolution
    (X Y : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (hX : IsNonemptyEquidimensional X 4) (hY : IsNonemptyEquidimensional Y 2)
    (W_sub : Scheme.{0}) [AlgebraicGeometry.IsIntegral W_sub]
    (j : W_sub ⟶ X.obj.left) [IsClosedImmersion j]
    (r : Y.obj.left ⟶ W_sub) [IsProper r]
    (hr_bir : Stacks.AlgebraicGeometry.IsBirational r)
    (f : Y ⟶ X) (hf : f.hom.left = r ≫ j) :
    closedSubschemeClass X.obj.hom j 2 =
      equidimensionalPushforward f 2 4 0 2 (by norm_num) (fundamentalClass Y) := by
  have : Smooth X.obj.hom := X.property.1
  have : Smooth Y.obj.hom := Y.property.1
  have : LocallyOfFiniteType (j ≫ X.obj.hom) := inferInstance
  have : IsProper j := inferInstance
  have : IsProper f.hom.left := by
    rw [hf]; infer_instance
  have : IsIso (dimPart Y.obj.hom 2).ι :=
    Stacks.WeilDeRham.isIso_dimPart_ι_of_relativeDimension Y.obj.hom hY.relativeDimension
  have : IsProper (dimPart Y.obj.hom 2).ι :=
    (isClopenDecomposition_dimPart Y.obj.hom).isProper_ι 2
  funext e
  by_cases he : e = 4
  · subst he
    simp only [closedSubschemeClass_apply, equidimensionalPushforward, AddMonoidHom.pi_apply,
      dite_true, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
      Pi.evalAddMonoidHom_apply]
    change chowGroupRestrict (fieldChowSituation ℂ) X.obj.hom (partBase X.obj.hom 4)
        (dimPart X.obj.hom 4).ι rfl 2
        (QuotientAddGroup.mk' (rationalEquivalences (fieldChowSituation ℂ) X.obj.hom 2)
          (cycleAssociatedToClosedSubscheme (fieldChowSituation ℂ) X.obj.hom j 2)) =
      chowGroupRestrict (fieldChowSituation ℂ) X.obj.hom (partBase X.obj.hom 4)
        (dimPart X.obj.hom 4).ι rfl 2
        (properChowPushforward (fieldChowSituation ℂ) (partBase Y.obj.hom 2) X.obj.hom
          ((dimPart Y.obj.hom 2).ι ≫ f.hom.left) (by rw [Category.assoc, Over.w f.hom]) 2
          (properPushforwardDescends _ _ _ _ _ _)
          (fundamentalChowClass (fieldChowSituation ℂ) (partBase Y.obj.hom 2) 2))
    congr 1
    have hrf : r ≫ (j ≫ X.obj.hom) = Y.obj.hom := by
      rw [← Category.assoc, ← hf, Over.w f.hom]
    have h1 := Stacks.Chow.properChowPushforward_fundamentalChowClass_of_isIso
      (fieldChowSituation ℂ) (partBase Y.obj.hom 2) Y.obj.hom (dimPart Y.obj.hom 2).ι rfl 2
      (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
    have h2 := properChowPushforward_fundamentalChowClass_of_isBirational (fieldChowSituation ℂ)
      Y.obj.hom (j ≫ X.obj.hom) r hrf hr_bir 2
      (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
    have h3 := properChowPushforward_fundamentalChowClass_eq_mk (k := ℂ) X.obj.hom j 2
    have hcomp1 := properChowPushforward_properChowPushforward (fieldChowSituation ℂ)
      (partBase Y.obj.hom 2) Y.obj.hom (j ≫ X.obj.hom)
      (dimPart Y.obj.hom 2).ι r rfl hrf 2
      (fundamentalChowClass (fieldChowSituation ℂ) (partBase Y.obj.hom 2) 2)
    have hcomp2 := properChowPushforward_properChowPushforward (fieldChowSituation ℂ)
      (partBase Y.obj.hom 2) (j ≫ X.obj.hom) X.obj.hom
      ((dimPart Y.obj.hom 2).ι ≫ r) j (by rw [Category.assoc, hrf]) rfl 2
      (fundamentalChowClass (fieldChowSituation ℂ) (partBase Y.obj.hom 2) 2)
    rw [h1, h2] at hcomp1
    rw [hcomp1] at h3
    rw [hcomp2] at h3
    have hmor : ((dimPart Y.obj.hom 2).ι ≫ r) ≫ j = (dimPart Y.obj.hom 2).ι ≫ f.hom.left := by
      rw [Category.assoc, hf]
    have hpush_congr :
        properChowPushforward (fieldChowSituation ℂ) (partBase Y.obj.hom 2) X.obj.hom
          (((dimPart Y.obj.hom 2).ι ≫ r) ≫ j) (by rw [Category.assoc, Category.assoc, hrf]) 2
          (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
          (fundamentalChowClass (fieldChowSituation ℂ) (partBase Y.obj.hom 2) 2) =
        properChowPushforward (fieldChowSituation ℂ) (partBase Y.obj.hom 2) X.obj.hom
          ((dimPart Y.obj.hom 2).ι ≫ f.hom.left) (by rw [Category.assoc, Over.w f.hom]) 2
          (properPushforwardDescends _ _ _ _ _ _)
          (fundamentalChowClass (fieldChowSituation ℂ) (partBase Y.obj.hom 2) 2) := by
      have : ∀ (g₁ g₂ : (dimPart Y.obj.hom 2).toScheme ⟶ X.obj.left) [IsProper g₁] [IsProper g₂]
          (hg : g₁ = g₂) (h1 : g₁ ≫ X.obj.hom = partBase Y.obj.hom 2)
          (h2 : g₂ ≫ X.obj.hom = partBase Y.obj.hom 2)
          (hf1 : ProperPushforwardFactorsThroughRationalEquivalence (fieldChowSituation ℂ)
            (partBase Y.obj.hom 2) X.obj.hom g₁ h1 2)
          (hf2 : ProperPushforwardFactorsThroughRationalEquivalence (fieldChowSituation ℂ)
            (partBase Y.obj.hom 2) X.obj.hom g₂ h2 2),
          properChowPushforward (fieldChowSituation ℂ) (partBase Y.obj.hom 2) X.obj.hom g₁ h1 2 hf1
            (fundamentalChowClass (fieldChowSituation ℂ) (partBase Y.obj.hom 2) 2) =
          properChowPushforward (fieldChowSituation ℂ) (partBase Y.obj.hom 2) X.obj.hom g₂ h2 2 hf2
            (fundamentalChowClass (fieldChowSituation ℂ) (partBase Y.obj.hom 2) 2) := by
        rintro g₁ _ _ _ rfl _ _ _ _; rfl
      exact this _ _ hmor _ _ _ _
    exact h3.symm.trans hpush_congr
  · have : IsEmpty (dimPart X.obj.hom e).toScheme :=
      isEmpty_dimPart_of_ne X.obj.hom hX.relativeDimension he
    exact @Subsingleton.elim _ (subsingleton_chowGroup_of_isEmpty _ _ _) _ _

/-- For an integral closed surface `j : W_sub ↪ X` and a projective birational resolution
`r : Y ⟶ W_sub` with `f = r ≫ j`, `projectiveCycleClass` of `[W_sub]` equals `f_* [Y]_ℚ`. -/
theorem projectiveCycleClass_closedSubschemeCycle_eq_resolution
    (X Y : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral X.obj.left]
    [AlgebraicGeometry.IsProjective X.obj.hom]
    [AlgebraicGeometry.IsIntegral Y.obj.left]
    [SmoothOfRelativeDimension 2 Y.obj.hom]
    [AlgebraicGeometry.IsProjective Y.obj.hom]
    (W_sub : Scheme.{0}) [AlgebraicGeometry.IsIntegral W_sub]
    (j : W_sub ⟶ X.obj.left) [IsClosedImmersion j]
    (hWdim : topologicalKrullDim W_sub = 2)
    (r : Y.obj.left ⟶ W_sub) [AlgebraicGeometry.IsProjective r]
    (pIso : Scheme.PartialIso Y.obj.left W_sub)
    (hpIso : pIso.iso.hom ≫ pIso.target.ι = pIso.source.ι ≫ r)
    (f : Y ⟶ X) (hf : f.hom.left = r ≫ j) :
    letI : X.obj.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.obj.hom⟩
    haveI : IsLocallyNoetherian X.obj.left :=
      LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    haveI : LocallyOfFiniteType (X.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.obj.hom)
    haveI : ConnectedSpace Y.obj.left := IrreducibleSpace.connectedSpace Y.obj.left
    HodgeAtoms.projectiveCycleClass X.obj (2 : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle j 2)) =
      AlgebraicTopology.Singular.homologyMap ℚ 4 (bettiMap f)
        (HodgeAtoms.rationalFundamentalClass 2 Y.obj) := by
  classical
  let : X.obj.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.obj.hom⟩
  have : IsNoetherian X.obj.left := AlgebraicGeometry.isNoetherian_of_isProjective X.obj
  have : IsLocallyNoetherian X.obj.left := inferInstance
  have : LocallyOfFiniteType (X.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.obj.hom)
  have : ConnectedSpace Y.obj.left := IrreducibleSpace.connectedSpace Y.obj.left
  have : IsNoetherian Y.obj.left := AlgebraicGeometry.isNoetherian_of_isProjective Y.obj
  have : IsLocallyNoetherian Y.obj.left := inferInstance
  have hWProj : AlgebraicGeometry.IsProjective (j ≫ X.obj.hom) :=
    closedSubscheme_isProjective ℂ X.obj.hom j
  let Wover : Over (Spec (CommRingCat.of ℂ)) := Over.mk (j ≫ X.obj.hom)
  let jOver : Wover ⟶ X.obj := Over.homMk j rfl
  have : AlgebraicGeometry.IsIntegral Wover.left := ‹AlgebraicGeometry.IsIntegral W_sub›
  have : AlgebraicGeometry.IsProjective Wover.hom := hWProj
  have : IsClosedImmersion jOver.left := ‹IsClosedImmersion j›
  have : IsNoetherian W_sub := @AlgebraicGeometry.isNoetherian_of_isProjective Wover hWProj
  have : IsLocallyNoetherian W_sub := inferInstance
  have : IsLocallyNoetherian Wover.left := inferInstanceAs (IsLocallyNoetherian W_sub)
  let : W_sub.Over (Spec (CommRingCat.of ℂ)) := ⟨j ≫ X.obj.hom⟩
  have : LocallyOfFiniteType (W_sub ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (j ≫ X.obj.hom))
  have hrf : r ≫ (j ≫ X.obj.hom) = Y.obj.hom := by
    rw [← Category.assoc, ← hf, Over.w f.hom]
  let rOver : Y.obj ⟶ Wover := Over.homMk r hrf
  have : AlgebraicGeometry.IsProjective rOver.left := ‹AlgebraicGeometry.IsProjective r›
  have hr_bir_over : Scheme.BirationalOver rOver.left (𝟙 Wover.left) := by
    refine ⟨pIso, ?_⟩
    change pIso.iso.hom ≫ pIso.target.ι ≫ 𝟙 W_sub = pIso.source.ι ≫ r
    rw [Category.comp_id]
    exact hpIso
  have hspec := Classical.choose_spec HodgeAtoms.rationalEquivalenceAndProperPushforward
  have hres := (hspec X.obj X.obj 2 (𝟙 X.obj) 1 0).2 X.obj Wover 2 jOver hWdim
  have hgW : genericPoint W_sub ∈
      TauCeti.AlgebraicGeometry.Chow.pointsOfDimension W_sub (2 : ℤ) := by
    refine TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨2, ?_, rfl⟩
    have hco : Order.coheight (genericPoint W_sub) = 0 :=
      Order.coheight_eq_zero.mpr fun z _ => genericPoint_specializes z
    have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim
      ℂ (genericPoint W_sub)
    simp only [hco, WithBot.coe_zero, zero_add, hWdim] at hsum
    exact WithBot.coe_injective hsum
  let αW : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Wover.left (2 : ℤ) :=
    ⟨Function.locallyFinsuppWithin.single (genericPoint W_sub) 1,
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hgW⟩
  have hpush_eq : TauCeti.AlgebraicGeometry.Chow.cyclesPushforward jOver.left αW =
      HodgeAtoms.Chow.closedSubschemeCycle j 2 := by
    have hcycW : HodgeAtoms.Chow.closedSubschemeCycle j (2 : ℤ) =
        ⟨Function.locallyFinsuppWithin.single (j (genericPoint W_sub)) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension (by
            rw [TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension]
            refine ⟨2, ?_, rfl⟩
            rw [Scheme.Hom.height_apply_eq_height j (genericPoint W_sub)]
            have hco : Order.coheight (genericPoint W_sub) = 0 :=
              Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y
            have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim
              ℂ (genericPoint W_sub)
            simp only [hco, WithBot.coe_zero, zero_add, hWdim] at hsum
            exact WithBot.coe_injective hsum)⟩ :=
      HodgeAtoms.Chow.closedSubschemeCycle_eq_single_genericPoint j 2 hWdim
    rw [hcycW]
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro z
    change (TauCeti.AlgebraicGeometry.Chow.cyclesPushforward j αW).1 z = _
    by_cases hz : z ∈ Set.range j
    · obtain ⟨w, rfl⟩ := hz
      rw [TauCeti.AlgebraicGeometry.Chow.cyclesPushforward_apply]
      simp only [αW, Function.locallyFinsuppWithin.single_apply,
        j.isClosedEmbedding.injective.eq_iff]
    · rw [TauCeti.AlgebraicGeometry.Chow.cyclesPushforward_apply_of_notMem_range _ hz]
      have hne : z ≠ j (genericPoint W_sub) := fun h => hz ⟨genericPoint W_sub, h.symm⟩
      simp [Function.locallyFinsuppWithin.single_apply, hne]
  have hres_eq := hres αW rfl Y.obj rOver hr_bir_over
  rw [hpush_eq] at hres_eq
  have hcl : HodgeAtoms.projectiveCycleClass X.obj (2 : ℤ)
      ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle j 2)) =
      Classical.choose HodgeAtoms.rationalEquivalenceAndProperPushforward X.obj 2
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle j 2)) :=
    congrFun (congrArg DFunLike.coe (HodgeAtoms.projectiveCycleClass_ofNat X.obj 2)) _
  have hcand := HodgeAtoms.resolvedCycleCandidate_single X.obj 2 Wover jOver
    inferInstance inferInstance hWdim Y.obj rOver ‹AlgebraicGeometry.IsProjective r› hr_bir_over
  have hf_eq : rOver ≫ jOver = f.hom :=
    CategoryTheory.CommaMorphism.ext hf.symm (Subsingleton.elim _ _)
  rw [hcl, hres_eq, hcand, HodgeAtoms.rationalFundamentalClass_eq_analytic_orientation 2 Y.obj,
    hf_eq]

/-- Pairing a degree-4 Betti class `α` against the Weil cycle class of `[W_sub]` equals evaluating
`f^* α` on the rational fundamental class `[Y]_ℚ` of a smooth projective birational resolution
`f = r ≫ j : Y ⟶ X`. -/
theorem bettiWeil_pairing_cycleClass_eq_resolution
    (X Y : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral Y.obj.left]
    [SmoothOfRelativeDimension 2 Y.obj.hom]
    [AlgebraicGeometry.IsProjective Y.obj.hom]
    (hX : IsNonemptyEquidimensional X 4) (hY : IsNonemptyEquidimensional Y 2)
    (W_sub : Scheme.{0}) [AlgebraicGeometry.IsIntegral W_sub]
    (j : W_sub ⟶ X.obj.left) [IsClosedImmersion j]
    (r : Y.obj.left ⟶ W_sub) [IsProper r]
    (hr_bir : Stacks.AlgebraicGeometry.IsBirational r)
    (f : Y ⟶ X) (hf : f.hom.left = r ≫ j)
    (α : bettiNatPiece X 4) :
    haveI : ConnectedSpace Y.obj.left := IrreducibleSpace.connectedSpace Y.obj.left
    bettiWeil.toWeilData.pairingTw X 4 hX 4 4 (by norm_num) 2 2 (by norm_num)
        (bettiToTw X 4 4 rfl 2 α) (bettiWeil.toWeilData.cycleClass X 2 (closedSubschemeClass X.obj.hom j 2)) =
      ((bettiSpace Y).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 4
        ((TopCat.singularCohomologyMap (bettiMap f) 4).hom α)).hom
        (HodgeAtoms.rationalFundamentalClass 2 Y.obj) := by
  have : ConnectedSpace Y.obj.left := IrreducibleSpace.connectedSpace Y.obj.left
  let T := bettiWeil.toWeilCohomologyTheory betti_globalSectionsAxiom
  let W := bettiWeil.toWeilData
  have hfundY : W.cycleClass Y 0 (fundamentalClass Y) =
      bettiToTw Y 0 0 rfl 0 ((bettiSpace Y).singularCohomologyZeroOne (k := ℚ)) := by
    apply (tateTwistCoordinates (V := bettiGrade Y 0) bettiCoord 0).injective
    apply Subtype.ext
    have hsub := congrArg (tateTwistCoordinates (V := bettiCohomology Y) bettiCoord 0)
      (bettiWeil.isCohomologicalChernCharacter.tateTwistMap_toWeilData_cycleClass
        betti_coproductAxiom betti_projectiveBundleAxiom betti_kunnethAxiom bettiWeil.trace
        Y 0 (fundamentalClass Y))
    rw [bettiWeil.isCohomologicalChernCharacter.codimensionCycleClass_fundamentalClass Y,
      FirstChernClassData.unitTw, tateTwistCoordinates_zero, LinearEquiv.apply_symm_apply] at hsub
    refine (tateTwistCoordinates_map bettiCoord 0 (bettiGrade Y 0).subtype _).symm.trans
      (hsub.trans ?_)
    rw [tateTwistCoordinates_bettiToTw]
    exact TopCat.one_singularCohomology (bettiSpace Y)
  have hpf : W.cycleClass X 2
      (equidimensionalPushforward f 2 4 0 2 (by norm_num) (fundamentalClass Y)) =
      W.pushforward T.poincareDuality.perfectPairing f hY hX 0 0 4 2 (by norm_num) (by norm_num)
        (W.cycleClass Y 0 (fundamentalClass Y)) :=
    T.cycleClassAxiom.pushforward f 2 4 hY hX 0 2 (by norm_num) (fundamentalClass Y)
  rw [closedSubschemeClass_eq_equidimensionalPushforward_resolution X Y hX hY W_sub j r
      hr_bir f hf, hpf]
  have hpt := (W.pushforward_trace T.poincareDuality.perfectPairing
    f hY hX 0 0 4 2 (by norm_num) (by norm_num) (bettiToTw X 4 4 rfl 2 α)
    (W.cycleClass Y 0 (fundamentalClass Y))).symm
  refine hpt.trans ?_
  rw [hfundY]
  change W.trace Y 2 hY (W.cupTw Y 4 0 4 (by norm_num) 2 0 2 (by norm_num)
      (W.pullTw f 4 2 (bettiToTw X 4 4 rfl 2 α))
      (bettiToTw Y 0 0 rfl 0 ((bettiSpace Y).singularCohomologyZeroOne (k := ℚ)))) = _
  rw [bettiToTw_pull f 4 4 rfl 2 α]
  have hcupY : W.cupTw Y 4 0 4 (by norm_num) 2 0 2 (by norm_num)
      (bettiToTw Y 4 4 rfl 2 ((TopCat.singularCohomologyMap (bettiMap f) 4).hom α))
      (bettiToTw Y 0 0 rfl 0 ((bettiSpace Y).singularCohomologyZeroOne (k := ℚ))) =
      bettiToTw Y (2 * 2) (2 * ((2 : ℕ) : ℤ)) (by push_cast) ((2 : ℕ) : ℤ)
        ((bettiSpace Y).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom 4 0 4 rfl
          ((TopCat.singularCohomologyMap (bettiMap f) 4).hom α)
          ((bettiSpace Y).singularCohomologyZeroOne (k := ℚ))) :=
    bettiToTw_cup Y 4 0 4 0 4 rfl rfl rfl (by norm_num) 2 0 _ _
  rw [hcupY,
    (bettiSpace Y).singularCup_singularCohomologyZeroOne_right (p := 4) rfl]
  exact bettiWeil_trace_eq_kronecker_fundamentalClass Y 2 hY _

/-- Pairing a degree-4 Betti class `α` against `bettiToTw` of `projectiveCohomologicalClass` of
`[W_sub]` equals evaluating `f^* α` on the rational fundamental class `[Y]_ℚ` of a smooth
projective birational resolution `f = r ≫ j : Y ⟶ X`. -/
theorem bettiWeil_pairing_projectiveCohomologicalClass_eq_resolution
    (X Y : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral X.obj.left]
    [SmoothOfRelativeDimension 4 X.obj.hom]
    [AlgebraicGeometry.IsProjective X.obj.hom]
    [AlgebraicGeometry.IsIntegral Y.obj.left]
    [SmoothOfRelativeDimension 2 Y.obj.hom]
    [AlgebraicGeometry.IsProjective Y.obj.hom]
    (hX : IsNonemptyEquidimensional X 4)
    (W_sub : Scheme.{0}) [AlgebraicGeometry.IsIntegral W_sub]
    (j : W_sub ⟶ X.obj.left) [IsClosedImmersion j]
    (f : Y ⟶ X)
    (hproj_cyc :
      letI : X.obj.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.obj.hom⟩
      haveI : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
      haveI : LocallyOfFiniteType (X.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType X.obj.hom)
      haveI : ConnectedSpace Y.obj.left := IrreducibleSpace.connectedSpace Y.obj.left
      HodgeAtoms.projectiveCycleClass X.obj (2 : ℤ)
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle j 2)) =
        AlgebraicTopology.Singular.homologyMap ℚ 4 (bettiMap f)
          (HodgeAtoms.rationalFundamentalClass 2 Y.obj))
    (α : bettiNatPiece X 4) :
    letI : X.obj.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.obj.hom⟩
    haveI : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    haveI : LocallyOfFiniteType (X.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.obj.hom)
    haveI : ConnectedSpace Y.obj.left := IrreducibleSpace.connectedSpace Y.obj.left
    bettiWeil.toWeilData.pairingTw X 4 hX 4 4 (by norm_num) 2 2 (by norm_num)
        (bettiToTw X 4 4 rfl 2 α)
        (bettiToTw X 4 4 rfl 2 (HodgeAtoms.projectiveCohomologicalClass X.obj 4 2
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle j 2)))) =
      ((bettiSpace Y).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 4
        ((TopCat.singularCohomologyMap (bettiMap f) 4).hom α)).hom
        (HodgeAtoms.rationalFundamentalClass 2 Y.obj) := by
  let : X.obj.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.obj.hom⟩
  have : Smooth X.obj.hom := X.property.1
  have : ConnectedSpace X.obj.left := IrreducibleSpace.connectedSpace X.obj.left
  have : ConnectedSpace Y.obj.left := IrreducibleSpace.connectedSpace Y.obj.left
  have : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : LocallyOfFiniteType (X.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.obj.hom)
  let W := bettiWeil.toWeilData
  let z_proj : bettiNatPiece X 4 :=
    HodgeAtoms.projectiveCohomologicalClass X.obj 4 2
      ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle j 2))
  have hcupX : W.cupTw X 4 4 8 (by norm_num) 2 2 4 (by norm_num)
      (bettiToTw X 4 4 rfl 2 α) (bettiToTw X 4 4 rfl 2 z_proj) =
      bettiToTw X (2 * 4) (2 * ((4 : ℕ) : ℤ)) (by push_cast) ((4 : ℕ) : ℤ)
        ((bettiSpace X).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom 4 4 8 rfl α z_proj) :=
    bettiToTw_cup X 4 4 4 4 8 rfl rfl rfl (by norm_num) 2 2 α z_proj
  change W.trace X 4 hX (W.cupTw X 4 4 8 (by norm_num) 2 2 4 (by norm_num)
      (bettiToTw X 4 4 rfl 2 α) (bettiToTw X 4 4 rfl 2 z_proj)) = _
  rw [hcupX, bettiWeil_trace_eq_kronecker_fundamentalClass X 4 hX]
  have hcomm : (bettiSpace X).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom 4 4 8 rfl α z_proj =
      (bettiSpace X).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom 4 4 8 rfl z_proj α := by
    have hc := (bettiSpace X).singularCup_gradedComm_tensorUnit ℚ
      (μ := (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) (by simp [unitors_inv_equal])
      (p := 4) (q := 4) (n := 8) rfl z_proj α
    simpa using hc
  rw [hcomm]
  have hfour : ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ)
      (M := ModuleCat.of ℚ ℚ) ℚ 8
      ((bettiSpace X).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom 4 4 8 rfl z_proj α)).hom
      (HodgeAtoms.rationalFundamentalClass 4 X.obj) =
      HodgeAtoms.fourfoldIntersection X.obj z_proj α := by
    rw [HodgeAtoms.fourfoldIntersection_apply, HodgeAtoms.rationalIntegration_degreeComponent]
    have hCancel : ∀ x : (bettiSpace X).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 8,
        (HodgeAtoms.cochainModelComparison ℚ (bettiSpace X) 8).hom
          ((HodgeAtoms.cochainModelComparison ℚ (bettiSpace X) 8).inv x) = x :=
      fun x => ConcreteCategory.congr_hom
        (HodgeAtoms.cochainModelComparison ℚ (bettiSpace X) 8).inv_hom_id x
    have hcomp := HodgeAtoms.rationalHodgeTauCetiKroneckerComparison (bettiSpace X) 8
      ((HodgeAtoms.cochainModelComparison ℚ (bettiSpace X) 8).inv
        ((bettiSpace X).singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          4 4 8 rfl z_proj α))
      (HodgeAtoms.rationalFundamentalClass 4 X.obj)
    rw [hCancel] at hcomp
    exact hcomp.symm
  rw [hfour, HodgeAtoms.fourfoldIntersection_projectiveCohomologicalClass X.obj _ α,
    hproj_cyc, ← HodgeAtoms.mixedKroneckerPairing_naturality ℚ (bettiMap f) 4 α _,
    HodgeAtoms.mixedKroneckerPairing_rat_apply]

/-- For an integral smooth projective complex fourfold `X` and an integral closed surface
`j : W_sub ↪ X`, the Betti Weil cycle class `γ([W_sub]) ∈ H^4(X)(2)` agrees under `bettiToTw`
with `HodgeAtoms.projectiveCohomologicalClass` of `[W_sub]`. -/
theorem bettiWeil_cycleClass_eq_projectiveCohomologicalClass
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral X.obj.left]
    [SmoothOfRelativeDimension 4 X.obj.hom]
    [AlgebraicGeometry.IsProjective X.obj.hom]
    (hX : IsNonemptyEquidimensional X 4)
    (W_sub : Scheme.{0}) [AlgebraicGeometry.IsIntegral W_sub]
    (j : W_sub ⟶ X.obj.left) [IsClosedImmersion j]
    (hWdim : topologicalKrullDim W_sub = 2) :
    letI : X.obj.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.obj.hom⟩
    haveI : IsLocallyNoetherian X.obj.left :=
      LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    haveI : LocallyOfFiniteType (X.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.obj.hom)
    bettiWeil.toWeilData.cycleClass X 2 (closedSubschemeClass X.obj.hom j 2) =
      bettiToTw X 4 4 rfl 2 (HodgeAtoms.projectiveCohomologicalClass X.obj 4 2
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle j 2))) := by
  classical
  let : X.obj.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.obj.hom⟩
  have : Smooth X.obj.hom := X.property.1
  have : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : LocallyOfFiniteType (X.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.obj.hom)
  have hWProj : AlgebraicGeometry.IsProjective (j ≫ X.obj.hom) :=
    closedSubscheme_isProjective ℂ X.obj.hom j
  obtain ⟨Ytilde, r, ⟨hYInt, hYProj⟩, hYSmooth, _, _, hRProj, ⟨pIso, hpIso⟩, _⟩ :=
    projective_resolution_of_integral_variety W_sub (j ≫ X.obj.hom)
      ⟨inferInstance, hWProj⟩ 2 hWdim
  have : AlgebraicGeometry.IsIntegral Ytilde := hYInt
  have : AlgebraicGeometry.IsProjective (r ≫ j ≫ X.obj.hom) := hYProj
  have : SmoothOfRelativeDimension 2 (r ≫ j ≫ X.obj.hom) := hYSmooth
  have hYSmooth' : Smooth (r ≫ j ≫ X.obj.hom) := SmoothOfRelativeDimension.smooth 2 _
  have : AlgebraicGeometry.IsProjective r := hRProj
  have : IsProper r := hRProj.isProper
  let Y : (SmoothProjectiveScheme ℂ).FullSubcategory :=
    ⟨Over.mk (r ≫ j ≫ X.obj.hom),
      ⟨hYSmooth', HodgeAtoms.stacksIsProjective_of_isProjective (r ≫ j ≫ X.obj.hom)⟩⟩
  let f : Y ⟶ X := ObjectProperty.homMk (Over.homMk (r ≫ j) (by simp [Y, Category.assoc]))
  have : AlgebraicGeometry.IsIntegral Y.obj.left := hYInt
  have : SmoothOfRelativeDimension 2 Y.obj.hom := hYSmooth
  have : AlgebraicGeometry.IsProjective Y.obj.hom := hYProj
  have hY : IsNonemptyEquidimensional Y 2 :=
    ⟨inferInstance,
      Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension 2 Y.obj.hom⟩
  have hr_bir : Stacks.AlgebraicGeometry.IsBirational r :=
    isBirational_of_partialIso r pIso hpIso
  have hproj_cyc := projectiveCycleClass_closedSubschemeCycle_eq_resolution X Y W_sub j hWdim r
    pIso hpIso f rfl
  let T := bettiWeil.toWeilCohomologyTheory betti_globalSectionsAxiom
  have hperf : (bettiWeil.toWeilData.pairingTw X 4 hX 4 4 (by norm_num) 2 2 (by norm_num)).flip.IsPerfPair :=
    (T.poincareDuality.perfectPairing.pairingTw
      X 4 hX 4 4 (by norm_num) 2 2 (by norm_num)).flip
  apply hperf.bijective_left.1
  apply LinearMap.ext
  intro b
  obtain ⟨α, hα⟩ : ∃ α : bettiNatPiece X 4, b = bettiToTw X 4 4 rfl 2 α := by
    let u := tateTwistCoordinates (V := bettiGrade X 4) bettiCoord 2 b
    refine ⟨(u : bettiCohomology X) 4, ?_⟩
    apply (tateTwistCoordinates (V := bettiGrade X 4) bettiCoord 2).injective
    apply Subtype.ext
    rw [tateTwistCoordinates_bettiToTw]
    exact bettiGrade_eq_of X 4 (u : bettiCohomology X) u.property
  subst hα
  exact (bettiWeil_pairing_cycleClass_eq_resolution X Y hX hY W_sub j r hr_bir f rfl α).trans
    (bettiWeil_pairing_projectiveCohomologicalClass_eq_resolution X Y hX W_sub j f hproj_cyc α).symm

/-- For an integral smooth projective complex fourfold `X` and an integral closed surface
`j : W_sub ↪ X`, the Betti self-intersection `fourfoldIntersection X z z` of the cohomological
cycle class `z` of `W_sub` equals the rational cast of the Stacks Chow self-intersection degree
`codimensionDegree X 4 ([W_sub] · [W_sub])`. -/
theorem fourfoldIntersection_self_eq_codimensionDegree
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral X.obj.left]
    [SmoothOfRelativeDimension 4 X.obj.hom]
    [AlgebraicGeometry.IsProjective X.obj.hom]
    (hX : IsNonemptyEquidimensional X 4)
    (W_sub : Scheme.{0}) [AlgebraicGeometry.IsIntegral W_sub]
    (j : W_sub ⟶ X.obj.left) [IsClosedImmersion j]
    (hWdim : topologicalKrullDim W_sub = 2) :
    letI : X.obj.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.obj.hom⟩
    haveI : IsLocallyNoetherian X.obj.left :=
      LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    haveI : LocallyOfFiniteType (X.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.obj.hom)
    haveI : Smooth X.obj.hom := X.property.1
    let z := HodgeAtoms.projectiveCohomologicalClass X.obj 4 2
      ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle j 2))
    HodgeAtoms.fourfoldIntersection X.obj z z =
      (codimensionDegree X 4
        (codimensionChowGroupCongr X.obj.hom (by norm_num : (2 : ℤ) + 2 = 4)
          (codimensionIntersectionProduct ℂ X.obj.hom 2 2
            (closedSubschemeClass X.obj.hom j 2)
            (closedSubschemeClass X.obj.hom j 2))) : ℚ) := by
  let : X.obj.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.obj.hom⟩
  have : Smooth X.obj.hom := X.property.1
  have : ConnectedSpace X.obj.left := IrreducibleSpace.connectedSpace X.obj.left
  have : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : LocallyOfFiniteType (X.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.obj.hom)
  dsimp only
  let z := HodgeAtoms.projectiveCohomologicalClass X.obj 4 2
    ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
      (HodgeAtoms.Chow.closedSubschemeCycle j 2))
  let T := bettiWeil.toWeilCohomologyTheory betti_globalSectionsAxiom
  let W := bettiWeil.toWeilData
  have hfour : HodgeAtoms.fourfoldIntersection X.obj z z =
      ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 8
        ((bettiSpace X).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom 4 4 8 rfl z z)).hom
        (HodgeAtoms.rationalFundamentalClass 4 X.obj) := by
    rw [HodgeAtoms.fourfoldIntersection_apply, HodgeAtoms.rationalIntegration_degreeComponent]
    have hCancel : ∀ x : (bettiSpace X).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 8,
        (HodgeAtoms.cochainModelComparison ℚ (bettiSpace X) 8).hom
          ((HodgeAtoms.cochainModelComparison ℚ (bettiSpace X) 8).inv x) = x :=
      fun x => ConcreteCategory.congr_hom
        (HodgeAtoms.cochainModelComparison ℚ (bettiSpace X) 8).inv_hom_id x
    have hcomp := HodgeAtoms.rationalHodgeTauCetiKroneckerComparison (bettiSpace X) 8
      ((HodgeAtoms.cochainModelComparison ℚ (bettiSpace X) 8).inv
        ((bettiSpace X).singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          4 4 8 rfl z z))
      (HodgeAtoms.rationalFundamentalClass 4 X.obj)
    rw [hCancel] at hcomp
    exact hcomp
  have hcup_eq : bettiToTw X (2 * 4) (2 * ((4 : ℕ) : ℤ)) (by push_cast) ((4 : ℕ) : ℤ)
      ((bettiSpace X).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom 4 4 8 rfl z z) =
      W.cupTw X 4 4 8 (by norm_num) 2 2 4 (by norm_num)
        (bettiToTw X 4 4 rfl 2 z) (bettiToTw X 4 4 rfl 2 z) :=
    (bettiToTw_cup X 4 4 4 4 8 rfl rfl rfl (by norm_num) 2 2 z z).symm
  rw [hfour, ← bettiWeil_trace_eq_kronecker_fundamentalClass X 4 hX, hcup_eq,
    ← bettiWeil_cycleClass_eq_projectiveCohomologicalClass X hX W_sub j hWdim]
  have hmul : W.cupTw X 4 4 8 (by norm_num) 2 2 4 (by norm_num)
      (W.cycleClass X 2 (closedSubschemeClass X.obj.hom j 2))
      (W.cycleClass X 2 (closedSubschemeClass X.obj.hom j 2)) =
      W.cycleClass X 4 (codimensionChowGroupCongr X.obj.hom (by norm_num : (2 : ℤ) + 2 = 4)
        (codimensionIntersectionProduct ℂ X.obj.hom 2 2
          (closedSubschemeClass X.obj.hom j 2)
          (closedSubschemeClass X.obj.hom j 2))) :=
    (T.cycleClassAxiom.mul X 2 2
      (closedSubschemeClass X.obj.hom j 2) (closedSubschemeClass X.obj.hom j 2)).symm
  rw [hmul]
  exact W.trace_cycleClass_eq_codimensionDegree T.poincareDuality
    T.kunneth T.cycleClassAxiom hX
    (codimensionChowGroupCongr X.obj.hom (by norm_num : (2 : ℤ) + 2 = 4)
      (codimensionIntersectionProduct ℂ X.obj.hom 2 2
        (closedSubschemeClass X.obj.hom j 2)
        (closedSubschemeClass X.obj.hom j 2)))

end HodgeAtoms.BettiWeil
