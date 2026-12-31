module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import Mathlib.Topology.GDelta.MetrizableSpace
public import TauCeti.RingTheory.LocalRing.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.curve_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_push_basis_eq_image_cycle
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable

@[expose] public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory HodgeAtoms
open scoped TensorProduct

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup curveEquivalence)
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)

@[blueprint "degree_rational_curve_step_resolution_data"]
theorem degreeRationalCurveStepResolutionData
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    [CompactSpace X.left]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (x : {y : X.left // Order.height y = 1})
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left) :
    let T := TopCat.of (ComplexPoint X)
    let degree := oneCyclePairing X.hom
    let chow := (cycleClass (X := X.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.left ≤ cyclesOfDimension X.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun y hy => mem_pointsOfDimension.mpr ⟨1, hZ y hy, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl : oneCycleGroup X.left →+ Singular.Homology ℚ T 2 :=
      (projectiveCycleClass X 1).toAddMonoidHom.comp (rationalize.comp chow)
    let e := (curveEquivalence X.left).symm (Finsupp.single x 1)
    ∃ (C : Over (Spec (CommRingCat.of ℂ)))
      (hCCurve : C.left.IsCurveOver ℂ) (hCInt : AlgebraicGeometry.IsIntegral C.left)
      (hCLoc : IsLocallyNoetherian C.left) (hCProjective : IsProjective C.hom)
      (hCNoetherian : AlgebraicGeometry.IsNoetherian C.left)
      (hCDim : topologicalKrullDim C.left = (1 : WithBot ℕ∞))
      (i : C ⟶ X) (hClosed : IsClosedImmersion i.left)
      (hGeneric : i.left.base (genericPoint C.left) = x.1)
      (Y : Over (Spec (CommRingCat.of ℂ))) (hYInt : AlgebraicGeometry.IsIntegral Y.left)
      (hYLoc : IsLocallyNoetherian Y.left)
      (hYSmooth : SmoothOfRelativeDimension 1 Y.hom)
      (hYProjective : IsProjective Y.hom) (hYConnected : ConnectedSpace Y.left)
      (hYT2 : T2Space (ComplexPoint Y))
      (hYSecondCountable : SecondCountableTopology (ComplexPoint Y))
      (r : Y ⟶ C) (hRProjective : IsProjective r.left)
      (hBir : Scheme.BirationalOver r.left (𝟙 C.left)),
      letI : C.left.Over (Spec (CommRingCat.of ℂ)) := ⟨C.hom⟩
      letI : Y.left.Over (Spec (CommRingCat.of ℂ)) := ⟨Y.hom⟩
      letI : C.left.IsCurveOver ℂ := hCCurve
      letI : AlgebraicGeometry.IsIntegral C.left := hCInt
      letI : IsLocallyNoetherian C.left := hCLoc
      letI : IsProjective C.hom := hCProjective
      letI : AlgebraicGeometry.IsNoetherian C.left := hCNoetherian
      letI : AlgebraicGeometry.IsIntegral Y.left := hYInt
      letI : IsLocallyNoetherian Y.left := hYLoc
      letI : SmoothOfRelativeDimension 1 Y.hom := hYSmooth
      letI : IsProjective Y.hom := hYProjective
      letI : ConnectedSpace Y.left := hYConnected
      letI : T2Space (ComplexPoint Y) := hYT2
      letI : SecondCountableTopology (ComplexPoint Y) := hYSecondCountable
      letI : IsProjective r.left := hRProjective
      letI : Scheme.BirationalOver r.left (𝟙 C.left) := hBir
      cl e = Singular.homologyMap ℚ 2
        (TopCat.ofHom (Point.continuousMap (r ≫ i)))
        (HodgeAtoms.rationalFundamentalClass 1 Y) ∧
      (degree L e : ℚ) =
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (r.left ≫ i.left)).obj L).eulerDegree ℂ := by
  classical
  -- The reduced closure of `x`, as an integral projective curve.
  obtain ⟨Cs, hCsOver, hCsCurve, is, hisClosed, hisOver, hgen⟩ :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.exists_integral_curve_representative
      X.hom x.1 x.2
  letI : Cs.Over (Spec (CommRingCat.of ℂ)) := hCsOver
  haveI : Cs.IsCurveOver ℂ := hCsCurve
  haveI : IsClosedImmersion is := hisClosed
  let C : Over (Spec (CommRingCat.of ℂ)) := Over.mk (Cs ↘ Spec (CommRingCat.of ℂ))
  have hCInt : AlgebraicGeometry.IsIntegral C.left := inferInstanceAs (AlgebraicGeometry.IsIntegral Cs)
  haveI : AlgebraicGeometry.IsIntegral C.left := hCInt
  have hCProjective : IsProjective C.hom := by
    have hhom : C.hom = is ≫ X.hom := hisOver.symm
    rw [hhom]
    exact HodgeAtoms.closedSubscheme_isProjective ℂ X.hom is
  haveI : IsProjective C.hom := hCProjective
  have hCNoetherian : AlgebraicGeometry.IsNoetherian C.left := AlgebraicGeometry.isNoetherian_of_isProjective C
  haveI : AlgebraicGeometry.IsNoetherian C.left := hCNoetherian
  have hCLoc : IsLocallyNoetherian C.left := inferInstance
  have hCDim : topologicalKrullDim C.left = (1 : WithBot ℕ∞) :=
    hCsCurve.topologicalKrullDim_eq_one
  have hCDimNat : topologicalKrullDim C.left = ((1 : ℕ) : WithBot ℕ∞) := by
    simpa using hCDim
  haveI : LocallyOfFiniteType (C.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType C.hom)
  let i : C ⟶ X := Over.homMk is hisOver
  -- A strong Hironaka resolution of `C`.
  let Valg : AlgebraicGeometry.AlgScheme ℂ :=
    AlgebraicGeometry.AlgScheme.ofHom C.hom inferInstance inferInstance
  haveI : AlgebraicGeometry.IsIntegral Valg.left := hCInt
  haveI : IsProjective Valg.hom := hCProjective
  obtain ⟨S, hS⟩ := AlgebraicGeometry.exists_strong_resolution (k := ℂ) Valg
  obtain ⟨hYIntS, hYConnS, hYProjS, hYDimS, hBirS, hRProjS, hYSmoothS, _hpS, _⟩ :=
    HodgeAtoms.hironakaResolutionResidualBridge 1 Valg hCDimNat S hS
  let Y : Over (Spec (CommRingCat.of ℂ)) := Over.mk (S.composite ≫ C.hom)
  let r : Y ⟶ C := Over.homMk S.composite rfl
  have hYInt : AlgebraicGeometry.IsIntegral Y.left := hYIntS
  haveI : AlgebraicGeometry.IsIntegral Y.left := hYInt
  have hYProjective : IsProjective Y.hom := hYProjS
  haveI : IsProjective Y.hom := hYProjective
  have hYSmooth : SmoothOfRelativeDimension 1 Y.hom := hYSmoothS
  haveI : SmoothOfRelativeDimension 1 Y.hom := hYSmooth
  have hYNoetherian : AlgebraicGeometry.IsNoetherian Y.left := AlgebraicGeometry.isNoetherian_of_isProjective Y
  haveI : AlgebraicGeometry.IsNoetherian Y.left := hYNoetherian
  have hYLoc : IsLocallyNoetherian Y.left := inferInstance
  have hYDim : topologicalKrullDim Y.left = ((1 : ℕ) : WithBot ℕ∞) := hYDimS
  have hYConnected : ConnectedSpace Y.left := hYConnS
  have hYT2 : T2Space (ComplexPoint Y) := inferInstance
  haveI : Smooth Y.hom := SmoothOfRelativeDimension.smooth 1 Y.hom
  have hYSecondCountable : SecondCountableTopology (ComplexPoint Y) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology Y
  have hRProjective : IsProjective r.left := hRProjS
  haveI : IsProjective r.left := hRProjective
  have hBir : Scheme.BirationalOver r.left (𝟙 C.left) := hBirS
  letI : C.left.Over (Spec (CommRingCat.of ℂ)) := ⟨C.hom⟩
  letI : Y.left.Over (Spec (CommRingCat.of ℂ)) := ⟨Y.hom⟩
  haveI : AlgebraicGeometry.IsNoetherian Cs := hCNoetherian
  haveI : IsLocallyNoetherian C.left := hCLoc
  haveI : IsLocallyNoetherian Y.left := hYLoc
  haveI : DecidableEq C.left := fun a b => Classical.propDecidable (a = b)
  have hGenC : Order.height (genericPoint C.left) = 1 := by
    have h := TauCeti.height_eq_topologicalKrullDim_closure_singleton (genericPoint C.left)
    rw [(genericPoint_spec C.left).def,
      (Homeomorph.Set.univ C.left).isHomeomorph.topologicalKrullDim_eq, hCDim] at h
    exact_mod_cast h
  have hGenY : Order.height (genericPoint Y.left) = 1 := by
    have h := TauCeti.height_eq_topologicalKrullDim_closure_singleton (genericPoint Y.left)
    have hdim1 : topologicalKrullDim Y.left = (1 : WithBot ℕ∞) := by simpa using hYDim
    rw [(genericPoint_spec Y.left).def,
      (Homeomorph.Set.univ Y.left).isHomeomorph.topologicalKrullDim_eq, hdim1] at h
    exact_mod_cast h
  -- The generic one-cycle on `C`.
  have hGenCMem : genericPoint C.left ∈
      TauCeti.AlgebraicGeometry.Chow.pointsOfDimension C.left (1 : ℤ) :=
    TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨1, hGenC, rfl⟩
  let α : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension C.left (1 : ℤ) :=
    ⟨Function.locallyFinsuppWithin.single (genericPoint C.left) (1 : ℤ),
      TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff.mpr fun y hy => by
        rw [Function.mem_support, Function.locallyFinsuppWithin.single_apply] at hy
        split_ifs at hy with h
        · exact h ▸ hGenCMem
        · exact absurd rfl hy⟩
  have hα : (α : AlgebraicCycle C.left ℤ) =
      Function.locallyFinsuppWithin.single (genericPoint C.left) (1 : ℤ) := rfl
  -- Coefficient formula for image cycles from a one-dimensional integral source.
  have hImgCoeff : ∀ {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z] [AlgebraicGeometry.IsNoetherian Z] (f : Z ⟶ X.left),
      Order.height (genericPoint Z) = 1 → f (genericPoint Z) = x.1 →
      f.residueDegree (genericPoint Z) = 1 → ∀ y : X.left,
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle f).1 y =
        if y = x.1 then (1 : ℤ) else 0 := by
    intro Z _ _ f hf1 hfpt hfdeg y
    have hcomp : ∀ t : Z, closure {t} ∈ irreducibleComponents Z → t = genericPoint Z := by
      intro t ht
      rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at ht
      exact IsGenericPoint.eq ht (genericPoint_spec Z)
    rw [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle_apply]
    by_cases hy : y = x.1
    · subst hy
      rw [if_pos rfl]
      have hS : {t : Z | f t = x.1 ∧ closure {t} ∈ irreducibleComponents Z ∧
          Order.height t = 1 ∧ Order.height (f t) = 1} = {genericPoint Z} := by
        ext t
        constructor
        · rintro ⟨-, hc, -, -⟩
          exact Set.mem_singleton_iff.mpr (hcomp t hc)
        · intro ht
          rw [Set.mem_singleton_iff] at ht
          subst ht
          refine ⟨hfpt, ?_, hf1, ?_⟩
          · rw [(genericPoint_spec Z).def, irreducibleComponents_eq_singleton]
            exact Set.mem_singleton _
          · rw [hfpt]
            exact x.2
      rw [hS, finsum_mem_singleton, hfdeg]
      simp
    · rw [if_neg hy]
      have hS : {t : Z | f t = y ∧ closure {t} ∈ irreducibleComponents Z ∧
          Order.height t = 1 ∧ Order.height (f t) = 1} = ∅ := by
        ext t
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hft, hc, -, -⟩
        apply hy
        rw [← hft, hcomp t hc, hfpt]
      rw [hS, finsum_mem_empty]
  haveI : C.left.IsCurveOver ℂ := hCsCurve
  let eX : oneCycleGroup X.left := (curveEquivalence X.left).symm (Finsupp.single x 1)
  have heEq : eX.1 =
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle is).1 := by
    have h := HodgeAtoms.BlowupCoefficientRings.properCyclePairing_pushBasis_eq_imageCycle
      (k := ℂ) (𝟙 X.left) x.1 x.2 C.left is hgen
    simpa only [AlgebraicCycle.map_id, CategoryTheory.Category.comp_id] using h
  have heCoeff : ∀ y : X.left, eX.1 y = if y = x.1 then (1 : ℤ) else 0 := by
    intro y
    rw [heEq]
    exact hImgCoeff is hGenC hgen
      (Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks is _) y
  have hPushCoeff : ∀ y : X.left,
      ((TauCeti.AlgebraicGeometry.Chow.cyclesPushforward is α : AlgebraicCycle X.left ℤ) y) =
        if y = x.1 then (1 : ℤ) else 0 := by
    intro y
    by_cases hy : y = x.1
    · subst hy
      rw [if_pos rfl]
      have h1 := TauCeti.AlgebraicGeometry.Chow.cyclesPushforward_apply (i := is) α (genericPoint C.left)
      have hpt : is (genericPoint C.left) = x.1 := hgen
      rw [hpt] at h1
      rw [h1, hα]
      simp [Function.locallyFinsuppWithin.single_apply]
    · rw [if_neg hy]
      by_cases hrange : y ∈ Set.range is
      · obtain ⟨t, rfl⟩ := hrange
        rw [TauCeti.AlgebraicGeometry.Chow.cyclesPushforward_apply]
        have htne : t ≠ genericPoint C.left := by
          intro ht
          apply hy
          rw [ht]
          exact hgen
        rw [hα]
        simp [Function.locallyFinsuppWithin.single_apply, htne]
      · exact TauCeti.AlgebraicGeometry.Chow.cyclesPushforward_apply_of_notMem_range α hrange
  have hle : oneCycleGroup X.left ≤ TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.left 1 :=
    fun _ hZ => mem_cyclesOfDimension_iff.mpr
      (fun y hy => mem_pointsOfDimension.mpr ⟨1, hZ y hy, rfl⟩)
  let inclE := AddSubgroup.inclusion hle eX
  have hInclEq : inclE = TauCeti.AlgebraicGeometry.Chow.cyclesPushforward is α := by
    apply Subtype.ext
    ext y
    show eX.1 y = ((TauCeti.AlgebraicGeometry.Chow.cyclesPushforward is α :
      AlgebraicCycle X.left ℤ) y)
    rw [heCoeff y, hPushCoeff y]
  -- The birational resolution sends generic point to generic point, with residue degree one.
  let p := hBir.partialIso
  have hpEq : p.iso.hom ≫ p.target.ι = p.source.ι ≫ r.left := by
    have h := Scheme.BirationalOver.partialIso_isOver r.left (𝟙 C.left) hBir
    change p.iso.hom ≫ p.target.ι ≫ (𝟙 C.left) = p.source.ι ≫ r.left at h
    simpa using h
  have hηYmem : genericPoint Y.left ∈ p.source :=
    (genericPoint_spec Y.left).mem_open_set_iff p.source.is_open' |>.2
      (by simpa using p.dense_source.nonempty)
  let ξ : p.source.toScheme := ⟨genericPoint Y.left, hηYmem⟩
  have hξmap : p.source.ι ξ = genericPoint Y.left := rfl
  have hrηdeg : r.left.residueDegree (genericPoint Y.left) = 1 := by
    have hdegEq := congrArg (fun f : p.source.toScheme ⟶ C.left => f.residueDegree ξ) hpEq
    simpa [Scheme.Hom.residueDegree_comp,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks, hξmap] using hdegEq.symm
  have hdom : IsDominant r.left := by
    haveI : IsDominant (p.source.ι ≫ r.left) := by
      rw [← hpEq]
      refine ⟨?_⟩
      show Dense (Set.range ⇑(p.iso.hom ≫ p.target.ι))
      have hr : Set.range ⇑(p.iso.hom ≫ p.target.ι) = (p.target : Set C.left) := by
        rw [← Scheme.Opens.range_ι p.target]
        ext z
        constructor
        · rintro ⟨u, rfl⟩
          exact ⟨p.iso.hom u, by simp⟩
        · rintro ⟨t, rfl⟩
          exact ⟨p.iso.inv t, by simp⟩
      rw [hr]
      exact p.dense_target
    exact IsDominant.of_comp p.source.ι r.left
  have hrη : r.left (genericPoint Y.left) = genericPoint C.left :=
    AlgebraicGeometry.isDominant_iff_genericPoint_eq.mp hdom
  have hgpt : (r.left ≫ i.left) (genericPoint Y.left) = x.1 := by
    rw [Scheme.Hom.comp_apply, hrη]
    exact hgen
  haveI : SurjectiveOnStalks i.left := inferInstanceAs (SurjectiveOnStalks is)
  have hgdeg : (r.left ≫ i.left).residueDegree (genericPoint Y.left) = 1 := by
    rw [Scheme.Hom.residueDegree_comp, hrη, hrηdeg,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks, mul_one]
  have hImgEq : (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle (r.left ≫ i.left)) = eX := by
    apply Subtype.ext
    ext y
    rw [hImgCoeff (r.left ≫ i.left) hGenY hgpt hgdeg y, heCoeff y]
  -- Euler degree on `Y`.
  haveI : IsProper (X.left ↘ Spec (CommRingCat.of ℂ)) := inferInstanceAs (IsProper X.hom)
  haveI : Y.left.IsCurveOver ℂ := by
    rw [Scheme.isCurveOver_iff]
    refine ⟨hYInt, ?_, by simpa using hYDim⟩
    exact inferInstanceAs (IsProper Y.hom)
  have hdegInt : oneCyclePairing X.hom L
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle (r.left ≫ i.left)) =
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (r.left ≫ i.left)).obj L).eulerDegree ℂ := by
    apply HodgeAtoms.curveImageCyclePairing
    show (r.left ≫ i.left) ≫ X.hom = Y.hom
    rw [CategoryTheory.Category.assoc, Over.w i, Over.w r]
  have hdegEq : oneCyclePairing X.hom L eX =
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (r.left ≫ i.left)).obj L).eulerDegree ℂ := by
    rw [← hImgEq]
    exact hdegInt
  -- Homology class formula from the chosen cycle class.
  haveI : IsClosedImmersion i.left := hisClosed
  haveI : ConnectedSpace Y.left := hYConnected
  haveI : T2Space (ComplexPoint Y) := hYT2
  haveI : SecondCountableTopology (ComplexPoint Y) := hYSecondCountable
  haveI : LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.hom)
  have hspec := ((Classical.choose_spec
    HodgeAtoms.rationalEquivalenceAndProperPushforward) X X 1 (𝟙 X) 1 0).2
    X C 1 i hCDimNat α hα Y r hBir
  have hHom : projectiveCycleClass X (1 : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] cycleClass (TauCeti.AlgebraicGeometry.Chow.cyclesPushforward is α)) =
      Singular.homologyMap ℚ 2 (TopCat.ofHom (Point.continuousMap (r ≫ i)))
        (HodgeAtoms.rationalFundamentalClass 1 Y) := by
    exact ((congrArg (fun F => F ((1 : ℚ) ⊗ₜ[ℤ]
        cycleClass (TauCeti.AlgebraicGeometry.Chow.cyclesPushforward is α)))
      (HodgeAtoms.projectiveCycleClass_ofNat X 1)).trans hspec).trans
      (HodgeAtoms.resolvedCycleCandidate_single X 1 C i hCInt hisClosed
        hCDimNat Y r hRProjective hBir)
  have hclEq : projectiveCycleClass X (1 : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] cycleClass inclE) =
      Singular.homologyMap ℚ 2 (TopCat.ofHom (Point.continuousMap (r ≫ i)))
        (HodgeAtoms.rationalFundamentalClass 1 Y) := by
    rw [hInclEq]
    exact hHom
  refine ⟨C, hCsCurve, hCInt, hCLoc, hCProjective, hCNoetherian, hCDim, i, hisClosed, hgen,
    Y, hYInt, hYLoc, hYSmooth, hYProjective, hYConnected, hYT2, hYSecondCountable,
    r, hRProjective, hBir, ?_, ?_⟩
  · exact hclEq
  · exact_mod_cast hdegEq

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
