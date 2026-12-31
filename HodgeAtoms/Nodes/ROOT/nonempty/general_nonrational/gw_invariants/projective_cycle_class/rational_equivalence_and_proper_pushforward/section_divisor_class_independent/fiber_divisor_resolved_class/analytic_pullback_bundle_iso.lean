module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.holomorphy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.pullback_frame_coordinate_unit
public import TauCeti.Geometry.Manifold.VectorBundle.CoordinateHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso_holomorphic_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso_holomorphic_global
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RegularLocalRing.Defs
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api

/-!
# Analytic pullback bundle isomorphism
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The topological comparison, retaining the frame formulas in both directions. -/
theorem analyticPullbackBundleFrames
    (A B : Over (Spec ↧ℂ)) (g : A ⟶ B)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf B.left) :
    let gM : TauCeti.AlgebraicGeometry.InvertibleSheaf A.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M
    let LB := generalAnalyticLineBundle B M
    let LA := generalAnalyticLineBundle A gM
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
    let t' := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible gM.obj
    let N := (Scheme.Modules.pullback g.left).obj M.obj
    let u := (Scheme.Modules.pullbackPushforwardAdjunction g.left).unit.app M.obj
    let cc : ∀ (i : t.I) (j : t'.I), Γ(A.left, g.left ⁻¹ᵁ t.X i ⊓ t'.X j) := fun i j =>
      Scheme.Modules.trivializationCoordinate N (t'.iso j) (infLERight (g.left ⁻¹ᵁ t.X i) (t'.X j))
        (N.presheaf.map (infLELeft (g.left ⁻¹ᵁ t.X i) (t'.X j)).op
          (u.app (t.X i) (Scheme.Modules.trivializationGenerator M.obj (t.iso i))))
    let coeff : ∀ (i : t.I) (j : t'.I) (x : ComplexPoint A), ℂ := fun i j x =>
      Point.evaluate (g.left ⁻¹ᵁ t.X i ⊓ t'.X j) (cc i j) x
    ∃ (e_fiber : ∀ x : ComplexPoint A,
          LA.Fiber x ≃L[ℂ]
            ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber) x)
        (Φ : Bundle.TotalSpace ℂ LA.Fiber ≃ₜ
          Bundle.TotalSpace ℂ
            ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber)),
      (∀ p : Bundle.TotalSpace ℂ LA.Fiber,
        Φ p = ⟨p.proj, e_fiber p.proj p.snd⟩) ∧
      (∀ q : Bundle.TotalSpace ℂ
          ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber),
        Φ.symm q = ⟨q.proj, (e_fiber q.proj).symm q.snd⟩) ∧
      (∀ (x : ComplexPoint A) (v : LA.Fiber x),
        e_fiber x v = (coeff (LB.indexAt (Point.map g x)) (LA.indexAt x) x)⁻¹ • v) ∧
      (∀ (i : t.I) (j : t'.I) (x : ComplexPoint A),
        Point.map g x ∈ LB.baseSet i → x ∈ LA.baseSet j → ∀ v : ℂ,
        LA.coordChange (LA.indexAt x) j x ((e_fiber x).symm v) =
          coeff i j x * LB.coordChange (LB.indexAt (Point.map g x)) i (Point.map g x) v) := by
  classical
  -- Unfold the let-bindings
  let gM : TauCeti.AlgebraicGeometry.InvertibleSheaf A.left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M
  let LB := generalAnalyticLineBundle B M
  let LA := generalAnalyticLineBundle A gM
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
  let t' := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible gM.obj
  let N := (Scheme.Modules.pullback g.left).obj M.obj
  let u := (Scheme.Modules.pullbackPushforwardAdjunction g.left).unit.app M.obj
  let cc : ∀ (i : t.I) (j : t'.I), Γ(A.left, g.left ⁻¹ᵁ t.X i ⊓ t'.X j) := fun i j =>
    Scheme.Modules.trivializationCoordinate N (t'.iso j) (infLERight (g.left ⁻¹ᵁ t.X i) (t'.X j))
      (N.presheaf.map (infLELeft (g.left ⁻¹ᵁ t.X i) (t'.X j)).op
        (u.app (t.X i) (Scheme.Modules.trivializationGenerator M.obj (t.iso i))))
  let coeff : ∀ (i : t.I) (j : t'.I) (x : ComplexPoint A), ℂ := fun i j x =>
    Point.evaluate (g.left ⁻¹ᵁ t.X i ⊓ t'.X j) (cc i j) x
  -- The transition scalar of the pullback frame against the canonical frame
  have hne : ∀ (i : t.I) (j : t'.I) (x : ComplexPoint A),
      Point.map g x ∈ LB.baseSet i → x ∈ LA.baseSet j →
      coeff i j x ≠ 0 := by
    intro i j x hi hj
    let Ω : A.left.Opens := g.left ⁻¹ᵁ t.X i ⊓ t'.X j
    have hpt (q : ↥(Spec ↧ℂ)) : x.left q = x.underlying := by
      have hq : q = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
      rw [hq]
      rfl
    simp only [LB, LA, generalAnalyticLineBundle_eq] at hi hj
    have hunit := pullbackFrameCoordinate_isUnit x.left g.left M.obj (t.iso i)
      (fun q => by rw [hpt]; exact hi) (t'.iso j)
    have hxΩ : x ∈ Point.overOpen Ω := ⟨hi, hj⟩
    have hbo : x ∈ Point.overOpen (A.left.basicOpen (cc i j)) := by
      have hpre : x.left ⁻¹ᵁ A.left.basicOpen (cc i j) = x.left ⁻¹ᵁ Ω := by
        rw [Scheme.preimage_basicOpen]
        exact Scheme.basicOpen_of_isUnit _ hunit
      let q0 : ↥(Spec ↧ℂ) := IsLocalRing.closedPoint ℂ
      have hq : q0 ∈ x.left ⁻¹ᵁ Ω := by
        change x.left q0 ∈ Ω
        rw [hpt]
        exact hxΩ
      rw [← hpre] at hq
      have hmem : x.left q0 ∈ A.left.basicOpen (cc i j) := hq
      rw [hpt] at hmem
      exact hmem
    exact ((Point.mem_overOpen_basicOpen_iff_isUnit_evaluate (cc i j) x hxΩ).mp hbo).ne_zero
  have hcompat : ∀ (i i' : t.I) (j j' : t'.I) (x : ComplexPoint A),
      Point.map g x ∈ LB.baseSet i → Point.map g x ∈ LB.baseSet i' →
      x ∈ LA.baseSet j → x ∈ LA.baseSet j' → ∀ v : ℂ,
        LA.coordChange j j' x (coeff i j x * v) =
          coeff i' j' x * LB.coordChange i i' (Point.map g x) v := by
    intro i i' j j' x hi hi' hj hj' v
    let U₀ : B.left.Opens := t.X i ⊓ t.X i'
    let A' : A.left.Opens := g.left ⁻¹ᵁ U₀ ⊓ (t'.X j ⊓ t'.X j')
    let hAU : A' ⟶ g.left ⁻¹ᵁ U₀ := homOfLE inf_le_left
    let hAj : A' ⟶ t'.X j := homOfLE (inf_le_right.trans inf_le_left)
    let hAj' : A' ⟶ t'.X j' := homOfLE (inf_le_right.trans inf_le_right)
    let s₀ : Γ(M.obj, U₀) := M.obj.presheaf.map (infLELeft (t.X i) (t.X i')).op
      (Scheme.Modules.trivializationGenerator M.obj (t.iso i))
    let q : Γ(N, A') := N.presheaf.map hAU.op (u.app U₀ s₀)
    simp only [LB, LA, generalAnalyticLineBundle_eq] at hi hi' hj hj'
    have hxA : x ∈ Point.overOpen A' := ⟨⟨hi, hi'⟩, hj, hj'⟩
    have hfx : Point.map g x ∈ Point.overOpen U₀ := ⟨hi, hi'⟩
    have k1 : Point.evaluate A' (Scheme.Modules.trivializationCoordinate N (t'.iso j) hAj q) x =
        Point.evaluate U₀ (Scheme.Modules.trivializationCoordinate M.obj (t.iso i)
          (infLELeft (t.X i) (t.X i')) s₀) (Point.map g x) * coeff i j x :=
      evaluate_pullbackFrameCoordinate g M.obj (t.iso i) (infLELeft (t.X i) (t.X i')) s₀
        (t'.iso j) hAU hAj x hxA
    have k1' : Point.evaluate A' (Scheme.Modules.trivializationCoordinate N (t'.iso j') hAj' q) x =
        Point.evaluate U₀ (Scheme.Modules.trivializationCoordinate M.obj (t.iso i')
          (infLERight (t.X i) (t.X i')) s₀) (Point.map g x) * coeff i' j' x :=
      evaluate_pullbackFrameCoordinate g M.obj (t.iso i') (infLERight (t.X i) (t.X i')) s₀
        (t'.iso j') hAU hAj' x hxA
    have k2 := evaluate_frameCoordinate_change N (t'.iso j) (t'.iso j') hAj hAj' q x hxA
    have hone : Point.evaluate U₀ (Scheme.Modules.trivializationCoordinate M.obj (t.iso i)
        (infLELeft (t.X i) (t.X i')) s₀) (Point.map g x) = 1 := by
      simp only [s₀]
      rw [Scheme.Modules.trivializationCoordinate_map_trivializationGenerator]
      exact (Point.evaluationHom_apply U₀ ⟨_, hfx⟩ 1).symm.trans
        (map_one (Point.evaluationHom U₀ ⟨_, hfx⟩).hom)
    rw [hone, one_mul] at k1
    rw [k1] at k2
    have key := k2.symm.trans k1'
    refine (congrArg (fun T : ℂ →L[ℂ] ℂ => T (coeff i j x * v))
      (generalAnalyticLineBundle_coordChange_eq A gM j j' x)).trans ?_
    refine Eq.trans ?_ (congrArg (fun T : ℂ →L[ℂ] ℂ => coeff i' j' x * T v)
      (generalAnalyticLineBundle_coordChange_eq B M i i' (Point.map g x))).symm
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * v) key).trans
      ((congrArg (· * v) (mul_comm _ _)).trans (mul_assoc _ _ _)))
  have hLB : ∀ i, LB.baseSet i = Point.overOpen (t.X i) := fun _ => by
    simp only [LB, generalAnalyticLineBundle_eq]; rfl
  have hLA : ∀ j, LA.baseSet j = Point.overOpen (t'.X j) := fun _ => by
    simp only [LA, generalAnalyticLineBundle_eq]; rfl
  -- Pullback core on A(C) representing (Point.map g)^* LB
  let P : VectorBundleCore ℂ (ComplexPoint A) ℂ t.I :=
    { baseSet := fun i => (Point.map g) ⁻¹' LB.baseSet i
      isOpen_baseSet := fun i => (LB.isOpen_baseSet i).preimage (Point.continuous_map g)
      indexAt := fun x => LB.indexAt (Point.map g x)
      mem_baseSet_at := fun x => LB.mem_baseSet_at _
      coordChange := fun i j x => LB.coordChange i j (Point.map g x)
      coordChange_self := fun i x hx v => LB.coordChange_self i _ hx v
      continuousOn_coordChange := fun i j =>
        (LB.continuousOn_coordChange i j).comp (Point.continuous_map g).continuousOn (fun _ hx => hx)
      coordChange_comp := fun i j k x hx v => LB.coordChange_comp i j k _ hx v }
  have hP : ∀ i, P.baseSet i = Point.overOpen (g.left ⁻¹ᵁ t.X i) := by
    intro i
    simp only [P, hLB]
    rw [Set.ext_iff]
    intro x
    simp [Point.overOpen, Point.mem_overOpen_map_iff]
  have hcap : ∀ (i : t.I) (j : t'.I),
      P.baseSet i ∩ LA.baseSet j = Point.overOpen (g.left ⁻¹ᵁ t.X i ⊓ t'.X j) := by
    intro i j
    rw [hP i, hLA j]
    ext x
    simp only [Set.mem_inter_iff, Point.overOpen, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      Opens.mem_inf]
  have hcont : ∀ (i : t.I) (j : t'.I),
      ContinuousOn (coeff i j) (P.baseSet i ∩ LA.baseSet j) := by
    intro i j
    rw [hcap i j]
    have heval : ContinuousOn (fun z : ComplexPoint A =>
        Point.evaluate (g.left ⁻¹ᵁ t.X i ⊓ t'.X j) (cc i j) z)
        (Point.overOpen (g.left ⁻¹ᵁ t.X i ⊓ t'.X j)) := by
      rw [continuousOn_iff']
      intro V hV
      refine ⟨Point.overOpen (g.left ⁻¹ᵁ t.X i ⊓ t'.X j) ∩
        (fun z : ComplexPoint A => Point.evaluate (g.left ⁻¹ᵁ t.X i ⊓ t'.X j) (cc i j) z) ⁻¹' V,
        Point.isOpen_overOpen_inter_preimage (g.left ⁻¹ᵁ t.X i ⊓ t'.X j) (cc i j) V hV, ?_⟩
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Point.overOpen, Opens.mem_inf,
        Set.mem_ofPred_eq]
      tauto
    exact heval
  have hsmulA : ∀ (i : t.I) (j : t'.I),
      ContinuousOn (fun x => coeff i j x • ContinuousLinearMap.id ℂ ℂ)
        (P.baseSet i ∩ LA.baseSet j) := fun i j => (hcont i j).smul continuousOn_const
  have hsmulB : ∀ (i : t.I) (j : t'.I),
      ContinuousOn (fun x => (coeff i j x)⁻¹ • ContinuousLinearMap.id ℂ ℂ)
        (P.baseSet i ∩ LA.baseSet j) := by
    intro i j
    have hinv : ContinuousOn (fun x => (coeff i j x)⁻¹) (P.baseSet i ∩ LA.baseSet j) :=
      (hcont i j).inv₀ (fun x hx => hne i j x hx.1 hx.2)
    exact hinv.smul continuousOn_const
  let a : VectorBundleCore.CoordinateHom P LA :=
    { operator := fun i j =>
        ⟨(P.baseSet i ∩ LA.baseSet j).domRestrict (fun x => coeff i j x • ContinuousLinearMap.id ℂ ℂ),
         (hsmulA i j).domRestrict⟩,
      compatible := fun i i' j j' x hi hi' hj hj' v =>
        hcompat i i' j j' x hi hi' hj hj' v }
  let b : VectorBundleCore.CoordinateHom LA P :=
    { operator := fun i j =>
        ⟨(LA.baseSet i ∩ P.baseSet j).domRestrict (fun x => (coeff j i x)⁻¹ • ContinuousLinearMap.id ℂ ℂ),
         (by rw [Set.inter_comm (LA.baseSet i) (P.baseSet j)]; exact (hsmulB j i).domRestrict)⟩,
      compatible := by
        intro i i' j j' x hi hi' hj hj' v
        have hcne1 : coeff j i x ≠ 0 := hne j i x hj hi
        have hcne2 : coeff j' i' x ≠ 0 := hne j' i' x hj' hi'
        have hc := hcompat j j' i i' x hj hj' hi hi' ((coeff j i x)⁻¹ • v)
        have hmul : coeff j i x * ((coeff j i x)⁻¹ * v) = v := by
          rw [← mul_assoc, mul_inv_cancel₀ hcne1, one_mul]
        rw [show ((coeff j i x)⁻¹ • v) = (coeff j i x)⁻¹ * v from smul_eq_mul _ _] at hc
        rw [hmul] at hc
        -- hc : LA.coordChange i i' x v = coeff j' i' x * (P.coordChange j j' x ((coeff j i x)⁻¹ • v))
        have hleft : P.coordChange j j' x ((coeff j i x)⁻¹ • v) = (coeff j i x)⁻¹ • (P.coordChange j j' x v) := by
          rw [map_smul]
        have hright : (coeff j' i' x)⁻¹ • (LA.coordChange i i' x v) = P.coordChange j j' x ((coeff j i x)⁻¹ • v) := by
          rw [hc]
          rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcne2, one_mul, ← smul_eq_mul _ _]
        exact hright.symm }
  have ha_bij : ∀ x, Function.Bijective (a.fiberMap x) := by
    intro x
    have hne' := hne (P.indexAt x) (LA.indexAt x) x (P.mem_baseSet_at x) (LA.mem_baseSet_at x)
    have hfm : a.fiberMap x = coeff (P.indexAt x) (LA.indexAt x) x • ContinuousLinearMap.id ℂ ℂ := by
      rw [VectorBundleCore.CoordinateHom.fiberMap_def]
      rfl
    rw [hfm]
    have hScale : (⇑(coeff (P.indexAt x) (LA.indexAt x) x • ContinuousLinearMap.id ℂ ℂ) : ℂ → ℂ) =
        ⇑(LinearEquiv.smulOfNeZero ℂ ℂ _ hne') := by
      funext v
      simp only [smul_apply, ContinuousLinearMap.id_apply, LinearEquiv.smulOfNeZero_apply]
    rw [hScale]
    exact (LinearEquiv.smulOfNeZero ℂ ℂ _ hne').bijective
  have hb_bij : ∀ x, Function.Bijective (b.fiberMap x) := by
    intro x
    have hne' := hne (P.indexAt x) (LA.indexAt x) x (P.mem_baseSet_at x) (LA.mem_baseSet_at x)
    have hfm : b.fiberMap x = (coeff (P.indexAt x) (LA.indexAt x) x)⁻¹ • ContinuousLinearMap.id ℂ ℂ := by
      rw [VectorBundleCore.CoordinateHom.fiberMap_def]
      rfl
    rw [hfm]
    have hneInv : (coeff (P.indexAt x) (LA.indexAt x) x)⁻¹ ≠ 0 := inv_ne_zero hne'
    have hScale : (⇑((coeff (P.indexAt x) (LA.indexAt x) x)⁻¹ • ContinuousLinearMap.id ℂ ℂ) : ℂ → ℂ) =
        ⇑(LinearEquiv.smulOfNeZero ℂ ℂ _ hneInv) := by
      funext v
      simp only [smul_apply, ContinuousLinearMap.id_apply, LinearEquiv.smulOfNeZero_apply]
    rw [hScale]
    exact (LinearEquiv.smulOfNeZero ℂ ℂ _ hneInv).bijective
  have hcomp_ab : ∀ (p : P.TotalSpace), b.totalSpaceMap (a.totalSpaceMap p) = p := by
    intro p
    obtain ⟨x, v⟩ := p
    have h : b.fiberMap x (a.fiberMap x v) = v := by
      have ha : a.fiberMap x = coeff (P.indexAt x) (LA.indexAt x) x • ContinuousLinearMap.id ℂ ℂ := by
        rw [VectorBundleCore.CoordinateHom.fiberMap_def]; rfl
      have hb : b.fiberMap x = (coeff (P.indexAt x) (LA.indexAt x) x)⁻¹ • ContinuousLinearMap.id ℂ ℂ := by
        rw [VectorBundleCore.CoordinateHom.fiberMap_def]; rfl
      rw [ha, hb]
      simp only [smul_apply, ContinuousLinearMap.id_apply]
      have hcne := hne (P.indexAt x) (LA.indexAt x) x (P.mem_baseSet_at x) (LA.mem_baseSet_at x)
      calc _ = (coeff (P.indexAt x) (LA.indexAt x) x)⁻¹ • (coeff (P.indexAt x) (LA.indexAt x) x • v) := rfl
        _ = ((coeff (P.indexAt x) (LA.indexAt x) x)⁻¹ * coeff (P.indexAt x) (LA.indexAt x) x) • v := by rw [smul_smul]
        _ = (1 : ℂ) • v := by rw [inv_mul_cancel₀ hcne]
        _ = v := by rw [one_smul]
    have h1 : a.totalSpaceMap ⟨x, v⟩ = ⟨x, a.fiberMap x v⟩ := VectorBundleCore.CoordinateHom.totalSpaceMap_mk a x v
    have h2 : b.totalSpaceMap ⟨x, a.fiberMap x v⟩ = ⟨x, b.fiberMap x (a.fiberMap x v)⟩ := VectorBundleCore.CoordinateHom.totalSpaceMap_mk b x (a.fiberMap x v)
    have htotal : b.totalSpaceMap (a.totalSpaceMap ⟨x, v⟩) = ⟨x, b.fiberMap x (a.fiberMap x v)⟩ := by
      rw [h1, h2]
    rw [htotal, h]
  have hcomp_ba : ∀ (q : LA.TotalSpace), a.totalSpaceMap (b.totalSpaceMap q) = q := by
    intro q
    obtain ⟨x, v⟩ := q
    have h : a.fiberMap x (b.fiberMap x v) = v := by
      have ha : a.fiberMap x = coeff (P.indexAt x) (LA.indexAt x) x • ContinuousLinearMap.id ℂ ℂ := by
        rw [VectorBundleCore.CoordinateHom.fiberMap_def]; rfl
      have hb : b.fiberMap x = (coeff (P.indexAt x) (LA.indexAt x) x)⁻¹ • ContinuousLinearMap.id ℂ ℂ := by
        rw [VectorBundleCore.CoordinateHom.fiberMap_def]; rfl
      rw [ha, hb]
      simp only [smul_apply, ContinuousLinearMap.id_apply]
      have hcne := hne (P.indexAt x) (LA.indexAt x) x (P.mem_baseSet_at x) (LA.mem_baseSet_at x)
      calc _ = coeff (P.indexAt x) (LA.indexAt x) x • ((coeff (P.indexAt x) (LA.indexAt x) x)⁻¹ • v) := rfl
        _ = (coeff (P.indexAt x) (LA.indexAt x) x * (coeff (P.indexAt x) (LA.indexAt x) x)⁻¹) • v := by rw [smul_smul]
        _ = (1 : ℂ) • v := by rw [mul_inv_cancel₀ hcne]
        _ = v := by rw [one_smul]
    have h1 : b.totalSpaceMap ⟨x, v⟩ = ⟨x, b.fiberMap x v⟩ := VectorBundleCore.CoordinateHom.totalSpaceMap_mk b x v
    have h2 : a.totalSpaceMap ⟨x, b.fiberMap x v⟩ = ⟨x, a.fiberMap x (b.fiberMap x v)⟩ := VectorBundleCore.CoordinateHom.totalSpaceMap_mk a x (b.fiberMap x v)
    have htotal : a.totalSpaceMap (b.totalSpaceMap ⟨x, v⟩) = ⟨x, a.fiberMap x (b.fiberMap x v)⟩ := by
      rw [h1, h2]
    rw [htotal, h]
  let hPW : P.TotalSpace ≃ₜ LA.TotalSpace :=
    { toFun := a.totalSpaceMap
      invFun := b.totalSpaceMap
      left_inv := fun p => hcomp_ab p
      right_inv := fun q => hcomp_ba q
      continuous_toFun := a.continuous_totalSpaceMap
      continuous_invFun := b.continuous_totalSpaceMap }
  -- Identification of pullback bundle with P
  let η : Bundle.TotalSpace ℂ ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber) ≃ₜ P.TotalSpace :=
    { toFun := fun q => ⟨q.proj, q.snd⟩
      invFun := fun p => ⟨p.proj, p.snd⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro q₀
        rw [FiberBundle.continuousAt_totalSpace]
        refine ⟨?_, ?_⟩
        · -- base projection is continuous (it is Bundle.proj for the pullback bundle)
          exact (FiberBundle.continuous_proj ℂ _).continuousAt
        · -- second coordinate: (P.localTriv i0 (η q)).2 = (pullbackTriv q).2
          let i0 := P.indexAt q₀.proj
          have heq : ∀ q, ((trivializationAt ℂ P.Fiber q₀.proj) (⟨q.proj, q.snd⟩ : P.TotalSpace)).2 =
              (((LB.localTriv i0).pullback (Point.continuousMap g) q).2) := by
            intro q
            rfl
          rw [show (fun q => ((trivializationAt ℂ P.Fiber q₀.proj) (⟨q.proj, q.snd⟩ : P.TotalSpace)).2) =
              (fun q => (((LB.localTriv i0).pullback (Point.continuousMap g) q).2)) from funext heq]
          -- continuity of pullback trivialization second coordinate
          have hsrc : q₀ ∈ (((LB.localTriv i0).pullback (Point.continuousMap g)).source) := by
            simp only [Bundle.Trivialization.mem_source, Bundle.Trivialization.pullback_baseSet]
            exact P.mem_baseSet_at q₀.proj
          have hopen : (((LB.localTriv i0).pullback (Point.continuousMap g)).source) ∈ nhds q₀ :=
            (((LB.localTriv i0).pullback (Point.continuousMap g)).open_source).mem_nhds hsrc
          have hcontOn : ContinuousOn (fun q => (((LB.localTriv i0).pullback (Point.continuousMap g) q).2))
              (((LB.localTriv i0).pullback (Point.continuousMap g)).source) :=
            (continuous_snd.comp_continuousOn ((LB.localTriv i0).pullback (Point.continuousMap g)).continuousOn)
          exact hcontOn.continuousAt hopen
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        intro p₀
        rw [FiberBundle.continuousAt_totalSpace]
        refine ⟨?_, ?_⟩
        · exact (VectorBundleCore.continuous_proj P).continuousAt
        · -- second coordinate for P -> Pullback
          let i0 := P.indexAt p₀.proj
          have heq : ∀ p, ((trivializationAt ℂ ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber) p₀.proj) (⟨p.proj, p.snd⟩ : Bundle.TotalSpace ℂ ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber))).2 =
              ((P.localTriv i0) p).2 := by
            intro p
            rfl
          rw [show (fun p => ((trivializationAt ℂ ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber) p₀.proj) (⟨p.proj, p.snd⟩ : Bundle.TotalSpace ℂ ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber))).2) =
              (fun p => ((P.localTriv i0) p).2) from funext heq]
          have hsrc : p₀ ∈ ((P.localTriv i0).source) := (P.mem_localTriv_source i0 p₀).mpr (P.mem_baseSet_at _)
          have hopen : ((P.localTriv i0).source) ∈ nhds p₀ := ((P.localTriv i0).open_source).mem_nhds hsrc
          have hcontOn : ContinuousOn (fun p => ((P.localTriv i0) p).2) ((P.localTriv i0).source) :=
            (continuous_snd.comp_continuousOn (P.localTriv i0).continuousOn)
          exact hcontOn.continuousAt hopen }
  -- The desired homeomorphism and fiber equivalences (topological part)
  let Φ : Bundle.TotalSpace ℂ LA.Fiber ≃ₜ Bundle.TotalSpace ℂ ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber) :=
    hPW.symm.trans η.symm
  let e_fiber : ∀ x : ComplexPoint A, LA.Fiber x ≃L[ℂ] ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber) x :=
    fun x => b.fiberEquiv hb_bij x
  have h1 : ∀ p : Bundle.TotalSpace ℂ LA.Fiber, Φ p = ⟨p.proj, e_fiber p.proj p.snd⟩ := by
    intro p
    obtain ⟨x, v⟩ := p
    have ha : hPW.symm ⟨x, v⟩ = ⟨x, b.fiberMap x v⟩ := by
      show b.totalSpaceMap ⟨x, v⟩ = ⟨x, b.fiberMap x v⟩
      exact VectorBundleCore.CoordinateHom.totalSpaceMap_mk b x v
    have hη : η.symm ⟨x, b.fiberMap x v⟩ = ⟨x, e_fiber x v⟩ := by
      have he : e_fiber x v = b.fiberMap x v := VectorBundleCore.CoordinateHom.fiberEquiv_apply b hb_bij x v
      rw [he]
      rfl
    calc Φ ⟨x, v⟩ = η.symm (hPW.symm ⟨x, v⟩) := rfl
      _ = ⟨x, e_fiber x v⟩ := by rw [ha, hη]
  have h2 : ∀ q : Bundle.TotalSpace ℂ ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber), Φ.symm q = ⟨q.proj, (e_fiber q.proj).symm q.snd⟩ := by
    intro q
    obtain ⟨x, v⟩ := q
    have ha : hPW (η ⟨x, v⟩) = ⟨x, a.fiberMap x v⟩ := by
      have hη : η ⟨x, v⟩ = (⟨x, v⟩ : P.TotalSpace) := rfl
      rw [hη]
      show a.totalSpaceMap ⟨x, v⟩ = ⟨x, a.fiberMap x v⟩
      exact VectorBundleCore.CoordinateHom.totalSpaceMap_mk a x v
    have hΦ : Φ.symm ⟨x, v⟩ = ⟨x, a.fiberMap x v⟩ := by
      show (η.trans hPW) ⟨x, v⟩ = ⟨x, a.fiberMap x v⟩
      exact ha
    have hcomp : e_fiber x (a.fiberMap x v) = v := by
      have h1f : b.fiberMap x (a.fiberMap x v) = v := by
        have ha' : a.fiberMap x = coeff (P.indexAt x) (LA.indexAt x) x • ContinuousLinearMap.id ℂ ℂ := by
          rw [VectorBundleCore.CoordinateHom.fiberMap_def]; rfl
        have hb' : b.fiberMap x = (coeff (P.indexAt x) (LA.indexAt x) x)⁻¹ • ContinuousLinearMap.id ℂ ℂ := by
          rw [VectorBundleCore.CoordinateHom.fiberMap_def]; rfl
        rw [ha', hb']
        simp only [smul_apply, ContinuousLinearMap.id_apply]
        have hcne := hne (P.indexAt x) (LA.indexAt x) x (P.mem_baseSet_at x) (LA.mem_baseSet_at x)
        calc _ = (coeff (P.indexAt x) (LA.indexAt x) x)⁻¹ • (coeff (P.indexAt x) (LA.indexAt x) x • v) := rfl
          _ = ((coeff (P.indexAt x) (LA.indexAt x) x)⁻¹ * coeff (P.indexAt x) (LA.indexAt x) x) • v := by rw [smul_smul]
          _ = (1 : ℂ) • v := by rw [inv_mul_cancel₀ hcne]
          _ = v := by rw [one_smul]
      have h2f : e_fiber x (a.fiberMap x v) = b.fiberMap x (a.fiberMap x v) := by
        exact VectorBundleCore.CoordinateHom.fiberEquiv_apply b hb_bij x (a.fiberMap x v)
      rw [h2f, h1f]
    have heq : (e_fiber x).symm v = a.fiberMap x v := (ContinuousLinearEquiv.symm_apply_eq (e_fiber x) (y := a.fiberMap x v) (x := v)).mpr hcomp.symm
    calc Φ.symm ⟨x, v⟩ = ⟨x, a.fiberMap x v⟩ := hΦ
      _ = ⟨x, (e_fiber x).symm v⟩ := by rw [heq]
  refine ⟨e_fiber, Φ, h1, h2, ?_, ?_⟩
  · intro x v
    change e_fiber x v = (coeff (P.indexAt x) (LA.indexAt x) x)⁻¹ • v
    rw [show e_fiber x v = b.fiberMap x v from
      VectorBundleCore.CoordinateHom.fiberEquiv_apply b hb_bij x v]
    rw [VectorBundleCore.CoordinateHom.fiberMap_def]
    rfl
  · intro i j x hi hj v
    let q : Bundle.TotalSpace ℂ
        ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber) := ⟨x, v⟩
    have hq : Φ.symm q = ⟨x, a.fiberMap x v⟩ := by
      change a.totalSpaceMap ⟨x, v⟩ = _
      exact VectorBundleCore.CoordinateHom.totalSpaceMap_mk a x v
    have he : (e_fiber x).symm v = a.fiberMap x v :=
      congrArg (fun p : LA.TotalSpace => (p.snd : ℂ)) ((h2 q).symm.trans hq)
    rw [he, VectorBundleCore.CoordinateHom.fiberMap_def]
    exact hcompat (P.indexAt x) i (LA.indexAt x) j x
      (P.mem_baseSet_at x) hi (LA.mem_baseSet_at x) hj v

/-- Step of the analytic pullback Chern class theorem: the analytification of a pulled back
invertible sheaf is isomorphic to the analytic pullback of its analytification, via fiberwise
C-linear equivalences and a total-space homeomorphism which is holomorphic on opens of
constant relative dimension. -/
@[blueprint "analytic_pullback_bundle_iso"]
theorem analytic_pullback_bundle_iso
    (A B : Over (Spec ↧ℂ)) (g : A ⟶ B)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf B.left) :
    let gM : TauCeti.AlgebraicGeometry.InvertibleSheaf A.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M
    let LB := generalAnalyticLineBundle B M
    let LA := generalAnalyticLineBundle A gM
    ∃ (e_fiber : ∀ x : ComplexPoint A,
          LA.Fiber x ≃L[ℂ]
            ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber) x)
        (Φ : Bundle.TotalSpace ℂ LA.Fiber ≃ₜ
          Bundle.TotalSpace ℂ
            ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber)),
      (∀ p : Bundle.TotalSpace ℂ LA.Fiber,
        Φ p = ⟨p.proj, e_fiber p.proj p.snd⟩) ∧
      (∀ q : Bundle.TotalSpace ℂ
          ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber),
        Φ.symm q = ⟨q.proj, (e_fiber q.proj).symm q.snd⟩) ∧
      (∀ (U : A.left.Opens) (e : ℕ) [SmoothOfRelativeDimension e (U.ι ≫ A.hom)],
        let AU := ComplexPoint.openScheme A U
        let incU : AU ⟶ A := ComplexPoint.openInclusion A U
        let gU : AU ⟶ B := incU ≫ g
        letI : SmoothOfRelativeDimension e AU.hom :=
          inferInstanceAs (SmoothOfRelativeDimension e (U.ι ≫ A.hom))
        letI : ContMDiffVectorBundle ω ℂ
            ((Point.continuousMap incU : ComplexPoint AU → ComplexPoint A) *ᵖ LA.Fiber)
            𝓘(ℂ, Fin e → ℂ) :=
          (algebraicLineBundleCore_isHolomorphic A gM).2 AU incU e
        letI : ContMDiffVectorBundle ω ℂ
            ((Point.continuousMap gU : ComplexPoint AU → ComplexPoint B) *ᵖ LB.Fiber)
            𝓘(ℂ, Fin e → ℂ) :=
          (algebraicLineBundleCore_isHolomorphic B M).2 AU gU e
        ContMDiff ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω
          (fun p : Bundle.TotalSpace ℂ
              ((Point.continuousMap incU : ComplexPoint AU → ComplexPoint A) *ᵖ LA.Fiber) =>
            (⟨p.proj, e_fiber (Point.continuousMap incU p.proj) p.snd⟩ :
              Bundle.TotalSpace ℂ
                ((Point.continuousMap gU : ComplexPoint AU → ComplexPoint B) *ᵖ LB.Fiber))) ∧
        ContMDiff ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω
          (fun q : Bundle.TotalSpace ℂ
              ((Point.continuousMap gU : ComplexPoint AU → ComplexPoint B) *ᵖ LB.Fiber) =>
            (⟨q.proj, (e_fiber (Point.continuousMap incU q.proj)).symm q.snd⟩ :
              Bundle.TotalSpace ℂ
                ((Point.continuousMap incU : ComplexPoint AU → ComplexPoint A) *ᵖ LA.Fiber)))) ∧
      (∀ (e : ℕ) [SmoothOfRelativeDimension e A.hom],
        letI : LA.IsContMDiff 𝓘(ℂ, Fin e → ℂ) ω :=
          (algebraicLineBundleCore_isHolomorphic A gM).1 e
        letI : ContMDiffVectorBundle ω ℂ
            ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber)
            𝓘(ℂ, Fin e → ℂ) :=
          (algebraicLineBundleCore_isHolomorphic B M).2 A g e
        ContMDiff ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω Φ ∧
        ContMDiff ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω Φ.symm) := by
  classical
  -- Unfold the let-bindings
  let gM : TauCeti.AlgebraicGeometry.InvertibleSheaf A.left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M
  let LB := generalAnalyticLineBundle B M
  let LA := generalAnalyticLineBundle A gM
  obtain ⟨e_fiber, Φ, h1, h2, hforward, hframe⟩ := analyticPullbackBundleFrames A B g M
  refine ⟨e_fiber, Φ, h1, h2, ?_, ?_⟩
  · exact analytic_pullback_bundle_iso_holomorphic_open A B g M e_fiber hforward
  · intro e inst
    have h := analytic_pullback_bundle_iso_holomorphic_global A B g M e_fiber hframe e
    have hΦeq : (Φ : Bundle.TotalSpace ℂ LA.Fiber → Bundle.TotalSpace ℂ ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber)) = (fun p => (⟨p.proj, e_fiber p.proj p.snd⟩ : Bundle.TotalSpace ℂ ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber))) := by
      funext p
      exact h1 p
    have hΦsymmeq : (Φ.symm : Bundle.TotalSpace ℂ ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber) → Bundle.TotalSpace ℂ LA.Fiber) = (fun q => (⟨q.proj, (e_fiber q.proj).symm q.snd⟩ : Bundle.TotalSpace ℂ LA.Fiber)) := by
      funext q
      exact h2 q
    rw [hΦeq, hΦsymmeq]
    exact h

end HodgeAtoms
