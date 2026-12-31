module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_associated_stage_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_vertical_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_curve_injectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.leading.antidiagonal_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pushforward_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.def.geometry.ample_integral_curve_positive_euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import TauCeti.AlgebraicGeometry.ResidueDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.RingHom.EssFiniteType

import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineLine
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- The marked fibres determine a single embedding on effective numerical curves. -/
theorem associatedBundle_effective_embedding (W : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint W.over)] [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    {s : ℕ} {U B : Over S} {Y : Over B.left} {π : U ⟶ B}
    {cover : U ⊗ W.over ⟶ (Over.map B.hom).obj Y}
    {coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))}
    {eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s}
    {eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint W.over) s}
    {G : Over S} {actU : G ⊗ U ⟶ U} {actW : G ⊗ W.over ⟶ W.over}
    (ha : IsAlgebraicAssociatedBundle actU actW π Y cover)
    (h : BorelAssociatedBundleChart s U W.over B Y π cover coordinates eB eY)
    [IsIntegral ((Over.map B.hom).obj Y).left] [IsProjective ((Over.map B.hom).obj Y).hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left + s)
      ((Over.map B.hom).obj Y).hom] (L : ℕ) :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ _ : Module.Basis (Fin (L+1)) (Polynomial ℂ) H,
    let V : SmoothProjectiveComplexVariety :=
      { scheme := ((Over.map B.hom).obj Y).left
        structureMap := ((Over.map B.hom).obj Y).hom
        smooth := SmoothOfRelativeDimension.smooth (TopologicalSpace.dim W.over.left + s) _ }
    let p := fun w : ComplexPoint U => (Over.homMk (W.over.hom ≫ w.left) (by
      rw [Category.assoc, w.w]; exact Category.comp_id _) : W.over ⟶ U)
    let j : ComplexPoint U → (W.over ⟶ V.over) := fun w => lift (p w) (𝟙 W.over) ≫ cover
    TopologicalSpace.dim V.scheme = TopologicalSpace.dim W.scheme + s ∧
    (∃ A : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme, IsAmple V.scheme A) ∧
    ∃ ι : effectiveNumericalCurveClasses W.structureMap →+
          effectiveNumericalCurveClasses V.structureMap,
      Function.Injective ι ∧ ∀ w : ComplexPoint U,
        IsPullback (j w).left W.structureMap Y.hom (w ≫ π).left ∧
        ∃ hcl : IsClosedImmersion (j w).left,
          @numericalInclusionPushforward W V (j w).left hcl (j w).w = ι := by
  intro H b V p j
  have : Smooth ((Over.map B.hom).obj Y).hom := V.smooth
  have hd : TopologicalSpace.dim V.scheme = TopologicalSpace.dim W.scheme + s := SmoothOfRelativeDimension.dim_eq ((Over.map B.hom).obj Y).hom
    (TopologicalSpace.dim W.over.left + s)
  refine ⟨hd, ?_, ?_⟩
  · let _ : V.scheme.Over S := ⟨V.structureMap⟩
    have : IsGrothendieckProjective (V.scheme ↘ S) :=
      smoothProjectiveComplexVariety_isGrothendieckProjective V
    exact projectiveHasAmpleInvertibleSheaf ℂ V.scheme
  obtain ⟨u,hu⟩ := borelFibre_exists_surjective h L b
  have hi (w : ComplexPoint U) : IsClosedImmersion (j w).left :=
    (associatedBundle_fibre_closed ha w).2
  have := hi u
  refine ⟨numericalInclusionPushforward (Z := W) (Y := V) (j u).left (j u).w,
    effectiveInclusion_injective_of_surjective (W := W) (V := V) (j u) hu,
    fun w => ⟨(associatedBundle_fibre_closed ha w).1, hi w, ?_⟩⟩
  have := hi w
  have : IsLocallyNoetherian W.over.left := LocallyOfFiniteType.isLocallyNoetherian W.over.hom
  have : LocallyOfFiniteType (W.over.left ↘ S) :=
    inferInstanceAs (LocallyOfFiniteType W.over.hom)
  have := ComplexPoint.secondCountableTopology W.over
  have : IsIntegral V.over.left := V.isIntegral
  have : IsProjective V.over.hom := V.projective
  have : Smooth V.over.hom := V.smooth
  have : SmoothOfRelativeDimension (TopologicalSpace.dim V.over.left) V.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral V.over.hom
  have := ComplexPoint.secondCountableTopology V.over
  have he := numericalPushforward_eq_of_homotopic (TopologicalSpace.dim W.over.left)
    (TopologicalSpace.dim V.over.left) (j w) (j u) (borelFibre_homotopic h w u)
  apply AddMonoidHom.ext
  intro d
  apply Subtype.ext
  rw [BlowupCoefficientRings.numericalInclusionPushforward_coe,
    BlowupCoefficientRings.numericalInclusionPushforward_coe]
  exact DFunLike.congr_fun he d.val


open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
open TauCeti.AlgebraicGeometry (height_eq_toNat_trdeg_residueField trdeg_residueField_lt_aleph0)

/-- The residue degree at a point whose image has the same dimension is nonzero. -/
theorem residueDegree_ne_zero_of_equal_height {X Y : Scheme.{0}}
    [X.Over S] [Y.Over S] [LocallyOfFiniteType (X ↘ S)] [LocallyOfFiniteType (Y ↘ S)]
    (f : X ⟶ Y) [f.IsOver S] [LocallyOfFiniteType f] (x : X)
    (h : Order.height (f x) = Order.height x) : f.residueDegree x ≠ 0 := by
  let : Algebra (Y.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower ℂ (Y.residueField (f x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun c => (f.residueFieldMap_algebraMap ℂ x c).symm
  have : Algebra.EssFiniteType (Y.residueField (f x)) (X.residueField x) :=
    RingHom.essFiniteType_algebraMap.mp (LocallyOfFiniteType.stalkMap f x).residueFieldMap
  have he : Algebra.trdeg ℂ (Y.residueField (f x)) = Algebra.trdeg ℂ (X.residueField x) := by
    rw [← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_residueField_lt_aleph0 ℂ (f x)),
      ← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_residueField_lt_aleph0 ℂ x)]
    rw [height_eq_toNat_trdeg_residueField ℂ, height_eq_toNat_trdeg_residueField ℂ] at h
    exact_mod_cast h
  have : Algebra.IsAlgebraic (Y.residueField (f x)) (X.residueField x) := by
    apply trdeg_eq_zero_iff.mp
    by_contra hn
    have hlt := (Cardinal.add_lt_add_iff_of_left_lt_aleph0
      (trdeg_residueField_lt_aleph0 ℂ (f x))).mpr (pos_of_ne_zero hn)
    rw [add_zero, trdeg_add_eq] at hlt
    exact hlt.ne he
  exact (f.residueDegree_ne_zero_iff x).mpr Algebra.finite_of_essFiniteType_of_isAlgebraic

/-- An ample sheaf detects the numerical class of each integral curve. -/
theorem ample_positive_curve_generator (V : SmoothProjectiveComplexVariety)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme) (hL : IsAmple V.scheme L)
    (x : {x : V.scheme // Order.height x = 1}) :
    0 < oneCyclePairing V.structureMap L ((curveEquivalence V.scheme).symm
      (Finsupp.single x 1)) := by
  classical
  let rep := exists_integral_curve_representative V.structureMap x.1 x.2
  let C := Classical.choose rep
  let hCO : C.Over S := Classical.choose (Classical.choose_spec rep)
  let hCC : C.IsCurveOver ℂ := Classical.choose (Classical.choose_spec (Classical.choose_spec rep))
  let i : C ⟶ V.scheme := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec rep)))
  obtain ⟨hi,hbase,_⟩ := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec rep)))
  have he : oneCyclePairing V.structureMap L ((curveEquivalence V.scheme).symm
      (Finsupp.single x 1)) =
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L).eulerDegree ℂ := by
    simp [oneCyclePairing_eq, i]
  rw [he]
  exact eulerDegree_pos_of_isAmple_restrict_integralProjectiveCurve V C i hi hbase L hL

/-- A proper map that kills a curve generator numerically contracts the curve. -/
theorem closed_image_of_numerical_generator_zero {V B : SmoothProjectiveComplexVariety}
    (q : V.over ⟶ B.over) [IsProper q.left]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf B.scheme) (hL : IsAmple B.scheme L)
    (x : {x : V.scheme // Order.height x = 1})
    (hz : properNumericalCurvePushforward q.left q.w
      (QuotientAddGroup.mk ((curveEquivalence V.scheme).symm (Finsupp.single x 1))) = 0) :
    IsClosed ({q.left x.1} : Set B.scheme) := by
  classical
  by_contra hn
  have hl := q.left.isClosedMap.specializingMap.height_apply_le_height x.1
  have hy : Order.height (q.left x.1) = 1 := le_antisymm
    (hl.trans x.2.le) (Order.one_le_iff_ne_zero.mpr
      (TauCeti.height_pos_of_not_isClosed_singleton hn).ne')
  have : LocallyOfFiniteType (V.over.left ↘ S) := inferInstanceAs
    (LocallyOfFiniteType V.over.hom)
  have : LocallyOfFiniteType (B.over.left ↘ S) := inferInstanceAs
    (LocallyOfFiniteType B.over.hom)
  have hq := residueDegree_ne_zero_of_equal_height q.left x.1 (hy.trans x.2.symm)
  let y : {y : B.scheme // Order.height y = 1} := ⟨q.left x.1,hy⟩
  let z := (curveEquivalence V.scheme).symm (Finsupp.single x 1)
  let t := (curveEquivalence B.scheme).symm (Finsupp.single y 1)
  have he : (⟨AlgebraicCycle.map q.left Order.height Order.height z.1,
      properCycleMap_support q.left q.w z⟩ : oneCycleGroup B.scheme) =
      (q.left.residueDegree x.1 : ℤ) • t := by
    apply Subtype.ext
    change AlgebraicCycle.map q.left Order.height Order.height z.1 =
      (q.left.residueDegree x.1 : ℤ) • t.1
    dsimp only [z,t]
    rw [curveEquivalence_symm_single_apply, curveEquivalence_symm_single_apply,
      AlgebraicCycle.map_height_single ℂ, one_mul]
    ext b
    change _ = (q.left.residueDegree x.1 : ℤ) * _
    simp [Function.locallyFinsuppWithin.single_apply, y]
  rw [properNumericalCurvePushforward_mk] at hz
  have h := AddMonoidHom.mem_ker.mp (AddSubgroup.mem_iInf.mp
    ((QuotientAddGroup.eq_zero_iff _).mp hz) L)
  change oneCyclePairing B.structureMap L
    (⟨AlgebraicCycle.map q.left Order.height Order.height z.1,
      properCycleMap_support q.left q.w z⟩ : oneCycleGroup B.scheme) = 0 at h
  rw [he, map_zsmul, zsmul_eq_mul] at h
  exact (mul_ne_zero (Int.natCast_ne_zero.mpr hq)
    (ample_positive_curve_generator B L hL y).ne') h

open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open TauCeti.AlgebraicGeometry.Chow (mem_pointsOfDimension)
open BlowupCoefficientRings

/-- A generator in the image of a closed immersion lifts with multiplicity one. -/
theorem curve_generator_lifts_closed {W V : SmoothProjectiveComplexVariety}
    (j : W.over ⟶ V.over) [IsClosedImmersion j.left]
    (x : {x : V.scheme // Order.height x = 1}) (hx : x.1 ∈ Set.range j.left) :
    ∃ d : effectiveNumericalCurveClasses W.structureMap,
      (numericalInclusionPushforward (Z := W) (Y := V) j.left j.w d).1 =
        QuotientAddGroup.mk ((curveEquivalence V.scheme).symm (Finsupp.single x 1)) := by
  classical
  obtain ⟨a,ha⟩ := hx
  have : LocallyOfFiniteType (W.over.left ↘ S) := inferInstanceAs
    (LocallyOfFiniteType W.over.hom)
  have : LocallyOfFiniteType (V.over.left ↘ S) := inferInstanceAs
    (LocallyOfFiniteType V.over.hom)
  have hr := Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks j.left a
  have hh := TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero
    ℂ j.left (x := a) (by rw [hr]; exact one_ne_zero)
  let y : {y : W.scheme // Order.height y = 1} := ⟨a, hh.symm.trans
    ((congrArg Order.height ha).trans x.2)⟩
  let z := (curveEquivalence W.scheme).symm (Finsupp.single y 1)
  have hm : QuotientAddGroup.mk z ∈ effectiveNumericalCurveClasses W.structureMap := by
    rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def]
    exact AddSubmonoid.subset_closure ⟨⟨a, mem_pointsOfDimension.mpr ⟨1,y.2,rfl⟩⟩,rfl⟩
  refine ⟨⟨_,hm⟩,?_⟩
  rw [numericalInclusionPushforward_coe]
  change properNumericalCurvePushforward j.left j.w (QuotientAddGroup.mk z) = _
  rw [properNumericalCurvePushforward_mk]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  change AlgebraicCycle.map j.left Order.height Order.height z.1 =
    ((curveEquivalence V.scheme).symm (Finsupp.single x 1)).1
  dsimp only [z]
  rw [curveEquivalence_symm_single_apply, curveEquivalence_symm_single_apply,
    AlgebraicCycle.map_height_single ℂ]
  change Function.locallyFinsuppWithin.single (j.left a) ((1 : ℤ) * j.left.residueDegree a) = _
  rw [ha,hr,Nat.cast_one,one_mul]

/-- If all fibres over closed points are covered by closed copies of W inducing the
same curve map, the effective kernel of projection lies in that map's image. -/
theorem effective_kernel_lifts_fibre {W V B : SmoothProjectiveComplexVariety}
    (q : V.over ⟶ B.over) [IsProper q.left]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf B.scheme) (hL : IsAmple B.scheme L)
    (ω : AmpleRealDivisorClass B.scheme)
    (ι : effectiveNumericalCurveClasses W.structureMap →+
      effectiveNumericalCurveClasses V.structureMap)
    (hc : ∀ x : V.scheme, IsClosed ({q.left x} : Set B.scheme) →
      ∃ (j : W.over ⟶ V.over) (hj : IsClosedImmersion j.left),
        x ∈ Set.range j.left ∧ @numericalInclusionPushforward W V j.left hj j.w = ι)
    (d : effectiveNumericalCurveClasses V.structureMap)
    (hz : properNumericalCurvePushforward q.left q.w d.1 = 0) :
    ∃ c, ι c = d := by
  classical
  let P := properNumericalCurvePushforward q.left q.w
  have aux : ∀ a ∈ effectiveNumericalCurveClasses V.structureMap,
      P a = 0 → ∃ c, (ι c).1 = a := by
    intro a ha
    have hm := effectiveNumericalCurveClasses_eq V.structureMap
    rw [effectiveNumericalCurveClassesOverField_def] at hm
    rw [hm] at ha
    induction ha using AddSubmonoid.closure_induction with
    | zero => exact fun _ => ⟨0, by rw [map_zero]; rfl⟩
    | add a b ha hb ia ib =>
      intro h
      rw [map_add] at h
      rw [← hm] at ha hb
      let u : effectiveNumericalCurveClasses B.structureMap :=
        ⟨P a, SourceMapInjective.properPushforward_mem_effective q.left q.w ha⟩
      let v : effectiveNumericalCurveClasses B.structureMap :=
        ⟨P b, SourceMapInjective.properPushforward_mem_effective q.left q.w hb⟩
      obtain ⟨hu,hv⟩ := effectiveNumericalCurveClasses_eq_zero_of_add_eq_zero B ω
        (show u + v = 0 from Subtype.ext h)
      obtain ⟨c,rfl⟩ := ia (congrArg Subtype.val hu)
      obtain ⟨e,rfl⟩ := ib (congrArg Subtype.val hv)
      exact ⟨c+e,by rw [map_add]; rfl⟩
    | mem z hz =>
      obtain ⟨p,rfl⟩ := hz
      have hp : Order.height p.val = 1 := by
        obtain ⟨n,hn,he⟩ := mem_pointsOfDimension.mp p.property
        have : n = 1 := Int.ofNat.inj he
        simpa [this] using hn
      intro h
      obtain ⟨j,hj,hx,he⟩ := hc p.val
        (closed_image_of_numerical_generator_zero (V := V) (B := B) q L hL ⟨p.val,hp⟩ h)
      obtain ⟨c,hc'⟩ := curve_generator_lifts_closed (W := W) (V := V) j ⟨p.val,hp⟩ hx
      rw [he] at hc'
      exact ⟨c,hc'⟩
  obtain ⟨c,hc'⟩ := aux d.1 d.2 hz
  exact ⟨c,Subtype.ext hc'⟩

/-- The inclusion of a fibre followed by projection kills numerical curves, since
the composite factors through a point. -/
theorem numericalFibre_projection_zero {W V B : SmoothProjectiveComplexVariety}
    (j : W.over ⟶ V.over) [IsClosedImmersion j.left]
    (q : V.over ⟶ B.over) [IsProper q.left]
    (u : S ⟶ B.scheme) [IsProper u] (hu : u ≫ B.structureMap = 𝟙 S)
    (h : j.left ≫ q.left = W.structureMap ≫ u)
    (d : effectiveNumericalCurveClasses W.structureMap) :
    properNumericalCurvePushforward q.left q.w
      (numericalInclusionPushforward (Z := W) (Y := V) j.left j.w d).1 = 0 := by
  have hzero : properNumericalCurvePushforward W.structureMap
      (Category.comp_id W.structureMap) d.1 = 0 := by
    generalize d.val = a
    induction a using QuotientAddGroup.induction_on with
    | _ z =>
      rw [properNumericalCurvePushforward_mk]
      have hz : (⟨AlgebraicCycle.map W.structureMap Order.height Order.height z.1,
          properCycleMap_support W.structureMap (Category.comp_id W.structureMap) z⟩ :
          oneCycleGroup S) = 0 := by
        apply Subtype.ext
        ext x
        change AlgebraicCycle.map W.structureMap Order.height Order.height z.1 x = 0
        by_contra hn
        have hx := properCycleMap_support W.structureMap (Category.comp_id W.structureMap) z x hn
        have hmin : IsMin x := fun y _ => (Subsingleton.elim x y).le
        exact zero_ne_one ((Order.height_eq_zero.mpr hmin).symm.trans hx)
      rw [hz]
      rfl
  rw [numericalInclusionPushforward_coe, properNumericalCurvePushforward_comp_apply]
  have he := properNumericalCurvePushforward_comp_apply W.structureMap
    (Category.comp_id W.structureMap) u hu d.1
  rw [hzero,map_zero] at he
  exact (congrArg (fun k : W.scheme ⟶ B.scheme =>
    ∀ (hk : k ≫ B.structureMap = W.structureMap) (_ : IsProper k),
      properNumericalCurvePushforward k hk d.1 = 0) h).mpr
    (fun _ _ => he.symm) (by rw [h, Category.assoc, hu, Category.comp_id]) inferInstance

/-- The common image of the fibre monoids is closed under taking effective summands. -/
theorem effective_fibre_summands {W V B : SmoothProjectiveComplexVariety}
    (q : V.over ⟶ B.over) [IsProper q.left]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf B.scheme) (hL : IsAmple B.scheme L)
    (ω : AmpleRealDivisorClass B.scheme)
    (ι : effectiveNumericalCurveClasses W.structureMap →+
      effectiveNumericalCurveClasses V.structureMap)
    (hc : ∀ x : V.scheme, IsClosed ({q.left x} : Set B.scheme) →
      ∃ (j : W.over ⟶ V.over) (hj : IsClosedImmersion j.left),
        x ∈ Set.range j.left ∧ @numericalInclusionPushforward W V j.left hj j.w = ι)
    (j : W.over ⟶ V.over) [IsClosedImmersion j.left]
    (hj : numericalInclusionPushforward (Z := W) (Y := V) j.left j.w = ι)
    (u : S ⟶ B.scheme) [IsProper u] (hu : u ≫ B.structureMap = 𝟙 S)
    (h : j.left ≫ q.left = W.structureMap ≫ u)
    (a b : effectiveNumericalCurveClasses V.structureMap)
    (d : effectiveNumericalCurveClasses W.structureMap) (hd : a+b = ι d) :
    ∃ c e, a = ι c ∧ b = ι e := by
  let P := properNumericalCurvePushforward q.left q.w
  let x : effectiveNumericalCurveClasses B.structureMap :=
    ⟨P a.1, SourceMapInjective.properPushforward_mem_effective q.left q.w a.2⟩
  let y : effectiveNumericalCurveClasses B.structureMap :=
    ⟨P b.1, SourceMapInjective.properPushforward_mem_effective q.left q.w b.2⟩
  have he : x+y = 0 := by
    apply Subtype.ext
    change P a.1 + P b.1 = 0
    rw [← map_add]
    change P (a+b).1 = 0
    rw [hd, ← hj]
    exact numericalFibre_projection_zero (W := W) (V := V) (B := B) j q u hu h d
  obtain ⟨hx,hy⟩ := effectiveNumericalCurveClasses_eq_zero_of_add_eq_zero B ω he
  have lift := effective_kernel_lifts_fibre (W := W) (V := V) (B := B) q L hL ω ι hc
  obtain ⟨c,hc'⟩ := lift a (congrArg Subtype.val hx)
  obtain ⟨e,he'⟩ := lift b (congrArg Subtype.val hy)
  exact ⟨c,e,hc'.symm,he'.symm⟩

/-- Every scheme point over a closed base point lies on a marked fibre. -/
theorem associatedBundle_closed_fibre_cover {s : ℕ} {U X B : Over S}
    [LocallyOfFiniteType B.hom] [MulAction ℂˣ (ComplexPoint X)]
    {Y : Over B.left} {π : U ⟶ B} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    {coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))}
    {eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s}
    {eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X) s}
    {G : Over S} {actU : G ⊗ U ⟶ U} {actX : G ⊗ X ⟶ X}
    (ha : IsAlgebraicAssociatedBundle actU actX π Y cover)
    (h : BorelAssociatedBundleChart s U X B Y π cover coordinates eB eY)
    (x : Y.left) (hx : IsClosed ({Y.hom x} : Set B.left)) :
    let p := fun w : ComplexPoint U => (Over.homMk (X.hom ≫ w.left) (by
      rw [Category.assoc, w.w]; exact Category.comp_id _) : X ⟶ U)
    ∃ w : ComplexPoint U, x ∈ Set.range (lift (p w) (𝟙 X) ≫ cover).left := by
  intro p
  let b : ComplexPoint B := Over.homMk (pointOfClosedPoint B.hom _ hx)
    (pointOfClosedPoint_comp B.hom _ hx)
  let E := Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ)
  let : MulAction ℂˣ E := SubMulAction.mulAction E
  have hrep : ∃ v : E,
      eB b = TauCeti.BalancedProduct.mk ℂˣ v (PUnit.unit : PUnit.{1}) :=
    TauCeti.BalancedProduct.ind (G := ℂˣ) (E := E) (A := PUnit.{1}) (fun v _ => ⟨v,rfl⟩) (eB b)
  obtain ⟨v,hv⟩ := hrep
  obtain ⟨w,hw⟩ := coordinates.surjective v
  have he : w ≫ π = b := by
    apply eB.injective
    have hm := (((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp h).2 w).1
    rw [hw] at hm
    exact hm.trans hv.symm
  refine ⟨w, ?_⟩
  have hr := Stacks.Chow.range_fst_of_isPullback (associatedBundle_fibre_closed ha w).1
  refine hr.ge ?_
  refine ⟨IsLocalRing.closedPoint ℂ, ?_⟩
  rw [he]
  exact pointOfClosedPoint_apply B.hom _ hx _

end HodgeAtoms
