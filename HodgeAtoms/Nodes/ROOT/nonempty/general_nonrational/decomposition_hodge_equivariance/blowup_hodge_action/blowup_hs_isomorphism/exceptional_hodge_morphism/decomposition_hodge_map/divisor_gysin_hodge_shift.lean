module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.divisor_gysin_nat_hodge_shift
import HodgeAtoms.Nodes.Concepts.complex_oriented_gysin_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.hodge_shift_to_twist_shift
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Topology.Instances.ENat
public import TauCeti.Geometry.Manifold.ContMDiff.Defs

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct Manifold

namespace HodgeAtoms

/-- The rational Gysin pushforward along a smooth divisor is the rational
specialization of `complexOrientedGysinPushforward`, and after the Tate twist
by `-1` it is a morphism of rational Hodge structures. The complex points of
the smooth projective variety and its smooth divisor carry their induced
holomorphic charts; the real charts and homological orientations are chosen
from those complex charts by `complexChartTauOrientation`. Thus the result uses
the canonical complex orientations, including for a disconnected divisor,
without caller-supplied chart or orientation data. Projectivity of the divisor
is obtained from its closed immersion into the projective variety. For each
integer `n`, the pushforward is `ℚ`-linear from `H^n(D(C); ℚ)` to
`H^{n+2}(Y(C); ℚ)`. Its complexification carries the Hodge piece of bidegree
`(a, b)` into the piece of bidegree `(a + 1, b + 1)`. By `tateTwist`, the
bidegree-`(a, b)` piece of the twist by `-1` is the original piece of bidegree
`(a - 1, b - 1)`, so the pushforward is a morphism of rational Hodge structures
`H^n(D; ℚ)(-1) → H^{n+2}(Y; ℚ)`. For `n < 0` the source and map are zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.divisor_gysin_hodge_shift"]
theorem divisorGysin_hodgeShift
    (d : ℕ) (hd : 1 ≤ d)
    {Y : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of ℂ))
    (hY : «def.projective_variety» Y fY)
    [SmoothOfRelativeDimension d fY]
    (I : Y.IdealSheafData) (hCart : I.IsEffectiveCartier)
    [SmoothOfRelativeDimension (d - 1) (I.subschemeι ≫ fY)]
    (n : ℤ) :
    let nD : ℕ := 2 * (d - 1)
    let nY : ℕ := 2 * d
    let YY : Over (Spec (CommRingCat.of ℂ)) := Over.mk fY
    let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fY)
    let hPD : IsProjective (I.subschemeι ≫ fY) := by
      obtain ⟨P⟩ := hY.2.nonempty_presentation
      letI : IsClosedImmersion I.subschemeι := by infer_instance
      letI : IsClosedImmersion P.immersion := P.isClosedImmersion
      exact ⟨⟨P.ambientDimension, I.subschemeι ≫ P.immersion,
        by rw [Category.assoc, P.immersion_toBase]⟩⟩
    letI : IsProjective YY.hom := by dsimp [YY]; exact hY.2
    letI : SmoothOfRelativeDimension d YY.hom := by dsimp [YY]; infer_instance
    let hT2Y : T2Space (ComplexPoint YY) := inferInstance
    let hCompactY : CompactSpace (ComplexPoint YY) := inferInstance
    letI : IsProjective YD.hom := by dsimp [YD]; exact hPD
    letI : SmoothOfRelativeDimension (d - 1) YD.hom := by dsimp [YD]; infer_instance
    let hT2D : T2Space (ComplexPoint YD) := by
      letI : IsClosedImmersion I.subschemeι := by infer_instance
      infer_instance
    let hCompactD : CompactSpace (ComplexPoint YD) := by
      letI : IsClosedImmersion I.subschemeι := by infer_instance
      infer_instance
    let hCD := complexChartTauOrientation (d - 1) (ComplexPoint YD)
    let chartD := Classical.choose hCD
    let oD := Classical.choose (Classical.choose_spec hCD)
    let hCY := complexChartTauOrientation d (ComplexPoint YY)
    let chartY := Classical.choose hCY
    let oY := Classical.choose (Classical.choose_spec hCY)
    let jOver : YD ⟶ YY := Over.homMk I.subschemeι (by dsimp [YY, YD])
    let TD : TopCat := TopCat.of (ComplexPoint YD)
    let TY : TopCat := TopCat.of (ComplexPoint YY)
    let jTop : TD ⟶ TY := TopCat.ofHom (Point.continuousMap jOver)
    letI : AlgebraicGeometry.IsIntegral Y := hY.1
    letI : IsProjective YY.hom := by
      dsimp [YY]
      exact hY.2
    letI : Smooth YY.hom := by
      dsimp [YY]
      exact SmoothOfRelativeDimension.smooth (n := d) (f := fY)
    letI : IsProjective YD.hom := by
      dsimp [YD]
      exact hPD
    letI : Smooth YD.hom := by
      dsimp [YD]
      exact SmoothOfRelativeDimension.smooth (n := d - 1) (f := I.subschemeι ≫ fY)
    letI : T2Space (ComplexPoint YD) := hT2D
    letI : CompactSpace (ComplexPoint YD) := hCompactD
    letI : ChartedSpace (Fin nD → ℝ) (ComplexPoint YD) := chartD
    letI : T2Space (ComplexPoint YY) := hT2Y
    letI : CompactSpace (ComplexPoint YY) := hCompactY
    letI : ChartedSpace (Fin nY → ℝ) (ComplexPoint YY) := chartY
    let g := complexOrientedGysinPushforward ℚ nD nY (ComplexPoint YD) (ComplexPoint YY)
      oD oY jTop n
    let HtotD := ⨁ k : ℕ, (Cohomology ℚ TD k : Type)
    let HtotY := ⨁ k : ℕ, (Cohomology ℚ TY k : Type)
    letI : FiniteDimensional ℚ HtotD := (componentwiseBettiHodgeFacts YD).1
    letI : FiniteDimensional ℚ HtotY := (componentwiseBettiHodgeFacts YY).1
    let HD : RationalHodgeStructure HtotD := smoothProjectiveBettiHodgeStructure YD
    let HY : RationalHodgeStructure HtotY := smoothProjectiveBettiHodgeStructure YY
    ((nD : ℤ) = 2 * (d : ℤ) - 2 ∧ (nY : ℤ) = 2 * (d : ℤ)) ∧
      (n - ((nD : ℤ) - (nY : ℤ)) = n + 2) ∧
      (n < 0 →
        g = 0 ∧
          ((if _hm : 0 ≤ n then Cohomology ℚ TD n.toNat
            else ModuleCat.of ℚ PUnit : ModuleCat ℚ) = ModuleCat.of ℚ PUnit)) ∧
      (∀ hn : 0 ≤ n,
        let hshift : n.toNat + nY = (n + 2).toNat + nD := by
          dsimp [nD, nY]
          omega
        let gN : Cohomology ℚ TD n.toNat →ₗ[ℚ] Cohomology ℚ TY (n + 2).toNat :=
          complexOrientedGysinPushforwardNat ℚ nD nY (ComplexPoint YD) (ComplexPoint YY)
            oD oY jTop n.toNat (n + 2).toNat hshift
        let hdeg : n - ((nD : ℤ) - (nY : ℤ)) = n + 2 := by
          dsimp [nD, nY]
          omega
        let hle : 0 ≤ n - ((nD : ℤ) - (nY : ℤ)) := by
          rw [hdeg]
          omega
        let hnat : (n - ((nD : ℤ) - (nY : ℤ))).toNat = (n + 2).toNat := by
          rw [hdeg]
        let hsrc :
            (if _hm : 0 ≤ n then Cohomology ℚ TD n.toNat else ModuleCat.of ℚ PUnit) =
              Cohomology ℚ TD n.toNat :=
          dite_eq_left hn
        let htgt :
            (if _hm : 0 ≤ n - ((nD : ℤ) - (nY : ℤ)) then
                Cohomology ℚ TY (n - ((nD : ℤ) - (nY : ℤ))).toNat
              else ModuleCat.of ℚ PUnit) =
              Cohomology ℚ TY (n + 2).toNat := by
          rw [dite_eq_left hle]
          exact congrArg (fun k => Cohomology ℚ TY k) hnat
        (g =
            ((@eqToHom (ModuleCat ℚ) _ _ _ htgt.symm).hom).comp
              (gN.comp ((@eqToHom (ModuleCat ℚ) _ _ _ hsrc).hom))) ∧
          (∀ (a b : ℤ) (ξ : ℂ ⊗[ℚ] (Cohomology ℚ TD n.toNat)),
            (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ TD k : Type)) n.toNat).baseChange ℂ ξ ∈
                HD.piece (a, b) →
              (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ TY k : Type)) (n + 2).toNat).baseChange ℂ
                  (gN.baseChange ℂ ξ) ∈
                HY.piece (a + 1, b + 1)) ∧
          (∀ (a b : ℤ) (ξ : ℂ ⊗[ℚ] (Cohomology ℚ TD n.toNat)),
            (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ TD k : Type)) n.toNat).baseChange ℂ ξ ∈
                (tateTwist HD (-1)).piece (a, b) →
              (DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ TY k : Type)) (n + 2).toNat).baseChange ℂ
                  (gN.baseChange ℂ ξ) ∈
                HY.piece (a, b))) := by
  have hCastD : ((2 * (d - 1) : ℕ) : ℤ) = 2 * (d : ℤ) - 2 := by
    have h1 : (2 * (d - 1) : ℕ) = 2 * d - 2 := by omega
    rw [h1]
    have h3 : 2 ≤ 2 * d := by omega
    rw [Nat.cast_sub h3]
    simp [Nat.cast_mul, Nat.cast_ofNat]
  have hCastY : ((2 * d : ℕ) : ℤ) = 2 * (d : ℤ) := by
    simp [Nat.cast_mul, Nat.cast_ofNat]
  have hShiftArith : ∀ (m : ℤ), m - (((2 * (d - 1) : ℕ) : ℤ) - ((2 * d : ℕ) : ℤ)) = m + 2 := by
    intro m
    rw [hCastD, hCastY]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨hCastD, hCastY⟩
  · exact hShiftArith n
  · intro hn
    constructor
    · simp [complexOrientedGysinPushforward, hn]
    · simp [hn]
  · intro hn
    refine ⟨?_, ?_, ?_⟩
    · let nD' : ℕ := 2 * (d - 1)
      let nY' : ℕ := 2 * d
      let YY' : Over (Spec (CommRingCat.of ℂ)) := Over.mk fY
      let YD' : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fY)
      let hPD' : IsProjective (I.subschemeι ≫ fY) := by
        obtain ⟨P⟩ := hY.2.nonempty_presentation
        letI : IsClosedImmersion I.subschemeι := by infer_instance
        letI : IsClosedImmersion P.immersion := P.isClosedImmersion
        exact ⟨⟨P.ambientDimension, I.subschemeι ≫ P.immersion, by rw [Category.assoc, P.immersion_toBase]⟩⟩
      letI : IsProjective YY'.hom := by dsimp [YY']; exact hY.2
      letI : SmoothOfRelativeDimension d YY'.hom := by dsimp [YY']; infer_instance
      let hT2Y' : T2Space (ComplexPoint YY') := inferInstance
      let hCompactY' : CompactSpace (ComplexPoint YY') := inferInstance
      letI : IsProjective YD'.hom := by dsimp [YD']; exact hPD'
      letI : SmoothOfRelativeDimension (d - 1) YD'.hom := by dsimp [YD']; infer_instance
      let hT2D' : T2Space (ComplexPoint YD') := by
        letI : IsClosedImmersion I.subschemeι := by infer_instance
        infer_instance
      let hCompactD' : CompactSpace (ComplexPoint YD') := by
        letI : IsClosedImmersion I.subschemeι := by infer_instance
        infer_instance
      let hCD' := complexChartTauOrientation (d - 1) (ComplexPoint YD')
      let chartD' := Classical.choose hCD'
      let oD' := Classical.choose (Classical.choose_spec hCD')
      let hCY' := complexChartTauOrientation d (ComplexPoint YY')
      let chartY' := Classical.choose hCY'
      let oY' := Classical.choose (Classical.choose_spec hCY')
      let jOver' : YD' ⟶ YY' := Over.homMk I.subschemeι (by dsimp [YY', YD'])
      let TD' : TopCat := TopCat.of (ComplexPoint YD')
      let TY' : TopCat := TopCat.of (ComplexPoint YY')
      let jTop' : TD' ⟶ TY' := TopCat.ofHom (Point.continuousMap jOver')
      letI : AlgebraicGeometry.IsIntegral Y := hY.1
      letI : IsProjective YY'.hom := by dsimp [YY']; exact hY.2
      letI : Smooth YY'.hom := by dsimp [YY']; exact SmoothOfRelativeDimension.smooth (n := d) (f := fY)
      letI : IsProjective YD'.hom := by dsimp [YD']; exact hPD'
      letI : Smooth YD'.hom := by dsimp [YD']; exact SmoothOfRelativeDimension.smooth (n := d - 1) (f := I.subschemeι ≫ fY)
      letI : T2Space (ComplexPoint YD') := hT2D'
      letI : CompactSpace (ComplexPoint YD') := hCompactD'
      letI : ChartedSpace (Fin nD' → ℝ) (ComplexPoint YD') := chartD'
      letI : T2Space (ComplexPoint YY') := hT2Y'
      letI : CompactSpace (ComplexPoint YY') := hCompactY'
      letI : ChartedSpace (Fin nY' → ℝ) (ComplexPoint YY') := chartY'
      have hdeg : n - ((nD' : ℤ) - (nY' : ℤ)) = n + 2 := by dsimp [nD', nY']; omega
      have hle : 0 ≤ n - ((nD' : ℤ) - (nY' : ℤ)) := by rw [hdeg]; omega
      have hnat : (n - ((nD' : ℤ) - (nY' : ℤ))).toNat = (n + 2).toNat := by rw [hdeg]
      have hgen := complexOrientedGysinTransport ℚ nD' nY' (ComplexPoint YD') (ComplexPoint YY') oD' oY' jTop' n hn hle
      let hshift' : n.toNat + nY' = (n + 2).toNat + nD' := by dsimp [nD', nY']; omega
      let gN' : Cohomology ℚ TD' n.toNat →ₗ[ℚ] Cohomology ℚ TY' (n + 2).toNat :=
        complexOrientedGysinPushforwardNat ℚ nD' nY' (ComplexPoint YD') (ComplexPoint YY')
          oD' oY' jTop' n.toNat (n + 2).toNat hshift'
      let hsrc' :
          (if _hm : 0 ≤ n then Cohomology ℚ TD' n.toNat else ModuleCat.of ℚ PUnit) =
            Cohomology ℚ TD' n.toNat :=
        dite_eq_left hn
      let htgt' :
          (if _hm : 0 ≤ n - ((nD' : ℤ) - (nY' : ℤ)) then
              Cohomology ℚ TY' (n - ((nD' : ℤ) - (nY' : ℤ))).toNat
            else ModuleCat.of ℚ PUnit) =
            Cohomology ℚ TY' (n + 2).toNat := by
        rw [dite_eq_left hle]
        exact congrArg (fun k => Cohomology ℚ TY' k) hnat
      show complexOrientedGysinPushforward ℚ nD' nY' (ComplexPoint YD') (ComplexPoint YY')
          oD' oY' jTop' n = ((@eqToHom (ModuleCat ℚ) _ _ _ htgt'.symm).hom).comp
        (gN'.comp ((@eqToHom (ModuleCat ℚ) _ _ _ hsrc').hom))
      have natHelper : ∀ (t1 t2 : ℕ) (h : t1 = t2) (h1 : n.toNat + nY' = t1 + nD') (h2 : n.toNat + nY' = t2 + nD'),
          ((@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (fun k => Cohomology ℚ (TopCat.of (ComplexPoint YY')) k) h)).hom).comp
            (complexOrientedGysinPushforwardNat ℚ nD' nY' (ComplexPoint YD') (ComplexPoint YY') oD' oY' jTop' n.toNat t1 h1) =
          complexOrientedGysinPushforwardNat ℚ nD' nY' (ComplexPoint YD') (ComplexPoint YY') oD' oY' jTop' n.toNat t2 h2 := by
        intro t1 t2 h h1 h2
        cases h
        simp
      have transportEq : ∀ (t1 t2 : ℕ) (h : t1 = t2)
          (he1 : (n - ((nD' : ℤ) - (nY' : ℤ))).toNat = t1)
          (he2 : (n - ((nD' : ℤ) - (nY' : ℤ))).toNat = t2)
          (h1 : n.toNat + nY' = t1 + nD') (h2 : n.toNat + nY' = t2 + nD'),
          ((@eqToHom (ModuleCat ℚ) _ _ _ ((show ((if _hm : 0 ≤ n - ((nD' : ℤ) - (nY' : ℤ)) then Cohomology ℚ TY' (n - ((nD' : ℤ) - (nY' : ℤ))).toNat else ModuleCat.of ℚ PUnit : ModuleCat ℚ) = Cohomology ℚ TY' (n - ((nD' : ℤ) - (nY' : ℤ))).toNat) from dite_eq_left hle).trans (congrArg (fun k => Cohomology ℚ TY' k) he1)).symm).hom).comp
            ((complexOrientedGysinPushforwardNat ℚ nD' nY' (ComplexPoint YD') (ComplexPoint YY') oD' oY' jTop' n.toNat t1 h1).comp
              ((@eqToHom (ModuleCat ℚ) _ _ _ (show ((if _hm : 0 ≤ n then Cohomology ℚ TD' n.toNat else ModuleCat.of ℚ PUnit : ModuleCat ℚ) = Cohomology ℚ TD' n.toNat) from dite_eq_left hn)).hom)) =
          ((@eqToHom (ModuleCat ℚ) _ _ _ ((show ((if _hm : 0 ≤ n - ((nD' : ℤ) - (nY' : ℤ)) then Cohomology ℚ TY' (n - ((nD' : ℤ) - (nY' : ℤ))).toNat else ModuleCat.of ℚ PUnit : ModuleCat ℚ) = Cohomology ℚ TY' (n - ((nD' : ℤ) - (nY' : ℤ))).toNat) from dite_eq_left hle).trans (congrArg (fun k => Cohomology ℚ TY' k) he2)).symm).hom).comp
            ((complexOrientedGysinPushforwardNat ℚ nD' nY' (ComplexPoint YD') (ComplexPoint YY') oD' oY' jTop' n.toNat t2 h2).comp
              ((@eqToHom (ModuleCat ℚ) _ _ _ (show ((if _hm : 0 ≤ n then Cohomology ℚ TD' n.toNat else ModuleCat.of ℚ PUnit : ModuleCat ℚ) = Cohomology ℚ TD' n.toNat) from dite_eq_left hn)).hom)) := by
        intro t1 t2 h he1 he2 h1 h2
        cases h
        simp
      rw [hgen]
      exact transportEq _ _ hnat rfl hnat _ _
    · have hPD : IsProjective (I.subschemeι ≫ fY) := by
        obtain ⟨P⟩ := hY.2.nonempty_presentation
        letI : IsClosedImmersion I.subschemeι := by infer_instance
        letI : IsClosedImmersion P.immersion := P.isClosedImmersion
        exact ⟨⟨P.ambientDimension, I.subschemeι ≫ P.immersion,
          by rw [Category.assoc, P.immersion_toBase]⟩⟩
      haveI : Smooth ((Over.mk (I.subschemeι ≫ fY) : Over (Spec (CommRingCat.of ℂ))).hom) :=
        SmoothOfRelativeDimension.smooth (n := d - 1) (f := I.subschemeι ≫ fY)
      haveI : IsProjective ((Over.mk (I.subschemeι ≫ fY) : Over (Spec (CommRingCat.of ℂ))).hom) := hPD
      haveI : Smooth ((Over.mk fY : Over (Spec (CommRingCat.of ℂ))).hom) :=
        SmoothOfRelativeDimension.smooth (n := d) (f := fY)
      haveI : IsProjective ((Over.mk fY : Over (Spec (CommRingCat.of ℂ))).hom) := hY.2
      exact divisorGysinNat_hodgeShift d hd fY hY I hCart n hn
    · have hPD : IsProjective (I.subschemeι ≫ fY) := by
        obtain ⟨P⟩ := hY.2.nonempty_presentation
        letI : IsClosedImmersion I.subschemeι := by infer_instance
        letI : IsClosedImmersion P.immersion := P.isClosedImmersion
        exact ⟨⟨P.ambientDimension, I.subschemeι ≫ P.immersion,
          by rw [Category.assoc, P.immersion_toBase]⟩⟩
      haveI : Smooth ((Over.mk (I.subschemeι ≫ fY) : Over (Spec (CommRingCat.of ℂ))).hom) :=
        SmoothOfRelativeDimension.smooth (n := d - 1) (f := I.subschemeι ≫ fY)
      haveI : IsProjective ((Over.mk (I.subschemeι ≫ fY) : Over (Spec (CommRingCat.of ℂ))).hom) := hPD
      haveI : Smooth ((Over.mk fY : Over (Spec (CommRingCat.of ℂ))).hom) :=
        SmoothOfRelativeDimension.smooth (n := d) (f := fY)
      haveI : IsProjective ((Over.mk fY : Over (Spec (CommRingCat.of ℂ))).hom) := hY.2
      refine hodgeShift_to_twistShift _ _ _ _ _ ?_
      exact divisorGysinNat_hodgeShift d hd fY hY I hCart n hn

end HodgeAtoms
