module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.blowup_pullback_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.pair_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.pullback_injective_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.signed_self_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.square_chase
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Hironaka.Scheme.Smooth.ExceptionalDivisor
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.RingTheory.GradedAlgebra.FiniteType
import TauCeti.Topology.Algebra.ConstMulAction

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open scoped BigOperators

namespace HodgeAtoms

/-- For every smooth connected projective complex variety `X` of relative dimension `n` and every
smooth connected closed subvariety `Z ⊂ X` of codimension `r ≥ 2`, let `φ : X̃ = Bl_Z X → X` be the
blow-up, `D` its exceptional divisor, `j : D → X̃` the inclusion, `π : D → Z` the projection, and
`p = c₁(O_D(1))` the rational first Chern class. Singular cohomology is rational cohomology of the
complex points; groups in negative degree are the zero module, and Tate twists do not change the
underlying `ℚ`-module. For every integer `k` the map
`(α, (β_l)) ↦ φ*α + Σ_{l=0}^{r-2} j_*(p^l ∪ π*β_l)` is a bijection
`H^k(X;ℚ) ⊕ ⨁_l H^{k-2l-2}(Z;ℚ) → H^k(X̃;ℚ)`. For `k < 0` this is the zero linear map
between zero modules, using the degree convention of `complexOrientedGysinPushforward`.

`j_*` is the complex-oriented Gysin pushforward of real codimension 2 along `j(ℂ)`, for the given
real charts and homological orientations of `D(ℂ)` and `X̃(ℂ)`. `p^0 ∪ γ` is `γ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1"]
theorem underlying_q_bijection_v1
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    [IsProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (hcodim : topologicalKrullDim X = topologicalKrullDim I.subscheme + r)
    (hT2D : T2Space (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (hSCD : SecondCountableTopology (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (hCompactD : CompactSpace (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (chartD : ChartedSpace (Fin (2 * (n - 1)) → ℝ) (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (oD : @TauCeti.HomologicalOrientation
      (ComplexPoint (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))
      (Fin (2 * (n - 1)) → ℝ)
      inferInstance hT2D inferInstance inferInstance inferInstance chartD
      (2 * (n - 1)))
    (hT2B : T2Space (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))))
    (hCompactB : CompactSpace (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))))
    (chartB : ChartedSpace (Fin (2 * (n - 1 + 1)) → ℝ)
      (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))))
    (oB : @TauCeti.HomologicalOrientation
      (ComplexPoint (Over.mk (I.blowUpπ ≫ fX)))
      (Fin (2 * (n - 1 + 1)) → ℝ)
      inferInstance hT2B inferInstance inferInstance inferInstance chartB
      (2 * (n - 1 + 1)))
    (k : ℤ) :
    let _hr := hr
    let _hcodim := hcodim
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YD : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ fX)
    let φOver : YB ⟶ YX := Over.homMk I.blowUpπ rfl
    let ιOver : YZ ⟶ YX := Over.homMk I.subschemeι rfl
    let jOver : YD ⟶ YB :=
      Over.homMk I.exceptionalDivisor.subschemeι (by dsimp [YB, YD])
    let πSch : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
      (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι
    let πOver : YD ⟶ YZ := Over.homMk πSch (by
      dsimp [YZ, YD]
      have hπ : πSch ≫ I.subschemeι =
          I.exceptionalDivisor.subschemeι ≫ I.blowUpπ := by
        simp [πSch, Scheme.IdealSheafData.exceptionalDivisor]
      calc
        πSch ≫ (I.subschemeι ≫ fX) = (πSch ≫ I.subschemeι) ≫ fX := (Category.assoc _ _ _).symm
        _ = (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ) ≫ fX := by rw [hπ]
        _ = I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX := rfl)
    let TX := TopCat.of (ComplexPoint YX)
    let TZ := TopCat.of (ComplexPoint YZ)
    let TD := TopCat.of (ComplexPoint YD)
    let TB := TopCat.of (ComplexPoint YB)
    let φTop : TB ⟶ TX := TopCat.ofHom (Point.continuousMap φOver)
    let jTop : TD ⟶ TB := TopCat.ofHom (Point.continuousMap jOver)
    let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
    let E := I.exceptionalDivisor
    let hInv : E.IsInvertible := Scheme.IdealSheafData.blowUp.isInvertible_comap_π I
    let hCart : E.IsEffectiveCartier :=
      (E.isEffectiveCartier_iff).2 (fun x => by
        obtain ⟨U, hxU, g, hg, hspan⟩ := hInv x
        refine ⟨U, hxU, g, ?_, hspan⟩
        rw [isSMulRegular_iff_right_eq_zero_of_smul]
        intro y hy
        exact (mem_nonZeroDivisors_iff.mp hg).1 y (by simpa [smul_eq_mul] using hy))
    let OmD := Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf hCart
    let OD := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual OmD
    let jSch := I.exceptionalDivisor.subschemeι
    let Om1 := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback jSch).obj OD
    let O1 := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual Om1
    let p : Cohomology ℚ TD 2 :=
      have : SmoothOfRelativeDimension (n - 1) YD.hom :=
        AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
      have : T2Space (ComplexPoint YD) := hT2D
      have : SecondCountableTopology (ComplexPoint YD) := hSCD
      (integralToRationalCohomology TD 2)
        (algebraicLineBundleFirstChernClass YD (n - 1) O1)
    let pPow : ∀ t : ℕ, Cohomology ℚ TD (2 * (t + 1)) :=
      fun t => Nat.rec
        (motive := fun t => Cohomology ℚ TD (2 * (t + 1)))
        p
        (fun s prev => rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 prev p)
        t
    let nD : ℕ := 2 * (n - 1)
    let nB : ℕ := 2 * (n - 1 + 1)
    letI : T2Space (ComplexPoint YD) := hT2D
    letI : CompactSpace (ComplexPoint YD) := hCompactD
    letI : ChartedSpace (Fin nD → ℝ) (ComplexPoint YD) := chartD
    letI : T2Space (ComplexPoint YB) := hT2B
    letI : CompactSpace (ComplexPoint YB) := hCompactB
    letI : ChartedSpace (Fin nB → ℝ) (ComplexPoint YB) := chartB
    (match k with
    | .ofNat deg =>
        let domain :=
          (Cohomology ℚ TX deg : Type) ×
            (Π l : Fin (r - 1),
              if _h : 2 * l.val + 2 ≤ deg then
                (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type)
              else
                PUnit)
        let gysin (hdeg : 2 ≤ deg) (γ : Cohomology ℚ TD (deg - 2)) :
            (Cohomology ℚ TB deg : Type) :=
          Eq.mp (by
            have hm : (0 : ℤ) ≤ (deg - 2 : ℤ) := by
              have := hdeg
              omega
            have htarget :
                (0 : ℤ) ≤ (deg - 2 : ℤ) - (((nD : ℕ) : ℤ) - ((nB : ℕ) : ℤ)) := by
              dsimp [nD, nB]
              omega
            have hout :
                (((deg - 2 : ℤ) - (((nD : ℕ) : ℤ) - ((nB : ℕ) : ℤ))).toNat) = deg := by
              dsimp [nD, nB]
              omega
            simp only [dite_eq_left htarget, hout, TB])
            (complexOrientedGysinPushforward ℚ nD nB (ComplexPoint YD) (ComplexPoint YB)
              oD oB jTop (deg - 2 : ℤ)
              (Eq.mp (by
                have hm : (0 : ℤ) ≤ (deg - 2 : ℤ) := by
                  have := hdeg
                  omega
                have hin : ((deg - 2 : ℤ).toNat) = deg - 2 := by omega
                simp only [dite_eq_left hm, hin, TD]) γ))
        let term (l : Fin (r - 1))
            (βs : Π l : Fin (r - 1),
              if _h : 2 * l.val + 2 ≤ deg then
                (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type)
              else
                PUnit) : Cohomology ℚ TB deg :=
          if h : 2 * l.val + 2 ≤ deg then
            let d := deg - 2 * l.val - 2
            let β : Cohomology ℚ TZ d := Eq.mp (dite_eq_left h) (βs l)
            let βD : Cohomology ℚ TD d := cohomologyMap ℚ d πTop β
            let classOnD : Cohomology ℚ TD (deg - 2) :=
              if hl : l.val = 0 then
                Eq.mp (by
                  have hd : d = deg - 2 := by dsimp [d]; omega
                  rw [hd]) βD
              else
                let pow : Cohomology ℚ TD (2 * l.val) :=
                  Eq.mp (by
                    have hl0 : 1 ≤ l.val := by omega
                    have : 2 * ((l.val - 1) + 1) = 2 * l.val := by omega
                    exact congrArg (fun j => (Cohomology ℚ TD j : Type)) this) (pPow (l.val - 1))
                Eq.mp (by
                  have hcup : 2 * l.val + d = deg - 2 := by dsimp [d]; omega
                  exact congrArg (fun j => (Cohomology ℚ TD j : Type)) hcup)
                  (rationalCohomologyCupOnHC TD (2 * l.val) d pow βD)
            gysin (by omega) classOnD
          else
            0
        Function.Bijective (fun p : domain =>
          cohomologyMap ℚ deg φTop p.1 + ∑ l : Fin (r - 1), term l p.2)
    | .negSucc t =>
        let domain :=
          ((if _h : 0 ≤ Int.negSucc t then
              Cohomology ℚ TX (Int.negSucc t).toNat
            else ModuleCat.of ℚ PUnit : ModuleCat ℚ) : Type) ×
            (Π l : Fin (r - 1),
              ((if _h : 0 ≤ Int.negSucc t - 2 * (l.val : ℤ) - 2 then
                  Cohomology ℚ TZ (Int.negSucc t - 2 * (l.val : ℤ) - 2).toNat
                else ModuleCat.of ℚ PUnit : ModuleCat ℚ) : Type))
        let target :=
          ((if _h : 0 ≤ Int.negSucc t then
              Cohomology ℚ TB (Int.negSucc t).toNat
            else ModuleCat.of ℚ PUnit : ModuleCat ℚ) : Type)
        Function.Bijective (0 : domain →ₗ[ℚ] target)) ∧
      Set.range (Point.map jOver) = (Point.map φOver) ⁻¹' Set.range (Point.map ιOver) := by
  intro _hr' _hcodim' YX YZ YD YB φOver ιOver jOver πSch πOver TX TZ TD TB φTop jTop πTop
    E hInv hCart OmD OD jSch Om1 O1 p pPow nD nB
  have hOverSq : πOver ≫ ιOver = jOver ≫ φOver := by
    apply Over.OverMorphism.ext
    change πSch ≫ I.subschemeι = I.exceptionalDivisor.subschemeι ≫ I.blowUpπ
    simp [πSch, Scheme.IdealSheafData.exceptionalDivisor]
  let ιTop : TZ ⟶ TX := TopCat.ofHom (Point.continuousMap ιOver)
  have hTopSq : πTop ≫ ιTop = jTop ≫ φTop := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun g => z ≫ g) hOverSq).trans (Category.assoc _ _ _).symm)
  have hrange : Set.range (Point.map jOver) =
      (Point.map φOver) ⁻¹' Set.range (Point.map ιOver) := by
    ext b
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨Point.map πOver d, (Category.assoc _ _ _).trans
        ((congrArg (fun g => d ≫ g) hOverSq).trans (Category.assoc _ _ _).symm)⟩
    · rintro ⟨z, hz⟩
      have hz' : z.left ≫ I.subschemeι = b.left ≫ I.blowUpπ :=
        congrArg (fun g => g.left) hz
      let l := pullback.lift b.left z.left hz'.symm ≫ (I.comapIso I.blowUpπ).inv
      have hl : l ≫ I.exceptionalDivisor.subschemeι = b.left := by
        simp [l, Scheme.IdealSheafData.exceptionalDivisor,
          ← Scheme.IdealSheafData.comapIso_hom_fst]
      refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl⟩
      have hb : b.left ≫ I.blowUpπ ≫ fX = 𝟙 _ := by simpa [YB] using Over.w b
      exact (Category.assoc l _ _).symm.trans
        ((congrArg (fun g => g ≫ I.blowUpπ ≫ fX) hl).trans hb)
  refine ⟨?_, hrange⟩
  have hjClosed : IsClosedImmersion jOver.left := by
    change IsClosedImmersion I.exceptionalDivisor.subschemeι
    infer_instance
  have hιClosed : IsClosedImmersion ιOver.left := by
    change IsClosedImmersion I.subschemeι
    infer_instance
  have hιEmb : Topology.IsEmbedding ιTop :=
    (ComplexPoint.isClosedEmbedding_map_of_closedImmersion ιOver).isEmbedding
  have hjEmb : Topology.IsEmbedding jTop :=
    (ComplexPoint.isClosedEmbedding_map_of_closedImmersion jOver).isEmbedding
  have hXs : Smooth fX := SmoothOfRelativeDimension.smooth n fX
  have hZs : Smooth (I.subschemeι ≫ fX) := SmoothOfRelativeDimension.smooth (n - r) _
  have hXc : _root_.IsConnected (Set.univ : Set X) := isConnected_univ
  have hZc : _root_.IsConnected (Set.univ : Set I.subscheme) := isConnected_univ
  have hblow : IsBlowUp I φOver.left := Scheme.IdealSheafData.blowUp.isBlowUp I
  let blowdown : TopPair.ofSubset (φTop ⁻¹' Set.range ιTop) ⟶ TopPair.ofSubset (Set.range ιTop) :=
    TopPair.ofHom φTop
      (TopCat.ofHom
        { toFun := fun b => ⟨Point.map φOver b.1, b.2⟩
          continuous_toFun :=
            ((Point.continuousMap φOver).continuous.comp
              continuous_subtypeVal).subtype_mk (fun b => b.2) })
  have hrel : ∀ m : ℕ, Function.Bijective (relativeCohomologyMap ℚ m blowdown) := fun m =>
    relative_pair_cohomology (B := YB) (X := YX) φOver I hXs hXc ‹_› hZs hZc r hr hcodim hblow
      (Int.ofNat m)
  have hlift : ∀ (deg : ℕ) (y : Cohomology ℚ TB deg) (γ : Cohomology ℚ TZ deg),
      cohomologyMap ℚ deg jTop y = cohomologyMap ℚ deg πTop γ →
        ∃ a : Cohomology ℚ TX deg, cohomologyMap ℚ deg φTop a = y := fun deg y γ h =>
    embedded_square_cohomology_lift ιTop jTop φTop πTop hιEmb hjEmb hTopSq hrange blowdown rfl
      hrel deg y γ h
  have hφInj : ∀ deg : ℕ, Function.Injective (cohomologyMap ℚ deg φTop) := fun deg =>
    cohomologyMap_injective_of_tauCeti φTop deg
      (blowup_pullback_injective (B := YB) (X := YX) φOver I hXs hXc ‹_› hZs hZc r hr hcodim
        hblow (Int.ofNat deg))
  have hsqCoh : ∀ (deg : ℕ) (a : Cohomology ℚ TX deg),
      cohomologyMap ℚ deg jTop (cohomologyMap ℚ deg φTop a) =
        cohomologyMap ℚ deg πTop (cohomologyMap ℚ deg ιTop a) := fun deg a => by
    have h₁ := LinearMap.congr_fun (cohomologyMap_comp ℚ deg jTop φTop) a
    have h₂ := LinearMap.congr_fun (cohomologyMap_comp ℚ deg πTop ιTop) a
    rw [hTopSq] at h₂
    exact h₁.symm.trans h₂
  cases k with
  | ofNat deg =>
    obtain ⟨s, hs, hG⟩ := blowup_signed_self_intersection fX n r I hr hrn hcodim hT2D hSCD
      hCompactD chartD oD hT2B hCompactB chartB oB
    have hPd := blowup_exceptional_power_basis fX n r I hr hrn hcodim hT2D hSCD deg
    have finish : ∀ {C : Type} (term : Fin (r - 1) → C → Cohomology ℚ TB deg)
        (qterm : Fin (r - 1) → C → Cohomology ℚ TD deg),
        (∀ l c, cohomologyMap ℚ deg jTop (term l c) = s • qterm l c) →
        Function.Bijective (fun c : (Cohomology ℚ TZ deg : Type) × C =>
          cohomologyMap ℚ deg πTop c.1 + ∑ l, qterm l c.2) →
        Function.Bijective (fun p : (Cohomology ℚ TX deg : Type) × C =>
          cohomologyMap ℚ deg φTop p.1 + ∑ l, term l p.2) := by
      intro C term qterm hterm hbasis
      exact blowup_square_chase (K := ℚ)
        (cohomologyMap ℚ deg φTop).toAddMonoidHom (cohomologyMap ℚ deg ιTop).toAddMonoidHom
        (cohomologyMap ℚ deg jTop).toAddMonoidHom (cohomologyMap ℚ deg πTop)
        (fun c => ∑ l, term l c) (fun c => ∑ l, qterm l c) s hs (hφInj deg) (hsqCoh deg)
        (hlift deg) hbasis (fun c => by
          change cohomologyMap ℚ deg jTop (∑ l, term l c) = s • ∑ l, qterm l c
          rw [map_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun l _ => hterm l c)
    exact finish _ _ (hG deg) hPd
  | negSucc t =>
    have hneg : ¬ (0 : ℤ) ≤ Int.negSucc t := by omega
    have hnegl : ∀ l : Fin (r - 1), ¬ (0 : ℤ) ≤ Int.negSucc t - 2 * (l.val : ℤ) - 2 := by
      intro l
      omega
    have hsubT : ∀ T : TopCat.{0}, Subsingleton
        ((if _h : 0 ≤ Int.negSucc t then Cohomology ℚ T (Int.negSucc t).toNat
          else ModuleCat.of ℚ PUnit : ModuleCat ℚ) : Type) := fun T => by
      rw [dite_eq_right hneg]
      infer_instance
    have hsubl : ∀ l : Fin (r - 1), Subsingleton
        ((if _h : 0 ≤ Int.negSucc t - 2 * (l.val : ℤ) - 2 then
            Cohomology ℚ TZ (Int.negSucc t - 2 * (l.val : ℤ) - 2).toNat
          else ModuleCat.of ℚ PUnit : ModuleCat ℚ) : Type) := fun l => by
      rw [dite_eq_right (hnegl l)]
      infer_instance
    have := hsubT TX
    have := hsubT TB
    have := hsubl
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end HodgeAtoms
