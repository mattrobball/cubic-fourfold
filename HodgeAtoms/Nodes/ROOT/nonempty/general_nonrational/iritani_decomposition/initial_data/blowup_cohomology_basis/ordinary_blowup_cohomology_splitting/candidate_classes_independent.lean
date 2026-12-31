module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child3
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child5
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child6
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

/-- For every smooth connected projective complex variety `X` of relative dimension `n`,
and every smooth connected closed subvariety `Z ⊂ X` of complex codimension `r ≥ 2`,
let `φ : X̃ = Bl_Z X → X` be the blow-up, `D` its exceptional divisor, `j : D → X̃` and
`π : D → Z` the projections, and `p = c₁(O_D(1))`. For every pair of homogeneous
`ℂ`-bases of `H*(X(ℂ); ℂ)` and `H*(Z(ℂ); ℂ)`, the classes `φ* φ_X,i` together with
`j_*(p^ℓ ∪ π* φ_Z,m)` for `0 ≤ ℓ ≤ r - 2` are `ℂ`-linearly independent in
`H*(X̃(ℂ); ℂ)`.

`O_D(1)` is the dual of the pullback along `j` of `O(D)`, and `O(D)` is the dual of
the exceptional ideal sheaf. `j_*` is the complex-coefficient Gysin of real
codimension 2 on the underlying real manifolds of `D(ℂ)` and `X̃(ℂ)`. The real chart
dimension `2 * (n - 1)` is not reused as a complex chart dimension. The blow-up chart
is indexed by `2 * (n - 1 + 1)`, the real dimension `2 * n` written so it matches the
Gysin target of a source of complex dimension `n - 1`.

Source: Iritani, Quantum cohomology of blowups, arXiv:2307.13555v3. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent"]
lemma candidate_classes_independent
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    [IsGrothendieckProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n) (hI : I ≠ ⊥)
    {ιX ιZ : Type} (degX : ιX → ℕ) (degZ : ιZ → ℕ)
    (cX : (i : ιX) → (TopCat.of (ComplexPoint (Over.mk fX))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (degX i))
    (cZ : (m : ιZ) → (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (degZ m))
    (hXind : LinearIndependent ℂ (fun i =>
      DirectSum.lof ℂ ℕ (fun k => (TopCat.of (ComplexPoint (Over.mk fX))).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) (degX i) (cX i)))
    (hXspan : Submodule.span ℂ (Set.range (fun i =>
      DirectSum.lof ℂ ℕ (fun k => (TopCat.of (ComplexPoint (Over.mk fX))).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) (degX i) (cX i))) = ⊤)
    (hZind : LinearIndependent ℂ (fun m =>
      DirectSum.lof ℂ ℕ (fun k =>
        (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) (degZ m) (cZ m)))
    (hZspan : Submodule.span ℂ (Set.range (fun m =>
      DirectSum.lof ℂ ℕ (fun k =>
        (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ fX)))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) (degZ m) (cZ m))) = ⊤)
    (hT2D : T2Space (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (hSCD : SecondCountableTopology (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (hCompactD : CompactSpace (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (chartD : ChartedSpace (Fin (2 * (n - 1)) → ℝ) (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (oD : @TauCeti.HomologicalOrientation (ComplexPoint (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))) (Fin (2 * (n - 1)) → ℝ)
      inferInstance hT2D inferInstance inferInstance inferInstance chartD
      (2 * (n - 1)))
    (hT2B : T2Space (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))))
    (hCompactB : CompactSpace (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))))
    (chartB : ChartedSpace (Fin (2 * (n - 1 + 1)) → ℝ)
      (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))))
    (oB : @TauCeti.HomologicalOrientation (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))) (Fin (2 * (n - 1 + 1)) → ℝ)
      inferInstance hT2B inferInstance inferInstance inferInstance chartB (2 * (n - 1 + 1))) :
    let _hr := hr
    let _hI := hI
    let _hXind := hXind
    let _hXspan := hXspan
    let _hZind := hZind
    let _hZspan := hZspan
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YD : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ fX)
    let φOver : YB ⟶ YX := Over.homMk I.blowUpπ rfl
    let jOver : YD ⟶ YB :=
      Over.homMk I.exceptionalDivisor.subschemeι (by
        dsimp [YB, YD])
    let πSch : I.exceptionalDivisor.subscheme ⟶ I.subscheme :=
      (I.comapIso I.blowUpπ).hom ≫ CategoryTheory.Limits.pullback.snd I.blowUpπ I.subschemeι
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
    let p : TD.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      ordinaryExceptionalHyperplaneClass fX n r I hrn hT2D hSCD
    let pPow : (k : ℕ) → TD.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * k) :=
      fun k => Nat.rec
        (motive := fun k =>
          TD.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * k))
        ((TD.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
          (TD.constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ))))
        (fun t prev =>
          TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
            (2 * t) 2 (2 * (t + 1)) (by rw [Nat.mul_succ]) prev p)
        k
    let HBl : ℕ → Type := fun d =>
      TB.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d
    let family : ιX ⊕ (Fin (r - 1) × ιZ) → (⨁ k, HBl k) :=
      Sum.elim
        (fun i => DirectSum.lof ℂ ℕ HBl (degX i)
          (TopCat.singularCohomologyMap φTop (degX i) (cX i)))
        (fun a =>
          let ℓ : Fin (r - 1) := a.1
          let m : ιZ := a.2
          let degIn := 2 * ℓ.val + degZ m
          DirectSum.lof ℂ ℕ HBl (degIn + 2)
            ((@bettiOrientedGysinPushforward ℂ _ (2 * (n - 1)) (2 * (n - 1 + 1))
                (ComplexPoint YD) (ComplexPoint YB)
                inferInstance hT2D chartD hCompactD inferInstance hT2B chartB hCompactB
                oD oB jTop degIn (degIn + 2) (by omega))
              (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
                (2 * ℓ.val) (degZ m) degIn rfl (pPow ℓ.val)
                (TopCat.singularCohomologyMap πTop (degZ m) (cZ m)))))
    LinearIndependent ℂ family := by
  have hleftside := candidatePullbackExceptionalSpanDisjoint
    fX n r I hr hrn hI degX degZ cX cZ hXind hXspan hZind hZspan
    hT2D hSCD hCompactD chartD oD hT2B hCompactB chartB oB
  rcases hleftside with ⟨hleft, hdisjoint⟩
  have hexceptional := candidateExceptionalClassesIndependent
    fX n r I hr hrn hI degX degZ cX cZ hXind hXspan hZind hZspan
    hT2D hSCD hCompactD chartD oD hT2B hCompactB chartB oB
  exact LinearIndependent.sum_type hleft hexceptional hdisjoint

end HodgeAtoms
