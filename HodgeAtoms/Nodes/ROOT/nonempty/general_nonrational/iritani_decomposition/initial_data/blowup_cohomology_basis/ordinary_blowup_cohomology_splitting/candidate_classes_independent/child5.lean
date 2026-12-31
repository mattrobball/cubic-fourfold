module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child3
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
import TauCeti.AlgebraicTopology.Cohomology.Cap.Associativity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.singular_cap_cohomology_model_comparison
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child5.candidateExceptional_selfIntersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child5.candidateExceptionalProjectiveBundle_independent

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

/-- The exceptional Gysin family in the blow-up construction is linearly independent. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child5"]
lemma candidateExceptionalClassesIndependent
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
      (singularCohomologyCupPower TD p).1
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
    LinearIndependent ℂ (fun a : Fin (r - 1) × ιZ => family (Sum.inr a)) := by
  intro _hr _hI _hXind _hXspan _hZind _hZspan YX YZ YD YB φOver jOver πSch πOver
    TX TZ TD TB φTop jTop πTop p pPow HBl family
  obtain ⟨ε, hε, hself⟩ :=
    candidateExceptional_selfIntersection fX n r I hr hrn hI degZ cZ
      hT2D hSCD hCompactD chartD oD hT2B hCompactB chartB oB
  have hPB := candidateExceptionalProjectiveBundle_independent fX n r I hr hrn hI
    degZ cZ hZind hT2D hSCD
  set HD : ℕ → Type := fun k =>
    TD.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k with hHD
  set qfam : Fin (r - 1) × ιZ → (⨁ k, HD k) := fun a =>
    DirectSum.lof ℂ ℕ HD (2 * a.1.val + degZ a.2 + 2)
      (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
        (2 * (a.1.val + 1)) (degZ a.2) (2 * a.1.val + degZ a.2 + 2) (by omega)
        (pPow (a.1.val + 1))
        (TopCat.singularCohomologyMap πTop (degZ a.2) (cZ a.2))) with hqfam
  have hPB' : LinearIndependent ℂ qfam := hPB
  set Rmap : (⨁ k, HBl k) →ₗ[ℂ] (⨁ k, HD k) :=
    DirectSum.lmap (fun k => (TopCat.singularCohomologyMap jTop k).hom) with hRmap
  have hR : ∀ a : Fin (r - 1) × ιZ, Rmap (family (Sum.inr a)) = ε • qfam a := by
    rintro ⟨ℓ, m⟩
    set G : TB.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        (2 * ℓ.val + degZ m + 2) :=
      (@bettiOrientedGysinPushforward ℂ _ (2 * (n - 1)) (2 * (n - 1 + 1))
          (ComplexPoint YD) (ComplexPoint YB)
          inferInstance hT2D chartD hCompactD inferInstance hT2B chartB hCompactB
          oD oB jTop (2 * ℓ.val + degZ m) (2 * ℓ.val + degZ m + 2) (by omega))
        (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
          (2 * ℓ.val) (degZ m) (2 * ℓ.val + degZ m) rfl (pPow ℓ.val)
          (TopCat.singularCohomologyMap πTop (degZ m) (cZ m))) with hG
    have hfam : family (Sum.inr (ℓ, m)) =
        DirectSum.lof ℂ ℕ HBl (2 * ℓ.val + degZ m + 2) G := rfl
    have hq : qfam (ℓ, m) = DirectSum.lof ℂ ℕ HD (2 * ℓ.val + degZ m + 2)
        (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
          (2 * (ℓ.val + 1)) (degZ m) (2 * ℓ.val + degZ m + 2) (by omega)
          (pPow (ℓ.val + 1))
          (TopCat.singularCohomologyMap πTop (degZ m) (cZ m))) := rfl
    have hself' : TopCat.singularCohomologyMap jTop (2 * ℓ.val + degZ m + 2) G =
        ε • (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
          (2 * (ℓ.val + 1)) (degZ m) (2 * ℓ.val + degZ m + 2) (by omega)
          (pPow (ℓ.val + 1))
          (TopCat.singularCohomologyMap πTop (degZ m) (cZ m))) := hself ℓ m
    rw [hfam, hq, hRmap, DirectSum.lmap_lof]
    show DirectSum.lof ℂ ℕ HD (2 * ℓ.val + degZ m + 2)
        (TopCat.singularCohomologyMap jTop (2 * ℓ.val + degZ m + 2) G) =
      ε • DirectSum.lof ℂ ℕ HD (2 * ℓ.val + degZ m + 2)
        (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
          (2 * (ℓ.val + 1)) (degZ m) (2 * ℓ.val + degZ m + 2) (by omega)
          (pPow (ℓ.val + 1))
          (TopCat.singularCohomologyMap πTop (degZ m) (cZ m)))
    rw [hself']
    exact map_smul _ _ _
  refine linearIndependent_iff.mpr (fun g hg => ?_)
  have h0 : Rmap (Finsupp.linearCombination ℂ
      (fun a : Fin (r - 1) × ιZ => family (Sum.inr a)) g) = 0 := by
    rw [hg]
    exact map_zero Rmap
  have h0' : Finsupp.linearCombination ℂ
      (Rmap ∘ fun a : Fin (r - 1) × ιZ => family (Sum.inr a)) g = 0 := by
    rw [Finsupp.linearCombination_linear_comp]
    exact h0
  have hcomp : (Rmap ∘ fun a : Fin (r - 1) × ιZ => family (Sum.inr a)) =
      fun a => ε • qfam a := funext hR
  rw [hcomp] at h0'
  have hscaled : Finsupp.linearCombination ℂ (fun a => ε • qfam a) g =
      ε • Finsupp.linearCombination ℂ qfam g := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    simp only [Finsupp.sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_comm (g i) ε (qfam i)]
  rw [hscaled] at h0'
  have hcomb : Finsupp.linearCombination ℂ qfam g = 0 := by
    rcases smul_eq_zero.mp h0' with h | h
    · exact absurd h hε
    · exact h
  exact linearIndependent_iff.mp hPB' g hcomb

/-- Projection formula for the degree-two Betti Gysin pushforward: pushing forward
a cup product with a class pulled back from the target cups the pushed-forward class
with that target class. -/
theorem bettiDivisorGysin_projectionFormula
    (d : ℕ) (D X : Type) [TopologicalSpace D] [T2Space D]
    [ChartedSpace (Fin d → ℝ) D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin (d + 2) → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin (d + 2) → ℝ) (d + 2))
    (j : TopCat.of D ⟶ TopCat.of X) (a b : ℕ) (hab : a + b ≤ d)
    (α : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a)
    (β : (TopCat.of X).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b) :
    bettiOrientedGysinPushforward ℂ d (d + 2) D X oD oX j (a + b) ((a + 2) + b) (by omega)
        ((TopCat.of D).singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
          a b (a + b) rfl α (TopCat.singularCohomologyMap j b β)) =
      (TopCat.of X).singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
        (a + 2) b ((a + 2) + b) rfl
        (bettiOrientedGysinPushforward ℂ d (d + 2) D X oD oX j a (a + 2) (by omega) α) β := by
  set γ : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (a + b) :=
    (TopCat.of D).singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
      a b (a + b) rfl α (TopCat.singularCohomologyMap j b β) with hγ
  have ha : a ≤ d := by omega
  have hqD : b + (d - (a + b)) = d - a := by omega
  have assoc : ∀ (Y : TopCat.{0}) {p q r m n : ℕ} (hp : p + m = n) (hq : q + r = m)
      (α' : Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p)
      (β' : Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q),
      Y.singularCap ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
          p m n hp α' ≫
        Y.singularCap ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
          q r m hq β' =
        Y.singularCap ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
          (p + q) r n (by omega)
          (Y.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
            p q (p + q) rfl α' β') := by
    intro Y p q r m n hp hq α' β'
    have h := TopCat.singularCap_assoc Y ℂ hp hq α' β'
    rwa [← MonoidalCategory.unitors_equal] at h
  have charα := bettiDivisorGysin_cap d (d + 2) D X oD oX j rfl a ha α
  have charγ := bettiDivisorGysin_cap d (d + 2) D X oD oX j rfl (a + b) hab γ
  have castlemma : ∀ t (ht : (a + b) + 2 = t),
      (complexCoefficientCap (TopCat.of X) t (d - (a + b)) (d + 2) (by omega)
        (bettiOrientedGysinPushforward ℂ d (d + 2) D X oD oX j (a + b) t (by omega) γ)).hom
          (coefficientFundamentalClass ℂ (d + 2) X oX) =
      (complexCoefficientCap (TopCat.of X) ((a + b) + 2) (d - (a + b)) (d + 2) (by omega)
        (bettiOrientedGysinPushforward ℂ d (d + 2) D X oD oX j (a + b) ((a + b) + 2)
          (by omega) γ)).hom
          (coefficientFundamentalClass ℂ (d + 2) X oX) := by
    intro t ht
    subst ht
    rfl
  have assocD : (complexCoefficientCap (TopCat.of D) b (d - (a + b)) (d - a) hqD
        (TopCat.singularCohomologyMap j b β)).hom
      ((complexCoefficientCap (TopCat.of D) a (d - a) d (Nat.add_sub_cancel' ha) α).hom
        (coefficientFundamentalClass ℂ d D oD)) =
      (complexCoefficientCap (TopCat.of D) (a + b) (d - (a + b)) d (by omega) γ).hom
        (coefficientFundamentalClass ℂ d D oD) := by
    have h := ConcreteCategory.congr_hom
      (assoc (TopCat.of D) (Nat.add_sub_cancel' ha) hqD α
        (TopCat.singularCohomologyMap j b β))
      (coefficientFundamentalClass ℂ d D oD)
    exact h
  have natapp : homologyMap ℂ (d - (a + b)) j
        ((complexCoefficientCap (TopCat.of D) b (d - (a + b)) (d - a) hqD
          (TopCat.singularCohomologyMap j b β)).hom
          ((complexCoefficientCap (TopCat.of D) a (d - a) d (Nat.add_sub_cancel' ha) α).hom
            (coefficientFundamentalClass ℂ d D oD))) =
      (complexCoefficientCap (TopCat.of X) b (d - (a + b)) (d - a) hqD β).hom
        (homologyMap ℂ (d - a) j
          ((complexCoefficientCap (TopCat.of D) a (d - a) d (Nat.add_sub_cancel' ha) α).hom
            (coefficientFundamentalClass ℂ d D oD))) := by
    have h := ConcreteCategory.congr_hom
      (TopCat.singularCap_naturality j ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
        ((λ_ (ModuleCat.of ℂ ℂ)).hom) b (d - (a + b)) (d - a) hqD β)
      ((complexCoefficientCap (TopCat.of D) a (d - a) d (Nat.add_sub_cancel' ha) α).hom
        (coefficientFundamentalClass ℂ d D oD))
    exact h
  have assocX : (complexCoefficientCap (TopCat.of X) b (d - (a + b)) (d - a) hqD β).hom
        ((complexCoefficientCap (TopCat.of X) (a + 2) (d - a) (d + 2) (by omega)
          (bettiOrientedGysinPushforward ℂ d (d + 2) D X oD oX j a (a + 2) (by omega) α)).hom
            (coefficientFundamentalClass ℂ (d + 2) X oX)) =
      (complexCoefficientCap (TopCat.of X) ((a + 2) + b) (d - (a + b)) (d + 2) (by omega)
        ((TopCat.of X).singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
          (a + 2) b ((a + 2) + b) rfl
          (bettiOrientedGysinPushforward ℂ d (d + 2) D X oD oX j a (a + 2) (by omega) α) β)).hom
          (coefficientFundamentalClass ℂ (d + 2) X oX) := by
    have h := ConcreteCategory.congr_hom
      (assoc (TopCat.of X) (show (a + 2) + (d - a) = d + 2 by omega) hqD
        (bettiOrientedGysinPushforward ℂ d (d + 2) D X oD oX j a (a + 2) (by omega) α) β)
      (coefficientFundamentalClass ℂ (d + 2) X oX)
    exact h
  have hcap : (complexCoefficientCap (TopCat.of X) ((a + 2) + b) (d - (a + b)) (d + 2) (by omega)
        (bettiOrientedGysinPushforward ℂ d (d + 2) D X oD oX j (a + b) ((a + 2) + b)
          (by omega) γ)).hom
          (coefficientFundamentalClass ℂ (d + 2) X oX) =
      (complexCoefficientCap (TopCat.of X) ((a + 2) + b) (d - (a + b)) (d + 2) (by omega)
        ((TopCat.of X).singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
          (a + 2) b ((a + 2) + b) rfl
          (bettiOrientedGysinPushforward ℂ d (d + 2) D X oD oX j a (a + 2) (by omega) α) β)).hom
          (coefficientFundamentalClass ℂ (d + 2) X oX) := by
    calc (complexCoefficientCap (TopCat.of X) ((a + 2) + b) (d - (a + b)) (d + 2) (by omega)
            (bettiOrientedGysinPushforward ℂ d (d + 2) D X oD oX j (a + b) ((a + 2) + b)
              (by omega) γ)).hom
              (coefficientFundamentalClass ℂ (d + 2) X oX)
        = homologyMap ℂ (d - (a + b)) j
            ((complexCoefficientCap (TopCat.of D) (a + b) (d - (a + b)) d (by omega) γ).hom
              (coefficientFundamentalClass ℂ d D oD)) :=
          (castlemma ((a + 2) + b) (by omega)).trans charγ.symm
      _ = homologyMap ℂ (d - (a + b)) j
            ((complexCoefficientCap (TopCat.of D) b (d - (a + b)) (d - a) hqD
                (TopCat.singularCohomologyMap j b β)).hom
              ((complexCoefficientCap (TopCat.of D) a (d - a) d (Nat.add_sub_cancel' ha) α).hom
                (coefficientFundamentalClass ℂ d D oD))) :=
          congrArg (homologyMap ℂ (d - (a + b)) j) assocD.symm
      _ = (complexCoefficientCap (TopCat.of X) b (d - (a + b)) (d - a) hqD β).hom
            (homologyMap ℂ (d - a) j
              ((complexCoefficientCap (TopCat.of D) a (d - a) d (Nat.add_sub_cancel' ha) α).hom
                (coefficientFundamentalClass ℂ d D oD))) := natapp
      _ = (complexCoefficientCap (TopCat.of X) b (d - (a + b)) (d - a) hqD β).hom
            ((complexCoefficientCap (TopCat.of X) (a + 2) (d - a) (d + 2) (by omega)
                (bettiOrientedGysinPushforward ℂ d (d + 2) D X oD oX j a (a + 2)
                  (by omega) α)).hom
              (coefficientFundamentalClass ℂ (d + 2) X oX)) :=
          congrArg _ charα
      _ = (complexCoefficientCap (TopCat.of X) ((a + 2) + b) (d - (a + b)) (d + 2)
            (by omega)
            ((TopCat.of X).singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv)
              ((λ_ (ModuleCat.of ℂ ℂ)).hom) (a + 2) b ((a + 2) + b) rfl
              (bettiOrientedGysinPushforward ℂ d (d + 2) D X oD oX j a (a + 2)
                (by omega) α) β)).hom
            (coefficientFundamentalClass ℂ (d + 2) X oX) := assocX
  let Y := TopCat.of X
  let c := Classical.choose (betti_hc_cochain_comparison ℂ)
  let e := ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ)
    ((a + 2) + b)).mapIso (c Y)).toLinearEquiv
  have compare (n : ℕ) (hn : ((a + 2) + b) + (d - (a + b)) = n) (z : Homology ℂ Y n)
      (β' : Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ((a + 2) + b)) :
      (complexCoefficientCap Y ((a + 2) + b) (d - (a + b)) n hn β').hom z =
        standardCapCohomologyLinear ℂ Y ((a + 2) + b) (d - (a + b)) (e β')
          (cast (congrArg (fun i => (Homology ℂ Y i : Type)) hn.symm) z) := by
    subst n
    exact singularCapCohomologyModelComparison ℂ Y ((a + 2) + b) (d - (a + b)) β' z
  have hdeg : ((a + 2) + b) + (d - (a + b)) = d + 2 := by omega
  apply e.injective
  apply (capFundamentalClass_bijective ℂ (d + 2) X oX ((a + 2) + b) (d - (a + b)) hdeg).injective
  simp only [capFundamentalClass_standard]
  rw [← compare (d + 2) hdeg (coefficientFundamentalClass ℂ (d + 2) X oX),
    ← compare (d + 2) hdeg (coefficientFundamentalClass ℂ (d + 2) X oX)]
  exact hcap

end HodgeAtoms
