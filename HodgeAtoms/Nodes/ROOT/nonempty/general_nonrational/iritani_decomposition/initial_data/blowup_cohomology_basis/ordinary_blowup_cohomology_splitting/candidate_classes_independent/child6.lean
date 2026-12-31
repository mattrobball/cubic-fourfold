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
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1_zero
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child6_fundamental_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child6_exceptional_pushforward_vanishing

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

/-- Pullback along a map of compact oriented `n`-manifolds that sends the complex
fundamental class of the source to that of the target is injective in degree `p`
with complementary degree `q`: cap-product naturality pushes capped classes
forward, and Poincare duality on the target detects the class. -/
theorem singularCohomologyMap_injective_of_fundamentalClassMap
    (n : ℕ) (B X : Type) [TopologicalSpace B] [T2Space B]
    [ChartedSpace (Fin n → ℝ) B] [CompactSpace B]
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin n → ℝ) X] [CompactSpace X]
    (oB : TauCeti.HomologicalOrientation B (Fin n → ℝ) n)
    (oX : TauCeti.HomologicalOrientation X (Fin n → ℝ) n)
    (f : TopCat.of B ⟶ TopCat.of X)
    (hfund : (((singularHomologyFunctor (ModuleCat ℂ) n).obj
        (𝟙_ (ModuleCat ℂ))).map f).hom
        (oB.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℂ) =
      oX.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℂ)
    (p q : ℕ) (h : p + q = n)
    (α β : (TopCat.of X).singularCohomology (𝟙_ (ModuleCat ℂ)) ℂ
      (𝟙_ (ModuleCat ℂ)) p)
    (hab : TopCat.singularCohomologyMap f p α =
      TopCat.singularCohomologyMap f p β) :
    α = β := by
  have hbij := oX.bijective_singularCapLinearMap_fundamentalClassOver
    (Module.finrank_fin_fun ℝ) ℂ h
  apply hbij.injective
  have natα := TopCat.singularCapLinearMap_naturality (k := ℂ) f h
    (oB.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℂ) α
  have natβ := TopCat.singularCapLinearMap_naturality (k := ℂ) f h
    (oB.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℂ) β
  rw [hfund] at natα natβ
  rw [hab] at natα
  exact natα.symm.trans natβ

/-- The pullback family is independent and its span is disjoint from the exceptional Gysin span. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child6"]
lemma candidatePullbackExceptionalSpanDisjoint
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
    (LinearIndependent ℂ (fun i : ιX => family (Sum.inl i)) ∧
      Disjoint
        (Submodule.span ℂ (Set.range (fun i : ιX => family (Sum.inl i))))
        (Submodule.span ℂ
          (Set.range (fun a : Fin (r - 1) × ιZ => family (Sum.inr a))))) := by
  intro _hr _hI _hXind _hXspan _hZind _hZspan YX YZ YD YB φOver jOver πSch πOver TX TZ TD TB
    φTop jTop πTop p pPow HBl family
  letI := hT2D
  letI := chartD
  letI := hCompactD
  letI := hT2B
  letI := chartB
  letI := hCompactB
  obtain ⟨chartX, hT2X, hCompactX, oX, hfund⟩ :=
    candidatePullbackFundamentalComparison fX n r I hr hrn hI oB
  letI := chartX
  letI := hT2X
  letI := hCompactX
  have hvanishX : ∀ (k : ℕ), 2 * (n - 1 + 1) < k →
      ∀ c : TX.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k, c = 0 := by
    intro k hk c
    have h0 : CategoryTheory.Limits.IsZero (TX.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :=
      TauCeti.isZero_singularCohomology_of_compactSpace (ModuleCat.of ℂ ℂ)
        (ModuleCat.of ℂ ℂ) (Module.finrank_fin_fun ℝ) hk
    haveI : Subsingleton (TX.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) k) :=
      ModuleCat.subsingleton_of_isZero h0
    exact Subsingleton.elim c 0
  have hcomp : ∀ {ι : Type} {β : ℕ → Type} [∀ j, AddCommGroup (β j)] [∀ j, Module ℂ (β j)]
      (fam : ι → (⨁ j, β j)) (l : ι →₀ ℂ) (k : ℕ),
      (DirectSum.component ℂ ℕ β k) (Finsupp.linearCombination ℂ fam l) =
        ∑ i ∈ l.support, l i • (DirectSum.component ℂ ℕ β k) (fam i) := by
    intro ι β _ _ fam l k
    rw [Finsupp.linearCombination_apply]
    exact (map_sum (DirectSum.component ℂ ℕ β k) (fun i => l i • fam i) l.support).trans
      (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  have hcompNe : ∀ {β : ℕ → Type} [∀ j, AddCommGroup (β j)] [∀ j, Module ℂ (β j)]
      {j k : ℕ} (h : j ≠ k) (x : β j),
      (DirectSum.component ℂ ℕ β k) (DirectSum.lof ℂ ℕ β j x) = 0 := by
    intro β _ _ j k h x
    have h1 := LinearMap.congr_fun (DirectSum.component_comp_lof (R := ℂ) (M := β) k j) x
    simpa [h] using h1
  have hfamInl : ∀ i : ιX, family (Sum.inl i) =
      DirectSum.lof ℂ ℕ HBl (degX i) (TopCat.singularCohomologyMap φTop (degX i) (cX i)) :=
    fun i => rfl
  have hfamInr : ∀ a : Fin (r - 1) × ιZ, family (Sum.inr a) =
      DirectSum.lof ℂ ℕ HBl (2 * a.1.val + degZ a.2 + 2)
        ((@bettiOrientedGysinPushforward ℂ _ (2 * (n - 1)) (2 * (n - 1 + 1))
            (ComplexPoint YD) (ComplexPoint YB)
            inferInstance hT2D chartD hCompactD inferInstance hT2B chartB hCompactB
            oD oB jTop (2 * a.1.val + degZ a.2) (2 * a.1.val + degZ a.2 + 2) (by omega))
          (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
            (2 * a.1.val) (degZ a.2) (2 * a.1.val + degZ a.2) rfl (pPow a.1.val)
            (TopCat.singularCohomologyMap πTop (degZ a.2) (cZ a.2)))) :=
    fun a => rfl
  have hcompPull : ∀ (a : ιX →₀ ℂ) (k : ℕ),
      (DirectSum.component ℂ ℕ HBl k)
          (Finsupp.linearCombination ℂ (fun i : ιX => family (Sum.inl i)) a) =
        TopCat.singularCohomologyMap φTop k
          ((DirectSum.component ℂ ℕ (fun j => TX.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) k)
            (Finsupp.linearCombination ℂ (fun i : ιX =>
              DirectSum.lof ℂ ℕ (fun j => TX.singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) (degX i) (cX i)) a)) := by
    intro a k
    rw [hcomp, hcomp]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [hfamInl i]
    by_cases h : degX i = k
    · subst h
      rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
    · rw [hcompNe h, hcompNe h]
      simp
  have hhomcomp : ∀ (k : ℕ) (x : Homology ℂ TD k),
      homologyMap ℂ k φTop (homologyMap ℂ k jTop x) = homologyMap ℂ k (jTop ≫ φTop) x :=
    fun k x => LinearMap.congr_fun (homologyMap_comp ℂ k jTop φTop).symm x
  have hψpull : ∀ (k q : ℕ) (hk : k + q = 2 * (n - 1 + 1))
      (c : TX.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k),
      homologyMap ℂ q φTop (TB.singularCapLinearMap ℂ hk
          (coefficientFundamentalClass ℂ (2 * (n - 1 + 1)) (ComplexPoint YB) oB)
          (TopCat.singularCohomologyMap φTop k c)) =
        TX.singularCapLinearMap ℂ hk
          (coefficientFundamentalClass ℂ (2 * (n - 1 + 1)) (ComplexPoint YX) oX) c := by
    intro k q hk c
    have hnat := TopCat.singularCapLinearMap_naturality (k := ℂ) φTop hk
      (coefficientFundamentalClass ℂ (2 * (n - 1 + 1)) (ComplexPoint YB) oB) c
    have hfund' : (((singularHomologyFunctor (ModuleCat ℂ) (2 * (n - 1 + 1))).obj
        (𝟙_ (ModuleCat ℂ))).map φTop).hom
          (coefficientFundamentalClass ℂ (2 * (n - 1 + 1)) (ComplexPoint YB) oB) =
        coefficientFundamentalClass ℂ (2 * (n - 1 + 1)) (ComplexPoint YX) oX := hfund
    rw [hfund'] at hnat
    exact hnat
  have hψexc : ∀ (ℓ : Fin (r - 1)) (m : ιZ) (q : ℕ)
      (hk : 2 * ℓ.val + degZ m + 2 + q = 2 * (n - 1 + 1)),
      homologyMap ℂ q φTop (TB.singularCapLinearMap ℂ hk
          (coefficientFundamentalClass ℂ (2 * (n - 1 + 1)) (ComplexPoint YB) oB)
          ((@bettiOrientedGysinPushforward ℂ _ (2 * (n - 1)) (2 * (n - 1 + 1))
              (ComplexPoint YD) (ComplexPoint YB)
              inferInstance hT2D chartD hCompactD inferInstance hT2B chartB hCompactB
              oD oB jTop (2 * ℓ.val + degZ m) (2 * ℓ.val + degZ m + 2) (by omega))
            (TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
              (2 * ℓ.val) (degZ m) (2 * ℓ.val + degZ m) rfl (pPow ℓ.val)
              (TopCat.singularCohomologyMap πTop (degZ m) (cZ m))))) = 0 := by
    intro ℓ m q hk
    by_cases hdeg : 2 * ℓ.val + degZ m ≤ 2 * (n - 1)
    · have hq : q = 2 * (n - 1) - (2 * ℓ.val + degZ m) := by omega
      subst hq
      set α := TD.singularCup ℂ ((λ_ (ModuleCat.of ℂ ℂ)).inv) ((λ_ (ModuleCat.of ℂ ℂ)).hom)
        (2 * ℓ.val) (degZ m) (2 * ℓ.val + degZ m) rfl (pPow ℓ.val)
        (TopCat.singularCohomologyMap πTop (degZ m) (cZ m)) with hα
      set G := (@bettiOrientedGysinPushforward ℂ _ (2 * (n - 1)) (2 * (n - 1 + 1))
          (ComplexPoint YD) (ComplexPoint YB)
          inferInstance hT2D chartD hCompactD inferInstance hT2B chartB hCompactB
          oD oB jTop (2 * ℓ.val + degZ m) (2 * ℓ.val + degZ m + 2) (by omega)) α with hG
      have hcap : TB.singularCapLinearMap ℂ hk
            (coefficientFundamentalClass ℂ (2 * (n - 1 + 1)) (ComplexPoint YB) oB) G =
          (complexCoefficientCap TB (2 * ℓ.val + degZ m + 2)
            (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1 + 1)) hk G).hom
            (coefficientFundamentalClass ℂ (2 * (n - 1 + 1)) (ComplexPoint YB) oB) :=
        TopCat.singularCapLinearMap_apply TB ℂ hk _ _
      have hcapEq : (complexCoefficientCap TB (2 * ℓ.val + degZ m + 2)
            (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1 + 1)) hk G) =
          (complexCoefficientCap TB (2 * ℓ.val + degZ m + 2)
            (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1 + 1)) (by omega) G) :=
        congr_arg (fun h => complexCoefficientCap TB _ _ _ h G) (proof_irrel hk _)
      have hbc := bettiDivisorGysin_cap (2 * (n - 1)) (2 * (n - 1 + 1))
        (ComplexPoint YD) (ComplexPoint YB) oD oB jTop (by omega)
        (2 * ℓ.val + degZ m) hdeg α
      have hbc2 : (complexCoefficientCap TB (2 * ℓ.val + degZ m + 2)
            (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1 + 1)) hk G).hom
            (coefficientFundamentalClass ℂ (2 * (n - 1 + 1)) (ComplexPoint YB) oB) =
          homologyMap ℂ (2 * (n - 1) - (2 * ℓ.val + degZ m)) jTop
            ((complexCoefficientCap TD (2 * ℓ.val + degZ m)
              (2 * (n - 1) - (2 * ℓ.val + degZ m)) (2 * (n - 1))
              (Nat.add_sub_cancel' hdeg) α).hom
              (coefficientFundamentalClass ℂ (2 * (n - 1)) (ComplexPoint YD) oD)) := by
        rw [hcapEq]
        exact hbc.symm
      rw [hcap, hbc2, hhomcomp]
      exact exceptionalHomologyPushforwardVanishing fX n r I hr hrn degZ cZ hSCD oD ℓ m hdeg
    · push_neg at hdeg
      have hmap0 : (@bettiOrientedGysinPushforward ℂ _ (2 * (n - 1)) (2 * (n - 1 + 1))
            (ComplexPoint YD) (ComplexPoint YB)
            inferInstance hT2D chartD hCompactD inferInstance hT2B chartB hCompactB
            oD oB jTop (2 * ℓ.val + degZ m) (2 * ℓ.val + degZ m + 2) (by omega)) = 0 :=
        bettiDivisorGysin_eq_zero (2 * (n - 1)) (2 * (n - 1 + 1)) (ComplexPoint YD)
          (ComplexPoint YB) oD oB jTop (by omega) (2 * ℓ.val + degZ m) hdeg
      rw [hmap0]
      simp
  have hcapBij : ∀ (k q : ℕ) (hk : k + q = 2 * (n - 1 + 1)),
      Function.Bijective (TX.singularCapLinearMap ℂ hk
        (coefficientFundamentalClass ℂ (2 * (n - 1 + 1)) (ComplexPoint YX) oX)) := by
    intro k q hk
    exact oX.bijective_singularCapLinearMap_fundamentalClassOver
      (Module.finrank_fin_fun ℝ) ℂ hk
  have hφinj : ∀ (k q : ℕ) (hk : k + q = 2 * (n - 1 + 1))
      (α β : TX.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k),
      TopCat.singularCohomologyMap φTop k α = TopCat.singularCohomologyMap φTop k β →
        α = β := by
    intro k q hk α β hab
    exact singularCohomologyMap_injective_of_fundamentalClassMap (2 * (n - 1 + 1))
      (ComplexPoint YB) (ComplexPoint YX) oB oX φTop hfund k q hk α β hab
  have hindep : LinearIndependent ℂ (fun i : ιX => family (Sum.inl i)) := by
    rw [linearIndependent_iff] at hXind ⊢
    intro a ha
    apply hXind a
    apply DirectSum.ext
    intro k
    by_cases hk : k ≤ 2 * (n - 1 + 1)
    · have h0 : (DirectSum.component ℂ ℕ HBl k)
          (Finsupp.linearCombination ℂ (fun i : ιX => family (Sum.inl i)) a) = 0 := by
        rw [ha]
        exact map_zero _
      rw [hcompPull a k] at h0
      have hceq : (DirectSum.component ℂ ℕ (fun j => TX.singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) k)
          (Finsupp.linearCombination ℂ (fun i : ιX =>
            DirectSum.lof ℂ ℕ (fun j => TX.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) (degX i) (cX i)) a) = 0 :=
        hφinj k (2 * (n - 1 + 1) - k) (by omega) _ 0 (by rw [h0]; simp)
      exact hceq
    · push_neg at hk
      have hceq : (DirectSum.component ℂ ℕ (fun j => TX.singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) k)
          (Finsupp.linearCombination ℂ (fun i : ιX =>
            DirectSum.lof ℂ ℕ (fun j => TX.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) (degX i) (cX i)) a) = 0 :=
        hvanishX k hk _
      exact hceq
  have hdisj : Disjoint
      (Submodule.span ℂ (Set.range (fun i : ιX => family (Sum.inl i))))
      (Submodule.span ℂ (Set.range (fun a : Fin (r - 1) × ιZ => family (Sum.inr a)))) := by
    rw [Submodule.disjoint_def]
    intro w hwPull hwExc
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hwPull
    obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hwExc
    apply DirectSum.ext
    intro k
    have hcompw : (DirectSum.component ℂ ℕ HBl k) w =
        TopCat.singularCohomologyMap φTop k
          ((DirectSum.component ℂ ℕ (fun j => TX.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) k)
            (Finsupp.linearCombination ℂ (fun i : ιX =>
              DirectSum.lof ℂ ℕ (fun j => TX.singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) (degX i) (cX i)) a)) := by
      rw [← ha]
      exact hcompPull a k
    by_cases hk : k ≤ 2 * (n - 1 + 1)
    · have hΨ0 : homologyMap ℂ (2 * (n - 1 + 1) - k) φTop
          (TB.singularCapLinearMap ℂ (show k + (2 * (n - 1 + 1) - k) = 2 * (n - 1 + 1) by omega)
            (coefficientFundamentalClass ℂ (2 * (n - 1 + 1)) (ComplexPoint YB) oB)
            ((DirectSum.component ℂ ℕ HBl k) w)) = 0 := by
        have hcompw2 : (DirectSum.component ℂ ℕ HBl k) w =
            ∑ j ∈ b.support, b j • (DirectSum.component ℂ ℕ HBl k) (family (Sum.inr j)) := by
          rw [← hb]
          exact hcomp _ b k
        rw [hcompw2, map_sum, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        obtain ⟨ℓ, m⟩ := j
        rw [hfamInr (ℓ, m)]
        by_cases hd : 2 * ℓ.val + degZ m + 2 = k
        · subst hd
          rw [DirectSum.component.lof_self, map_smul, map_smul]
          have h0 := hψexc ℓ m (2 * (n - 1 + 1) - (2 * ℓ.val + degZ m + 2)) (by omega)
          exact smul_eq_zero.mpr (Or.inr h0)
        · rw [hcompNe hd]
          simp
      have hΨpullk := hψpull k (2 * (n - 1 + 1) - k) (by omega)
        ((DirectSum.component ℂ ℕ (fun j => TX.singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) k)
          (Finsupp.linearCombination ℂ (fun i : ιX =>
            DirectSum.lof ℂ ℕ (fun j => TX.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) (degX i) (cX i)) a))
      have hstep1 : homologyMap ℂ (2 * (n - 1 + 1) - k) φTop
            (TB.singularCapLinearMap ℂ (by omega : k + (2 * (n - 1 + 1) - k) =
                2 * (n - 1 + 1))
              (coefficientFundamentalClass ℂ (2 * (n - 1 + 1)) (ComplexPoint YB) oB)
              ((DirectSum.component ℂ ℕ HBl k) w)) =
          TX.singularCapLinearMap ℂ (by omega : k + (2 * (n - 1 + 1) - k) =
              2 * (n - 1 + 1))
            (coefficientFundamentalClass ℂ (2 * (n - 1 + 1)) (ComplexPoint YX) oX)
            ((DirectSum.component ℂ ℕ (fun j => TX.singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) k)
              (Finsupp.linearCombination ℂ (fun i : ιX =>
                DirectSum.lof ℂ ℕ (fun j => TX.singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) (degX i) (cX i)) a)) := by
        rw [hcompw]
        exact hΨpullk
      have hSLM0 : TX.singularCapLinearMap ℂ (by omega : k + (2 * (n - 1 + 1) - k) =
            2 * (n - 1 + 1))
          (coefficientFundamentalClass ℂ (2 * (n - 1 + 1)) (ComplexPoint YX) oX)
          ((DirectSum.component ℂ ℕ (fun j => TX.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) k)
            (Finsupp.linearCombination ℂ (fun i : ιX =>
              DirectSum.lof ℂ ℕ (fun j => TX.singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) (degX i) (cX i)) a)) = 0 :=
        hstep1.symm.trans hΨ0
      have hcompX0 : (DirectSum.component ℂ ℕ (fun j => TX.singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) k)
          (Finsupp.linearCombination ℂ (fun i : ιX =>
            DirectSum.lof ℂ ℕ (fun j => TX.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) (degX i) (cX i)) a) = 0 := by
        apply (hcapBij k (2 * (n - 1 + 1) - k) (by omega)).injective
        exact hSLM0.trans (map_zero _).symm
      have hceq : (DirectSum.component ℂ ℕ HBl k) w = 0 := by
        rw [hcompw, hcompX0]
        simp
      exact hceq
    · push_neg at hk
      have hcompX0 : (DirectSum.component ℂ ℕ (fun j => TX.singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) k)
          (Finsupp.linearCombination ℂ (fun i : ιX =>
            DirectSum.lof ℂ ℕ (fun j => TX.singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) (degX i) (cX i)) a) = 0 :=
        hvanishX k hk _
      have hceq : (DirectSum.component ℂ ℕ HBl k) w = 0 := by
        rw [hcompw, hcompX0]
        simp
      exact hceq
  exact ⟨hindep, hdisj⟩

end HodgeAtoms
