module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_koszul_module
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection.Induction
public import StacksFrontier.AlgebraicGeometry.Chow.Degrees.DegreeHomomorphism
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CapRule
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistByInvertible
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CapRuleRankOne
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CapRuleTwist
import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.WhitneyTop
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassHigher.ProjectiveBundleRelation
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Action
import StacksFrontier.AlgebraicGeometry.FunctionField.ProductFunctionField
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing.cap_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projectiveO1_smooth_relative_dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Abelian.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

/-- The top intersection number in Stacks' vocabulary: the degree over `Spec ℂ` of the
    fourth Chern class of the Koszul module `O(3,0) ⊞ O(2,1) ⊞ O(1,2) ⊞ O(0,3)` capped
    with the fundamental class of `W = P^a × P^b` in `CH_0(W)` equals
    `bidegreeTopIntersection a b hab`. Pure intersection theory on the split bundle; no
    hypotheses on the incidence data. -/
@[blueprint "incidence_bidegree_cap_degree"]
theorem incidence_bidegree_cap_degree (a b : ℕ) (hab : a + b = 4) :
    let W := pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
    letI : W.Over (Spec (.of ℂ)) := ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
    haveI : IsProper (W ↘ Spec (.of ℂ)) := standardProjectivePair_isProper a b
    haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of ℂ))
    haveI : CompactSpace W := (quasiCompact_iff_compactSpace (W ↘ Spec (.of ℂ))).mp inferInstance
    have hsub : Subsingleton (Stacks.Chow.fieldChowSituation ℂ).S :=
      inferInstanceAs (Subsingleton (Spec (.of ℂ)))
    haveI hrank : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
        (bidegreeKoszulModule a b) 4 := bidegreeKoszulModule_rank_four a b
    Stacks.Chow.chowDegree (Stacks.Chow.fieldChowSituation ℂ) (fun _ => rfl)
        (W ↘ Spec (.of ℂ)) (IsLocalRing.closedPoint ℂ)
        (Stacks.Chow.GenuineChern.chernCap (Stacks.Chow.fieldChowSituation ℂ) 4
          (W ↘ Spec (.of ℂ)) (bidegreeKoszulModule a b) 4 (Fin.last 4)
          (QuotientAddGroup.mk'
            (Stacks.Chow.rationalEquivalences (Stacks.Chow.fieldChowSituation ℂ)
              (W ↘ Spec (.of ℂ)) 4)
            (Stacks.Chow.cycleAssociatedToClosedSubscheme
              (Stacks.Chow.fieldChowSituation ℂ) (W ↘ Spec (.of ℂ)) (𝟙 W) 4))) =
      bidegreeTopIntersection a b hab := by
  classical
  dsimp only
  let W := pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
  letI : W.Over (Spec (.of ℂ)) := ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
  haveI hproper : IsProper (W ↘ Spec (.of ℂ)) := standardProjectivePair_isProper a b
  haveI hln : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of ℂ))
  haveI hcompact : CompactSpace W :=
    (quasiCompact_iff_compactSpace (W ↘ Spec (.of ℂ))).mp inferInstance
  haveI hlf : LocallyOfFiniteType (W ↘ Spec (.of ℂ)) := inferInstance
  haveI : IsAlgClosed ℂ := Complex.isAlgClosed
  let C := Stacks.Chow.fieldChowSituation ℂ
  let p := W ↘ Spec (.of ℂ)
  haveI hBin : CategoryTheory.Limits.HasBinaryBiproducts W.Modules :=
    CategoryTheory.Abelian.hasBinaryBiproducts (C := W.Modules)

  -- The product is integral and smooth of relative dimension `4`.
  have hIntPa : AlgebraicGeometry.IsIntegral (standardProjectiveO1 a).1.left := by
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ
    letI : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
    change AlgebraicGeometry.IsIntegral (AlgebraicGeometry.Proj 𝒜)
    refine AlgebraicGeometry.Proj.isIntegral_of_isDomain 𝒜 ?_
    intro hbot
    have hmem : (MvPolynomial.X (0 : Fin (a + 1)) : MvPolynomial (Fin (a + 1)) ℂ) ∈
        HomogeneousIdeal.irrelevant 𝒜 :=
      HomogeneousIdeal.mem_irrelevant_of_mem _
        (show (0 : ℕ) < 1 by omega) (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (a + 1)))
    have hmem' : (MvPolynomial.X (0 : Fin (a + 1)) : MvPolynomial (Fin (a + 1)) ℂ) ∈
        (HomogeneousIdeal.irrelevant 𝒜).toIdeal := hmem
    rw [hbot, HomogeneousIdeal.toIdeal_bot] at hmem'
    exact MvPolynomial.X_ne_zero (R := ℂ) (σ := Fin (a + 1)) (0 : Fin (a + 1))
      (by simpa using hmem')
  have hIntPb : AlgebraicGeometry.IsIntegral (standardProjectiveO1 b).1.left := by
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ
    letI : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
    change AlgebraicGeometry.IsIntegral (AlgebraicGeometry.Proj 𝒜)
    refine AlgebraicGeometry.Proj.isIntegral_of_isDomain 𝒜 ?_
    intro hbot
    have hmem : (MvPolynomial.X (0 : Fin (b + 1)) : MvPolynomial (Fin (b + 1)) ℂ) ∈
        HomogeneousIdeal.irrelevant 𝒜 :=
      HomogeneousIdeal.mem_irrelevant_of_mem _
        (show (0 : ℕ) < 1 by omega) (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (b + 1)))
    have hmem' : (MvPolynomial.X (0 : Fin (b + 1)) : MvPolynomial (Fin (b + 1)) ℂ) ∈
        (HomogeneousIdeal.irrelevant 𝒜).toIdeal := hmem
    rw [hbot, HomogeneousIdeal.toIdeal_bot] at hmem'
    exact MvPolynomial.X_ne_zero (R := ℂ) (σ := Fin (b + 1)) (0 : Fin (b + 1))
      (by simpa using hmem')
  haveI hIntW : AlgebraicGeometry.IsIntegral W :=
    Stacks.AlgebraicGeometry.IsIntegral.pullback_of_isAlgClosed (k := ℂ)
      (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
  haveI hPa : SmoothOfRelativeDimension a (standardProjectiveO1 a).1.hom :=
    HodgeAtoms.standardProjectiveO1_smoothOfRelativeDimension a
  haveI hPb : SmoothOfRelativeDimension b (standardProjectiveO1 b).1.hom :=
    HodgeAtoms.standardProjectiveO1_smoothOfRelativeDimension b
  haveI hFst : SmoothOfRelativeDimension b
      (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom) :=
    Stacks.AlgebraicGeometry.smoothOfRelativeDimension_pullback_fst
      (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom b
  haveI hSm : SmoothOfRelativeDimension (b + a) p := by
    change SmoothOfRelativeDimension (b + a)
      (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
        (standardProjectiveO1 a).1.hom)
    infer_instance
  haveI hSm4 : SmoothOfRelativeDimension 4 p := by
    have hba : b + a = 4 := by omega
    exact hba ▸ hSm
  have hOrder : Order.krullDim W = (4 : WithBot ℕ∞) :=
    AlgebraicGeometry.SmoothOfRelativeDimension.orderKrullDim_eq_complex
      (f := p) (d := 4)
  have hDim : topologicalKrullDim W = (4 : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact hOrder
  have hξ : genericPoint W ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension W (4 : ℤ) :=
    (TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension_iff_eq_genericPoint
      (κ := ℂ) (n := 4) hDim).mpr rfl
  have hcycle : HodgeAtoms.Chow.closedSubschemeCycle (𝟙 W) (4 : ℤ) =
      ⟨Function.locallyFinsuppWithin.single (genericPoint W) (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩ := by
    have h := HodgeAtoms.Chow.closedSubschemeCycle_eq_single_genericPoint
      (X := W) (W := W) (j := 𝟙 W) (d := 4) hDim
    refine Subtype.ext ?_
    simpa using congrArg Subtype.val h

  -- The four bidegree line bundles and their local instances.
  let bundle : ℕ → ℕ → InvertibleSheaf W :=
    fun i j => bidegreeLineBundle (Spec (.of ℂ)) (standardProjectiveO1 a).1 (standardProjectiveO1 b).1
      (standardProjectiveO1 a).2 (standardProjectiveO1 b).2 i j
  let L30 : W.Modules := (bundle 3 0).obj
  let L21 : W.Modules := (bundle 2 1).obj
  let L12 : W.Modules := (bundle 1 2).obj
  let L03 : W.Modules := (bundle 0 3).obj
  have hL : ∀ i j, Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      ((bundle i j).obj) 1 := by
    intro i j
    have hstack : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible W.sheaf.obj
        W.ringCatSheaf.property ((bundle i j).obj) :=
      HodgeAtoms.Chow.stacks_isInvertible_of_isInvertible _ (bundle i j).property
    exact Stacks.Chow.isFiniteLocallyFreeOfRank_one_of_isInvertible _ (h := hstack)
  haveI hL30 : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L30 1 := hL 3 0
  haveI hL21 : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L21 1 := hL 2 1
  haveI hL12 : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L12 1 := hL 1 2
  haveI hL03 : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L03 1 := hL 0 3
  haveI hTau30 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W L30 :=
    (bundle 3 0).property
  haveI hTau21 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W L21 :=
    (bundle 2 1).property
  haveI hTau12 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W L12 :=
    (bundle 1 2).property
  haveI hTau03 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W L03 :=
    (bundle 0 3).property
  haveI hrank4 : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (bidegreeKoszulModule a b) 4 := bidegreeKoszulModule_rank_four a b
  haveI hInv30 : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible W.sheaf.obj
      W.ringCatSheaf.property L30 :=
    HodgeAtoms.Chow.stacks_isInvertible_of_isInvertible _ (bundle 3 0).property
  haveI hInv21 : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible W.sheaf.obj
      W.ringCatSheaf.property L21 :=
    HodgeAtoms.Chow.stacks_isInvertible_of_isInvertible _ (bundle 2 1).property
  haveI hInv12 : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible W.sheaf.obj
      W.ringCatSheaf.property L12 :=
    HodgeAtoms.Chow.stacks_isInvertible_of_isInvertible _ (bundle 1 2).property
  haveI hInv03 : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible W.sheaf.obj
      W.ringCatSheaf.property L03 :=
    HodgeAtoms.Chow.stacks_isInvertible_of_isInvertible _ (bundle 0 3).property
  haveI hprod3021 : CategoryTheory.Limits.HasBinaryBiproduct L30 L21 :=
    CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct (C := W.Modules) L30 L21
  let B1 : W.Modules := L30 ⊞ L21
  haveI hprodB1L12 : CategoryTheory.Limits.HasBinaryBiproduct B1 L12 :=
    CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct (C := W.Modules) B1 L12
  let B2 : W.Modules := B1 ⊞ L12
  haveI hprodB2L03 : CategoryTheory.Limits.HasBinaryBiproduct B2 L03 :=
    CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct (C := W.Modules) B2 L03
  let B3 : W.Modules := B2 ⊞ L03
  haveI h12 : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank B1 2 :=
    Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact
      (ShortComplex.mk (biprod.inl : L30 ⟶ B1)
        (biprod.snd : B1 ⟶ L21) biprod.inl_snd)
      ((ShortComplex.Splitting.ofHasBinaryBiproduct L30 L21).shortExact) 1 1 hL30 hL21
  haveI h123 : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank B2 3 :=
    Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact
      (ShortComplex.mk (biprod.inl : B1 ⟶ B2)
        (biprod.snd : B2 ⟶ L12) biprod.inl_snd)
      ((ShortComplex.Splitting.ofHasBinaryBiproduct B1 L12).shortExact)
      2 1 h12 hL12
  haveI hK4 : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank B3 4 :=
    Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact
      (ShortComplex.mk (biprod.inl : B2 ⟶ B3)
        (biprod.snd : B3 ⟶ L03) biprod.inl_snd)
      ((ShortComplex.Splitting.ofHasBinaryBiproduct B2 L03).shortExact)
      3 1 h123 hL03
  have splitExact : ∀ (F G : W.Modules) [CategoryTheory.Limits.HasBinaryBiproduct F G],
      (ShortComplex.mk (biprod.inl : F ⟶ F ⊞ G)
        (biprod.snd : F ⊞ G ⟶ G) biprod.inl_snd).ShortExact := fun F G _ =>
    (ShortComplex.Splitting.ofHasBinaryBiproduct F G).shortExact

  -- The fundamental zero-cycle class in Stacks' Chow group.
  let z : Stacks.Chow.chowGroup C p 4 :=
    QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences C p 4)
      (Stacks.Chow.cycleAssociatedToClosedSubscheme C p (𝟙 W) 4)

  -- Comparison of the Tau Ceti fundamental class with `z`.
  have hfund : HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p 4
      (TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 W) (4 : ℤ))) = z := by
    have h := HodgeAtoms.tauCeti_chowEquiv_genericPoint (k := ℂ) (X := W)
      (4 : ℤ) hξ
    rw [← hcycle] at h
    simpa only [z] using h

  -- Split by the four line bundles, applying the top Chern class of an extension.
  have hstep4 :
      Stacks.Chow.GenuineChern.chernCap C 4 p (bidegreeKoszulModule a b) 4 (Fin.last 4) z ≍
        Stacks.Chow.GenuineChern.chernCap C 3 p B2 (4 - 1) (Fin.last 3)
          (Stacks.Chow.GenuineChern.chernCap C 1 p L03 4 (Fin.last 1) z) := by
    have hKdef : bidegreeKoszulModule a b = B3 := by
      simpa only [B3, B2, B1, L30, L21, L12, L03, bundle] using bidegreeKoszulModule_def a b
    have hEq :
        Stacks.Chow.GenuineChern.chernCap C 4 p (bidegreeKoszulModule a b) 4 (Fin.last 4) z =
          Stacks.Chow.GenuineChern.chernCap C 4 p B3 4 (Fin.last 4) z :=
      Stacks.Chow.GenuineChern.chernCap_congr C p
        (E := bidegreeKoszulModule a b) (E' := B3) (r := 4)
        (CategoryTheory.eqToIso hKdef) (k := 4) (j := Fin.last 4) (α := z)
    rw [hEq]
    exact Stacks.Chow.SectionZeroScheme.chernCap_top_eq_of_shortExact C p
      (ShortComplex.mk
        (biprod.inl : B2 ⟶ B3)
        (biprod.snd : B3 ⟶ L03) biprod.inl_snd)
      (splitExact B2 L03) 3 4 z
  have hstep3 :
      Stacks.Chow.GenuineChern.chernCap C 3 p B2 3 (Fin.last 3)
          (Stacks.Chow.GenuineChern.chernCap C 1 p L03 4 (Fin.last 1) z) ≍
        Stacks.Chow.GenuineChern.chernCap C 2 p B1 (3 - 1) (Fin.last 2)
          (Stacks.Chow.GenuineChern.chernCap C 1 p L12 3 (Fin.last 1)
            (Stacks.Chow.GenuineChern.chernCap C 1 p L03 4 (Fin.last 1) z)) := by
    exact Stacks.Chow.SectionZeroScheme.chernCap_top_eq_of_shortExact C p
      (ShortComplex.mk
        (biprod.inl : B1 ⟶ B2)
        (biprod.snd : B2 ⟶ L12) biprod.inl_snd)
      (splitExact B1 L12) 2 3
      (Stacks.Chow.GenuineChern.chernCap C 1 p L03 4 (Fin.last 1) z)
  have hstep2 :
      Stacks.Chow.GenuineChern.chernCap C 2 p B1 2 (Fin.last 2)
          (Stacks.Chow.GenuineChern.chernCap C 1 p L12 3 (Fin.last 1)
            (Stacks.Chow.GenuineChern.chernCap C 1 p L03 4 (Fin.last 1) z)) ≍
        Stacks.Chow.GenuineChern.chernCap C 1 p L30 1 (Fin.last 1)
          (Stacks.Chow.GenuineChern.chernCap C 1 p L21 2 (Fin.last 1)
            (Stacks.Chow.GenuineChern.chernCap C 1 p L12 3 (Fin.last 1)
              (Stacks.Chow.GenuineChern.chernCap C 1 p L03 4 (Fin.last 1) z))) := by
    exact Stacks.Chow.SectionZeroScheme.chernCap_top_eq_of_shortExact C p
      (ShortComplex.mk (biprod.inl : L30 ⟶ B1)
        (biprod.snd : B1 ⟶ L21) biprod.inl_snd)
      (splitExact L30 L21) 1 2
      (Stacks.Chow.GenuineChern.chernCap C 1 p L12 3 (Fin.last 1)
        (Stacks.Chow.GenuineChern.chernCap C 1 p L03 4 (Fin.last 1) z))
  have hchain :
      Stacks.Chow.GenuineChern.chernCap C 4 p (bidegreeKoszulModule a b) 4 (Fin.last 4) z ≍
        Stacks.Chow.GenuineChern.chernCap C 1 p L30 1 (Fin.last 1)
          (Stacks.Chow.GenuineChern.chernCap C 1 p L21 2 (Fin.last 1)
            (Stacks.Chow.GenuineChern.chernCap C 1 p L12 3 (Fin.last 1)
              (Stacks.Chow.GenuineChern.chernCap C 1 p L03 4 (Fin.last 1) z))) :=
    (hstep4.trans hstep3).trans hstep2

  -- Replace the first Chern classes by the `invCap` operators.
  have cast_self : ∀ {k : ℤ} (h : k = k) (y : Stacks.Chow.chowGroup C p k),
      Stacks.Chow.chowGroupCast C p h y = y := by
    intro k h y
    rw [Subsingleton.elim h rfl]
    exact Stacks.Chow.chowGroupCast_rfl C p y
  have hc03 : Stacks.Chow.GenuineChern.chernCap C 1 p L03 4 (Fin.last 1) z =
      (Stacks.Chow.invCap C p L03).capOnChow C p 3 z := by
    have h := Stacks.Chow.GenuineChern.chernCap_one_eq_invCap C p L03 4 z
    have hcast : Stacks.Chow.chowGroupCast C p
        (by omega : (4 : ℤ) = (4 - 1) + 1) z = z := cast_self _ z
    rw [hcast] at h
    exact h
  have hc12 : ∀ y : Stacks.Chow.chowGroup C p 3,
      Stacks.Chow.GenuineChern.chernCap C 1 p L12 3 (Fin.last 1) y =
        (Stacks.Chow.invCap C p L12).capOnChow C p 2 y := by
    intro y
    have h := Stacks.Chow.GenuineChern.chernCap_one_eq_invCap C p L12 3 y
    have hcast : Stacks.Chow.chowGroupCast C p
        (by omega : (3 : ℤ) = (3 - 1) + 1) y = y := cast_self _ y
    rw [hcast] at h
    exact h
  have hc21 : ∀ y : Stacks.Chow.chowGroup C p 2,
      Stacks.Chow.GenuineChern.chernCap C 1 p L21 2 (Fin.last 1) y =
        (Stacks.Chow.invCap C p L21).capOnChow C p 1 y := by
    intro y
    have h := Stacks.Chow.GenuineChern.chernCap_one_eq_invCap C p L21 2 y
    have hcast : Stacks.Chow.chowGroupCast C p
        (by omega : (2 : ℤ) = (2 - 1) + 1) y = y := cast_self _ y
    rw [hcast] at h
    exact h
  have hc30 : ∀ y : Stacks.Chow.chowGroup C p 1,
      Stacks.Chow.GenuineChern.chernCap C 1 p L30 1 (Fin.last 1) y =
        (Stacks.Chow.invCap C p L30).capOnChow C p 0 y := by
    intro y
    have h := Stacks.Chow.GenuineChern.chernCap_one_eq_invCap C p L30 1 y
    have hcast : Stacks.Chow.chowGroupCast C p
        (by omega : (1 : ℤ) = (1 - 1) + 1) y = y := cast_self _ y
    rw [hcast] at h
    exact h
  have hchain_inv :
      Stacks.Chow.GenuineChern.chernCap C 4 p (bidegreeKoszulModule a b) 4 (Fin.last 4) z =
        (Stacks.Chow.invCap C p L30).capOnChow C p 0
          ((Stacks.Chow.invCap C p L21).capOnChow C p 1
            ((Stacks.Chow.invCap C p L12).capOnChow C p 2
              ((Stacks.Chow.invCap C p L03).capOnChow C p 3 z))) := by
    rw [eq_of_heq hchain, hc03]
    rw [hc12 ((Stacks.Chow.invCap C p L03).capOnChow C p 3 z)]
    rw [hc21 ((Stacks.Chow.invCap C p L12).capOnChow C p 2
      ((Stacks.Chow.invCap C p L03).capOnChow C p 3 z))]
    rw [hc30 ((Stacks.Chow.invCap C p L21).capOnChow C p 1
      ((Stacks.Chow.invCap C p L12).capOnChow C p 2
        ((Stacks.Chow.invCap C p L03).capOnChow C p 3 z)))]

  -- The nested cap products on the Tau Ceti side.
  let cap (i j : ℕ) {n : ℤ} : ChowGroup W (n + 1) →+ ChowGroup W n :=
    haveI := (bundle i j).property
    HodgeAtoms.Chow.ChowGroup.chernCap ℂ (bundle i j).obj
  let a0 : ChowGroup W ((3 : ℤ) + 1) :=
    cycleClass (Chow.closedSubschemeCycle (𝟙 W) ((3 : ℤ) + 1))
  let a1 : ChowGroup W 3 := cap 0 3 (n := 3) a0
  let a2 : ChowGroup W 2 := cap 1 2 (n := 2) a1
  let a3 : ChowGroup W 1 := cap 2 1 (n := 1) a2
  let a4 : ChowGroup W 0 := cap 3 0 (n := 0) a3
  have hTau1 : HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p 3 a1 =
      (Stacks.Chow.invCap C p L03).capOnChow C p 3
        (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p ((3 : ℤ) + 1) a0) := by
    have h := HodgeAtoms.tauCeti_chowEquiv_chernCap_eq_capOnChow (k := ℂ) (X := W)
      L03 (3 : ℤ) a0
    simpa only [C, p, a1, cap, L03, bundle] using h
  have hTau2 : HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p 2 a2 =
      (Stacks.Chow.invCap C p L12).capOnChow C p 2
        (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p ((2 : ℤ) + 1) a1) := by
    have h := HodgeAtoms.tauCeti_chowEquiv_chernCap_eq_capOnChow (k := ℂ) (X := W)
      L12 (2 : ℤ) a1
    simpa only [C, p, a2, cap, L12, bundle] using h
  have hTau3 : HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p 1 a3 =
      (Stacks.Chow.invCap C p L21).capOnChow C p 1
        (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p ((1 : ℤ) + 1) a2) := by
    have h := HodgeAtoms.tauCeti_chowEquiv_chernCap_eq_capOnChow (k := ℂ) (X := W)
      L21 (1 : ℤ) a2
    simpa only [C, p, a3, cap, L21, bundle] using h
  have hTau4 : HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p 0 a4 =
      (Stacks.Chow.invCap C p L30).capOnChow C p 0
        (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p ((0 : ℤ) + 1) a3) := by
    have h := HodgeAtoms.tauCeti_chowEquiv_chernCap_eq_capOnChow (k := ℂ) (X := W)
      L30 (0 : ℤ) a3
    simpa only [C, p, a4, cap, L30, bundle] using h
  have htau_zero :
      HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p 0 a4 =
        (Stacks.Chow.invCap C p L30).capOnChow C p 0
          ((Stacks.Chow.invCap C p L21).capOnChow C p 1
            ((Stacks.Chow.invCap C p L12).capOnChow C p 2
              ((Stacks.Chow.invCap C p L03).capOnChow C p 3
                (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p ((3 : ℤ) + 1) a0)))) := by
    calc
      HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p 0 a4 =
          (Stacks.Chow.invCap C p L30).capOnChow C p 0
            (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p ((0 : ℤ) + 1) a3) := hTau4
      _ = (Stacks.Chow.invCap C p L30).capOnChow C p 0
            ((Stacks.Chow.invCap C p L21).capOnChow C p 1
              (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p ((1 : ℤ) + 1) a2)) := by
        change (Stacks.Chow.invCap C p L30).capOnChow C p 0
            (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p 1 a3) =
          (Stacks.Chow.invCap C p L30).capOnChow C p 0
            ((Stacks.Chow.invCap C p L21).capOnChow C p 1
              (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p ((1 : ℤ) + 1) a2))
        rw [hTau3]
      _ = (Stacks.Chow.invCap C p L30).capOnChow C p 0
            ((Stacks.Chow.invCap C p L21).capOnChow C p 1
              ((Stacks.Chow.invCap C p L12).capOnChow C p 2
                (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p ((2 : ℤ) + 1) a1))) := by
        change (Stacks.Chow.invCap C p L30).capOnChow C p 0
            ((Stacks.Chow.invCap C p L21).capOnChow C p 1
              (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p 2 a2)) =
          (Stacks.Chow.invCap C p L30).capOnChow C p 0
            ((Stacks.Chow.invCap C p L21).capOnChow C p 1
              ((Stacks.Chow.invCap C p L12).capOnChow C p 2
                (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p ((2 : ℤ) + 1) a1)))
        rw [hTau2]
      _ = (Stacks.Chow.invCap C p L30).capOnChow C p 0
            ((Stacks.Chow.invCap C p L21).capOnChow C p 1
              ((Stacks.Chow.invCap C p L12).capOnChow C p 2
                ((Stacks.Chow.invCap C p L03).capOnChow C p 3
                  (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p ((3 : ℤ) + 1) a0)))) := by
        change (Stacks.Chow.invCap C p L30).capOnChow C p 0
            ((Stacks.Chow.invCap C p L21).capOnChow C p 1
              ((Stacks.Chow.invCap C p L12).capOnChow C p 2
                (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p 3 a1))) =
          (Stacks.Chow.invCap C p L30).capOnChow C p 0
            ((Stacks.Chow.invCap C p L21).capOnChow C p 1
              ((Stacks.Chow.invCap C p L12).capOnChow C p 2
                ((Stacks.Chow.invCap C p L03).capOnChow C p 3
                  (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p ((3 : ℤ) + 1) a0))))
        rw [hTau1]
  have hfund4 :
      HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p ((3 : ℤ) + 1) a0 = z := by
    change HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p 4
      (TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 W) (4 : ℤ))) = z
    exact hfund
  have hstack_tau :
      (Stacks.Chow.invCap C p L30).capOnChow C p 0
          ((Stacks.Chow.invCap C p L21).capOnChow C p 1
            ((Stacks.Chow.invCap C p L12).capOnChow C p 2
              ((Stacks.Chow.invCap C p L03).capOnChow C p 3 z))) =
        HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p 0 a4 := by
    rw [htau_zero, hfund4]
  have hfinal_apply :
      Stacks.Chow.GenuineChern.chernCap C 4 p (bidegreeKoszulModule a b) 4 (Fin.last 4) z =
        HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p 0 a4 := by
    rw [hchain_inv]
    exact hstack_tau

  -- Degree comparison and the definition of `bidegreeTopIntersection`.
  change Stacks.Chow.chowDegree C (fun _ => rfl) p (IsLocalRing.closedPoint ℂ)
      (Stacks.Chow.GenuineChern.chernCap C 4 p (bidegreeKoszulModule a b) 4 (Fin.last 4) z) =
    bidegreeTopIntersection a b hab
  have hdeg : Stacks.Chow.chowDegree C (fun _ => rfl) p (IsLocalRing.closedPoint ℂ)
      (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p 0 a4) =
      (Chow.properDegreeOfZeroCycles ℂ W).1 a4 := by
    have hδ : (fun _ : Spec (.of ℂ) => (show C.dimensionFunction _ = 0 from rfl)) =
        Stacks.Chow.fieldChowSituation_dimensionFunction_eq_zero ℂ := by
      funext t
      exact Subsingleton.elim _ _
    have h0 := HodgeAtoms.chowDegree_tauCeti_chowEquiv (k := ℂ) (X := W) a4
    rw [← hδ] at h0
    simpa only [C, p] using h0
  calc
    Stacks.Chow.chowDegree C (fun _ => rfl) p (IsLocalRing.closedPoint ℂ)
        (Stacks.Chow.GenuineChern.chernCap C 4 p (bidegreeKoszulModule a b) 4 (Fin.last 4) z) =
        Stacks.Chow.chowDegree C (fun _ => rfl) p (IsLocalRing.closedPoint ℂ)
          (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv p 0 a4) := by
      rw [hfinal_apply]
    _ = (Chow.properDegreeOfZeroCycles ℂ W).1 a4 := hdeg
    _ = bidegreeTopIntersection a b hab := by
      simp only [bidegreeTopIntersection, a0, a1, a2, a3, a4, cap]
      rfl

end HodgeAtoms
