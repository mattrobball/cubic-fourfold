module

public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift
public import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.ComplexClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Complex
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Plane
import SymplecticGeometry.AlgebraicTopology.Singular.RelativeClass
import SymplecticGeometry.AlgebraicTopology.Singular.Circle
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular TauCeti
open scoped Simplicial unitInterval

namespace HodgeAtoms

noncomputable section

/-- For any topological space with a chosen zero, the pair morphism from its punctured
coordinate line to the punctured space, given by evaluation at the unique coordinate. -/
def puncturedOneToComplexPair (X : Type*) [TopologicalSpace X] [Zero X] :
    TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (Fin 1 → X))) ⟶
      TopPair.ofSubset ({0}ᶜ : Set (TopCat.of X)) :=
  TopPair.ofSubsetHom
    (TopCat.ofHom (ContinuousMap.eval (0 : Fin 1)))
    (fun v hv h => hv (by ext i; fin_cases i; exact h))

/-- Machine-checked sign comparison between Tau Ceti's `Complex.orientation.localOrientation`
and HodgeConjecture's `standardComplexLocalClass ℤ 1` in `H₂(ℂ, ℂ ∖ {0}; ℤ)`. -/
theorem complexOrientation_localOrientation_eq_neg_standardComplexLocalClass :
    (relativeHomologyULiftIntegralIso (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))) 2).hom
        (Complex.orientation.localOrientation Complex.finrank_real_complex).val =
      -(relativeHomologyMap ℤ 2 (puncturedOneToComplexPair ℂ) (standardComplexLocalClass ℤ 1)) := by
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let B : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let P : TopPair.{0} := TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))
  let PR : TopPair.{0} := puncturedPair ℝ 2
  let eIso : Z ≅ B := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
  -- Step 1: Identify `standardLocalClass ℤ 2` with `PR.relClass Z (standardSingularSimplex 2) _`
  -- across `relativeHomologyULiftIntegralIso PR 2`.
  have hσR : ∀ i : Fin 3,
      Set.range (PR.fst.toSSetObjEquiv _ ((TopCat.toSSet.obj PR.fst).δ i (standardSingularSimplex 2))) ⊆
        Set.range PR.map := by
    intro i
    rintro _ ⟨t, rfl⟩
    refine ⟨standardFaceMap 1 i t, ?_⟩
    change (standardFaceMap 1 i t).val = _
    rw [TopCat.toSSetObjEquiv_δ_apply]
    simp only [standardFaceMap, standardSingularSimplex]
    rfl
  have htR : ∀ i : Fin 3,
      (TopCat.toSSet.obj PR.fst).δ i (standardSingularSimplex 2) =
        (TopCat.toSSet.map PR.map).app _ (standardFaceSimplex 1 i) := by
    intro i
    apply (PR.fst.toSSetObjEquiv _).injective
    ext t
    rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_toSSet_map_app]
    simp only [standardSingularSimplex, standardFaceSimplex, standardFaceMap,
      ContinuousMap.comp_apply]
    rfl
  have hcoeff_hom : ∀ (Q : TopPair.{0}),
      (relativeHomologyULiftIntegralIso Q 2).hom =
        HomologicalComplex.homologyMap
            (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app
              (TopPair.toSSetPair.obj Q)) 2 ≫
          (relativeHomologyTauCetiIso ℤ Q 2).inv := by
    intro Q
    unfold relativeHomologyULiftIntegralIso
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      HomologicalComplex.homologyFunctor_map]
    congr 1
    apply congrArg (HomologicalComplex.homologyMap · 2)
    simp [eIso]
  have hrelR :
      (relativeHomologyULiftIntegralIso PR 2).hom
          ((PR.relClass Z (standardSingularSimplex 2) hσR).hom (ULift.up 1)) =
        standardLocalClass ℤ 2 := by
    apply (relativeHomologyTauCetiIso ℤ PR 2).toLinearEquiv.injective
    change (relativeHomologyTauCetiIso ℤ PR 2).hom _ =
      (relativeHomologyTauCetiIso ℤ PR 2).hom (standardLocalClass ℤ 2)
    have hcoeff :
        (relativeHomologyTauCetiIso ℤ PR 2).hom
            ((relativeHomologyULiftIntegralIso PR 2).hom
              ((PR.relClass Z (standardSingularSimplex 2) hσR).hom (ULift.up 1))) =
          (PR.relClass B (standardSingularSimplex 2) hσR).hom 1 := by
      rw [hcoeff_hom PR]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [Iso.inv_hom_id_apply]
      let K := TopPair.toSSetPair.obj PR
      let φK := ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app K
      have hnat_mor :
          PR.relClass Z (standardSingularSimplex 2) hσR ≫ HomologicalComplex.homologyMap φK 2 =
            eIso.hom ≫ PR.relClass B (standardSingularSimplex 2) hσR := by
        rw [TopPair.relClass_eq PR Z _ hσR (standardFaceSimplex 1) htR,
            TopPair.relClass_eq PR B _ hσR (standardFaceSimplex 1) htR]
        erw [SSetPair.relClass_def, SSetPair.relClass_def]
        rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
          HomologicalComplex.liftCycles_comp_cyclesMap, ← Category.assoc,
          HomologicalComplex.comp_liftCycles]
        congr 2
        have hπ_nat : (K.chainComplexπ Z) ≫ φK =
            ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app K.right ≫
              (K.chainComplexπ B) := by
          have h := PR.singularChainComplexπ_coefficient_naturality eIso.hom
          rw [TauCeti.singularChainComplexFunctor_map_app] at h
          exact h.symm
        have hπ_f := congrArg (fun φ => φ.f 2) hπ_nat
        have hι_nat : K.right.ιChainComplex (R := Z) (standardSingularSimplex 2) ≫
            (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app K.right).f 2 =
            eIso.hom ≫ K.right.ιChainComplex (R := B) (standardSingularSimplex 2) :=
          SSet.ιChainComplex_chainComplexFunctor_map_app_f eIso.hom (standardSingularSimplex 2)
        change (K.right.ιChainComplex (R := Z) (standardSingularSimplex 2) ≫
            (K.chainComplexπ Z).f 2) ≫ φK.f 2 =
          eIso.hom ≫ K.right.ιChainComplex (R := B) (standardSingularSimplex 2) ≫
            (K.chainComplexπ B).f 2
        rw [Category.assoc, show (K.chainComplexπ Z).f 2 ≫ φK.f 2 =
            (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.hom).app K.right).f 2 ≫
              (K.chainComplexπ B).f 2 from hπ_f, ← Category.assoc, hι_nat, Category.assoc]
      have happ := ConcreteCategory.congr_hom hnat_mor (ULift.up 1)
      exact happ
    rw [hcoeff]
    have hrhs :
        standardLocalCycle ℤ 2 ≫ (standardLocalRelativeChainComplex ℤ 2).homologyπ 2 ≫
            (relativeHomologyTauCetiIso ℤ PR 2).hom =
          PR.relClass B (standardSingularSimplex 2) hσR := by
      rw [TopPair.relClass_eq PR B _ hσR (standardFaceSimplex 1) htR]
      erw [SSetPair.relClass_def]
      let cocIso : (standardLocalRelativeChainComplex ℤ 2) ≅ (TopPair.toSSetPair.obj PR).chainComplex B :=
        Limits.IsColimit.coconePointUniqueUpToIso
          (Limits.cokernelIsCokernel
            (SSet.chainComplexMap (TopPair.toSSetPair.obj PR).hom B))
          (PR.isColimitCokernelCoforkSingularChainComplex B)
      have hiso_eq : (relativeHomologyTauCetiIso ℤ PR 2).hom =
          HomologicalComplex.homologyMap cocIso.hom 2 := rfl
      rw [hiso_eq, HomologicalComplex.homologyπ_naturality, ← Category.assoc]
      dsimp only [standardLocalCycle]
      rw [HomologicalComplex.liftCycles_comp_cyclesMap]
      congr 2
      · have hcoc : relativeChainProjection ℤ PR ≫ cocIso.hom =
            (TopPair.toSSetPair.obj PR).chainComplexπ B :=
          Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
            (Limits.cokernelIsCokernel
              (SSet.chainComplexMap (TopPair.toSSetPair.obj PR).hom B))
            (PR.isColimitCokernelCoforkSingularChainComplex B)
            Limits.WalkingParallelPair.one
        have hcoc_f := congrArg (fun φ => φ.f 2) hcoc
        dsimp only [standardLocalChain, standardLocalProjection]
        rw [Category.assoc]
        exact congrArg (standardAmbientSimplexChain ℤ 2 ≫ ·) hcoc_f
      · simp
    exact (ConcreteCategory.congr_hom hrhs 1).symm
  -- Step 2: Transport along `gPair : PR ⟶ P` where `g : (Fin 2 → ℝ) → ℂ` sends `(x, y) ↦ x + y * I`.
  let gPair : PR ⟶ P := (standardComplexRealPairIso 1).inv ≫ puncturedOneToComplexPair ℂ
  have hgPair_apply (v : Fin 2 → ℝ) :
      ((TopPair.Hom.fst gPair : TopCat.of (Fin 2 → ℝ) ⟶ TopCat.of ℂ) v : ℂ) =
        (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
    have hfw : Complex.piCoordCLE 1 (fun _ : Fin 1 => (v 0 : ℂ) + (v 1 : ℂ) * Complex.I) = v := by
      ext i
      fin_cases i
      · simp [Complex.piCoordCLE, Complex.piBasisOneI, Module.Basis.equivFunL_apply,
          Module.Basis.smulTower'_repr, Complex.basisOneI, finProdFinEquiv, Fin.modNat]
      · simp [Complex.piCoordCLE, Complex.piBasisOneI, Module.Basis.equivFunL_apply,
          Module.Basis.smulTower'_repr, Complex.basisOneI, finProdFinEquiv, Fin.modNat]
    have hsymm := (Complex.piCoordCLE 1).symm_apply_eq.mpr hfw.symm
    exact congrFun hsymm 0
  let σC : (TopCat.toSSet.obj P.fst) _⦋2⦌ :=
    (TopCat.toSSet.map (TopPair.Hom.fst gPair)).app _ (standardSingularSimplex 2)
  have hσC : ∀ i : Fin 3,
      Set.range (P.fst.toSSetObjEquiv _ ((TopCat.toSSet.obj P.fst).δ i σC)) ⊆ Set.range P.map :=
    fun i => TopPair.range_toSSetObjEquiv_δ_toSSet_map_app_subset (standardSingularSimplex 2) hσR gPair i
  have hrelC :
      (relativeHomologyULiftIntegralIso P 2).hom ((P.relClass Z σC hσC).hom (ULift.up 1)) =
        relativeHomologyMap ℤ 2 (puncturedOneToComplexPair ℂ) (standardComplexLocalClass ℤ 1) := by
    have hnat :
        (relativeHomologyULiftIntegralIso P 2).hom
            (TopPair.singularHomologyMap gPair Z 2
              ((PR.relClass Z (standardSingularSimplex 2) hσR).hom (ULift.up 1))) =
          relativeHomologyMap ℤ 2 gPair
            ((relativeHomologyULiftIntegralIso PR 2).hom
              ((PR.relClass Z (standardSingularSimplex 2) hσR).hom (ULift.up 1))) := by
      have h1 :
          HomologicalComplex.homologyMap
              (((SSetPair.chainComplexFunctor (ModuleCat ℤ)).map eIso.hom).app
                (TopPair.toSSetPair.obj PR)) 2 ≫
            TopPair.singularHomologyMap gPair (ModuleCat.of ℤ ℤ) 2 =
          TopPair.singularHomologyMap gPair Z 2 ≫
            HomologicalComplex.homologyMap
              (((SSetPair.chainComplexFunctor (ModuleCat ℤ)).map eIso.hom).app
                (TopPair.toSSetPair.obj P)) 2 := by
        dsimp only [TopPair.singularHomologyMap, SSetPair.homologyMap]
        rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
        exact congrArg (fun φ => HomologicalComplex.homologyMap φ 2)
          ((((SSetPair.chainComplexFunctor (ModuleCat ℤ)).map eIso.hom).naturality
            (TopPair.toSSetPair.map gPair)).symm)
      have h2 : (relativeHomologyFunctor ℤ 2).map gPair ≫ (relativeHomologyTauCetiIso ℤ P 2).hom =
          (relativeHomologyTauCetiIso ℤ PR 2).hom ≫ TopPair.singularHomologyMap gPair B 2 :=
        relativeHomologyTauCetiIso_naturality ℤ gPair 2
      have h3 : TopPair.singularHomologyMap gPair B 2 ≫ (relativeHomologyTauCetiIso ℤ P 2).inv =
          (relativeHomologyTauCetiIso ℤ PR 2).inv ≫
            ((relativeHomologyFunctor ℤ 2).map gPair) := by
        rw [← cancel_mono (relativeHomologyTauCetiIso ℤ P 2).hom, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, h2, Iso.inv_hom_id_assoc]
      have hsq : TopPair.singularHomologyMap gPair Z 2 ≫ (relativeHomologyULiftIntegralIso P 2).hom =
          (relativeHomologyULiftIntegralIso PR 2).hom ≫ (relativeHomologyFunctor ℤ 2).map gPair := by
        rw [hcoeff_hom P, hcoeff_hom PR, ← Category.assoc, ← h1, Category.assoc, h3, Category.assoc]
      exact ConcreteCategory.congr_hom hsq _
    have hmap_rel := ConcreteCategory.congr_hom
      (TopPair.relClass_singularHomologyMap Z (standardSingularSimplex 2) hσR gPair) (ULift.up 1)
    rw [← hmap_rel]
    change (relativeHomologyULiftIntegralIso P 2).hom
        (TopPair.singularHomologyMap gPair Z 2
          ((PR.relClass Z (standardSingularSimplex 2) hσR).hom (ULift.up 1))) = _
    rw [hnat, hrelR]
    change relativeHomologyMap ℤ 2
        ((standardComplexRealPairIso 1).inv ≫ puncturedOneToComplexPair ℂ)
        (standardLocalClass ℤ 2) = _
    rw [relativeHomologyMap_comp]
    rfl
  -- Step 3: Compare in `P.singularHomology Z 2` using the isomorphism
  -- `Φ := (singularHomologyComplSingletonIsoOfOrientation Z (refl ℂ) _ Complex.orientation _).hom`.
  rw [← hrelC, ← map_neg]
  congr 1
  let ΦIso := singularHomologyComplSingletonIsoOfOrientation Z (OpenPartialHomeomorph.refl ℂ)
    (x := (0 : ℂ)) (by simp) (n := 1) Complex.orientation Complex.finrank_real_complex
  apply ΦIso.toLinearEquiv.injective
  change ΦIso.hom (Complex.orientation.localOrientation Complex.finrank_real_complex).val =
    ΦIso.hom (-((P.relClass Z σC hσC).hom (ULift.up 1)))
  have hΦeq := singularHomologyComplSingletonIsoOfOrientation_refl_hom_eq_radialProjection Z
    Complex.orientation Complex.finrank_real_complex 0 (LinearIsometryEquiv.refl ℝ ℂ) (by simp)
  rw [Circle.radialProjectionAt_refl_zero] at hΦeq
  have hLHS : ΦIso.hom (Complex.orientation.localOrientation Complex.finrank_real_complex).val =
      ULift.up 1 := by
    have h1 := SymplecticGeometry.singularHomologyOneIso_singularHomologyδ_localOrientation_complexOrientation
    have h2 := ConcreteCategory.congr_hom hΦeq
      (Complex.orientation.localOrientation Complex.finrank_real_complex).val
    rw [h2]
    exact h1
  let f₀ : I → ℂ := fun t => ((t : ℝ) : ℂ) + (2 * (t : ℝ) - 1) * Complex.I
  let f₁ : I → ℂ := fun t => ((1 - 2 * (t : ℝ) : ℝ) : ℂ) - (t : ℝ) * Complex.I
  let f₂ : I → ℂ := fun t => ((1 - (t : ℝ) : ℝ) : ℂ) + (t : ℝ) * Complex.I
  let θ₀ : C(I, ℝ) :=
    ⟨fun s => Real.pi + Complex.arg (f₀ s), by
      refine continuous_const.add ?_
      rw [continuous_iff_continuousAt]
      intro s
      have harg : ContinuousAt Complex.arg (f₀ s) := by
        apply Complex.continuousAt_arg
        by_cases hs : (s : ℝ) = 0
        · right; simp [f₀, hs]
        · left; simp [f₀, lt_of_le_of_ne s.2.1 (Ne.symm hs)]
      exact harg.comp (by fun_prop : Continuous f₀).continuousAt⟩
  let θ₁ : C(I, ℝ) :=
    ⟨fun s => Complex.arg (f₁ s), by
      rw [continuous_iff_continuousAt]
      intro s
      have harg : ContinuousAt Complex.arg (f₁ s) := by
        apply Complex.continuousAt_arg
        by_cases hs : (s : ℝ) = 0
        · left; simp [f₁, hs]
        · right; simp [f₁, hs]
      exact harg.comp (by fun_prop : Continuous f₁).continuousAt⟩
  let θ₂ : C(I, ℝ) :=
    ⟨fun s => Complex.arg (f₂ s), by
      rw [continuous_iff_continuousAt]
      intro s
      have harg : ContinuousAt Complex.arg (f₂ s) := by
        apply Complex.continuousAt_arg
        by_cases hs : (s : ℝ) = 0
        · left; simp [f₂, hs]
        · right; simp [f₂, hs]
      exact harg.comp (by fun_prop : Continuous f₂).continuousAt⟩
  have hθ₂₁ : θ₂ 0 = θ₁ 0 := by simp [θ₂, θ₁, f₂, f₁]
  have hθ₂₀ : θ₂ 1 = θ₀ 0 := by
    change Complex.arg (f₂ 1) = Real.pi + Complex.arg (f₀ 0)
    have hf2 : f₂ 1 = Complex.I := by simp [f₂]
    have hf0 : f₀ 0 = -Complex.I := by simp [f₀]
    rw [hf2, hf0, Complex.arg_I, Complex.arg_neg_I]
    ring
  have hθ₀₁ : θ₀ 1 = θ₁ 1 + 2 * Real.pi := by
    change Real.pi + Complex.arg (f₀ 1) = Complex.arg (f₁ 1) + 2 * Real.pi
    have hf0 : f₀ 1 = 1 + Complex.I := by simp [f₀]; ring
    have hf1 : f₁ 1 = -(1 + Complex.I) := by simp [f₁]; ring
    rw [hf0, hf1]
    have him : 0 < (1 + Complex.I).im := by simp
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
    ring
  have hCircle := Circle.liftCycles_simplex₁_exp_comp_homologyπ Z θ₀ θ₁ θ₂ hθ₂₁ hθ₂₀ hθ₀₁
  let tC : Fin 3 → (TopCat.toSSet.obj P.snd) _⦋1⦌ :=
    fun i => (TopCat.toSSet.map (TopPair.Hom.snd gPair)).app _ (standardFaceSimplex 1 i)
  have htC : ∀ i : Fin 3, (TopCat.toSSet.obj P.fst).δ i σC = (TopCat.toSSet.map P.map).app _ (tC i) :=
    fun i => SSetPair.δ_app_right_eq_hom_app (Q := TopPair.toSSetPair.obj PR)
      (TopPair.toSSetPair.map gPair) (standardSingularSimplex 2) i (standardFaceSimplex 1 i) (htR i)
  have hexp_arg (z : ℂ) (hz : z ≠ 0) :
      (Circle.exp (Complex.arg z) : ℂ) = ‖z‖⁻¹ • z := by
    rw [Circle.coe_exp, Complex.real_smul]
    have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hmul := Complex.norm_mul_exp_arg_mul_I z
    calc Complex.exp (↑(Complex.arg z) * Complex.I)
        = (‖z‖ : ℂ)⁻¹ * ((‖z‖ : ℂ) * Complex.exp (↑(Complex.arg z) * Complex.I)) := by
          rw [inv_mul_cancel_left₀ hnorm]
      _ = (‖z‖ : ℂ)⁻¹ * z := by rw [hmul]
      _ = ((‖z‖⁻¹ : ℝ) : ℂ) * z := by push_cast; rfl
  have htC_val (i : Fin 3) (w : Convexity.StdSimplex ℝ (Fin 2)) :
      (((P.snd.toSSetObjEquiv _ (tC i)) w).val : ℂ) =
        ((standardAffineSimplex 2 (Convexity.StdSimplex.map i.succAbove w) 0 : ℝ) : ℂ) +
          ((standardAffineSimplex 2 (Convexity.StdSimplex.map i.succAbove w) 1 : ℝ) : ℂ) * Complex.I := by
    have h1 : (((P.snd.toSSetObjEquiv _ (tC i)) w).val : ℂ) =
        (TopPair.Hom.snd gPair (standardFaceMap 1 i w)).val := by
      dsimp only [tC]
      rw [TopCat.toSSetObjEquiv_toSSet_map_app]
      simp only [ContinuousMap.comp_apply, standardFaceSimplex]
      rfl
    have h2 : (TopPair.Hom.snd gPair (standardFaceMap 1 i w)).val =
        TopPair.Hom.fst gPair (standardFaceMap 1 i w).val :=
      congrArg (fun f : PR.snd ⟶ P.fst => f (standardFaceMap 1 i w)) gPair.w
    exact h1.trans (h2.trans (hgPair_apply _))
  have hmap_self (i : Fin 3) (w : Convexity.StdSimplex ℝ (Fin 2)) :
      (Convexity.StdSimplex.map i.succAbove w).weights i = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact Fin.succAbove_ne i j hj)
  have hmap_img (i : Fin 3) (w : Convexity.StdSimplex ℝ (Fin 2)) (j : Fin 2) :
      (Convexity.StdSimplex.map i.succAbove w).weights (i.succAbove j) = w.weights j := by
    change (Finsupp.mapDomain i.succAbove w.weights) (i.succAbove j) = w.weights j
    exact Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective w.weights j
  have hrad_t0 : (TopCat.toSSet.map (TopCat.ofHom Circle.radialProjection)).app _ (tC 0) =
      TauCeti.TopCat.simplex₁ (Circle.exp.comp θ₀) := by
    apply ((TopCat.of Circle).toSSetObjEquiv _).injective
    have hmap := TopCat.toSSetObjEquiv_toSSet_map_app
      (TopCat.ofHom Circle.radialProjection) (tC 0)
    rw [hmap, TauCeti.TopCat.toSSetObjEquiv_simplex₁]
    ext w
    simp only [ContinuousMap.comp_apply, TopCat.hom_ofHom, ContinuousMap.coe_ofClass,
      Circle.coe_radialProjection_apply]
    set s := Convexity.StdSimplex.homeomorphI w
    have hw : w = Convexity.StdSimplex.homeomorphI.symm s := (Equiv.symm_apply_apply _ w).symm
    have hz : ((((TopCat.of ({0}ᶜ : Set ℂ)).toSSetObjEquiv _ (tC 0)) w).val : ℂ) = -f₀ s := by
      change (((P.snd.toSSetObjEquiv _ (tC 0)) w).val : ℂ) = -f₀ s
      rw [htC_val 0 w, hw]
      set ws := Convexity.StdSimplex.homeomorphI.symm s
      have h0 : (Convexity.StdSimplex.map (0 : Fin 3).succAbove ws).weights 0 = 0 :=
        hmap_self 0 ws
      have h1 : (Convexity.StdSimplex.map (0 : Fin 3).succAbove ws).weights 1 = 1 - (s : ℝ) :=
        (hmap_img 0 ws 0).trans (Convexity.StdSimplex.homeomorphI_symm_weights_zero s)
      have h2 : (Convexity.StdSimplex.map (0 : Fin 3).succAbove ws).weights 2 = (s : ℝ) :=
        (hmap_img 0 ws 1).trans (Convexity.StdSimplex.homeomorphI_symm_weights_one s)
      change (((Convexity.StdSimplex.map (0 : Fin 3).succAbove ws).weights 0 -
          (Convexity.StdSimplex.map (0 : Fin 3).succAbove ws).weights 2 : ℝ) : ℂ) +
        (((Convexity.StdSimplex.map (0 : Fin 3).succAbove ws).weights 1 -
          (Convexity.StdSimplex.map (0 : Fin 3).succAbove ws).weights 2 : ℝ) : ℂ) * Complex.I = -f₀ s
      rw [h0, h1, h2]
      simp only [f₀]; push_cast; ring
    have hzne : f₀ s ≠ 0 := by
      intro h0
      have hmem := (((TopCat.of ({0}ᶜ : Set ℂ)).toSSetObjEquiv _ (tC 0)) w).property
      apply hmem
      simp [hz, h0]
    rw [hz]
    simp only [θ₀, ContinuousMap.coe_mk]
    rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp Real.pi,
      show (Real.pi : ℂ) * Complex.I = Real.pi * Complex.I from rfl,
      Complex.exp_pi_mul_I,
      show Convexity.StdSimplex.homeomorphI.toContinuousMap w = s from rfl,
      hexp_arg _ hzne, norm_neg, neg_one_mul, smul_neg]
  have hrad_t1 : (TopCat.toSSet.map (TopCat.ofHom Circle.radialProjection)).app _ (tC 1) =
      TauCeti.TopCat.simplex₁ (Circle.exp.comp θ₁) := by
    apply ((TopCat.of Circle).toSSetObjEquiv _).injective
    have hmap := TopCat.toSSetObjEquiv_toSSet_map_app
      (TopCat.ofHom Circle.radialProjection) (tC 1)
    rw [hmap, TauCeti.TopCat.toSSetObjEquiv_simplex₁]
    ext w
    simp only [ContinuousMap.comp_apply, TopCat.hom_ofHom, ContinuousMap.coe_ofClass,
      Circle.coe_radialProjection_apply]
    set s := Convexity.StdSimplex.homeomorphI w
    have hw : w = Convexity.StdSimplex.homeomorphI.symm s := (Equiv.symm_apply_apply _ w).symm
    have hz : ((((TopCat.of ({0}ᶜ : Set ℂ)).toSSetObjEquiv _ (tC 1)) w).val : ℂ) = f₁ s := by
      change (((P.snd.toSSetObjEquiv _ (tC 1)) w).val : ℂ) = f₁ s
      rw [htC_val 1 w, hw]
      set ws := Convexity.StdSimplex.homeomorphI.symm s
      have h0 : (Convexity.StdSimplex.map (1 : Fin 3).succAbove ws).weights 0 = 1 - (s : ℝ) :=
        (hmap_img 1 ws 0).trans (Convexity.StdSimplex.homeomorphI_symm_weights_zero s)
      have h1 : (Convexity.StdSimplex.map (1 : Fin 3).succAbove ws).weights 1 = 0 :=
        hmap_self 1 ws
      have h2 : (Convexity.StdSimplex.map (1 : Fin 3).succAbove ws).weights 2 = (s : ℝ) :=
        (hmap_img 1 ws 1).trans (Convexity.StdSimplex.homeomorphI_symm_weights_one s)
      change (((Convexity.StdSimplex.map (1 : Fin 3).succAbove ws).weights 0 -
          (Convexity.StdSimplex.map (1 : Fin 3).succAbove ws).weights 2 : ℝ) : ℂ) +
        (((Convexity.StdSimplex.map (1 : Fin 3).succAbove ws).weights 1 -
          (Convexity.StdSimplex.map (1 : Fin 3).succAbove ws).weights 2 : ℝ) : ℂ) * Complex.I = f₁ s
      rw [h0, h1, h2]
      simp only [f₁]; push_cast; ring
    have hzne : f₁ s ≠ 0 := by
      intro h0
      have hmem := (((TopCat.of ({0}ᶜ : Set ℂ)).toSSetObjEquiv _ (tC 1)) w).property
      apply hmem
      simp [hz, h0]
    rw [hz]
    exact (hexp_arg _ hzne).symm
  have hrad_t2 : (TopCat.toSSet.map (TopCat.ofHom Circle.radialProjection)).app _ (tC 2) =
      TauCeti.TopCat.simplex₁ (Circle.exp.comp θ₂) := by
    apply ((TopCat.of Circle).toSSetObjEquiv _).injective
    have hmap := TopCat.toSSetObjEquiv_toSSet_map_app
      (TopCat.ofHom Circle.radialProjection) (tC 2)
    rw [hmap, TauCeti.TopCat.toSSetObjEquiv_simplex₁]
    ext w
    simp only [ContinuousMap.comp_apply, TopCat.hom_ofHom, ContinuousMap.coe_ofClass,
      Circle.coe_radialProjection_apply]
    set s := Convexity.StdSimplex.homeomorphI w
    have hw : w = Convexity.StdSimplex.homeomorphI.symm s := (Equiv.symm_apply_apply _ w).symm
    have hz : ((((TopCat.of ({0}ᶜ : Set ℂ)).toSSetObjEquiv _ (tC 2)) w).val : ℂ) = f₂ s := by
      change (((P.snd.toSSetObjEquiv _ (tC 2)) w).val : ℂ) = f₂ s
      rw [htC_val 2 w, hw]
      set ws := Convexity.StdSimplex.homeomorphI.symm s
      have h0 : (Convexity.StdSimplex.map (2 : Fin 3).succAbove ws).weights 0 = 1 - (s : ℝ) :=
        (hmap_img 2 ws 0).trans (Convexity.StdSimplex.homeomorphI_symm_weights_zero s)
      have h1 : (Convexity.StdSimplex.map (2 : Fin 3).succAbove ws).weights 1 = (s : ℝ) :=
        (hmap_img 2 ws 1).trans (Convexity.StdSimplex.homeomorphI_symm_weights_one s)
      have h2 : (Convexity.StdSimplex.map (2 : Fin 3).succAbove ws).weights 2 = 0 :=
        hmap_self 2 ws
      change (((Convexity.StdSimplex.map (2 : Fin 3).succAbove ws).weights 0 -
          (Convexity.StdSimplex.map (2 : Fin 3).succAbove ws).weights 2 : ℝ) : ℂ) +
        (((Convexity.StdSimplex.map (2 : Fin 3).succAbove ws).weights 1 -
          (Convexity.StdSimplex.map (2 : Fin 3).succAbove ws).weights 2 : ℝ) : ℂ) * Complex.I = f₂ s
      rw [h0, h1, h2]
      simp only [f₂]; push_cast; ring
    have hzne : f₂ s ≠ 0 := by
      intro h0
      have hmem := (((TopCat.of ({0}ᶜ : Set ℂ)).toSSetObjEquiv _ (tC 2)) w).property
      apply hmem
      simp [hz, h0]
    rw [hz]
    exact (hexp_arg _ hzne).symm
  have hδ : P.relClass Z σC hσC ≫ ΦIso.hom = -𝟙 Z := by
    let radMap : P.snd ⟶ TopCat.of Circle := TopCat.ofHom Circle.radialProjection
    have hcomp_lift :
        ((TopCat.toSSet.obj P.snd).chainComplex Z).liftCycles
            ((TopCat.toSSet.obj P.snd).ιChainComplex (R := Z) (tC 0) -
              (TopCat.toSSet.obj P.snd).ιChainComplex (R := Z) (tC 1) +
              (TopCat.toSSet.obj P.snd).ιChainComplex (R := Z) (tC 2)) 0 (by simp)
            (SSetPair.ιChainComplex_sub_add_comp_d (Q := TopPair.toSSetPair.obj P) Z σC tC htC 0) ≫
          ((TopCat.toSSet.obj P.snd).chainComplex Z).homologyπ 1 ≫
          HomologicalComplex.homologyMap
            (SSet.chainComplexMap (TopCat.toSSet.map radMap) Z) 1 =
        -(Circle.singularHomologyOneIso Z).inv := by
      rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc]
      refine Eq.trans ?_ hCircle
      congr 1
      rw [← cancel_mono (((TopCat.toSSet.obj (TopCat.of Circle)).chainComplex Z).iCycles 1),
        Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
        HomologicalComplex.liftCycles_i]
      erw [HomologicalComplex.liftCycles_i]
      simp only [Preadditive.add_comp, Preadditive.sub_comp, SSet.ι_chainComplexMap_f]
      exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg _ hrad_t0) (congrArg _ hrad_t1))
        (congrArg _ hrad_t2)
    have hδ0 := TopPair.relClass_singularHomologyδ_two P Z σC hσC tC htC
    rw [hΦeq, ← Category.assoc, hδ0]
    have hstep :
        (((TopCat.toSSet.obj P.snd).chainComplex Z).liftCycles
            ((TopCat.toSSet.obj P.snd).ιChainComplex (R := Z) (tC 0) -
              (TopCat.toSSet.obj P.snd).ιChainComplex (R := Z) (tC 1) +
              (TopCat.toSSet.obj P.snd).ιChainComplex (R := Z) (tC 2)) 0 (by simp)
            (SSetPair.ιChainComplex_sub_add_comp_d (Q := TopPair.toSSetPair.obj P) Z σC tC htC 0) ≫
          ((TopCat.toSSet.obj P.snd).chainComplex Z).homologyπ 1) ≫
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Z).map
            (TopCat.ofHom Circle.radialProjection) ≫
          (Circle.singularHomologyOneIso Z).hom) =
        (((TopCat.toSSet.obj P.snd).chainComplex Z).liftCycles
            ((TopCat.toSSet.obj P.snd).ιChainComplex (R := Z) (tC 0) -
              (TopCat.toSSet.obj P.snd).ιChainComplex (R := Z) (tC 1) +
              (TopCat.toSSet.obj P.snd).ιChainComplex (R := Z) (tC 2)) 0 (by simp)
            (SSetPair.ιChainComplex_sub_add_comp_d (Q := TopPair.toSSetPair.obj P) Z σC tC htC 0) ≫
          ((TopCat.toSSet.obj P.snd).chainComplex Z).homologyπ 1 ≫
          HomologicalComplex.homologyMap
            (SSet.chainComplexMap (TopCat.toSSet.map radMap) Z) 1) ≫
          (Circle.singularHomologyOneIso Z).hom := by
      simp only [Category.assoc]; rfl
    refine hstep.trans ?_
    rw [hcomp_lift]
    exact (Preadditive.neg_comp _ _).trans
      (congrArg Neg.neg (Circle.singularHomologyOneIso Z).inv_hom_id)
  rw [hLHS, map_neg]
  have hRHS := ConcreteCategory.congr_hom hδ (ULift.up 1)
  change (ΦIso.hom ((P.relClass Z σC hσC).hom (ULift.up 1))) = -ULift.up 1 at hRHS
  rw [hRHS, neg_neg]

end

end HodgeAtoms
