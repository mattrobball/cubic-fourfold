module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_degree_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.cubic_line_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.cubic_vanishing_direction
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

public section

open CategoryTheory AlgebraicGeometry Limits Opposite MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- There exists an integral homology class of hyperplane degree one for a smooth cubic fourfold. -/
theorem exists_degOne_class
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let Y := («def.cubic_fourfold» F hF hhom hSmooth).2.1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (cubicHypersurface_isIntegral F hF hhom hSmooth).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left
        isIntegral := inferInstanceAs (AlgebraicGeometry.IsIntegral Y.left)
        structureMap := Y.hom
        smooth := inferInstanceAs (AlgebraicGeometry.Smooth Y.hom)
        projective := inferInstanceAs (IsProjective Y.hom) }
    letI : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
    letI : IsProjective V.over.hom := V.projective
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 V.over.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    let i : Y ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : AlgebraicGeometry.IsClosedImmersion i.left :=
      cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let Ttop := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let HQ : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
    let HC : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
    letI : ∀ k, Module ℚ (HC k) := fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
    let P : HC 2 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (HodgeAtoms.singularCochainULiftIso ℚ Ttop).1).inv ≫
        (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) Ttop).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (HodgeAtoms.singularCochainULiftIso ℂ Ttop).1).hom).hom
        (hyperplaneClass Y i : HQ 2)
    let degOne (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        Prop :=
      (Ttop.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 P).hom
        (HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
          (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β)) = 1
    ∃ β₀ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over),
      degOne β₀ := by
  intro Y V iOver Ttop HQ HC P degOne
  classical
  have hFhom : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom
  -- Find a nonzero point `p` on the cubic.
  obtain ⟨p, hp, hpF⟩ : ∃ p : Fin 6 → ℂ, p ≠ 0 ∧ MvPolynomial.eval p F = 0 := by
    by_contra hno
    push Not at hno
    let v : ℂ → Fin 6 → ℂ := fun s => ![1, s, 0, 0, 0, 0]
    let w : ℂ → Fin 6 → ℂ := fun u => ![u, 1, 0, 0, 0, 0]
    let f : Fin 6 → Polynomial ℂ := ![1, Polynomial.X, 0, 0, 0, 0]
    have hev : ∀ s, Polynomial.eval s (MvPolynomial.aeval f F) = MvPolynomial.eval (v s) F := by
      intro s
      have hgen : ∀ G : MvPolynomial (Fin 6) ℂ, Polynomial.eval s (MvPolynomial.aeval f G) =
          MvPolynomial.eval (fun i => Polynomial.eval s (f i)) G := by
        intro G
        induction G using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp]
      have hpt : (fun i => Polynomial.eval s (f i)) = v s := by
        funext i
        fin_cases i <;> simp [v, f]
      rw [hgen F, hpt]
    have hv : ∀ s, v s ≠ 0 := fun s h0 =>
      one_ne_zero (by simpa [v] using congrFun h0 0 : (1 : ℂ) = 0)
    have hdeg : (MvPolynomial.aeval f F : Polynomial ℂ).degree = 0 := by
      by_contra hd
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ hd
      exact hno (v s) (hv s) (by rw [← hev]; exact hs)
    obtain ⟨c, hc⟩ : ∃ c, (MvPolynomial.aeval f F : Polynomial ℂ) = Polynomial.C c :=
      ⟨_, Polynomial.eq_C_of_degree_eq_zero hdeg⟩
    have hconst : ∀ s, MvPolynomial.eval (v s) F = c := fun s => by
      rw [← hev, hc, Polynomial.eval_C]
    have hw : ∀ u : ℂ, u ≠ 0 → MvPolynomial.eval (w u) F = c * u ^ 3 := by
      intro u hu
      have hwu : w u = u • v u⁻¹ := by
        funext i
        fin_cases i <;> simp [v, w, hu]
      rw [hwu, hFhom.eval_smul, hconst]
      ring
    have hwc : Continuous w := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp [w] <;> fun_prop
    have hcont : Continuous fun u => MvPolynomial.eval (w u) F :=
      (MvPolynomial.continuous_eval F).comp hwc
    have heq : (fun u => MvPolynomial.eval (w u) F) = fun u => c * u ^ 3 :=
      Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hcont (by fun_prop)
        (fun u hu => hw u hu)
    have h0 : MvPolynomial.eval (w 0) F = 0 := by simpa using congrFun heq 0
    have hw0 : w 0 ≠ 0 := fun h =>
      one_ne_zero (by simpa [w] using congrFun h 1 : (1 : ℂ) = 0)
    exact hno (w 0) hw0 h0
  obtain ⟨v, hnotprop, hvan⟩ := cubicVanishingDirection F hFhom p hp hpF
  obtain ⟨ii, hpi⟩ : ∃ ii : Fin 6, p ii ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hp (funext hno)
  let x : Fin 6 → ℂ := fun k => (p ii)⁻¹ * p k
  let y : Fin 6 → ℂ := v
  have hxi : x ii = 1 := by
    dsimp only [x]
    exact inv_mul_cancel₀ hpi
  have hexj : ∃ j : Fin 6, y j - x j * y ii ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hnotprop
    refine ⟨y ii * (p ii)⁻¹, ?_⟩
    funext k
    have hk : y k = x k * y ii := sub_eq_zero.mp (hno k)
    calc
      y k = x k * y ii := hk
      _ = ((p ii)⁻¹ * p k) * y ii := by simp [x]
      _ = y ii * (p ii)⁻¹ * p k := by ring
  obtain ⟨jj, hjjne⟩ := hexj
  let d : ℂˣ := Units.mk0 (y jj - x jj * y ii) hjjne
  have hd : (d : ℂ) = y jj - x jj * y ii := rfl
  let b : Fin 6 → ℂ := fun k => ((d⁻¹ : ℂˣ) : ℂ) * (y k - y ii * x k)
  let a : Fin 6 → ℂ := fun k => x k - x jj * b k
  have hline_eval : ∀ t : ℂ, MvPolynomial.eval (fun r => x r + t * y r) F = 0 := by
    intro t
    have h := hvan (p ii)⁻¹ t
    have hfun : (fun r => x r + t * y r) = ((p ii)⁻¹ • p + t • v) := by
      funext r
      simp [x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact h
  let g0 : Fin 6 → Polynomial (MvPolynomial (Fin 6 ⊕ Fin 6) ℂ) := fun r =>
    Polynomial.C (MvPolynomial.X (Sum.inl r)) +
      Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X
  let U : Polynomial (MvPolynomial (Fin 6 ⊕ Fin 6) ℂ) :=
    MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C) g0 F
  let Ppoly : Polynomial ℂ :=
    MvPolynomial.aeval (fun r => Polynomial.C (x r) + Polynomial.C (y r) * Polynomial.X) F
  have hmapU : Polynomial.map (MvPolynomial.aeval (Sum.elim x y)).toRingHom U = Ppoly := by
    dsimp only [U, Ppoly]
    change Polynomial.mapRingHom (MvPolynomial.aeval (Sum.elim x y)).toRingHom
      (MvPolynomial.eval₂ _ _ F) = MvPolynomial.aeval _ F
    rw [MvPolynomial.hom_eval₂, MvPolynomial.aeval_def]
    congr 1
    · ext c
      simp
    · ext r
      simp [g0]
  have hPeval : ∀ t : ℂ, Polynomial.eval t Ppoly =
      MvPolynomial.eval (fun r => x r + t * y r) F := by
    intro t
    dsimp only [Ppoly]
    have hgen : ∀ G : MvPolynomial (Fin 6) ℂ,
        Polynomial.eval t (MvPolynomial.aeval
          (fun r => Polynomial.C (x r) + Polynomial.C (y r) * Polynomial.X) G) =
        MvPolynomial.eval (fun r => x r + t * y r) G := by
      intro G
      induction G using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p r hp =>
          have h1 : Polynomial.eval t (MvPolynomial.aeval
              (fun r => Polynomial.C (x r) + Polynomial.C (y r) * Polynomial.X)
              (p * MvPolynomial.X r)) =
              Polynomial.eval t (MvPolynomial.aeval
                (fun r => Polynomial.C (x r) + Polynomial.C (y r) * Polynomial.X) p) *
                (x r + t * y r) := by
            rw [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            ring
          have h2 : MvPolynomial.eval (fun r => x r + t * y r)
              (p * MvPolynomial.X r) =
              MvPolynomial.eval (fun r => x r + t * y r) p * (x r + t * y r) := by
            rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
          rw [h1, h2, hp]
    exact hgen F
  have hPpoly_zero : Ppoly = 0 := by
    apply Polynomial.funext
    intro t
    rw [hPeval t, hline_eval t]
    simp
  have hcoeff : ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (U.coeff k) = 0 := by
    intro k
    have hk : Ppoly.coeff k = 0 := by rw [hPpoly_zero]; simp
    rw [← hmapU, Polynomial.coeff_map] at hk
    exact hk
  have hab := incidence_coeff_vanish_imp_ab_vanish F hhom x y ii jj hxi d hd hcoeff
  dsimp only [b, a] at hab
  obtain ⟨⟨hai, haj, hbi, hbj⟩, hxy, hF0, hF1⟩ := hab
  obtain ⟨l, hl_line⟩ := line_exists a b ii jj hai haj hbi hbj
  obtain ⟨lV, hlV_eq⟩ := line_factors_cubic F hF hhom a b ii jj hai haj hbi hbj
    l hl_line hF0 hF1
  have hlinebase := line_toBase a b ii jj hai haj hbi hbj l hl_line
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) =
      𝟙 (Spec (CommRingCat.of ℂ)) := by
    have h : CommRingCat.ofHom (algebraMap ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) := by
      ext z; simp
    rw [h, Spec.map_id]
  rw [hspec, Category.comp_id] at hlinebase
  let P5 : Scheme.{0} := _root_.ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
  let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
    ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
  have hcmp' : (standardProjectiveComparison 5).hom ≫ toBaseP5 =
      (standardProjectiveO1 5).1.hom := by
    have h1 : (standardProjectiveComparison 5).hom ≫ toBaseP5 =
        Proj.projToSpec (Fin 6) ℂ := IsPullback.isoPullback_hom_fst _
    have hProj : (standardProjectiveO1 5).1.hom = Proj.projToSpec (Fin 6) ℂ := by
      change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
      rw [Proj.toSpecCoeff_def]
      rfl
    exact h1.trans hProj.symm
  have hiP5' : (iOver.left ≫ (standardProjectiveComparison 5).hom) ≫ toBaseP5 =
      V.structureMap :=
    (Category.assoc _ _ _).trans ((congrArg (iOver.left ≫ ·) hcmp').trans (Over.w iOver))
  have hlV_base : lV ≫ V.structureMap =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) := by
    have hl_eq : lV ≫ (iOver.left ≫ (standardProjectiveComparison 5).hom) = l := hlV_eq
    calc
      lV ≫ V.structureMap
          = lV ≫ ((iOver.left ≫ (standardProjectiveComparison 5).hom) ≫ toBaseP5) :=
              (congrArg (fun m => lV ≫ m) hiP5').symm
      _ = (lV ≫ (iOver.left ≫ (standardProjectiveComparison 5).hom)) ≫ toBaseP5 := by
              rw [Category.assoc]
      _ = l ≫ toBaseP5 := by rw [hl_eq]
      _ = ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) := hlinebase
  have hlV_pt : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (v : Fin 2 → B)
      (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap ℂ B (a k) + v 1 * algebraMap ℂ B (b k)) = ⊤),
      projectiveCoordinatePoint (R := ℂ) v hv ≫ lV ≫
          (iOver.left ≫ (standardProjectiveComparison 5).hom) =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap ℂ B (a k) + v 1 * algebraMap ℂ B (b k)) hw := by
    intro B _ _ v hv hw
    have hl := hl_line B v hv hw
    have hl0 : lV ≫ (iOver.left ≫ (standardProjectiveComparison 5).hom) = l := hlV_eq
    rw [hl0]
    exact hl
  exact ⟨_, line_over_C_fibreDegree_degOne F hF hhom hSmooth a b ii jj hai haj hbi hbj
    (x jj) (y ii) (y jj) d hd lV hlV_base hlV_pt⟩

end HodgeAtoms
