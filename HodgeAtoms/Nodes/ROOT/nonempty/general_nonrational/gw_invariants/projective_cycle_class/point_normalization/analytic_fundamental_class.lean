module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import TauCeti.AlgebraicTopology.Singular.Reduced
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.FundamentalClass
import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.ComplexClass
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClass
import Other.AlgebraicTopology.LocalHomology.ChartFundamentalClass
import Other.AlgebraicGeometry.Cycle.SmoothPair.PointCoclassSection
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass.api

@[expose] public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory

namespace HodgeAtoms

/-- The projection of the integral singular vertex class at a point of a zero-dimensional
chart is the chart local class. -/
private theorem vertex_projection_eq_chartLocalClass_zero {M : Type} [TopologicalSpace M]
    [T1Space M] (φ : OpenPartialHomeomorph M (Fin 0 → ℂ)) (x : M) (hx : x ∈ φ.source) :
    (relativeHomologyProjection ℤ (pointComplementPair x) 0).hom
        ((TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) x).hom 1) =
      chartLocalClass 0 φ x hx := by
  have hprojNat : ∀ {P Q : TopPair.{0}} (g : P ⟶ Q) (a : Homology ℤ P.fst 0),
      relativeHomologyMap ℤ 0 g ((relativeHomologyProjection ℤ P 0).hom a) =
        (relativeHomologyProjection ℤ Q 0).hom (homologyMap ℤ 0 (TopPair.Hom.fst g) a) := by
    intro P Q g a
    have hnat := TopPair.Homotopy.relativeChainProjection_naturality (R := ℤ) g
    have hmor := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) hnat
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hmor
    have helem := congrArg (fun m : Homology ℤ P.fst 0 ⟶ RelativeHomology ℤ Q 0 => m.hom a) hmor
    exact helem
  have hsecNat : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (y : X),
      homologyMap ℤ 0 f ((TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) y).hom 1) =
        (TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) (f y)).hom 1 := by
    intro X Y f y
    have h := TauCeti.singularHomology₀Section_naturality (ModuleCat.of ℤ ℤ) f y
    have helem := congrArg
      (fun m : ModuleCat.of ℤ ℤ ⟶ ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
        (ModuleCat.of ℤ ℤ)).obj Y => m.hom (1 : ℤ)) h
    exact helem
  have hA : (relativeHomologyProjection ℤ (puncturedPair ℝ 0) 0).hom
        ((TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ)
          (0 : Fin 0 → ℝ)).hom 1) =
      standardLocalClass ℤ 0 := by
    have hv : TopCat.toSSetObj₀Equiv.symm (0 : Fin 0 → ℝ) =
        standardSingularSimplex 0 := by
      apply TopCat.toSSetObj₀Equiv.injective
      erw [Equiv.apply_symm_apply]
      exact Subsingleton.elim (0 : Fin 0 → ℝ) _
    let l : ModuleCat.of ℤ ℤ ⟶
        ((chainPairFunctor ℤ).obj (puncturedPair ℝ 0)).right.cycles 0 :=
      ((chainPairFunctor ℤ).obj (puncturedPair ℝ 0)).right.liftCycles
        ((TopCat.toSSet.obj (puncturedPair ℝ 0).fst).ιChainComplex
          (TopCat.toSSetObj₀Equiv.symm (0 : Fin 0 → ℝ))) 0 (by simp) (by
        rw [((chainPairFunctor ℤ).obj (puncturedPair ℝ 0)).right.shape 0 0 (by simp)]
        exact Limits.comp_zero)
    have hsecEq : TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) (0 : Fin 0 → ℝ) =
        l ≫ ((chainPairFunctor ℤ).obj (puncturedPair ℝ 0)).right.homologyπ 0 :=
      (TauCeti.singularHomology₀Section_def _ _).trans (SSet.ιHomology₀_def _ _)
    have hlift : l ≫ HomologicalComplex.cyclesMap
          (relativeChainProjection ℤ (puncturedPair ℝ 0)) 0 =
        standardLocalCycle ℤ 0 := by
      apply (cancel_mono ((standardLocalRelativeChainComplex ℤ 0).iCycles 0)).mp
      have hL : (l ≫ HomologicalComplex.cyclesMap
              (relativeChainProjection ℤ (puncturedPair ℝ 0)) 0) ≫
            (standardLocalRelativeChainComplex ℤ 0).iCycles 0 =
          (TopCat.toSSet.obj (puncturedPair ℝ 0).fst).ιChainComplex
              (TopCat.toSSetObj₀Equiv.symm (0 : Fin 0 → ℝ)) ≫
            (relativeChainProjection ℤ (puncturedPair ℝ 0)).f 0 :=
        (Category.assoc _ _ _).trans <|
          (congrArg (l ≫ ·) (HomologicalComplex.cyclesMap_i _ 0)).trans <|
            HomologicalComplex.liftCycles_i_assoc _ _ _ _ _ _
      rw [hL, standardLocalCycle_inclusion]
      erw [hv]
      rfl
    have hmor : TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ)
          (0 : Fin 0 → ℝ) ≫
          HomologicalComplex.homologyMap (relativeChainProjection ℤ (puncturedPair ℝ 0)) 0 =
        standardLocalCycle ℤ 0 ≫ (standardLocalRelativeChainComplex ℤ 0).homologyπ 0 := by
      have hNat : ((chainPairFunctor ℤ).obj (puncturedPair ℝ 0)).right.homologyπ 0 ≫
            HomologicalComplex.homologyMap (relativeChainProjection ℤ (puncturedPair ℝ 0)) 0 =
          HomologicalComplex.cyclesMap (relativeChainProjection ℤ (puncturedPair ℝ 0)) 0 ≫
            (standardLocalRelativeChainComplex ℤ 0).homologyπ 0 :=
        HomologicalComplex.homologyπ_naturality (relativeChainProjection ℤ (puncturedPair ℝ 0)) 0
      calc TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) (0 : Fin 0 → ℝ) ≫
              HomologicalComplex.homologyMap (relativeChainProjection ℤ (puncturedPair ℝ 0)) 0
          = (l ≫ ((chainPairFunctor ℤ).obj (puncturedPair ℝ 0)).right.homologyπ 0) ≫
              HomologicalComplex.homologyMap (relativeChainProjection ℤ (puncturedPair ℝ 0)) 0 :=
            congrArg (· ≫ _) hsecEq
        _ = l ≫ (((chainPairFunctor ℤ).obj (puncturedPair ℝ 0)).right.homologyπ 0 ≫
              HomologicalComplex.homologyMap (relativeChainProjection ℤ (puncturedPair ℝ 0)) 0) :=
            Category.assoc _ _ _
        _ = l ≫ (HomologicalComplex.cyclesMap (relativeChainProjection ℤ (puncturedPair ℝ 0)) 0 ≫
              (standardLocalRelativeChainComplex ℤ 0).homologyπ 0) :=
            congrArg (l ≫ ·) hNat
        _ = (l ≫ HomologicalComplex.cyclesMap (relativeChainProjection ℤ (puncturedPair ℝ 0)) 0) ≫
              (standardLocalRelativeChainComplex ℤ 0).homologyπ 0 :=
            (Category.assoc _ _ _).symm
        _ = standardLocalCycle ℤ 0 ≫ (standardLocalRelativeChainComplex ℤ 0).homologyπ 0 :=
            congrArg (· ≫ _) hlift
    exact ConcreteCategory.congr_hom hmor 1
  have hB : (relativeHomologyProjection ℤ (puncturedPair ℂ 0) 0).hom
        ((TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ)
          (0 : Fin 0 → ℂ)).hom 1) =
      standardComplexLocalClass ℤ 0 := by
    have hiso : (standardComplexRealRelativeHomologyIso ℤ 0).hom.hom
          (standardComplexLocalClass ℤ 0) = standardLocalClass ℤ 0 := by
      change (standardComplexRealRelativeHomologyIso ℤ 0).hom.hom
          ((standardComplexRealRelativeHomologyIso ℤ 0).inv.hom
            (standardLocalClass ℤ (0 * 2))) = _
      exact (standardComplexRealRelativeHomologyIso ℤ 0).inv_hom_id_apply _
    have h1 : (standardComplexRealRelativeHomologyIso ℤ 0).hom.hom
          ((relativeHomologyProjection ℤ (puncturedPair ℂ 0) 0).hom
            ((TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ)
              (0 : Fin 0 → ℂ)).hom 1)) =
        standardLocalClass ℤ 0 := by
      change relativeHomologyMap ℤ 0 (standardComplexRealPairIso 0).hom _ = _
      rw [hprojNat]
      have hsec := hsecNat (TopPair.Hom.fst (standardComplexRealPairIso 0).hom) (0 : Fin 0 → ℂ)
      have hfst : TopPair.Hom.fst (standardComplexRealPairIso 0).hom (0 : Fin 0 → ℂ) =
          (0 : Fin 0 → ℝ) := Subsingleton.elim (α := Fin 0 → ℝ) _ _
      erw [hfst] at hsec
      rw [hsec]
      exact hA
    have h2 := congrArg (standardComplexRealRelativeHomologyIso ℤ 0).inv.hom
      (h1.trans hiso.symm)
    simpa only [Iso.hom_inv_id_apply] using h2
  calc (relativeHomologyProjection ℤ (pointComplementPair x) 0).hom
        ((TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) x).hom 1)
      = relativeHomologyMap ℤ (2 * 0) (chartModelEmbeddingPair 0 φ x hx)
          (standardComplexLocalClass ℤ 0) := by
        rw [← hB, hprojNat]
        have hsec := hsecNat (TopPair.Hom.fst (chartModelEmbeddingPair 0 φ x hx)) (0 : Fin 0 → ℂ)
        have hfst : TopPair.Hom.fst (chartModelEmbeddingPair 0 φ x hx) (0 : Fin 0 → ℂ) = x :=
          chartModelEmbedding_zero 0 φ x hx
        erw [hfst] at hsec
        exact (congrArg (relativeHomologyProjection ℤ (pointComplementPair x) 0).hom hsec).symm
    _ = chartLocalClass 0 φ x hx :=
        (chartLocalClass_eq_chartModelEmbedding 0 φ x hx).symm

/-- Coefficient change to any commutative ring sends the integral singular vertex class
to the vertex class there. -/
theorem vertex_coefficientChange {R : Type} [CommRing R] (ρ : ℤ →+* R)
    (T : TopCat.{0}) (y : T) :
    (generalChainCoefficientChange.1 ρ).2.2.2.1 T 0
        ((TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) y).hom 1) =
      (TauCeti.singularHomology₀Section (ModuleCat.of R R) y).hom (ρ 1) := by
  let F := ModuleCat.restrictScalars ρ
  let coeff : ModuleCat.of ℤ ℤ ⟶ F.obj (ModuleCat.of R R) :=
    (generalChainCoefficientChange.1 ρ).1
  let X := TopCat.toSSet.obj T
  let v := TopCat.toSSetObj₀Equiv.symm y
  let CZ := X.chainComplex (ModuleCat.of ℤ ℤ)
  let CR := X.chainComplex (ModuleCat.of R R)
  let chainMap : CZ ⟶ (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj CR :=
    (generalChainCoefficientChange.1 ρ).2.1 T
  have hChain : X.ιChainComplex v ≫ chainMap.f 0 =
      coeff ≫ F.map (X.ιChainComplex v) :=
    (generalChainCoefficientChange.2.1 ρ).2.2.1 T 0 v
  have hCycles :
      CZ.liftCycles (X.ιChainComplex v) 0 (by simp) (by simp) ≫
        HomologicalComplex.cyclesMap chainMap 0 ≫ ((CR.sc 0).mapCyclesIso F).hom =
      coeff ≫ F.map (CR.liftCycles (X.ιChainComplex v) 0 (by simp) (by simp)) := by
    let lZ := CZ.liftCycles (X.ιChainComplex v) 0 (by simp) (by simp)
    let lR := CR.liftCycles (X.ιChainComplex v) 0 (by simp) (by simp)
    change (lZ ≫ HomologicalComplex.cyclesMap chainMap 0) ≫ ((CR.sc 0).mapCyclesIso F).hom =
      coeff ≫ F.map lR
    rw [← Iso.eq_comp_inv]
    apply (cancel_mono ((CR.sc 0).map F).iCycles).1
    have hL :
        (lZ ≫ HomologicalComplex.cyclesMap chainMap 0) ≫ ((CR.sc 0).map F).iCycles =
          X.ιChainComplex v ≫ chainMap.f 0 := by
      exact (Category.assoc _ _ _).trans <|
        (congrArg (lZ ≫ ·) (HomologicalComplex.cyclesMap_i chainMap 0)).trans <|
          HomologicalComplex.liftCycles_i_assoc CZ (X.ιChainComplex v) 0 (by simp) (by simp) _
    have hR :
        ((coeff ≫ F.map lR) ≫ ((CR.sc 0).mapCyclesIso F).inv) ≫ ((CR.sc 0).map F).iCycles =
          coeff ≫ F.map (X.ιChainComplex v) := by
      rw [Category.assoc, Category.assoc,
        ShortComplex.mapCyclesIso_inv_comp_iCycles, ← F.map_comp]
      exact congrArg (coeff ≫ F.map ·)
        (HomologicalComplex.liftCycles_i CR (X.ιChainComplex v) 0 (by simp) (by simp))
    exact hL.trans (hChain.trans hR.symm)
  have hExtend :
      TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) y ≫
          (HomologicalComplex.homologyMap chainMap 0 ≫ ((CR.sc 0).mapHomologyIso F).hom) =
        coeff ≫ F.map (TauCeti.singularHomology₀Section (ModuleCat.of R R) y) := by
    rw [TauCeti.singularHomology₀Section_def, TauCeti.singularHomology₀Section_def,
      SSet.ιHomology₀_def, SSet.ιHomology₀_def]
    let lZ := CZ.liftCycles (X.ιChainComplex v) 0 (by simp) (by simp)
    let lR := CR.liftCycles (X.ιChainComplex v) 0 (by simp) (by simp)
    have hNat :
        CZ.homologyπ 0 ≫ HomologicalComplex.homologyMap chainMap 0 =
          HomologicalComplex.cyclesMap chainMap 0 ≫
            ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj CR).homologyπ 0 :=
      ShortComplex.homologyπ_naturality ((HomologicalComplex.shortComplexFunctor _ _ 0).map
        chainMap)
    have hMap :
        ((CR.sc 0).map F).homologyπ ≫ ((CR.sc 0).mapHomologyIso F).hom =
          ((CR.sc 0).mapCyclesIso F).hom ≫ F.map (CR.sc 0).homologyπ :=
      ShortComplex.homologyπ_comp_mapHomologyIso_hom (CR.sc 0) F
    calc
      (lZ ≫ CZ.homologyπ 0) ≫
            (HomologicalComplex.homologyMap chainMap 0 ≫ ((CR.sc 0).mapHomologyIso F).hom)
        = lZ ≫ (CZ.homologyπ 0 ≫ HomologicalComplex.homologyMap chainMap 0) ≫
            ((CR.sc 0).mapHomologyIso F).hom := by
          rw [Category.assoc, Category.assoc]
      _ = lZ ≫ (HomologicalComplex.cyclesMap chainMap 0 ≫
            (((CR.sc 0).map F).homologyπ ≫ ((CR.sc 0).mapHomologyIso F).hom)) := by
          exact congrArg (lZ ≫ ·) ((congrArg (· ≫ ((CR.sc 0).mapHomologyIso F).hom) hNat).trans
            (Category.assoc _ _ _))
      _ = (lZ ≫ HomologicalComplex.cyclesMap chainMap 0 ≫ ((CR.sc 0).mapCyclesIso F).hom) ≫
            F.map (CR.homologyπ 0) := by
          exact (congrArg (lZ ≫ ·) (congrArg (HomologicalComplex.cyclesMap chainMap 0 ≫ ·)
            hMap)).trans (Category.assoc _ _ _).symm
      _ = (coeff ≫ F.map lR) ≫ F.map (CR.homologyπ 0) := by
          exact congrArg (· ≫ F.map (CR.homologyπ 0)) hCycles
      _ = coeff ≫ F.map (lR ≫ CR.homologyπ 0) := by
          rw [Category.assoc, ← F.map_comp]
  have hval :
      (HomologicalComplex.homologyMap chainMap 0 ≫ ((CR.sc 0).mapHomologyIso F).hom).hom
          ((TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) y).hom 1) =
        (TauCeti.singularHomology₀Section (ModuleCat.of R R) y).hom (ρ 1) := by
    have h := congrArg (fun g : ModuleCat.of ℤ ℤ ⟶ F.obj (X.homology (ModuleCat.of R R) 0) =>
      g.hom 1) hExtend
    have hcoeff : coeff.hom (1 : ℤ) = ρ 1 :=
      (generalChainCoefficientChange.2.1 ρ).1 1
    change (HomologicalComplex.homologyMap chainMap 0 ≫
        ((CR.sc 0).mapHomologyIso F).hom).hom
          ((TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) y).hom 1) =
        (coeff ≫ F.map (TauCeti.singularHomology₀Section (ModuleCat.of R R) y)).hom 1 at h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [hcoeff] at h
    exact h
  have hCoeff := (generalChainCoefficientChange.2.1 ρ).2.2.2.2.2.2.2.2.2.2.1 T 0
  simp only [Iso.symm_inv,
    CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app] at hCoeff
  rw [hCoeff]
  exact hval

/-- The rational image of the complex-oriented fundamental class of `Spec ℂ` is the
degree-zero singular class of its unique analytic point with coefficient one. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class"]
theorem complexSpec_rationalFundamentalClass :
    let X := Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))
    let T := TopCat.of (ComplexPoint X)
    let _ : AlgebraicGeometry.IsIntegral X.left := inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of ℂ)))
    let _ : SmoothOfRelativeDimension 0 X.hom :=
      inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec (CommRingCat.of ℂ))))
    let _ : IsProjective X.hom := complexSpecIdentity_isProjective
    let c := Classical.choose
      (analytic_manifold_orientation_fundamental_class 0 X).2.2.2.exists
    (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T 0 c =
      (TauCeti.singularHomology₀Section (X := T) (ModuleCat.of ℚ ℚ)
        (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))))).hom 1 := by
  intro X T _hInt _hSmooth _hProj c
  letI : AlgebraicGeometry.IsIntegral X.left := _hInt
  letI : SmoothOfRelativeDimension 0 X.hom := _hSmooth
  letI : IsProjective X.hom := _hProj
  have hu := (analytic_manifold_orientation_fundamental_class 0 X).2.2.2
  have hcv : Classical.choose hu.exists =
      (TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ)
        AlgebraicGeometry.ComplexPoint.complexSpecIdentityPoint).hom 1 := by
    apply hu.unique (Classical.choose_spec hu.exists)
    intro y φ _hφ hy
    have hyy : y = AlgebraicGeometry.ComplexPoint.complexSpecIdentityPoint :=
      (AlgebraicGeometry.ComplexPoint.complexSpecPoint_eq_identity y).trans
        (AlgebraicGeometry.ComplexPoint.complexSpecPoint_eq_identity
          AlgebraicGeometry.ComplexPoint.complexSpecIdentityPoint).symm
    subst hyy
    exact vertex_projection_eq_chartLocalClass_zero φ _ hy
  calc (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T 0 c
      = (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T 0
          ((TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ)
            AlgebraicGeometry.ComplexPoint.complexSpecIdentityPoint).hom 1) :=
        congrArg _ hcv
    _ = (TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ)
          AlgebraicGeometry.ComplexPoint.complexSpecIdentityPoint).hom 1 := by
        simpa using vertex_coefficientChange (Int.castRingHom ℚ) T
          AlgebraicGeometry.ComplexPoint.complexSpecIdentityPoint

end HodgeAtoms
