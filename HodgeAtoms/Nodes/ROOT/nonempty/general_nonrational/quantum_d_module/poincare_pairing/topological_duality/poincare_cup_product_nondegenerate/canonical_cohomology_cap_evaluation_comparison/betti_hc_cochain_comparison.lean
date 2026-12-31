module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Basic

@[expose] public section

open CategoryTheory Limits
open scoped BigOperators

universe u

/-- The comparison identifies categorical coproduct generators with the existing finitely
supported simplex chains. Evaluation and pullback are intertwined with the cochain
comparison and with its induced cohomology comparison on actual cycle representatives. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison"]
theorem betti_hc_cochain_comparison (K : Type u) [Field K] :
    let b : ∀ (T : TopCat.{u}) (n : ℕ),
        (C(Convexity.StdSimplex ℝ (Fin (n + 1)), T) →₀ K) ≃ₗ[K]
          (AlgebraicTopology.Singular.SingularChainComplex K T).X n := fun T n =>
      (Finsupp.mapDomain.linearEquiv K K
        (TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm).trans
        (IsColimit.coconePointUniqueUpToIso
          (ModuleCat.finsuppCoconeIsColimit K K
            ((TopCat.toSSet.obj T).obj (.op (SimplexCategory.mk n))))
          ((TopCat.toSSet.obj T).isColimitChainComplexXCofan (ModuleCat.of K K) n)).toLinearEquiv
    ∃ c : ∀ T : TopCat.{u},
        TopCat.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K) T ≅
          AlgebraicTopology.Singular.SingularCochainComplex K T,
      (∀ (T : TopCat.{u}) (j : ℕ)
          (φ : (TopCat.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K) T).X j),
        (c T).hom.f j φ = φ.hom) ∧
      (∀ {X Y : TopCat.{u}} (f : X ⟶ Y),
        TopCat.singularCochainComplexMap
            (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) f ≫ (c X).hom =
          (c Y).hom ≫ AlgebraicTopology.Singular.singularCochainComplexMap K f) ∧
      (∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
          (z : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) →₀ K),
        (AlgebraicTopology.Singular.singularChainComplexMap K f).f n (b X n z) =
          b Y n (Finsupp.lmapDomain K K (fun σ => f.hom.comp σ) z)) ∧
      (∀ T : TopCat.{u},
        let X := TopCat.toSSet.obj T
        (∀ n σ a, b T n (Finsupp.single σ a) =
          (X.ιChainComplex (R := ModuleCat.of K K) ((TopCat.toSSetObjEquiv T
            (.op (SimplexCategory.mk n))).symm σ)).hom a) ∧
        (∀ n (φ : (TopCat.singularCochainComplex (ModuleCat.of K K) K
            (ModuleCat.of K K) T).X n),
          (c T).hom.f (n + 1)
              ((TopCat.singularCochainComplex (ModuleCat.of K K) K
                (ModuleCat.of K K) T).d n (n + 1) φ) =
            φ.hom.comp
              ((AlgebraicTopology.Singular.SingularChainComplex K T).d (n + 1) n).hom)) ∧
      ∀ j : ℕ,
        let e : ∀ T : TopCat.{u},
            (TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K) j).obj (Opposite.op T) ≅
              AlgebraicTopology.Singular.Cohomology K T j :=
          fun T =>
            (Iso.refl _).trans
              ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) j).mapIso
                (c T))
        (∀ {X Y : TopCat.{u}} (f : X ⟶ Y),
          (AlgebraicTopology.Singular.cohomologyMap K j f).comp ((e Y).hom.hom) =
            ((e X).hom.hom).comp
              (((TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K) j).map (Opposite.op f)).hom)) ∧
        (∀ T : TopCat.{u},
          let Q := C(Convexity.StdSimplex ℝ (Fin (j + 1)), T)
          let A := TopCat.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K) T
          let S := (AlgebraicTopology.Singular.SingularChainComplex K T).sc j
          ∀ (φ : LinearMap.ker (A.sc j).g.hom) (z : Q →₀ K)
              (hz : S.g.hom (b T j z) = 0),
            let α := (A.sc j).moduleCatHomologyClass φ
            ((e T).hom.hom α =
              ShortComplex.moduleCatHomologyClass
                ((AlgebraicTopology.Singular.SingularCochainComplex K T).sc j)
                  (ShortComplex.moduleCatKerMap
                    ((HomologicalComplex.shortComplexFunctor (ModuleCat K)
                      (ComplexShape.up ℕ) j).map (c T).hom) φ)) ∧
            (AlgebraicTopology.Singular.cohomologyEquivDualHomology K T j
                ((e T).hom.hom α) (S.moduleCatHomologyClass ⟨b T j z, hz⟩) =
              φ.val.hom (b T j z))) ∧
        (∀ {X Y : TopCat.{u}} (f : X ⟶ Y)
            (α : (TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K) j).obj (Opposite.op Y))
            (z : AlgebraicTopology.Singular.Homology K X j),
          AlgebraicTopology.Singular.cohomologyEquivDualHomology K X j
              ((e X).hom.hom (((TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K) j).map (Opposite.op f)).hom α)) z =
            AlgebraicTopology.Singular.cohomologyEquivDualHomology K Y j
              ((e Y).hom.hom α) (AlgebraicTopology.Singular.homologyMap K j f z)) := by
  classical
  extract_lets b
  let c := bettiHcCochainIso K
  have hb (T : TopCat.{u}) (n : ℕ)
      (σ : C(Convexity.StdSimplex ℝ (Fin (n + 1)), T)) (a : K) :
      b T n (Finsupp.single σ a) =
        ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom a := by
    change
      (IsColimit.coconePointUniqueUpToIso
        (ModuleCat.finsuppCoconeIsColimit K K
          ((TopCat.toSSet.obj T).obj (.op (SimplexCategory.mk n))))
        ((TopCat.toSSet.obj T).isColimitChainComplexXCofan (ModuleCat.of K K) n)).hom.hom
          (Finsupp.mapDomain
            (TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm
            (Finsupp.single σ a)) = _
    rw [Finsupp.mapDomain_single]
    exact ConcreteCategory.congr_hom
      (IsColimit.comp_coconePointUniqueUpToIso_hom
        (ModuleCat.finsuppCoconeIsColimit K K
          ((TopCat.toSSet.obj T).obj (.op (SimplexCategory.mk n))))
        ((TopCat.toSSet.obj T).isColimitChainComplexXCofan (ModuleCat.of K K) n)
        ⟨(TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ⟩) a
  have hp (T : TopCat.{u}) (j : ℕ)
      (φ : LinearMap.ker ((TopCat.singularCochainComplex (ModuleCat.of K K) K
        (ModuleCat.of K K) T).sc j).g.hom)
      (x : LinearMap.ker ((AlgebraicTopology.Singular.SingularChainComplex K T).sc j).g.hom) :
      AlgebraicTopology.Singular.cohomologyEquivDualHomology K T j
        ((HomologicalComplex.homologyMap (c T).hom j).hom
          (((TopCat.singularCochainComplex (ModuleCat.of K K) K
            (ModuleCat.of K K) T).sc j).moduleCatHomologyClass φ))
        (ShortComplex.moduleCatHomologyClass
          ((AlgebraicTopology.Singular.SingularChainComplex K T).sc j) x) = φ.val.hom x.val := by
    let S := (AlgebraicTopology.Singular.SingularChainComplex K T).sc j
    let ψ := ShortComplex.moduleCatKerMap
      (HomologicalComplex.linearDualCochainComplexScIso
        (AlgebraicTopology.Singular.SingularChainComplex K T) j).hom
      (ShortComplex.moduleCatKerMap
        ((HomologicalComplex.shortComplexFunctor (ModuleCat K)
          (ComplexShape.up ℕ) j).map (c T).hom) φ)
    have heval := ShortComplex.linearDualHomologyEquiv_class_apply_class S ψ x
    change S.linearDualHomologyEquiv
      (ShortComplex.homologyMap
        (HomologicalComplex.linearDualCochainComplexScIso
          (AlgebraicTopology.Singular.SingularChainComplex K T) j).hom
        (ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor (ModuleCat K)
            (ComplexShape.up ℕ) j).map (c T).hom)
          (((TopCat.singularCochainComplex (ModuleCat.of K K) K
            (ModuleCat.of K K) T).sc j).moduleCatHomologyClass φ)))
      (S.moduleCatHomologyClass x) = _
    rw [ShortComplex.moduleCatHomologyClass_naturality,
      ShortComplex.moduleCatHomologyClass_naturality]
    exact heval
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
  · intro T j φ
    rfl
  · intro X Y f
    ext n φ
    rfl
  · intro X Y f n z
    have hn : ((AlgebraicTopology.Singular.singularChainComplexMap K f).f n).hom.comp
        (b X n).toLinearMap = (b Y n).toLinearMap.comp
          (Finsupp.lmapDomain K K (fun σ => f.hom.comp σ)) := by
      apply Finsupp.lhom_ext'
      intro σ
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      change ((AlgebraicTopology.Singular.singularChainComplexMap K f).f n).hom
        (b X n (Finsupp.single σ a)) = b Y n (Finsupp.single (f.hom.comp σ) a)
      rw [hb, hb]
      have hι := ConcreteCategory.congr_hom
        ((TopCat.toSSet.obj X).ι_chainComplexMap_f (TopCat.toSSet.obj Y) (TopCat.toSSet.map f) (ModuleCat.of K K)
          ((TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk n))).symm σ)) a
      exact hι
    exact LinearMap.congr_fun hn z
  · intro T
    refine ⟨?_, ?_⟩
    · exact hb T
    · intro n φ
      rfl
  · intro j
    extract_lets e
    have he (T : TopCat.{u}) : (e T).hom = HomologicalComplex.homologyMap (c T).hom j := rfl
    have hen {X Y : TopCat.{u}} (f : X ⟶ Y) :
        (AlgebraicTopology.Singular.cohomologyMap K j f).comp ((e Y).hom.hom) =
          ((e X).hom.hom).comp
            (((TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K) j).map (Opposite.op f)).hom) := by
      have hn : TopCat.singularCochainComplexMap
          (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) f ≫ (c X).hom =
            (c Y).hom ≫ AlgebraicTopology.Singular.singularCochainComplexMap K f := by
        ext n φ
        rfl
      have hn' := congrArg
        (HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) j).map hn
      rw [Functor.map_comp, Functor.map_comp] at hn'
      rw [he, he]
      exact (congrArg ModuleCat.Hom.hom hn').symm
    refine ⟨fun {_ _} f => hen f, ?_, ?_⟩
    · intro T
      extract_lets Q A S
      intro φ z hz
      extract_lets α
      have hclass : (e T).hom.hom α =
          ShortComplex.moduleCatHomologyClass
          ((AlgebraicTopology.Singular.SingularCochainComplex K T).sc j)
              (ShortComplex.moduleCatKerMap
                ((HomologicalComplex.shortComplexFunctor (ModuleCat K)
                  (ComplexShape.up ℕ) j).map (c T).hom) φ) := by
        rw [he]
        exact ShortComplex.moduleCatHomologyClass_naturality
          ((HomologicalComplex.shortComplexFunctor (ModuleCat K)
            (ComplexShape.up ℕ) j).map (c T).hom) φ
      have hpair : AlgebraicTopology.Singular.cohomologyEquivDualHomology K T j
          ((e T).hom.hom α) (S.moduleCatHomologyClass ⟨b T j z, hz⟩) =
            φ.val.hom (b T j z) := by
        rw [he]
        exact hp T j φ ⟨b T j z, hz⟩
      exact ⟨hclass, hpair⟩
    · intro X Y f α z
      have ha := LinearMap.congr_fun (hen f) α
      change AlgebraicTopology.Singular.cohomologyMap K j f ((e Y).hom.hom α) =
        (e X).hom.hom (((TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K) j).map (Opposite.op f)).hom α) at ha
      rw [← ha]
      exact AlgebraicTopology.Singular.cohomologyEquivDualHomology_cohomologyMap
        K j f ((e Y).hom.hom α) z
