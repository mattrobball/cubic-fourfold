module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero


public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory AlgebraicTopology
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ChernPairing


/-- Change of coefficients from `ℚ` to `ℂ` is compatible with the Kronecker pairing:
pairing `rationalToComplexCohomology T n x` with a rational homology class is the image in `ℂ` of the rational pairing. -/
lemma changeQC_mixedKronecker : ∀ (T : TopCat.{0}) (n : ℕ)
    (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)
    (z : AlgebraicTopology.Singular.Homology ℚ T n),
    mixedKroneckerPairing ℂ T n (rationalToComplexCohomology T n x) z =
      algebraMap ℚ ℂ ((T.singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ n x).hom z) := by
  let changeC (T : TopCat.{0}) (n : ℕ) :
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n →
        T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n := fun x =>
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℚ T).1).inv ≫
      (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n ≫
      (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ T).1).hom).hom x
  have hconv : ∀ (T : TopCat.{0}) (n : ℕ)
      (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      rationalToComplexCohomology T n x = changeC T n x :=
    fun T n x => rationalToComplexCohomology_apply T n x
  simp only [hconv]
  show ∀ (T : TopCat.{0}) (n : ℕ)
    (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)
    (z : AlgebraicTopology.Singular.Homology ℚ T n),
    mixedKroneckerPairing ℂ T n (changeC T n x) z =
      algebraMap ℚ ℂ ((T.singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ n x).hom z)
  intro T n x z
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n x
  obtain ⟨ζ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n z
  let F := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
  let coeff : ModuleCat.of ℚ ℚ ⟶ F.obj (ModuleCat.of ℂ ℂ) :=
    ModuleCat.semilinearMapAddEquiv (algebraMap ℚ ℂ) _ _
      { toFun := algebraMap ℚ ℂ
        map_add' := (algebraMap ℚ ℂ).map_add
        map_smul' := (algebraMap ℚ ℂ).map_mul }
  let chainMap : Singular.SingularChainComplex ℚ T ⟶
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (Singular.SingularChainComplex ℂ T) :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app (TopCat.toSSet.obj T) ≫
      (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℂ ℂ)).inv.app (TopCat.toSSet.obj T)
  let cochainMap : T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)) :=
    (singularCochainULiftIso ℚ T).1.inv ≫
      (singularCoefficientChange (algebraMap ℚ ℂ) T).1.1 ≫
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (singularCochainULiftIso ℂ T).1.hom
  -- On every `n`-cochain `f`, `chainMap.f n ≫ F.map (cochainMap.f n f) = f ≫ coeff`.
  have hCochainChain : ∀ (f : ((TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℚ ℚ)).X n ⟶
      ModuleCat.of ℚ ℚ),
      chainMap.f n ≫ F.map ((cochainMap.f n).hom f) = f ≫ coeff := by
    intro f
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    have hq : q = q • (1 : ℚ) := (mul_one q).symm
    rw [hq, map_smul, map_smul]
    congr 1
    -- Evaluate on `1 : ℚ` at simplex `σ`.
    have hι : SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) (TopCat.toSSet.obj T) σ ≫ chainMap.f n =
        coeff ≫ F.map (SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj T) σ) := by
      change SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) (TopCat.toSSet.obj T) σ ≫
          (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app (TopCat.toSSet.obj T)).f n ≫
          ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℂ ℂ)).inv.app (TopCat.toSSet.obj T)).f n = _
      rw [← Category.assoc]
      have h1 : SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) (TopCat.toSSet.obj T) σ ≫
          (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app (TopCat.toSSet.obj T)).f n =
          coeff ≫ SSet.ιChainComplex (R := F.obj (ModuleCat.of ℂ ℂ)) (TopCat.toSSet.obj T) σ := by
        simp [SSet.ιChainComplex, SSet.chainComplexFunctor, sigmaConst]
      rw [h1, Category.assoc, SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f]
    have hComp := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (show (SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) (TopCat.toSSet.obj T) σ ≫ chainMap.f n) ≫
            F.map ((cochainMap.f n).hom f) =
          coeff ≫ F.map (SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj T) σ ≫
            ((cochainMap.f n).hom f)) by
        rw [hι]
        exact (Category.assoc _ _ _).trans (congrArg (coeff ≫ ·) (F.map_comp _ _).symm))) 1
    change ((SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) (TopCat.toSSet.obj T) σ ≫ chainMap.f n) ≫
          F.map ((cochainMap.f n).hom f)).hom 1 =
        algebraMap ℚ ℂ ((SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) (TopCat.toSSet.obj T) σ ≫
          f).hom 1)
    rw [hComp]
    change ((SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj T) σ ≫
        ((cochainMap.f n).hom f : ((TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℂ ℂ)).X n ⟶
          ModuleCat.of ℂ ℂ)).hom (algebraMap ℚ ℂ 1)) =
      algebraMap ℚ ℂ ((SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) (TopCat.toSSet.obj T) σ ≫
        f).hom 1)
    rw [map_one]
    let fU := ((singularCochainULiftIso ℚ T).1.inv.f n).hom f
    have hfU : ((SSet.ιChainComplex (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (TopCat.toSSet.obj T) σ ≫
        fU).hom (ULift.up 1)).down =
      (SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) (TopCat.toSSet.obj T) σ ≫ f).hom 1 := by
      have h1 := (singularCochainULiftIso ℚ T).2 n fU σ
      have h2 : ((singularCochainULiftIso ℚ T).1.hom.f n).hom fU = f := by
        change (((singularCochainULiftIso ℚ T).1.inv ≫ (singularCochainULiftIso ℚ T).1.hom).f n).hom f = f
        rw [(singularCochainULiftIso ℚ T).1.inv_hom_id]
        rfl
      rw [h2] at h1
      exact h1.symm
    have hC1 := (singularCochainULiftIso ℂ T).2 n
      (((singularCoefficientChange (algebraMap ℚ ℂ) T).1.1.f n).hom fU) σ
    have hC2 := (singularCoefficientChange (algebraMap ℚ ℂ) T).2.1 n fU σ
    exact hC1.trans (hC2.trans (congrArg (algebraMap ℚ ℂ) hfU))
  -- Now compare `changeC` with `cochainMap` on cohomology!
  let φC : (T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).cycles n :=
    (((T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).sc n).mapCyclesIso F).hom.hom
      ((HomologicalComplex.cyclesMap cochainMap n).hom φ)
  have hChangeEq : changeC T n
      ((T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).homologyπ n φ) =
      (T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ n φC := by
    have hmap : changeC T n =
        fun a => ((((T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).sc n).mapHomologyIso F).hom.hom
          ((HomologicalComplex.homologyMap cochainMap n).hom a)) := by
      have hM :
          (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℚ T).1).inv ≫
            (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n ≫
              F.map ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
                (singularCochainULiftIso ℂ T).1).hom) =
          HomologicalComplex.homologyMap cochainMap n ≫
            (((T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).sc n).mapHomologyIso F).hom := by
        dsimp only [cochainMap]
        rw [(singularCoefficientChange (algebraMap ℚ ℂ) T).2.2 n]
        simp only [HomologicalComplex.homologyMap_comp, Functor.mapIso_inv, Functor.mapIso_hom,
          Category.assoc]
        have hnat := ShortComplex.mapHomologyIso_hom_naturality
          ((HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℕ) n).map
            (singularCochainULiftIso ℂ T).1.hom) F
        change _ ≫ _ ≫ _ ≫ F.map (ShortComplex.homologyMap _) = _ ≫ _ ≫ ShortComplex.homologyMap _ ≫ _
        rw [← hnat]
        rfl
      funext a
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hM) a
    rw [hmap]
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.homologyπ_naturality cochainMap n)) φ
    have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (shortComplex_homologyπ_mapHomologyIso_hom
        ((T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).sc n) F))
      ((HomologicalComplex.cyclesMap cochainMap n).hom φ)
    exact (congrArg _ h1).trans h2
  let ζC : (Singular.SingularChainComplex ℂ T).cycles n :=
    (((Singular.SingularChainComplex ℂ T).sc n).mapCyclesIso F).hom.hom
      ((HomologicalComplex.cyclesMap chainMap n).hom ζ)
  have hExtendEq :
      ((((Singular.SingularChainComplex ℂ T).sc n).mapHomologyIso F).hom.hom
        ((HomologicalComplex.homologyMap chainMap n).hom
          ((Singular.SingularChainComplex ℚ T).homologyπ n ζ))) =
      (Singular.SingularChainComplex ℂ T).homologyπ n ζC := by
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.homologyπ_naturality chainMap n)) ζ
    have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (shortComplex_homologyπ_mapHomologyIso_hom ((Singular.SingularChainComplex ℂ T).sc n) F))
      ((HomologicalComplex.cyclesMap chainMap n).hom ζ)
    exact (congrArg _ h1).trans h2
  change (T.singularKronecker ℂ n (changeC T n
      ((T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).homologyπ n φ))).hom
    ((((Singular.SingularChainComplex ℂ T).sc n).mapHomologyIso F).hom.hom
      ((HomologicalComplex.homologyMap chainMap n).hom
        ((Singular.SingularChainComplex ℚ T).homologyπ n ζ))) = _
  rw [hChangeEq, hExtendEq]
  have hKℂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (TopCat.singularKronecker_homologyπ T ℂ n φC)) ζC
  have hKℚ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (TopCat.singularKronecker_homologyπ T ℚ n φ)) ζ
  erw [hKℂ, hKℚ]
  -- Compare `(iCycles φC) (iCycles ζC)` with `algebraMap ℚ ℂ ((iCycles φ) (iCycles ζ))`!
  have hφC_i : (T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).iCycles n φC =
      (cochainMap.f n).hom
        ((T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).iCycles n φ) := by
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_i cochainMap n)) φ
    have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (((T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).sc n).mapCyclesIso_hom_iCycles F))
      ((HomologicalComplex.cyclesMap cochainMap n).hom φ)
    exact h2.trans h1
  have hζC_i : (Singular.SingularChainComplex ℂ T).iCycles n ζC =
      (chainMap.f n).hom ((Singular.SingularChainComplex ℚ T).iCycles n ζ) := by
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_i chainMap n)) ζ
    have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (((Singular.SingularChainComplex ℂ T).sc n).mapCyclesIso_hom_iCycles F))
      ((HomologicalComplex.cyclesMap chainMap n).hom ζ)
    exact h2.trans h1
  change (((T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).iCycles n φC).hom
      ((Singular.SingularChainComplex ℂ T).iCycles n ζC)) =
    algebraMap ℚ ℂ (((T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).iCycles n φ).hom
      ((Singular.SingularChainComplex ℚ T).iCycles n ζ))
  rw [hφC_i, hζC_i]
  have h := congrArg (fun g => g.hom ((Singular.SingularChainComplex ℚ T).iCycles n ζ))
    (hCochainChain ((T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).iCycles n φ))
  exact h

/-- Change of coefficients from `ℚ` to `ℂ` in degree two is natural in the space. -/
lemma changeQC_naturality_two {TW TP : TopCat.{0}} (g : TW ⟶ TP) :
    ∀ x : TP.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2,
      (TopCat.singularCohomologyMap g 2).hom (rationalToComplexCohomology TP 2 x) =
        rationalToComplexCohomology TW 2 ((TopCat.singularCohomologyMap g 2).hom x) := by
  let changeC (T : TopCat.{0}) (n : ℕ) :
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n →
        T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n := fun x =>
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℚ T).1).inv ≫
      (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n ≫
      (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ T).1).hom).hom x
  have hconv : ∀ (T : TopCat.{0}) (n : ℕ)
      (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      rationalToComplexCohomology T n x = changeC T n x :=
    fun T n x => rationalToComplexCohomology_apply T n x
  simp only [hconv]
  show ∀ x : TP.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2,
      (TopCat.singularCohomologyMap g 2).hom (changeC TP 2 x) =
        changeC TW 2 ((TopCat.singularCohomologyMap g 2).hom x)
  intro x
  have hNat := (singularCoefficientChange_naturality (algebraMap ℚ ℂ) g).2 2
  -- Also naturality of `singularCochainULiftIso`!
  have hULiftNat : ∀ (k : Type) [CommRing k] (n : ℕ),
      TopCat.singularCohomologyMap g n ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso k TW).1).hom =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso k TP).1).hom ≫
        TopCat.singularCohomologyMap g n := by
    intro k _ n
    change HomologicalComplex.homologyMap (TopCat.singularCochainComplexMap g) n ≫
        HomologicalComplex.homologyMap (singularCochainULiftIso k TW).1.hom n =
      HomologicalComplex.homologyMap (singularCochainULiftIso k TP).1.hom n ≫
        HomologicalComplex.homologyMap (TopCat.singularCochainComplexMap g) n
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    congr 1
    apply HomologicalComplex.hom_ext
    intro r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    have hv : v = v • (1 : k) := (mul_one v).symm
    rw [hv, map_smul, map_smul]
    congr 1
    have h1 := (singularCochainULiftIso k TW).2 r
      ((TopCat.singularCochainComplexMap g).f r |>.hom c) σ
    have h2 := (singularCochainULiftIso k TP).2 r c ((TopCat.toSSet.map g).app _ σ)
    change (SSet.ιChainComplex (R := ModuleCat.of k k) (TopCat.toSSet.obj TW) σ ≫
        ((singularCochainULiftIso k TW).1.hom.f r).hom
          ((TopCat.singularCochainComplexMap g).f r |>.hom c)).hom 1 =
      (SSet.ιChainComplex (R := ModuleCat.of k k) (TopCat.toSSet.obj TW) σ ≫
        (SSet.chainComplexMap (TopCat.toSSet.map g) (ModuleCat.of k k)).f r ≫
          ((singularCochainULiftIso k TP).1.hom.f r).hom c).hom 1
    rw [h1]
    erw [SSet.ι_chainComplexMap_f_assoc, SSet.ι_chainComplexMap_f_assoc]
    exact h2.symm
  have hULiftNatInv :
      TopCat.singularCohomologyMap g 2 ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℚ TW).1).inv =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℚ TP).1).inv ≫
        TopCat.singularCohomologyMap g 2 := by
    rw [Iso.comp_inv_eq, Category.assoc, hULiftNat ℚ 2, Iso.inv_hom_id_assoc]
  dsimp only [changeC]
  have hMapEq :
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℚ TP).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) TP).1.2 2 ≫
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℂ TP).1).hom ≫
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map (TopCat.singularCohomologyMap g 2) =
      TopCat.singularCohomologyMap g 2 ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℚ TW).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) TW).1.2 2 ≫
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℂ TW).1).hom := by
    calc _
        = ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℚ TP).1).inv ≫
          (singularCoefficientChange (algebraMap ℚ ℂ) TP).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            (TopCat.singularCohomologyMap g 2 ≫
              ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
                (singularCochainULiftIso ℂ TW).1).hom) := by
          rw [← Functor.map_comp, ← hULiftNat ℂ 2]
      _ = ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℚ TP).1).inv ≫
          ((singularCoefficientChange (algebraMap ℚ ℂ) TP).1.2 2 ≫
            (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
              (TopCat.singularCohomologyMap g 2)) ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℂ TW).1).hom := by
          rw [Functor.map_comp, Category.assoc]
      _ = (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℚ TP).1).inv ≫
          TopCat.singularCohomologyMap g 2) ≫
          (singularCoefficientChange (algebraMap ℚ ℂ) TW).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℂ TW).1).hom := by
          rw [← hNat, Category.assoc, Category.assoc]
      _ = _ := by
          rw [← hULiftNatInv, Category.assoc]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hMapEq) x

/-- Change of coefficients sends the rational unit class to the complex unit class. -/
lemma changeQC_zeroOne (TW : TopCat.{0}) :
    rationalToComplexCohomology TW 0 (TW.singularCohomologyZeroOne (k := ℚ)) =
      TW.singularCohomologyZeroOne (k := ℂ) := by
  let changeC (T : TopCat.{0}) (n : ℕ) :
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n →
        T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n := fun x =>
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℚ T).1).inv ≫
      (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n ≫
      (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ T).1).hom).hom x
  have hconv : ∀ (T : TopCat.{0}) (n : ℕ)
      (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      rationalToComplexCohomology T n x = changeC T n x :=
    fun T n x => rationalToComplexCohomology_apply T n x
  rw [hconv]
  show changeC TW 0 (TW.singularCohomologyZeroOne (k := ℚ)) = TW.singularCohomologyZeroOne (k := ℂ)
  let F := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
  let cochainMap : TW.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (TW.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)) :=
    (singularCochainULiftIso ℚ TW).1.inv ≫
      (singularCoefficientChange (algebraMap ℚ ℂ) TW).1.1 ≫
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (singularCochainULiftIso ℂ TW).1.hom
  let cQ := TW.constSingularCocycle ℚ (𝟙 (ModuleCat.of ℚ ℚ))
  let cC := TW.constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ))
  have hco : (cochainMap.f 0).hom
      ((TW.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).iCycles 0 cQ) =
      (TW.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).iCycles 0 cC := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    have hv : v = v • (1 : ℂ) := (mul_one v).symm
    rw [hv, map_smul, map_smul]
    congr 1
    let fQ := (TW.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).iCycles 0 cQ
    let fU := ((singularCochainULiftIso ℚ TW).1.inv.f 0).hom fQ
    have hfU : ((SSet.ιChainComplex (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (TopCat.toSSet.obj TW) σ ≫
        fU).hom (ULift.up 1)).down =
      (SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) (TopCat.toSSet.obj TW) σ ≫ fQ).hom 1 := by
      have h1 := (singularCochainULiftIso ℚ TW).2 0 fU σ
      have h2 : ((singularCochainULiftIso ℚ TW).1.hom.f 0).hom fU = fQ := by
        change (((singularCochainULiftIso ℚ TW).1.inv ≫
          (singularCochainULiftIso ℚ TW).1.hom).f 0).hom fQ = fQ
        rw [(singularCochainULiftIso ℚ TW).1.inv_hom_id]; rfl
      rw [h2] at h1
      exact h1.symm
    have hC1 := (singularCochainULiftIso ℂ TW).2 0
      (((singularCoefficientChange (algebraMap ℚ ℂ) TW).1.1.f 0).hom fU) σ
    have hC2 := (singularCoefficientChange (algebraMap ℚ ℂ) TW).2.1 0 fU σ
    have hLHS : (SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj TW) σ ≫
        ((cochainMap.f 0).hom fQ : ((TopCat.toSSet.obj TW).chainComplex (ModuleCat.of ℂ ℂ)).X 0 ⟶
          ModuleCat.of ℂ ℂ)).hom 1 =
        algebraMap ℚ ℂ ((SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) (TopCat.toSSet.obj TW) σ ≫
          fQ).hom 1) := hC1.trans (hC2.trans (congrArg (algebraMap ℚ ℂ) hfU))
    change (SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj TW) σ ≫
        ((cochainMap.f 0).hom fQ : ((TopCat.toSSet.obj TW).chainComplex (ModuleCat.of ℂ ℂ)).X 0 ⟶
          ModuleCat.of ℂ ℂ)).hom 1 =
      (SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj TW) σ ≫
        (TW.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).iCycles 0 cC).hom 1
    rw [hLHS]
    have hQ1 : (SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) (TopCat.toSSet.obj TW) σ ≫ fQ).hom 1 = 1 := by
      dsimp only [fQ, cQ]
      rw [TopCat.iCycles_constSingularCocycle, SSet.ιChainComplex_constCochain]
      rfl
    have hC_rhs : (SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj TW) σ ≫
        (TW.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).iCycles 0 cC).hom 1 = 1 := by
      dsimp only [cC]
      rw [TopCat.iCycles_constSingularCocycle, SSet.ιChainComplex_constCochain]
      rfl
    rw [hQ1, hC_rhs, map_one]
  let cQ_mapped : (TW.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).cycles 0 :=
    (((TW.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).sc 0).mapCyclesIso F).hom.hom
      ((HomologicalComplex.cyclesMap cochainMap 0).hom cQ)
  have hcEq : cQ_mapped = cC := by
    have hi : Function.Injective
        ((TW.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).iCycles 0).hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    apply hi
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.cyclesMap_i cochainMap 0)) cQ
    have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (((TW.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).sc 0).mapCyclesIso_hom_iCycles F))
      ((HomologicalComplex.cyclesMap cochainMap 0).hom cQ)
    exact (h2.trans h1).trans hco
  rw [TopCat.singularCohomologyZeroOne_def, TopCat.singularCohomologyZeroOne_def]
  have hmap : changeC TW 0 =
      fun x => ((((TW.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).sc 0).mapHomologyIso F).hom.hom
        ((HomologicalComplex.homologyMap cochainMap 0).hom x)) := by
    funext x
    dsimp only [changeC, cochainMap]
    rw [(singularCoefficientChange (algebraMap ℚ ℂ) TW).2.2 0]
    simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      Functor.mapIso_inv, Functor.mapIso_hom]
    have hnat := ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℕ) 0).map
        (singularCochainULiftIso ℂ TW).1.hom) F
    let y := (HomologicalComplex.homologyMap (singularCoefficientChange (algebraMap ℚ ℂ) TW).1.1 0).hom
      ((HomologicalComplex.homologyMap (singularCochainULiftIso ℚ TW).1.inv 0).hom x)
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hnat) y).symm
  rw [hmap]
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.homologyπ_naturality cochainMap 0)) cQ
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (shortComplex_homologyπ_mapHomologyIso_hom
      ((TW.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).sc 0) F))
    ((HomologicalComplex.cyclesMap cochainMap 0).hom cQ)
  exact ((congrArg _ h1).trans h2).trans (congrArg _ hcEq)

end ChernPairing

end HodgeAtoms

end
