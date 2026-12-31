module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso
public import Mathlib.LinearAlgebra.Contraction
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients

/-!
# Finite-dimensional comparison of rational and complex singular cohomology

For the Tau Ceti rational and complex singular cohomology constructed
by `rationalToComplexBettiCoefficients`, finite-dimensional rational singular homology
implies that extension of coefficients from `ℚ` to `ℂ` is an equivalence.  In
particular, the rational coefficient map is injective and restricts to an
equivalence from every rational subspace onto its image.
-/

public section

open Simplicial CategoryTheory
open scoped BigOperators Simplicial TensorProduct

universe u

namespace HodgeAtoms

/-- If all rational singular homology groups of `T` are finite dimensional, then
the scalar extension of rational singular cohomology to `ℂ` is the complex
singular cohomology of `T`.  The coefficient map is therefore injective and is
an equivalence from each rational subspace onto its image. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison"]
theorem finiteComparison_rationalToComplexCoefficients
    (T : Type u) [TopologicalSpace T]
    (hfinite : ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of T)).homology n))
    (k : ℕ) :
    let HQ : ℕ → Type u := fun n ↦ (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{u} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{u} ℚ)) n).obj (Opposite.op (TopCat.of T))
    let HC : ℕ → Type u := fun n ↦ (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{u} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{u} ℂ)) n).obj (Opposite.op (TopCat.of T))
    letI : ∀ n, Module ℚ (HC n) := fun n ↦ Module.compHom (HC n) (algebraMap ℚ ℂ)
    let data := rationalToComplexBettiCoefficients (TopCat.of T)
    let j : ∀ n, HQ n →ₗ[ℚ] HC n := fun n ↦ (data.1.2.1 n).hom
    let beta : ∀ n, (ℂ ⊗[ℚ] HQ n) →ₗ[ℂ] HC n := fun n ↦
      (j n).liftBaseChange ℂ
    (∃ e : (ℂ ⊗[ℚ] HQ k) ≃ₗ[ℂ] HC k, e.toLinearMap = beta k) ∧
      Function.Injective (j k) ∧
      ∀ W : Submodule ℚ (HQ k),
        Nonempty (W ≃ₗ[ℚ] Submodule.map (j k) W) := by
  intro HQ HC data j beta
  let _ : ∀ n, Module ℚ (HC n) := fun n ↦ Module.compHom (HC n) (algebraMap ℚ ℂ)
  let V := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
    (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of T) |>.homology k
  have key : ∃ (eQ : HQ k ≃ₗ[ℚ] (V →ₗ[ℚ] ℚ)) (eC : HC k ≃ₗ[ℂ] (V →ₗ[ℚ] ℂ)),
      ∀ x, eC (j k x) = (Algebra.linearMap ℚ ℂ).comp (eQ x) := by
    let X := TopCat.toSSet.obj (TopCat.of T)
    let BQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let BC : ModuleCat.{u} ℂ := ModuleCat.of ℂ (ULift.{u} ℂ)
    let Rs := ModuleCat.restrictScalars.{u} (algebraMap ℚ ℂ)
    let MC : ModuleCat.{u} ℚ := Rs.obj BC
    let A := X.chainComplex BQ
    let AC := X.chainComplex BC
    have inj : ∀ M : ModuleCat.{u} ℚ, Injective M := fun M => by
      have : Module.Injective ℚ M := Module.injective_of_isSemisimpleRing ℚ M
      exact Module.injective_object_of_injective_module ℚ M
    have injQ : Injective BQ := inj BQ
    have injM : Injective MC := inj MC
    have hκQ : Function.Bijective ((TopCat.of T).singularKronecker (R := BQ) (M := BQ) ℚ k) :=
      (TopCat.of T).singularKronecker_bijective ℚ k
    have hκM : Function.Bijective ((TopCat.of T).singularKronecker (R := BQ) (M := MC) ℚ k) :=
      (TopCat.of T).singularKronecker_bijective ℚ k
    let inclL : (BQ : Type u) →ₗ[ℚ] (MC : Type u) :=
      { toFun := fun q => (ULift.up (algebraMap ℚ ℂ q.down) : ULift.{u} ℂ)
        map_add' := fun a b => by apply ULift.ext; exact map_add _ _ _
        map_smul' := fun q a => by
          apply ULift.ext
          change algebraMap ℚ ℂ (q * a.down) = algebraMap ℚ ℂ q * algebraMap ℚ ℂ a.down
          exact map_mul _ _ _ }
    let incl : BQ ⟶ MC := ModuleCat.ofHom (X := (BQ : Type u)) (Y := (MC : Type u)) inclL
    let cf : ∀ n, A.X n ⟶ Rs.obj (AC.X n) := fun n =>
      Limits.Sigma.desc (fun σ : X _⦋n⦌ => incl ≫ Rs.map (X.ιChainComplex (R := BC) σ))
    have hcf : ∀ (n : ℕ) (σ : X _⦋n⦌), X.ιChainComplex (R := BQ) σ ≫ cf n =
        incl ≫ Rs.map (X.ιChainComplex (R := BC) σ) := fun n σ =>
      Limits.Sigma.ι_comp_desc _ _
    have hd : ∀ i : ℕ, A.d (i + 1) i ≫ cf i = cf (i + 1) ≫ Rs.map (AC.d (i + 1) i) := by
      intro i
      apply SSet.chainComplex_hom_ext
      intro σ
      have d : X.ιChainComplex (R := BQ) σ ≫ A.d (i + 1) i =
          ∑ j : Fin (i + 2), ((-1 : ℤ) ^ j.val) • X.ιChainComplex (R := BQ) (X.δ j σ) :=
        SSet.ιChainComplex_d X BQ σ
      have d' : X.ιChainComplex (R := BC) σ ≫ AC.d (i + 1) i =
          ∑ j : Fin (i + 2), ((-1 : ℤ) ^ j.val) • X.ιChainComplex (R := BC) (X.δ j σ) :=
        SSet.ιChainComplex_d X BC σ
      rw [← Category.assoc, d, ← Category.assoc, hcf, Category.assoc, ← Rs.map_comp, d',
        Preadditive.sum_comp, Functor.map_sum, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Preadditive.zsmul_comp, hcf, Functor.map_zsmul, Preadditive.comp_zsmul]
    -- a complex cochain is determined by its restriction along `cf`, and every mixed cochain
    -- arises in this way
    have hval : ∀ (n : ℕ) (φ : AC.X n ⟶ BC) (σ : X _⦋n⦌),
        ((X.ιChainComplex (R := BQ) σ ≫ cf n ≫ Rs.map φ).hom (ULift.up 1) : ULift.{u} ℂ) =
          (X.ιChainComplex (R := BC) σ ≫ φ).hom (ULift.up 1) := by
      intro n φ σ
      rw [← Category.assoc, hcf, Category.assoc, ← Rs.map_comp]
      apply ULift.ext
      change (((X.ιChainComplex (R := BC) σ ≫ φ).hom)
        (ULift.up (algebraMap ℚ ℂ 1))).down = _
      rw [map_one]
    have hθbij : ∀ n : ℕ, Function.Bijective
        (fun φ : AC.X n ⟶ BC => (cf n ≫ Rs.map φ : A.X n ⟶ MC)) := by
      intro n
      constructor
      · intro φ φ' h
        apply SSet.chainComplex_hom_ext
        intro σ
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have hx : x = x.down • (ULift.up 1 : ULift.{u} ℂ) := by
          apply ULift.ext
          exact (mul_one x.down).symm
        have h1 := congrArg (fun g : A.X n ⟶ MC =>
          ((X.ιChainComplex (R := BQ) σ ≫ g).hom (ULift.up 1) : ULift.{u} ℂ)) h
        have h2 : (X.ιChainComplex (R := BC) σ ≫ φ).hom (ULift.up 1) =
            (X.ιChainComplex (R := BC) σ ≫ φ').hom (ULift.up 1) :=
          (hval n φ σ).symm.trans (h1.trans (hval n φ' σ))
        rw [hx, map_smul, map_smul]
        exact congrArg _ h2
      · intro g
        let v : X _⦋n⦌ → ℂ := fun σ =>
          (show ULift.{u} ℂ from (X.ιChainComplex (R := BQ) σ ≫ g).hom (ULift.up 1)).down
        let L : X _⦋n⦌ → (BC ⟶ BC) := fun σ => ModuleCat.ofHom
          (ULift.moduleEquiv.symm.toLinearMap ∘ₗ LinearMap.mulRight ℂ (v σ) ∘ₗ
            ULift.moduleEquiv.toLinearMap)
        refine ⟨Limits.Sigma.desc L, ?_⟩
        apply SSet.chainComplex_hom_ext
        intro σ
        change X.ιChainComplex (R := BQ) σ ≫ cf n ≫ Rs.map (Limits.Sigma.desc L) = _
        have hL : X.ιChainComplex (R := BC) σ ≫ (Limits.Sigma.desc L : AC.X n ⟶ BC) = L σ :=
          Limits.Sigma.ι_comp_desc _ _
        rw [← Category.assoc, hcf, Category.assoc, ← Rs.map_comp, hL]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro q
        have h2 : (X.ιChainComplex (R := BQ) σ ≫ g).hom q =
            q.down • (X.ιChainComplex (R := BQ) σ ≫ g).hom (ULift.up 1) := by
          rw [← map_smul]
          congr 1
          apply ULift.ext
          exact (mul_one _).symm
        rw [h2]
        rfl
    let DC := (TopCat.of T).singularCochainComplex BC ℂ BC
    let Mx := (TopCat.of T).singularCochainComplex BQ ℚ MC
    let S := (Rs.mapHomologicalComplex (ComplexShape.up ℕ)).obj DC
    let θ : ∀ n, S.X n ⟶ Mx.X n := fun n => ModuleCat.ofHom (X := (S.X n : Type u))
      (Y := (Mx.X n : Type u))
      { toFun := fun φ => (cf n ≫ Rs.map (show AC.X n ⟶ BC from φ) : A.X n ⟶ MC)
        map_add' := fun φ φ' => by
          change cf n ≫ Rs.map ((show AC.X n ⟶ BC from φ) + (show AC.X n ⟶ BC from φ')) = _
          rw [Functor.map_add, Preadditive.comp_add]
        map_smul' := fun q φ => by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          rfl }
    let Θ : S ⟶ Mx :=
      { f := θ
        comm' := by
          intro i j hij
          have hij' : i + 1 = j := hij
          subst hij'
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro φ
          change A.d (i + 1) i ≫ cf i ≫ Rs.map (show AC.X i ⟶ BC from φ) =
            cf (i + 1) ≫ Rs.map (AC.d (i + 1) i ≫ (show AC.X i ⟶ BC from φ))
          rw [← Category.assoc, hd, Category.assoc, Rs.map_comp] }
    have hΘ : IsIso Θ := by
      have hc : ∀ n, IsIso (Θ.f n) := fun n =>
        (ConcreteCategory.isIso_iff_bijective _).2 (hθbij n)
      exact HomologicalComplex.Hom.isIso_of_components Θ
    let B : Rs.obj (DC.homology k) ⟶ Mx.homology k :=
      ((DC.sc k).mapHomologyIso Rs).inv ≫ HomologicalComplex.homologyMap Θ k
    have hB : Function.Bijective B := by
      have : IsIso B := by
        dsimp only [B]
        infer_instance
      exact ConcreteCategory.bijective_of_isIso B
    let κM := (TopCat.of T).singularKronecker (R := BQ) (M := MC) ℚ k
    have hF : ∀ u : DC.cycles k,
        A.homologyπ k ≫ κM (B (DC.homologyπ k u)) =
          A.iCycles k ≫ cf k ≫ Rs.map (show AC.X k ⟶ BC from DC.iCycles k u) := by
      intro u
      let Sc := DC.sc k
      let u' : (Sc.map Rs).cycles := (Sc.mapCyclesIso Rs).inv u
      have e3 : (Sc.mapCyclesIso Rs).hom u' = u :=
        congrArg (fun f => f.hom u) (Sc.mapCyclesIso Rs).inv_hom_id
      have e2 : (Sc.mapHomologyIso Rs).hom ((Sc.map Rs).homologyπ u') = DC.homologyπ k u := by
        have e := congrArg (fun f => f.hom u') (Sc.homologyπ_mapHomologyIso_hom Rs)
        exact e.trans (congrArg (fun y => (Rs.map Sc.homologyπ).hom y) e3)
      have h1 : (Sc.mapHomologyIso Rs).inv (DC.homologyπ k u) = (Sc.map Rs).homologyπ u' := by
        rw [← e2]
        exact congrArg (fun f => f.hom ((Sc.map Rs).homologyπ u'))
          (Sc.mapHomologyIso Rs).hom_inv_id
      have h2 : B (DC.homologyπ k u) =
          Mx.homologyπ k (HomologicalComplex.cyclesMap Θ k u') := by
        change HomologicalComplex.homologyMap Θ k
          ((Sc.mapHomologyIso Rs).inv (DC.homologyπ k u)) = _
        rw [h1]
        exact congrArg (fun f => f.hom u') (HomologicalComplex.homologyπ_naturality Θ k)
      have h3 : Mx.iCycles k (HomologicalComplex.cyclesMap Θ k u') = θ k (S.iCycles k u') :=
        congrArg (fun f => f.hom u') (HomologicalComplex.cyclesMap_i Θ k)
      have h4 : S.iCycles k u' = DC.iCycles k u := by
        have e := congrArg (fun f => f.hom u') (Sc.mapCyclesIso_hom_iCycles Rs)
        exact e.symm.trans (congrArg (fun y => (Rs.map Sc.iCycles).hom y) e3)
      rw [h2]
      refine ((TopCat.of T).singularKronecker_homologyπ (R := BQ) (M := MC) ℚ k
        (HomologicalComplex.cyclesMap Θ k u')).trans ?_
      rw [h3, h4]
      rfl
    let κQ := (TopCat.of T).singularKronecker (R := BQ) (M := BQ) ℚ k
    let DQ := (TopCat.of T).singularCochainComplex BQ ℚ BQ
    let dnC : (MC : Type u) ≃ₗ[ℚ] ℂ :=
      { toFun := fun x => (show ULift.{u} ℂ from x).down
        invFun := fun z => (ULift.up z : ULift.{u} ℂ)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun q x => (Algebra.smul_def q _).symm }
    let dnQ : (BQ : Type u) ≃ₗ[ℚ] ℚ := ULift.moduleEquiv
    let EQ : (V ⟶ BQ) ≃ₗ[ℚ] (V →ₗ[ℚ] ℚ) := ModuleCat.homLinearEquiv ≪≫ₗ dnQ.congrRight
    let EC : (V ⟶ MC) ≃ₗ[ℚ] (V →ₗ[ℚ] ℂ) := ModuleCat.homLinearEquiv ≪≫ₗ dnC.congrRight
    let κQe : HQ k ≃ₗ[ℚ] (V ⟶ BQ) := LinearEquiv.ofBijective κQ hκQ
    have hπA : Function.Surjective (A.homologyπ k) :=
      (ModuleCat.epi_iff_surjective _).1 inferInstance
    have hπC : Function.Surjective (DC.homologyπ k) :=
      (ModuleCat.epi_iff_surjective _).1 inferInstance
    have hπQ : Function.Surjective (DQ.homologyπ k) :=
      (ModuleCat.epi_iff_surjective _).1 inferInstance
    have hE : ∀ (u : DC.cycles k) (a : A.cycles k),
        EC (κM (B (DC.homologyπ k u))) (A.homologyπ k a) =
          ((show AC.X k ⟶ BC from DC.iCycles k u).hom
            ((cf k).hom ((A.iCycles k).hom a))).down := fun u a =>
      congrArg (fun m : ULift.{u} ℂ => m.down) (congrArg (fun f => f.hom a) (hF u))
    let Lc : HC k →ₗ[ℂ] (V →ₗ[ℚ] ℂ) :=
      { toFun := fun y => EC (κM (B y))
        map_add' := fun y y' => by
          change EC (κM (B.hom (y + y'))) = _
          rw [show B.hom (y + y') = B.hom y + B.hom y' from map_add B.hom y y']
          exact (congrArg EC (map_add κM _ _)).trans (map_add EC _ _)
        map_smul' := fun z y => by
          obtain ⟨w, rfl⟩ := hπC y
          apply LinearMap.ext
          intro v
          obtain ⟨a, rfl⟩ := hπA v
          have hzu : z • (DC.homologyπ k).hom w = (DC.homologyπ k).hom (z • w) :=
            (map_smul (DC.homologyπ k).hom z w).symm
          rw [RingHom.id_apply]
          change EC (κM (B (z • (DC.homologyπ k).hom w))) (A.homologyπ k a) =
            z • (EC (κM (B ((DC.homologyπ k).hom w))) (A.homologyπ k a))
          refine (congrArg (fun t => EC (κM (B t)) (A.homologyπ k a)) hzu).trans ?_
          refine (hE (z • w) a).trans ?_
          refine Eq.trans ?_ (congrArg (fun t => z • t) (hE w a).symm)
          rw [show DC.iCycles k (z • w) = z • DC.iCycles k w from
            map_smul (DC.iCycles k).hom z w]
          rfl }
    have hLc : Function.Bijective Lc := EC.bijective.comp (hκM.comp hB)
    let G := singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of T)
    let P : DQ ⟶ S := G.1.1
    have hjG : data.1.2.1 k = G.1.2 k := data.2.2.1 k
    have hj : ∀ u : DQ.cycles k, ∃ w : DC.cycles k,
        j k (DQ.homologyπ k u) = DC.homologyπ k w ∧
          DC.iCycles k w = P.f k (DQ.iCycles k u) := by
      intro u
      let Sc := DC.sc k
      let c' := HomologicalComplex.cyclesMap P k u
      refine ⟨(Sc.mapCyclesIso Rs).hom c', ?_, ?_⟩
      · have h0 : j k (DQ.homologyπ k u) = (G.1.2 k).hom (DQ.homologyπ k u) :=
          congrArg (fun f => f.hom (DQ.homologyπ k u)) hjG
        rw [h0, G.2.2 k]
        have h1 : HomologicalComplex.homologyMap P k (DQ.homologyπ k u) = S.homologyπ k c' :=
          congrArg (fun f => f.hom u) (HomologicalComplex.homologyπ_naturality P k)
        have h2 := congrArg (fun f => f.hom c') (Sc.homologyπ_mapHomologyIso_hom Rs)
        exact (congrArg (fun t => (Sc.mapHomologyIso Rs).hom t) h1).trans h2
      · have h1 := congrArg (fun f => f.hom c') (Sc.mapCyclesIso_hom_iCycles Rs)
        have h2 : S.iCycles k c' = P.f k (DQ.iCycles k u) :=
          congrArg (fun f => f.hom u) (HomologicalComplex.cyclesMap_i P k)
        exact h1.trans h2
    have hG : ∀ (f : A.X k ⟶ BQ) (y : A.X k),
        ((show AC.X k ⟶ BC from P.f k f).hom ((cf k).hom y)).down =
          algebraMap ℚ ℂ (f.hom y).down := by
      intro f y
      have hm : cf k ≫ Rs.map (show AC.X k ⟶ BC from P.f k f) = f ≫ incl := by
        apply SSet.chainComplex_hom_ext
        intro σ
        rw [← Category.assoc, hcf, Category.assoc, ← Rs.map_comp, ← Category.assoc]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro q
        have hv := G.2.1 k f σ
        have hq : (X.ιChainComplex (R := BQ) σ ≫ f).hom q =
            q.down • (X.ιChainComplex (R := BQ) σ ≫ f).hom (ULift.up 1) := by
          rw [← map_smul]
          congr 1
          apply ULift.ext
          exact (mul_one _).symm
        have hc1 : (ULift.up (algebraMap ℚ ℂ q.down) : ULift.{u} ℂ) =
            algebraMap ℚ ℂ q.down • (ULift.up 1 : ULift.{u} ℂ) := by
          apply ULift.ext
          exact (mul_one _).symm
        apply ULift.ext
        change ((X.ιChainComplex (R := BC) σ ≫ (show AC.X k ⟶ BC from P.f k f)).hom
          (ULift.up (algebraMap ℚ ℂ q.down))).down =
            algebraMap ℚ ℂ ((X.ιChainComplex (R := BQ) σ ≫ f).hom q).down
        rw [hc1, map_smul, hq]
        change algebraMap ℚ ℂ q.down *
            ((X.ιChainComplex (R := BC) σ ≫ (show AC.X k ⟶ BC from P.f k f)).hom
              (ULift.up 1)).down =
          algebraMap ℚ ℂ (q.down * ((X.ιChainComplex (R := BQ) σ ≫ f).hom (ULift.up 1)).down)
        rw [map_mul]
        exact congrArg _ hv
      exact congrArg (fun m : ULift.{u} ℂ => m.down) (congrArg (fun g => g.hom y) hm)
    refine ⟨κQe ≪≫ₗ EQ, LinearEquiv.ofBijective Lc hLc, ?_⟩
    intro x
    obtain ⟨u, rfl⟩ := hπQ x
    apply LinearMap.ext
    intro v
    obtain ⟨a, rfl⟩ := hπA v
    obtain ⟨w, hw1, hw2⟩ := hj u
    have hQ : EQ (κQ (DQ.homologyπ k u)) (A.homologyπ k a) =
        ((DQ.iCycles k u : A.X k ⟶ BQ).hom ((A.iCycles k).hom a)).down :=
      congrArg (fun m : ULift.{u} ℚ => m.down) (congrArg (fun f => f.hom a)
        ((TopCat.of T).singularKronecker_homologyπ (R := BQ) (M := BQ) ℚ k u))
    change Lc (j k (DQ.homologyπ k u)) (A.homologyπ k a) =
      algebraMap ℚ ℂ (EQ (κQ (DQ.homologyπ k u)) (A.homologyπ k a))
    rw [hw1, hQ]
    refine (hE w a).trans ?_
    rw [hw2]
    exact hG _ _
  obtain ⟨eQ, eC, hc⟩ := key
  have : FiniteDimensional ℚ V := hfinite k
  have hinj : Function.Injective (j k) := by
    intro x y hxy
    apply eQ.injective
    ext v
    have h := congrArg (fun f : V →ₗ[ℚ] ℂ => f v)
      ((hc x).symm.trans ((congrArg eC hxy).trans (hc y)))
    exact (algebraMap ℚ ℂ).injective h
  let Φ : (ℂ ⊗[ℚ] HQ k) →ₗ[ℚ] (V →ₗ[ℚ] ℂ) :=
    (dualTensorHomEquiv ℚ V ℂ).toLinearMap ∘ₗ
      (TensorProduct.map eQ.toLinearMap LinearMap.id) ∘ₗ
        (TensorProduct.comm ℚ ℂ (HQ k)).toLinearMap
  have hΦ : Function.Bijective Φ := by
    have h2 : Function.Bijective
        (TensorProduct.map eQ.toLinearMap (LinearMap.id : ℂ →ₗ[ℚ] ℂ)) :=
      (TensorProduct.congr eQ (LinearEquiv.refl ℚ ℂ)).bijective
    exact (dualTensorHomEquiv ℚ V ℂ).bijective.comp
      (h2.comp (TensorProduct.comm ℚ ℂ (HQ k)).bijective)
  have hβ : ∀ t, eC (beta k t) = Φ t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul z x =>
      ext v
      simp [beta, Φ, hc, LinearMap.liftBaseChange_tmul]
      rw [Rat.smul_def, mul_comm]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hbij : Function.Bijective (beta k) := by
    have hcomp : (eC ∘ beta k) = Φ := funext hβ
    exact (Function.Bijective.of_comp_iff' eC.bijective _).1 (hcomp ▸ hΦ)
  exact ⟨⟨LinearEquiv.ofBijective (beta k) hbij, by ext; rfl⟩, hinj,
    fun W => ⟨Submodule.equivMapOfInjective (j k) hinj W⟩⟩

end HodgeAtoms
