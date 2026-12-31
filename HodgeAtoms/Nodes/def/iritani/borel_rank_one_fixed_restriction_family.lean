module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Topology.Constructions.SumProd
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
public import Mathlib.CategoryTheory.Groupoid.Discrete
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.Constructions
import StacksFrontier.AlgebraicGeometry.DeRham.CupProduct.EvenDegreeClopenDecomposition
import TauCeti.LinearAlgebra.TensorProduct.Pi
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

/-- Degreewise Borel cohomology takes a finite disjoint union to a product. -/
@[blueprint "borel_cohomology_sigma_degree"]
theorem borelCohomology_sigma_degree
    (K : Type) [Field K] (J : Type) [Finite J] (F : J → Type)
    [∀ j, TopologicalSpace (F j)] [∀ j, MulAction ℂˣ (F j)]
    [∀ j, ContinuousSMul ℂˣ (F j)] [ContinuousSMul ℂˣ (Σ j, F j)] (k : ℕ) :
    Function.Bijective (fun z : borelCohomology (ModuleCat.of K K) (Σ j, F j) k =>
      fun j => (borelRestriction (ModuleCat.of K K) (ContinuousMap.sigmaMk j)
        (by intro t x; rfl) k).hom z) := by
  classical
  have hsigmaInc (j : J) : ∀ (t : ℂˣ) (x : F j),
      (ContinuousMap.sigmaMk j) (t • x) = t • (ContinuousMap.sigmaMk j) x := by
    intro t x
    rfl
  have hhomeo :
      ∃ h : borelApproximation (Σ j, F j) k ≃ₜ
          TopCat.of (Σ j, borelApproximation (F j) k),
        ∀ j,
          borelApproximationMap (ContinuousMap.sigmaMk j) (hsigmaInc j) k =
            TopCat.sigmaι (fun j => borelApproximation (F j) k) j ≫
              TopCat.ofHom h.symm.toContinuousMap := by
    let E := Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)
    let B : J → Type := fun j => TauCeti.BalancedProduct ℂˣ E (F j)
    let A := TauCeti.BalancedProduct ℂˣ E (Σ j, F j)
    letI : MulAction ℂˣ (Σ j, F j) := Sigma.instMulAction
    letI : SMul ℂˣ (E × (Σ j, F j)) :=
      ⟨fun g p => (g • p.1, g • p.2)⟩
    letI : MulAction ℂˣ (E × (Σ j, F j)) := {
      one_smul := by
        intro p
        rcases p with ⟨e, y⟩
        change (1 • e, 1 • y) = (e, y)
        exact Prod.ext (one_smul ℂˣ e) (one_smul ℂˣ y)
      mul_smul := by
        intro g h p
        rcases p with ⟨e, y⟩
        change ((g * h) • e, (g * h) • y) = (g • (h • e), g • (h • y))
        exact Prod.ext (mul_smul g h e) (mul_smul g h y)
    }
    let rep : E × (Σ j, F j) → Σ j, B j := fun p =>
      ⟨p.2.1, TauCeti.BalancedProduct.mk ℂˣ p.1 p.2.2⟩
    have hrep_respects : ∀ p q,
        MulAction.orbitRel ℂˣ (E × (Σ j, F j)) p q → rep p = rep q := by
      intro p q hpq
      obtain ⟨g, hg⟩ :=
        MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hpq)
      rcases p with ⟨v, ⟨i, x⟩⟩
      rcases q with ⟨v', ⟨j, y⟩⟩
      have hg' : (g • v', g • (⟨j, y⟩ : Σ j, F j)) = (v, ⟨i, x⟩) := by
        change g • (v', (⟨j, y⟩ : Σ j, F j)) = (v, ⟨i, x⟩)
        exact hg
      have he : g • v' = v := congrArg Prod.fst hg'
      have hs : (⟨j, g • y⟩ : Σ j, F j) = ⟨i, x⟩ := by
        simpa only [Sigma.smul_mk] using congrArg Prod.snd hg'
      have hidx : j = i := congrArg Sigma.fst hs
      have hx : HEq (g • y) x := (Sigma.mk.inj_iff.mp hs).2
      cases hidx
      have hx' : g • y = x := eq_of_heq hx
      exact Sigma.ext rfl (heq_of_eq
        ((TauCeti.BalancedProduct.mk_eq_mk_iff).2 ⟨g, he, hx'⟩))
    let fwd : A → Σ j, B j := Quotient.lift rep hrep_respects
    let inv : (Σ j, B j) → A := fun z =>
      match z with
      | ⟨j, z⟩ =>
          borelApproximationMap (ContinuousMap.sigmaMk j) (hsigmaInc j) k z
    let e : A ≃ Σ j, B j := {
      toFun := fwd
      invFun := inv
      left_inv := by
        intro z
        refine Quotient.inductionOn z ?_
        rintro ⟨v, ⟨j, x⟩⟩
        change borelApproximationMap (ContinuousMap.sigmaMk j) (hsigmaInc j) k
          (TauCeti.BalancedProduct.mk ℂˣ v x) =
          TauCeti.BalancedProduct.mk ℂˣ v (⟨j, x⟩ : Σ j, F j)
        rw [borelApproximationMap_mk]
        rfl
      right_inv := by
        rintro ⟨j, z⟩
        refine Quotient.inductionOn z ?_
        rintro ⟨v, x⟩
        change Quotient.lift rep hrep_respects
          (borelApproximationMap (ContinuousMap.sigmaMk j) (hsigmaInc j) k
            (TauCeti.BalancedProduct.mk ℂˣ v x)) =
          ⟨j, TauCeti.BalancedProduct.mk ℂˣ v x⟩
        rw [borelApproximationMap_mk]
        rfl
    }
    let dom : E × (Σ j, F j) ≃ₜ Σ j, F j × E :=
      (Homeomorph.prodComm E (Σ j, F j)).trans
        (Homeomorph.sigmaProdDistrib (X := F) (Y := E))
    let rep' : (Σ j, F j × E) → Σ j, B j := fun p =>
      ⟨p.1, TauCeti.BalancedProduct.mk ℂˣ p.2.2 p.2.1⟩
    have hrep_cont' : Continuous rep' := by
      apply continuous_sigma
      intro j
      have hquot : Continuous (fun p : E × F j =>
          TauCeti.BalancedProduct.mk ℂˣ p.1 p.2) := continuous_quotient_mk'
      exact continuous_sigmaMk.comp
        (hquot.comp (continuous_snd.prodMk continuous_fst))
    have hrep_cont : Continuous rep := by
      change Continuous (rep' ∘ dom)
      exact hrep_cont'.comp dom.continuous
    have hfwd_cont : Continuous fwd :=
      Continuous.quotient_lift hrep_cont hrep_respects
    have hinv_cont : Continuous inv := by
      apply continuous_sigma
      intro j
      exact (borelApproximationMap (ContinuousMap.sigmaMk j) (hsigmaInc j) k).hom.continuous
    let h : A ≃ₜ Σ j, B j :=
      { toEquiv := e
        continuous_toFun := hfwd_cont
        continuous_invFun := hinv_cont }
    refine ⟨h, ?_⟩
    intro j
    apply TopCat.hom_ext
    ext z
    refine Quotient.inductionOn z ?_
    rintro ⟨v, x⟩
    change (borelApproximationMap (ContinuousMap.sigmaMk j) (hsigmaInc j) k)
        (TauCeti.BalancedProduct.mk ℂˣ v x) =
      h.symm ⟨j, TauCeti.BalancedProduct.mk ℂˣ v x⟩
    apply h.injective
    rw [borelApproximationMap_mk, h.apply_symm_apply]
    rfl
  let X : J → TopCat := fun j => borelApproximation (F j) k
  let S : TopCat := TopCat.of (Σ j, X j)
  obtain ⟨h, hmaps⟩ := hhomeo
  let iso : S ≅ borelApproximation (Σ j, F j) k := {
    hom := TopCat.ofHom (Homeomorph.toContinuousMap (Homeomorph.symm h))
    inv := TopCat.ofHom (Homeomorph.toContinuousMap h)
    hom_inv_id := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro z
      exact h.apply_symm_apply z
    inv_hom_id := by
      ext z
      exact h.symm_apply_apply z
  }
  let H : TopCatᵒᵖ ⥤ ModuleCat K :=
    TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K) k
  let hIso := H.mapIso iso.op
  let proj : ∀ j, S.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) k ⟶
      (X j).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) k :=
    fun j => TopCat.singularCohomologyMap (TopCat.sigmaι X j) k
  have hlim : CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.Fan.mk
      (S.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) k) proj) := by
    exact TauCeti.isLimitFanSingularCohomology (X := X)
      (C := ModuleCat K) (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) (n := k)
  have hfan : Function.Bijective (fun z => fun j => (proj j).hom z) := by
    constructor
    · intro x y hxy
      let fx : ModuleCat.of K K ⟶ S.singularCohomology
          (ModuleCat.of K K) K (ModuleCat.of K K) k :=
        ModuleCat.ofHom (LinearMap.toSpanSingleton K
          (S.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) k) x)
      let fy : ModuleCat.of K K ⟶ S.singularCohomology
          (ModuleCat.of K K) K (ModuleCat.of K K) k :=
        ModuleCat.ofHom (LinearMap.toSpanSingleton K
          (S.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) k) y)
      have hmaps' : ∀ j, fx ≫ proj j = fy ≫ proj j := by
        intro j
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        change (proj j).hom (a • x) = (proj j).hom (a • y)
        rw [map_smul, map_smul]
        exact congrArg (fun b => a • b) (congrFun hxy j)
      have hfg : fx = fy :=
        CategoryTheory.Limits.Fan.IsLimit.hom_ext hlim fx fy hmaps'
      have hlinear :
          LinearMap.toSpanSingleton K
              (S.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) k) x =
            LinearMap.toSpanSingleton K
              (S.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) k) y := by
        change fx.hom = fy.hom
        exact congrArg (fun f => f.hom) hfg
      have hxy' : x = y := by
        simpa using congrArg (fun f : K →ₗ[K] S.singularCohomology
          (ModuleCat.of K K) K (ModuleCat.of K K) k => f 1) hlinear
      exact hxy'
    · intro y
      let fs : ∀ j, ModuleCat.of K K ⟶
          (X j).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) k :=
        fun j => ModuleCat.ofHom (LinearMap.toSpanSingleton K
          ((X j).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) k) (y j))
      let lift := CategoryTheory.Limits.Fan.IsLimit.lift hlim fs
      refine ⟨lift.hom 1, ?_⟩
      funext j
      have hj : lift ≫ proj j = fs j :=
        CategoryTheory.Limits.Fan.IsLimit.fac hlim fs j
      calc
        (proj j).hom (lift.hom 1) = (fs j).hom 1 :=
          congrArg (fun f => f.hom 1) hj
        _ = y j := by
          change LinearMap.toSpanSingleton K
            ((X j).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) k)
            (y j) 1 = y j
          exact LinearMap.toSpanSingleton_apply_one K
            ((X j).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) k) (y j)
  have hIsoHom : hIso.hom =
      TopCat.singularCohomologyMap
        (TopCat.ofHom (Homeomorph.toContinuousMap (Homeomorph.symm h))) k := by
    change H.map iso.op.hom = _
    rw [TauCeti.singularCohomologyFunctor_map]
    rfl
  have hcoh : Function.Bijective hIso.hom :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso hIso.hom
  have hrestr (j) :
      TopCat.singularCohomologyMap
          (borelApproximationMap (ContinuousMap.sigmaMk j) (hsigmaInc j) k) k =
        hIso.hom ≫ proj j := by
    rw [hmaps j, TopCat.singularCohomologyMap_comp, hIsoHom]
    rfl
  have hmain : Function.Bijective (fun z :
      (borelApproximation (Σ j, F j) k).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) k =>
      fun j => (TopCat.singularCohomologyMap
        (borelApproximationMap (ContinuousMap.sigmaMk j) (hsigmaInc j) k) k).hom z) := by
    have heq :
        (fun z : (borelApproximation (Σ j, F j) k).singularCohomology
            (ModuleCat.of K K) K (ModuleCat.of K K) k =>
          fun j => (TopCat.singularCohomologyMap
            (borelApproximationMap (ContinuousMap.sigmaMk j) (hsigmaInc j) k) k).hom z) =
        (fun z => fun j => (proj j).hom (hIso.hom z)) := by
      funext z j
      exact congrFun (congrArg (fun f => f.hom) (hrestr j)) z
    rw [heq]
    exact hfan.comp hcoh
  have hfun :
      (fun z : borelCohomology (ModuleCat.of K K) (Σ j, F j) k =>
        fun j => (borelRestriction (ModuleCat.of K K) (ContinuousMap.sigmaMk j)
          (hsigmaInc j) k).hom z) =
      (fun z : (borelApproximation (Σ j, F j) k).singularCohomology
          (ModuleCat.of K K) K (ModuleCat.of K K) k =>
        fun j => (TopCat.singularCohomologyMap
          (borelApproximationMap (ContinuousMap.sigmaMk j) (hsigmaInc j) k) k).hom z) := by
    funext z j
    exact congrFun (congrArg (fun f => f.hom)
      (borelRestriction_eq_singularCohomologyMap (ModuleCat.of K K)
        (ContinuousMap.sigmaMk j) (hsigmaInc j) k)) z
  rw [hfun]
  exact hmain

/-- Combined Borel localization for a finite decomposition of the fixed-point set. -/
@[blueprint "borel_rank_one_fixed_restriction_family"]
theorem localizedBorelRestrictionFamily_bijective
    (Y : Over (Spec (CommRingCat.of ℂ))) [Smooth Y.hom] [IsProper Y.hom]
    (a : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y)
    (K : Type) [Field K] [CharZero K] (J : Type) [Finite J]
    (F : J → Type) [∀ j, TopologicalSpace (F j)]
    [∀ j, MulAction ℂˣ (F j)] [∀ j, ContinuousSMul ℂˣ (F j)]
    (i : ∀ j, C(F j, ComplexPoint Y)) :
    letI := a
    letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
        (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
      CategoryTheory.Hom.mulAction _
    letI : MulAction ℂˣ (ComplexPoint Y) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
    ∀ (hi : ∀ j (t : ℂˣ) (x : F j), i j (t • x) = t • i j x)
    (hemb : Topology.IsEmbedding (fun x : Σ j, F j => i x.1 x.2))
    (hfixed : Set.range (fun x : Σ j, F j => i x.1 x.2) =
      MulAction.fixedPoints ℂˣ (ComplexPoint Y)),
      Function.Bijective (AlgHom.pi (fun j => localizedBorelPullback (R := K) (i j) (hi j))) := by
  letI := a
  letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
    CategoryTheory.Hom.mulAction _
  letI : MulAction ℂˣ (ComplexPoint Y) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
  intro hi hemb hfixed
  letI : ContinuousSMul ℂˣ (Σ j, F j) := ⟨by
    let h : Continuous (fun p : (Σ j, F j × ℂˣ) =>
        (⟨p.1, p.2.2 • p.2.1⟩ : Σ j, F j)) := by
      apply continuous_sigma
      intro j
      exact continuous_sigmaMk.comp (continuous_snd.smul continuous_fst)
    exact h.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)⟩
  let f : C((Σ j, F j), ComplexPoint Y) := ContinuousMap.sigma i
  have hf : ∀ (t : ℂˣ) (x : Σ j, F j), f (t • x) = t • f x := by
    rintro t ⟨j, x⟩
    exact hi j t x
  have hloc : Function.Bijective (localizedBorelPullback (R := K) f hf) := by
    apply borelRankOneFixedLocalization Y a K (Σ j, F j) f hf
    · exact hemb
    · exact hfixed
  let inc : ∀ j, C(F j, Σ j, F j) := fun j => ContinuousMap.sigmaMk j
  have hinc : ∀ j (t : ℂˣ) (x : F j), inc j (t • x) = t • inc j x := by
    intro j t x
    rfl
  have hadd : Function.Bijective (AlgHom.pi (fun j =>
      localizedBorelPullback (R := K) (inc j) (hinc j))) := by
    classical
    letI := Fintype.ofFinite J
    have hdegree : ∀ k, Function.Bijective (fun z : borelCohomology (ModuleCat.of K K) (Σ j, F j) k =>
        fun j => (borelRestriction (ModuleCat.of K K) (inc j) (hinc j) k).hom z) := by
      intro k
      exact borelCohomology_sigma_degree K J F k
    have hring : Function.Bijective (AlgHom.pi (fun j =>
        borelCohomologyRingPullback (R := K) (inc j) (hinc j))) := by
      apply Stacks.DirectSum.bijective_pi_of_bijective_apply
        (fun j => (borelCohomologyRingPullback (R := K) (inc j) (hinc j) : _ →+ _))
        (fun j k => (borelRestriction (ModuleCat.of K K) (inc j) (hinc j) k).hom.toAddMonoidHom)
        ?_ hdegree
      intro j x k
      simp only [AlgHom.coe_toAddMonoidHom, LinearMap.toAddMonoidHom_coe]
      induction x using DirectSum.induction_on with
      | zero => simp
      | of n x =>
        rw [← DirectSum.lof_eq_of K, borelCohomologyRingPullback_apply_of,
          DirectSum.lof_eq_of]
        by_cases h : k = n
        · subst k
          simp
        · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, h]
      | add x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy]
    have hloop : Function.Bijective (LinearMap.pi (fun j =>
        (borelLoopPullback (R := K) (inc j) (hinc j)).toLinearMap)) := by
      let q := (AlgHom.pi (fun j =>
        borelCohomologyRingPullback (R := K) (inc j) (hinc j))).toRingHom
      have hp : Function.Bijective (Polynomial.map q) :=
        ⟨Polynomial.map_injective q hring.1, Polynomial.map_surjective q hring.2⟩
      have hp' := (Polynomial.piEquiv (fun j => BorelCohomologyRing (F j) K)).bijective.comp hp
      have heq : ⇑(LinearMap.pi (fun j =>
          (borelLoopPullback (R := K) (inc j) (hinc j)).toLinearMap)) =
          (Polynomial.piEquiv (fun j => BorelCohomologyRing (F j) K)) ∘ Polynomial.map q := by
        funext p j
        apply Polynomial.ext
        intro n
        simp [Polynomial.piEquiv, Polynomial.mapRingHom, borelLoopPullback_apply,
          Polynomial.coeff_map, q]
      rw [heq]
      exact hp' 
    let e := LinearEquiv.ofBijective (LinearMap.pi (fun j =>
      (borelLoopPullback (R := K) (inc j) (hinc j)).toLinearMap)) hloop
    have htensor : Function.Bijective ((TensorProduct.piRight (MvPolynomial Bool K)
        (MvPolynomial Bool K) (HomogeneousParameterLocalization K)
          (fun j => BorelLoopCohomologyRing (F j) K)) ∘
        e.lTensor (HomogeneousParameterLocalization K)) := by
      exact (TensorProduct.piRight (MvPolynomial Bool K) (MvPolynomial Bool K)
        (HomogeneousParameterLocalization K) (fun j => BorelLoopCohomologyRing (F j) K)).bijective.comp
          (e.lTensor (HomogeneousParameterLocalization K)).bijective
    have heq : ⇑(AlgHom.pi (fun j => localizedBorelPullback (R := K) (inc j) (hinc j))) =
        (TensorProduct.piRight (MvPolynomial Bool K) (MvPolynomial Bool K)
          (HomogeneousParameterLocalization K) (fun j => BorelLoopCohomologyRing (F j) K)) ∘
          e.lTensor (HomogeneousParameterLocalization K) := by
      funext x j
      simp only [AlgHom.pi_apply, Function.comp_apply, localizedBorelPullback_eq_lTensor]
      induction x using TensorProduct.inductionOn with
      | tmul r p =>
        simp [LinearMap.lTensor_tmul, LinearEquiv.lTensor_tmul, TensorProduct.piRight_apply,
          TensorProduct.piRightHom_tmul, e]
      | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    rw [heq]
    exact htensor
  have hcomp : ∀ x j, localizedBorelPullback (R := K) (i j) (hi j) x =
      localizedBorelPullback (R := K) (inc j) (hinc j)
        (localizedBorelPullback (R := K) f hf x) := by
    intro x j
    have hfi : f.comp (inc j) = i j := by
      ext y
      rfl
    have hloop : ∀ p, borelLoopPullback (R := K) (i j) (hi j) p =
        borelLoopPullback (R := K) (inc j) (hinc j)
          (borelLoopPullback (R := K) f hf p) := by
      intro p
      apply Polynomial.ext
      intro n
      simp only [borelLoopPullback_apply, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have hfi_eq : ∀ (t : ℂˣ) (y : F j), (f.comp (inc j)) (t • y) =
          t • (f.comp (inc j)) y := by
        simpa only [hfi] using hi j
      simpa only [hfi] using
        (borelCohomologyRingPullback_comp f hf (inc j) (hinc j) hfi_eq (p.coeff n))
    simp only [localizedBorelPullback_eq_lTensor]
    induction x using TensorProduct.inductionOn with
    | tmul r p => simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, hloop]
    | add x y hx hy => simp only [map_add, hx, hy]
  have heq : ⇑(AlgHom.pi (fun j => localizedBorelPullback (R := K) (i j) (hi j))) =
      (AlgHom.pi (fun j => localizedBorelPullback (R := K) (inc j) (hinc j))) ∘
        localizedBorelPullback (R := K) f hf := by
    funext x j
    exact hcomp x j
  rw [heq]
  exact hadd.comp hloc

end HodgeAtoms
