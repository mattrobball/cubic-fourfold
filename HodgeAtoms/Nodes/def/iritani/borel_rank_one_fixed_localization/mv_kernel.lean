module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.mv_kernel_glue
import SymplecticGeometry.AlgebraicTopology.Cohomology.Cup.OpenCover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.MulAction

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

/-- Mayer–Vietoris for Borel cohomology: a class vanishing on both members of an invariant open
cover is killed by any power of `λ` that kills the Borel cohomology of the overlap. -/
@[blueprint "borel_mayer_vietoris_lambda_kernel"]
theorem borelMayerVietoris_lambda_kernel (R : Type) [CommRing R] (Z : Type) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (U V W : SubMulAction ℂˣ Z)
    (_hU : IsOpen (U : Set Z)) (_hV : IsOpen (V : Set Z)) (_hUV : ∀ z, z ∈ U ∨ z ∈ V)
    (_hW : ∀ z, z ∈ W ↔ z ∈ U ∧ z ∈ V) (N : ℕ) (_hN : borelLambda W R ^ N = 0)
    (x : BorelCohomologyRing Z R)
    (_hxU : borelCohomologyRingPullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, Z))
      (fun _ _ => rfl) x = 0)
    (_hxV : borelCohomologyRingPullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, Z))
      (fun _ _ => rfl) x = 0) :
    borelLambda Z R ^ N * x = 0 := by
  let jU : C(U, Z) := ⟨Subtype.val, continuous_subtypeVal⟩
  let jV : C(V, Z) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hglue : ∃ y : BorelCohomologyRing Z R,
      borelCohomologyRingPullback (R := R) jU (fun _ _ => rfl) y =
        borelCohomologyRingPullback (R := R) jU (fun _ _ => rfl) (borelLambda Z R ^ N) ∧
      borelCohomologyRingPullback (R := R) jV (fun _ _ => rfl) y = 0 := by
    obtain ⟨y, hyU, hyV⟩ := borelMvLambda_glue_zero R Z U V W _hU _hV _hUV _hW N _hN
    refine ⟨y, ?_, hyV⟩
    rw [map_pow, borelCohomologyRingPullback_lambda]
    exact hyU
  have hprod : ∀ (P Q : SubMulAction ℂˣ Z), IsOpen (P : Set Z) → IsOpen (Q : Set Z) →
      (∀ z, z ∈ P ∨ z ∈ Q) → ∀ a b : BorelCohomologyRing Z R,
      borelCohomologyRingPullback (R := R)
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(P, Z)) (fun _ _ => rfl) a = 0 →
      borelCohomologyRingPullback (R := R)
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(Q, Z)) (fun _ _ => rfl) b = 0 →
      a * b = 0 := by
    classical
    intro P Q hP hQ hPQ a b ha hb
    let A : ℕ → Type := fun k => (borelCohomology (ModuleCat.of R R) Z k : Type)
    let D (S : SubMulAction ℂˣ Z) : ℕ → Type :=
      fun k => (borelCohomology (ModuleCat.of R R) S k : Type)
    let j (S : SubMulAction ℂˣ Z) : C(S, Z) := ⟨Subtype.val, continuous_subtypeVal⟩
    have hcomp (S : SubMulAction ℂˣ Z) (c : BorelCohomologyRing Z R) (k : ℕ) :
        DirectSum.component R ℕ (D S) k
          (borelCohomologyRingPullback (R := R) (j S) (fun _ _ => rfl) c) =
        (borelRestriction (ModuleCat.of R R) (j S) (fun _ _ => rfl) k).hom
          (DirectSum.component R ℕ A k c) := by
      induction c using DirectSum.induction_on with
      | zero => simp
      | of i c =>
        rw [← DirectSum.lof_eq_of R, borelCohomologyRingPullback_apply_of]
        change DirectSum.component R ℕ (D S) k (DirectSum.lof R ℕ (D S) i
          ((borelRestriction (ModuleCat.of R R) (j S) (fun _ _ => rfl) i).hom c)) =
          (borelRestriction (ModuleCat.of R R) (j S) (fun _ _ => rfl) k).hom
            (DirectSum.component R ℕ A k (DirectSum.lof R ℕ A i c))
        by_cases h : i = k
        · subst i
          simp only [DirectSum.component.lof_self]
        · simp only [DirectSum.component.of, h, ↓reduceDIte, map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
    have hdegree (p q : ℕ) (c : A p) (d : A q)
        (hc : (borelRestriction (ModuleCat.of R R) (j P) (fun _ _ => rfl) p).hom c = 0)
        (hd : (borelRestriction (ModuleCat.of R R) (j Q) (fun _ _ => rfl) q).hom d = 0) :
        DirectSum.lof R ℕ A p c * DirectSum.lof R ℕ A q d = 0 := by
      have hcup : borelCup R Z p q c d = 0 := by
        classical
        let n := p + q
        let jj (S : SubMulAction ℂˣ Z) : C(S, Z) := ⟨Subtype.val, continuous_subtypeVal⟩
        have hnatMap (S : SubMulAction ℂˣ Z) {k : ℕ} (hkn : k ≤ n) :
            finiteModelInclusion S k n hkn ≫ borelApproximationMap (jj S) (fun _ _ => rfl) n =
              borelApproximationMap (jj S) (fun _ _ => rfl) k ≫ finiteModelInclusion Z k n hkn := by
          ext x
          refine Quotient.inductionOn' x fun ⟨e, y⟩ => ?_
          change borelApproximationMap (jj S) (fun _ _ => rfl) n
              (finiteModelInclusion S k n hkn (TauCeti.BalancedProduct.mk ℂˣ e y)) =
            finiteModelInclusion Z k n hkn
              (borelApproximationMap (jj S) (fun _ _ => rfl) k (TauCeti.BalancedProduct.mk ℂˣ e y))
          rw [finiteModelInclusion_mk, borelApproximationMap_mk,
            borelApproximationMap_mk, finiteModelInclusion_mk]
        have hnat (S : SubMulAction ℂˣ Z) (k : ℕ) (hkn : k ≤ n)
            (cc : borelCohomology (ModuleCat.of R R) Z k) :
            (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
              (M := ModuleCat.of R R) (borelApproximationMap (jj S) (fun _ _ => rfl) n) k).hom
              ((borelStabilityEquiv (ModuleCat.of R R) Z k n hkn).symm cc) =
            (borelStabilityEquiv (ModuleCat.of R R) S k n hkn).symm
              ((borelRestriction (ModuleCat.of R R) (jj S) (fun _ _ => rfl) k).hom cc) := by
          apply (borelStabilityEquiv (ModuleCat.of R R) S k n hkn).injective
          have h1 : (ModuleCat.Hom.hom (TopCat.singularCohomologyMap
              (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
              (finiteModelInclusion S k n hkn ≫ borelApproximationMap (jj S) (fun _ _ => rfl) n) k))
              ((borelStabilityEquiv (ModuleCat.of R R) Z k n hkn).symm cc) =
            (borelStabilityEquiv (ModuleCat.of R R) S k n hkn)
              ((TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
                (M := ModuleCat.of R R) (borelApproximationMap (jj S) (fun _ _ => rfl) n) k).hom
                ((borelStabilityEquiv (ModuleCat.of R R) Z k n hkn).symm cc)) := by
            rw [borelStabilityEquiv_apply R (ModuleCat.of R R) S k n hkn,
              TopCat.singularCohomologyMap_comp]
            rfl
          have h2 : (ModuleCat.Hom.hom (TopCat.singularCohomologyMap
              (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
              (borelApproximationMap (jj S) (fun _ _ => rfl) k ≫ finiteModelInclusion Z k n hkn) k))
              ((borelStabilityEquiv (ModuleCat.of R R) Z k n hkn).symm cc) =
            (borelRestriction (ModuleCat.of R R) (jj S) (fun _ _ => rfl) k).hom
              ((borelStabilityEquiv (ModuleCat.of R R) Z k n hkn)
                ((borelStabilityEquiv (ModuleCat.of R R) Z k n hkn).symm cc)) := by
            rw [borelStabilityEquiv_apply R (ModuleCat.of R R) Z k n hkn,
              TopCat.singularCohomologyMap_comp]
            rfl
          rw [← h1, hnatMap S hkn, h2, LinearEquiv.apply_symm_apply]
          simp only [LinearEquiv.apply_symm_apply]
        let E := Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)
        have hEmbedding (S : SubMulAction ℂˣ Z) (hS : IsOpen (S : Set Z)) :
            Topology.IsOpenEmbedding
              (borelApproximationMap (⟨Subtype.val, continuous_subtypeVal⟩ : C(S, Z))
                (fun _ _ => rfl) n) := by
          rw [borelApproximationMap_eq_ofHom_mapRight]
          apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
          · exact TauCeti.BalancedProduct.continuous_mapRight _ _ continuous_subtypeVal
          · intro x y hxy
            refine Quotient.inductionOn₂ x y ?_ hxy
            intro ⟨e, s⟩ ⟨e', s'⟩ heq
            change TauCeti.BalancedProduct.mapRight (E := E) (Subtype.val : S → Z)
                (fun _ _ => rfl) (TauCeti.BalancedProduct.mk ℂˣ e s) =
              TauCeti.BalancedProduct.mapRight (E := E) (Subtype.val : S → Z)
                (fun _ _ => rfl) (TauCeti.BalancedProduct.mk ℂˣ e' s') at heq
            rw [TauCeti.BalancedProduct.mapRight_mk, TauCeti.BalancedProduct.mapRight_mk] at heq
            obtain ⟨t, ht⟩ := Quotient.exact heq
            apply Quotient.sound
            have he : t • e' = e := congrArg Prod.fst ht
            refine ⟨t, Prod.ext he ?_⟩
            apply Subtype.ext
            exact congrArg Prod.snd ht
          · exact TauCeti.BalancedProduct.isOpenMap_mapRight _ _ hS.isOpenMap_subtypeVal
        let ju := borelApproximationMap (jj P) (fun _ _ => rfl) n
        let jv := borelApproximationMap (jj Q) (fun _ _ => rfl) n
        have hu := hEmbedding P hP
        have hv := hEmbedding Q hQ
        have hcover : Set.range ju ∪ Set.range jv = Set.univ := by
          apply Set.eq_univ_iff_forall.mpr
          intro x
          refine Quotient.inductionOn x ?_
          intro ⟨e, z⟩
          rcases hPQ z with hz | hz
          · left
            exact ⟨TauCeti.BalancedProduct.mk ℂˣ e ⟨z, hz⟩,
              borelApproximationMap_mk (jj P) (fun _ _ => rfl) n e ⟨z, hz⟩⟩
          · right
            exact ⟨TauCeti.BalancedProduct.mk ℂˣ e ⟨z, hz⟩,
              borelApproximationMap_mk (jj Q) (fun _ _ => rfl) n e ⟨z, hz⟩⟩
        have hzero (S : SubMulAction ℂˣ Z) (hS : IsOpen (S : Set Z))
            (k : ℕ) (hkn : k ≤ n) (cc : borelCohomology (ModuleCat.of R R) Z k)
            (hcc : (borelRestriction (ModuleCat.of R R) (jj S) (fun _ _ => rfl) k).hom cc = 0) :
            (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
              (M := ModuleCat.of R R) (TopCat.ofHom (ContinuousMap.subtypeVal
                (Set.range (borelApproximationMap (jj S) (fun _ _ => rfl) n)))) k).hom
              ((borelStabilityEquiv (ModuleCat.of R R) Z k n hkn).symm cc) = 0 := by
          let js := borelApproximationMap (jj S) (fun _ _ => rfl) n
          let es : borelApproximation S n ≃ₜ Set.range js := (hEmbedding S hS).isEmbedding.toHomeomorph
          let φ := TopCat.ofHom es.toContinuousMap
          let ι := TopCat.ofHom (ContinuousMap.subtypeVal (Set.range js))
          letI : IsIso φ := (TopCat.isIso_iff_isHomeomorph φ).2 es.isHomeomorph
          have hinj : Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of R R)
              (k := R) (M := ModuleCat.of R R) φ k) :=
            (ConcreteCategory.bijective_of_isIso _).1
          apply hinj
          rw [map_zero]
          have htop : φ ≫ ι = js := by
            ext x
            exact Topology.IsEmbedding.toHomeomorph_apply_coe (hEmbedding S hS).isEmbedding x
          have hcomp := congrArg (fun f : _ => f
            ((borelStabilityEquiv (ModuleCat.of R R) Z k n hkn).symm cc))
            (TopCat.singularCohomologyMap_comp (R := ModuleCat.of R R)
              (M := ModuleCat.of R R) φ ι k)
          rw [htop] at hcomp
          change (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
              (M := ModuleCat.of R R) js k).hom
              ((borelStabilityEquiv (ModuleCat.of R R) Z k n hkn).symm cc) =
            (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
              (M := ModuleCat.of R R) φ k).hom
              ((TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
                (M := ModuleCat.of R R) ι k).hom
                ((borelStabilityEquiv (ModuleCat.of R R) Z k n hkn).symm cc)) at hcomp
          rw [← hcomp, hnat S k hkn cc, hcc, map_zero]
        rw [borelCup_apply]
        apply TopCat.singularCup_eq_zero_of_union_eq_univ R (λ_ (ModuleCat.of R R)).inv
          (λ_ (ModuleCat.of R R)).hom hu.isOpen_range hv.isOpen_range hcover rfl
        · exact hzero P hP p (Nat.le_add_right p q) c hc
        · exact hzero Q hQ q (Nat.le_add_left q p) d hd
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of,
        borelCohomologyGRing_mul, hcup, map_zero]
    have ha' (p : ℕ) : (borelRestriction (ModuleCat.of R R) (j P)
        (fun _ _ => rfl) p).hom (a p) = 0 := by
      change (borelRestriction (ModuleCat.of R R) (j P) (fun _ _ => rfl) p).hom
        (DirectSum.component R ℕ A p a) = 0
      rw [← hcomp, ha, map_zero]
    have hb' (q : ℕ) : (borelRestriction (ModuleCat.of R R) (j Q)
        (fun _ _ => rfl) q).hom (b q) = 0 := by
      change (borelRestriction (ModuleCat.of R R) (j Q) (fun _ _ => rfl) q).hom
        (DirectSum.component R ℕ A q b) = 0
      rw [← hcomp, hb, map_zero]
    calc
      a * b = (∑ p ∈ a.support, DirectSum.lof R ℕ A p (a p)) *
          (∑ q ∈ b.support, DirectSum.lof R ℕ A q (b q)) := by
        have haSum : (∑ p ∈ a.support, DirectSum.lof R ℕ A p (a p)) = a := by
          simpa only [DirectSum.lof_eq_of] using DirectSum.sum_support_of a
        have hbSum : (∑ q ∈ b.support, DirectSum.lof R ℕ A q (b q)) = b := by
          simpa only [DirectSum.lof_eq_of] using DirectSum.sum_support_of b
        rw [haSum, hbSum]
      _ = 0 := by
        rw [Finset.sum_mul]
        apply Finset.sum_eq_zero
        intro p hp
        rw [Finset.mul_sum]
        apply Finset.sum_eq_zero
        intro q hq
        exact hdegree p q (a p) (b q) (ha' p) (hb' q)
  obtain ⟨y, hyU, hyV⟩ := hglue
  have h1 : y * x = 0 := hprod V U _hV _hU (fun z => (_hUV z).symm) y x hyV _hxU
  have h2U : borelCohomologyRingPullback (R := R) jU (fun _ _ => rfl)
      (borelLambda Z R ^ N - y) = 0 := by
    rw [map_sub, hyU, sub_self]
  have h2 : (borelLambda Z R ^ N - y) * x = 0 :=
    hprod U V _hU _hV _hUV _ x h2U _hxV
  rw [sub_mul, h1, sub_zero] at h2
  exact h2

end HodgeAtoms
