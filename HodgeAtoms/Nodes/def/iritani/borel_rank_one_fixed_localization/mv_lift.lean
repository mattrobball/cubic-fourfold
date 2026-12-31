module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Module
import TauCeti.Topology.Homeomorph.SetCongr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.MulAction

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

/-- Mayer–Vietoris for Borel cohomology: after multiplying by a power of `λ` that kills the
Borel cohomology of the overlap, every class on one member of an invariant open cover extends. -/
@[blueprint "borel_mayer_vietoris_lambda_lift"]
theorem borelMayerVietoris_lambda_lift (R : Type) [CommRing R] (Z : Type) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (U V W : SubMulAction ℂˣ Z)
    (_hU : IsOpen (U : Set Z)) (_hV : IsOpen (V : Set Z)) (_hUV : ∀ z, z ∈ U ∨ z ∈ V)
    (_hW : ∀ z, z ∈ W ↔ z ∈ U ∧ z ∈ V) (N : ℕ) (_hN : borelLambda W R ^ N = 0)
    (a : BorelCohomologyRing U R) :
    ∃ x : BorelCohomologyRing Z R,
      borelCohomologyRingPullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, Z))
        (fun _ _ => rfl) x = borelLambda U R ^ N * a := by
  let f : C(W, U) := ⟨fun w => ⟨w.1, ((_hW w.1).mp w.2).1⟩,
    continuous_subtypeVal.subtype_mk _⟩
  have hf : ∀ (t : ℂˣ) (w : W), f (t • w) = t • f w := by
    intro t w
    apply Subtype.ext
    rfl
  have hvanish : borelCohomologyRingPullback (R := R) f hf
      (borelLambda U R ^ N * a) = 0 := by
    rw [map_mul, map_pow, borelCohomologyRingPullback_lambda, _hN, zero_mul]
  have hextend : ∀ b : BorelCohomologyRing U R,
      borelCohomologyRingPullback (R := R) f hf b = 0 →
      ∃ x : BorelCohomologyRing Z R,
        borelCohomologyRingPullback (R := R)
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, Z)) (fun _ _ => rfl) x = b := by
    classical
    let A : ℕ → Type := fun k => (borelCohomology (ModuleCat.of R R) U k : Type)
    let B : ℕ → Type := fun k => (borelCohomology (ModuleCat.of R R) W k : Type)
    let C : ℕ → Type := fun k => (borelCohomology (ModuleCat.of R R) Z k : Type)
    let j : C(U, Z) := ⟨Subtype.val, continuous_subtypeVal⟩
    have hj : ∀ (t : ℂˣ) (u : U), j (t • u) = t • j u := fun _ _ => rfl
    have hcomponent (b : BorelCohomologyRing U R) (k : ℕ) :
        DirectSum.component R ℕ B k (borelCohomologyRingPullback (R := R) f hf b) =
          (borelRestriction (ModuleCat.of R R) f hf k).hom (DirectSum.component R ℕ A k b) := by
      induction b using DirectSum.induction_on with
      | zero => simp
      | of i c =>
        rw [← DirectSum.lof_eq_of R, borelCohomologyRingPullback_apply_of]
        change DirectSum.component R ℕ B k (DirectSum.lof R ℕ B i
          ((borelRestriction (ModuleCat.of R R) f hf i).hom c)) =
          (borelRestriction (ModuleCat.of R R) f hf k).hom
            (DirectSum.component R ℕ A k (DirectSum.lof R ℕ A i c))
        by_cases h : i = k
        · subst i
          simp only [DirectSum.component.lof_self]
        · simp only [DirectSum.component.of, h, ↓reduceDIte, map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
    have hdegree (k : ℕ) (c : A k)
        (hc : (borelRestriction (ModuleCat.of R R) f hf k).hom c = 0) :
        ∃ d : C k, (borelRestriction (ModuleCat.of R R) j hj k).hom d = c := by
      let E := Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)
      have hEmbedding (S : SubMulAction ℂˣ Z) (hS : IsOpen (S : Set Z)) :
          Topology.IsOpenEmbedding
            (borelApproximationMap (⟨Subtype.val, continuous_subtypeVal⟩ : C(S, Z))
              (fun _ _ => rfl) k) := by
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
      have hU' := hEmbedding U _hU
      have hV' := hEmbedding V _hV
      have hW' : Topology.IsOpenEmbedding
          (borelApproximationMap (⟨Subtype.val, continuous_subtypeVal⟩ : C(W, Z))
            (fun _ _ => rfl) k) := hEmbedding W (by
              have : (W : Set Z) = (U : Set Z) ∩ (V : Set Z) := by
                ext z; exact _hW z
              rw [this]
              exact _hU.inter _hV)
      let ju := borelApproximationMap j hj k
      let jv := borelApproximationMap (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, Z))
        (fun _ _ => rfl) k
      let jw := borelApproximationMap (⟨Subtype.val, continuous_subtypeVal⟩ : C(W, Z))
        (fun _ _ => rfl) k
      have hcover : Set.range ju ∪ Set.range jv = Set.univ := by
        apply Set.eq_univ_iff_forall.mpr
        intro x
        refine Quotient.inductionOn x ?_
        intro ⟨e, z⟩
        rcases _hUV z with hz | hz
        · left
          refine ⟨TauCeti.BalancedProduct.mk ℂˣ e ⟨z, hz⟩, ?_⟩
          exact borelApproximationMap_mk j hj k e ⟨z, hz⟩
        · right
          refine ⟨TauCeti.BalancedProduct.mk ℂˣ e ⟨z, hz⟩, ?_⟩
          exact borelApproximationMap_mk
            (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, Z)) (fun _ _ => rfl) k e ⟨z, hz⟩
      have hmem (S : SubMulAction ℂˣ Z) (e : E) (z : Z) :
          (TauCeti.BalancedProduct.mk ℂˣ e z : borelApproximation Z k) ∈
            Set.range (borelApproximationMap (⟨Subtype.val, continuous_subtypeVal⟩ : C(S, Z))
              (fun _ _ => rfl) k) ↔ z ∈ S := by
        constructor
        · rintro ⟨x, hx⟩
          refine Quotient.inductionOn x ?_ hx
          intro ⟨e', s⟩ hx
          rw [borelApproximationMap_mk] at hx
          obtain ⟨t, ht⟩ := Quotient.exact hx
          have hz : t • z = (s : Z) := congrArg Prod.snd ht
          have hm := S.smul_mem t⁻¹ s.2
          rw [← hz, inv_smul_smul] at hm
          exact hm
        · intro hz
          exact ⟨TauCeti.BalancedProduct.mk ℂˣ e ⟨z, hz⟩,
            borelApproximationMap_mk
              (⟨Subtype.val, continuous_subtypeVal⟩ : C(S, Z)) (fun _ _ => rfl) k e ⟨z, hz⟩⟩
      have hinter : Set.range jw = Set.range ju ∩ Set.range jv := by
        ext x
        refine Quotient.inductionOn x ?_
        intro ⟨e, z⟩
        change (TauCeti.BalancedProduct.mk ℂˣ e z : borelApproximation Z k) ∈ Set.range jw ↔
          (TauCeti.BalancedProduct.mk ℂˣ e z : borelApproximation Z k) ∈ Set.range ju ∩ Set.range jv
        change _ ↔ _ ∧ _
        exact (hmem W e z).trans ((_hW z).trans
          (and_congr (hmem U e z).symm (hmem V e z).symm))
      let eu : borelApproximation U k ≃ₜ Set.range ju := hU'.isEmbedding.toHomeomorph
      let ew : borelApproximation W k ≃ₜ ↥(Set.range ju ∩ Set.range jv) :=
        hW'.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hinter)
      let φu := TopCat.ofHom eu.toContinuousMap
      let φw := TopCat.ofHom ew.toContinuousMap
      let ιu := TopCat.ofHom (ContinuousMap.subtypeVal (Set.range ju))
      let ιwu := TopCat.ofHom (ContinuousMap.inclusion
        (Set.inter_subset_left : Set.range ju ∩ Set.range jv ⊆ Set.range ju))
      letI : IsIso φu := (TopCat.isIso_iff_isHomeomorph φu).2 eu.isHomeomorph
      letI : IsIso φw := (TopCat.isIso_iff_isHomeomorph φw).2 ew.isHomeomorph
      let Cu := TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
        (M := ModuleCat.of R R) φu k
      let Cw := TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
        (M := ModuleCat.of R R) φw k
      let Ci := TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
        (M := ModuleCat.of R R) ιwu k
      have hCu : Function.Bijective Cu := ConcreteCategory.bijective_of_isIso Cu
      have hCw : Function.Injective Cw := (ConcreteCategory.bijective_of_isIso Cw).1
      obtain ⟨b', hb'⟩ := hCu.2 c
      have htop : borelApproximationMap f hf k ≫ φu = φw ≫ ιwu := by
        ext x
        change ((eu (borelApproximationMap f hf k x) : Set.range ju) : borelApproximation Z k) =
          ((ew x : ↥(Set.range ju ∩ Set.range jv)) : borelApproximation Z k)
        simp only [eu, ew, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
          Topology.IsEmbedding.toHomeomorph_apply_coe]
        refine Quotient.inductionOn x ?_
        intro ⟨e, w⟩
        change ju (borelApproximationMap f hf k (TauCeti.BalancedProduct.mk ℂˣ e w)) =
          jw (TauCeti.BalancedProduct.mk ℂˣ e w)
        rw [borelApproximationMap_mk, borelApproximationMap_mk, borelApproximationMap_mk]
        rfl
      have hrestriction : Cw (Ci b') = (borelRestriction (ModuleCat.of R R) f hf k).hom c := by
        rw [borelRestriction_eq_singularCohomologyMap, ← hb']
        change (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
          (M := ModuleCat.of R R) φw k) ((TopCat.singularCohomologyMap
            (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R) ιwu k) b') = _
        have hm := congrArg (fun q : _ => q b')
          (TopCat.singularCohomologyMap_comp (R := ModuleCat.of R R) (k := R)
            (M := ModuleCat.of R R) φw ιwu k)
        have hn := congrArg (fun q : _ => q b')
          (TopCat.singularCohomologyMap_comp (R := ModuleCat.of R R) (k := R)
            (M := ModuleCat.of R R) (borelApproximationMap f hf k) φu k)
        rw [htop] at hn
        exact hm.symm.trans hn
      have hzero : Ci b' = 0 := by
        apply hCw
        rw [map_zero, hrestriction]
        exact hc
      have hglue : ∃ d : C k, (borelRestriction (ModuleCat.of R R) j hj k).hom d = c := by
        have hexact := TopCat.exact_singularCohomologyMayerVietorisToProd_fromProd
          (ModuleCat.of R R) R (ModuleCat.of R R) hU'.isOpen_range hV'.isOpen_range hcover k
        have hkernel : TopCat.singularCohomologyMayerVietorisFromProd
            (ModuleCat.of R R) R (ModuleCat.of R R) (Set.range ju) (Set.range jv) k (b', 0) = 0 := by
          simpa only [TopCat.singularCohomologyMayerVietorisFromProd_apply, map_zero, sub_zero] using hzero
        obtain ⟨d, hd⟩ := (hexact (b', 0)).1 hkernel
        refine ⟨d, ?_⟩
        have hdu : (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
            (M := ModuleCat.of R R) ιu k) d = b' := by
          have := congrArg Prod.fst hd
          simpa only [TopCat.singularCohomologyMayerVietorisToProd_apply] using this
        have htopu : φu ≫ ιu = ju := by
          ext x
          change ((eu x : Set.range ju) : borelApproximation Z k) = ju x
          exact Topology.IsEmbedding.toHomeomorph_apply_coe hU'.isEmbedding x
        have hfinal : (borelRestriction (ModuleCat.of R R) j hj k).hom d = Cu
            ((TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
              (M := ModuleCat.of R R) ιu k) d) := by
          rw [borelRestriction_eq_singularCohomologyMap]
          have hmap := congrArg (fun q : borelApproximation U k ⟶ borelApproximation Z k =>
            TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
              (M := ModuleCat.of R R) q k) htopu
          have happ := congrArg (fun q : _ => q d) hmap
          have hcomp := congrArg (fun q : _ => q d)
            (TopCat.singularCohomologyMap_comp (R := ModuleCat.of R R) (k := R)
              (M := ModuleCat.of R R) φu ιu k)
          exact happ.symm.trans hcomp
        rw [hfinal, hdu, hb']
      exact hglue
    intro b hb
    have hc (k : ℕ) : (borelRestriction (ModuleCat.of R R) f hf k).hom (b k) = 0 := by
      change (borelRestriction (ModuleCat.of R R) f hf k).hom
        (DirectSum.component R ℕ A k b) = 0
      rw [← hcomponent, hb, map_zero]
    choose d hd using fun k => hdegree k (b k) (hc k)
    refine ⟨∑ k ∈ b.support, DirectSum.lof R ℕ C k (d k), ?_⟩
    change borelCohomologyRingPullback (R := R) j hj
      (∑ k ∈ b.support, DirectSum.lof R ℕ C k (d k)) = b
    rw [map_sum]
    calc
      _ = ∑ k ∈ b.support, DirectSum.lof R ℕ A k (b k) := by
        apply Finset.sum_congr rfl
        intro k hk
        change borelCohomologyRingPullback (R := R) j hj (DirectSum.lof R ℕ C k (d k)) =
          DirectSum.lof R ℕ A k (b k)
        rw [borelCohomologyRingPullback_apply_of, hd]
      _ = b := by simpa only [DirectSum.lof_eq_of] using DirectSum.sum_support_of b
  exact hextend _ hvanish

end HodgeAtoms
