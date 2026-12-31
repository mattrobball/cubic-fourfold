module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth.h1cotangent_injective_of_etale.concept_koszul_regular_sequence
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth.h1cotangent_injective_of_etale.concept_koszul_regular_sequence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_morphism_syntomic.child2.koszul_regular_sequence_of_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_morphism_syntomic.child2.koszul_regular_sequence_map_ring_equiv
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Localization.BaseChange
import StacksFrontier.RingTheory.Koszul.Localization
import StacksFrontier.RingTheory.Koszul.Regular
import StacksFrontier.RingTheory.Koszul.Quasiregular
import StacksFrontier.RingTheory.Flat.RegularSequenceOverBase
import StacksFrontier.RingTheory.Flat.FibreCriterionNilpotent

@[expose] public section

namespace HodgeAtoms

/-- Local lifting step for Koszul-regular sequences across a flat, finitely presented
algebra: if a sequence in A is Koszul-regular in the residue-field fibre over the
contraction p of a prime q of A, then its image in the localization A_q is Koszul-regular.
Here the map R_p -> A_q is a flat local homomorphism of local rings (essentially of finite
presentation), the local fibre A_q ⊗[R_p] κ(p) is a localization of A ⊗[R] κ(p) (so the
fibre hypothesis passes to it by flat base change), and Stacks Lemma 10.128.6 lifts
regularity across the flat local map.

Proof (reuse of the Stacks library): the fibre ring at the prime over `q` is Noetherian, so the
Koszul-regular images there form a regular sequence (Stacks 09CC,
`Koszul.regular_koszulRegular_h1Regular_quasiRegular_tfae`); Mathlib's
`Ideal.Fiber.localizationAlgEquivQuotient` carries it to `A_q / 𝔪_p A_q`, and Stacks 0470
(`Module.Flat.isRegular_and_flat_quotient_ofList_of_isRegular_map_maximalIdeal`) lifts it to
`A_q`. The fibre transport follows the project lemma `regular_seq_of_fibre_regular_seq`. -/
@[blueprint "koszul_regular_sequence_local_step"]
theorem koszul_regular_sequence_local_step {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Flat R A] [Algebra.FinitePresentation R A] {m : ℕ}
    (f : Fin m → A) (p : Ideal R) [p.IsPrime] (q : Ideal A) [q.IsPrime]
    (hq : Ideal.comap (algebraMap R A) q = p)
    (hfib : isKoszulRegularSequence (TensorProduct R A p.ResidueField) m
      (fun j ↦ @Algebra.TensorProduct.includeLeft R R A p.ResidueField
        _ _ _ _ _ _ _ _ (f j))) :
    isKoszulRegularSequence (Localization.AtPrime q) m
      (fun j ↦ algebraMap A (Localization.AtPrime q) (f j)) := by
  classical
  by_cases hunit : ∃ j, f j ∉ q
  · obtain ⟨j, hj⟩ := hunit
    exact koszul_regular_sequence_of_unit _
      ⟨j, (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q) q (f j)).mpr hj⟩
  push Not at hunit
  -- The prime `J` of the fibre `κ(p) ⊗[R] A` lying over `q` (Mathlib's fibre correspondence).
  obtain ⟨J, hJp, hJ⟩ : ∃ J : Ideal (p.Fiber A), J.IsPrime ∧
      J.comap (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField) (B := A)) =
        q := by
    let pp : PrimeSpectrum R := ⟨p, inferInstance⟩
    let qq : PrimeSpectrum.comap (algebraMap R A) ⁻¹' {pp} :=
      ⟨⟨q, inferInstance⟩, PrimeSpectrum.ext hq⟩
    exact ⟨((PrimeSpectrum.preimageEquivFiber R A pp) qq).asIdeal, inferInstance,
      congrArg (fun x => x.1.asIdeal) ((PrimeSpectrum.preimageEquivFiber R A pp).left_inv qq)⟩
  subst hJ
  set q' := J.comap (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField) (B := A))
    with hq'
  -- The flat local homomorphism `R_p → A_q`.
  let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime q') :=
    (Localization.localRingHom p q' (algebraMap R A) hq.symm).toAlgebra
  have : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q') :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap A (Localization.AtPrime q') (algebraMap R A x) =
        Localization.localRingHom p q' (algebraMap R A) hq.symm
          (algebraMap R (Localization.AtPrime p) x)
      rw [Localization.localRingHom_to_map]
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q')) :=
    inferInstanceAs (IsLocalHom (Localization.localRingHom p q' (algebraMap R A) hq.symm))
  have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime q') := inferInstance
  have hS : (Stacks.RingHom.EssentiallyOfFinitePresentation (algebraMap (Localization.AtPrime p)
      (Localization.AtPrime q'))) := by
    -- `A_q` is a localization of `A_p = R_p ⊗[R] A`, which is finitely presented over `R_p`.
    let Ap := Localization (Algebra.algebraMapSubmonoid A p.primeCompl)
    have hle : Algebra.algebraMapSubmonoid A p.primeCompl ≤ q'.primeCompl := by
      rintro _ ⟨x, hx, rfl⟩ hxq
      exact hx (by rw [← hq]; exact hxq)
    let _ : Algebra Ap (Localization.AtPrime q') :=
      IsLocalization.localizationAlgebraOfSubmonoidLe Ap (Localization.AtPrime q') _
        q'.primeCompl hle
    have : IsScalarTower A Ap (Localization.AtPrime q') :=
      IsLocalization.localization_isScalarTower_of_submonoid_le Ap _ _ _ hle
    have : IsLocalization (q'.primeCompl.map (algebraMap A Ap)) (Localization.AtPrime q') :=
      IsLocalization.isLocalization_of_submonoid_le Ap _ _ _ hle
    have : IsScalarTower (Localization.AtPrime p) Ap (Localization.AtPrime q') := by
      refine IsScalarTower.of_algebraMap_eq' ?_
      refine IsLocalization.ringHom_ext p.primeCompl (RingHom.ext fun x => ?_)
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply R (Localization.AtPrime p) Ap,
        IsScalarTower.algebraMap_apply R A Ap, ← IsScalarTower.algebraMap_apply A Ap,
        ← IsScalarTower.algebraMap_apply R (Localization.AtPrime p),
        IsScalarTower.algebraMap_apply R A (Localization.AtPrime q')]
    have hpush : Algebra.IsPushout R (Localization.AtPrime p) A Ap :=
      (Algebra.isPushout_of_isLocalization p.primeCompl (Localization.AtPrime p) A Ap).symm
    have : Algebra.FinitePresentation (Localization.AtPrime p) Ap :=
      Algebra.FinitePresentation.equiv (Algebra.IsPushout.equiv R (Localization.AtPrime p) A Ap)
    exact Stacks.RingHom.EssentiallyOfFinitePresentation.of_isLocalization (C := Ap)
      (q'.primeCompl.map (algebraMap A Ap))
  -- The fibre condition, read in the local ring of the fibre at `J`.
  let g : Fin m → Localization.AtPrime J := fun j =>
    algebraMap (p.Fiber A) (Localization.AtPrime J)
      (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField) (B := A) (f j))
  have hregJ : RingTheory.Sequence.IsRegular (Localization.AtPrime J) (List.ofFn g) := by
    have hK : isKoszulRegularSequence (p.Fiber A) m (fun j =>
        Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField) (B := A) (f j)) := by
      have h := koszul_regular_sequence_map_ring_equiv
        (Algebra.TensorProduct.comm R A p.ResidueField).toRingEquiv _ hfib
      convert h using 2 with j
      simp
    have hKJ : Stacks.Koszul.IsKoszulRegular g :=
      Stacks.Koszul.isKoszulRegular_map_of_flat (S := Localization.AtPrime J) _
        ((isKoszulRegularSequence_iff_isKoszulRegular _).1 hK)
    have : IsNoetherianRing (p.Fiber A) := Algebra.FiniteType.isNoetherianRing p.ResidueField _
    have : IsNoetherianRing (Localization.AtPrime J) :=
      IsLocalization.isNoetherianRing J.primeCompl _ inferInstance
    have hmem : ∀ i, g i ∈ IsLocalRing.maximalIdeal (Localization.AtPrime J) := fun i =>
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime J) J _).mpr (hunit i)
    exact ((Stacks.Koszul.regular_koszulRegular_h1Regular_quasiRegular_tfae
      (M := Localization.AtPrime J) g hmem).2 (Stacks.Koszul.IsKoszulRegular g) (by simp)
      (RingTheory.Sequence.IsRegular (Localization.AtPrime J) (List.ofFn g)) (by simp)).mp hKJ
  -- Transport to `A_q ⧸ 𝔪_p A_q`.
  let mMap : Ideal (Localization.AtPrime q') :=
    Ideal.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime q'))
      (IsLocalRing.maximalIdeal (Localization.AtPrime p))
  have hfib' : RingTheory.Sequence.IsRegular (Localization.AtPrime q' ⧸ mMap)
      ((List.ofFn fun i : Fin m => algebraMap A (Localization.AtPrime q') (f i)).map
        (Ideal.Quotient.mk mMap)) := by
    have isRegular_of_ringEquiv : ∀ {S₁ S₂ : Type _} [CommRing S₁] [CommRing S₂]
        (e : S₁ ≃+* S₂) {l₁ : List S₁} {l₂ : List S₂} (_ : l₁.map e = l₂)
        (_ : RingTheory.Sequence.IsRegular S₁ l₁), RingTheory.Sequence.IsRegular S₂ l₂ := by
      intro S₁ S₂ _ _ e l₁ l₂ hl h
      subst hl
      exact (e.toAddEquiv.isRegular_congr
        (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x => map_mul e r x))).mp h
    let eFib : Localization.AtPrime J ≃ₐ[Localization.AtPrime p]
        (Localization.AtPrime q' ⧸ p.map (algebraMap R (Localization.AtPrime q'))) :=
      Ideal.Fiber.localizationAlgEquivQuotient p J
    have hp_max : p.map (algebraMap R (Localization.AtPrime q')) = mMap := by
      show _ = Ideal.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime q'))
        (IsLocalRing.maximalIdeal (Localization.AtPrime p))
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p),
        Ideal.map_map,
        ← IsScalarTower.algebraMap_eq R (Localization.AtPrime p) (Localization.AtPrime q')]
    let eQuot : (Localization.AtPrime q' ⧸ p.map (algebraMap R (Localization.AtPrime q'))) ≃+*
        (Localization.AtPrime q' ⧸ mMap) := Ideal.quotEquivOfEq hp_max
    let eTot : Localization.AtPrime J ≃+* (Localization.AtPrime q' ⧸ mMap) :=
      eFib.toRingEquiv.trans eQuot
    have hmap : (List.ofFn g).map eTot =
        ((List.ofFn fun i : Fin m => algebraMap A (Localization.AtPrime q') (f i)).map
          (Ideal.Quotient.mk mMap)) := by
      simp only [List.map_ofFn]
      congr 1
      funext i
      change eQuot (eFib (algebraMap (p.Fiber A) (Localization.AtPrime J)
        (Algebra.TensorProduct.includeRight (f i)))) = _
      have hfib_apply : ∀ a : A, eFib (algebraMap (p.Fiber A) (Localization.AtPrime J)
          (Algebra.TensorProduct.includeRight a)) =
          Ideal.Quotient.mk _ (algebraMap A (Localization.AtPrime q') a) := by
        intro a
        change (Ideal.quotientEquivAlgOfEq (Localization.AtPrime p) (Ideal.map_map _ _))
          (Ideal.Fiber.algEquivAux₂ p J
            (algebraMap (p.Fiber A) (Localization.AtPrime J)
              (Algebra.TensorProduct.includeRight a))) = _
        have haux : Ideal.Fiber.algEquivAux₂ p J
            (algebraMap (p.Fiber A) (Localization.AtPrime J)
              (Algebra.TensorProduct.includeRight a)) =
            Ideal.Quotient.mk _ (algebraMap A (Localization.AtPrime q') a) := by
          apply (Ideal.Fiber.algEquivAux₂ p J).symm.injective
          rw [AlgEquiv.symm_apply_apply]
          symm
          let _ : Algebra A (p.Fiber A) := Algebra.TensorProduct.rightAlgebra
          let e₁ := Ideal.Fiber.algEquivAux₁ (R := R) (S := A) p
          let SpS := A ⧸ p.map (algebraMap R A)
          have he₁ : e₁.symm (Ideal.Quotient.mk _ (algebraMap A _ a)) =
              Algebra.TensorProduct.includeRight a := by
            have h1 : (algebraMap A _ a : Localization (Algebra.algebraMapSubmonoid A p.primeCompl) ⧸
                Ideal.map (algebraMap A _) (Ideal.map (algebraMap R A) p)) =
                Ideal.Quotient.mk _ (algebraMap A _ a) := rfl
            rw [← h1, ← e₁.commutes a, AlgEquiv.symm_apply_apply]
            rfl
          dsimp only [Ideal.Fiber.algEquivAux₂]
          simp only [AlgEquiv.symm_trans_apply, AlgEquiv.symm_restrictScalars,
            AlgEquiv.restrictScalars_apply, AlgEquiv.symm_symm]
          have hqmk : Ideal.Quotient.mk
              (Ideal.map (algebraMap A (Localization.AtPrime q')) (Ideal.map (algebraMap R A) p))
              (algebraMap A (Localization.AtPrime q') a) =
              algebraMap SpS (Localization.AtPrime q' ⧸
                Ideal.map (algebraMap A (Localization.AtPrime q')) (Ideal.map (algebraMap R A) p))
                (Ideal.Quotient.mk (Ideal.map (algebraMap R A) p) a) := rfl
          rw [hqmk, AlgEquiv.commutes]
          have hsc : algebraMap SpS (Localization.AtPrime (Ideal.comap e₁.symm J))
              (Ideal.Quotient.mk (Ideal.map (algebraMap R A) p) a) =
              algebraMap (Localization (Algebra.algebraMapSubmonoid A p.primeCompl) ⧸
                Ideal.map (algebraMap A (Localization (Algebra.algebraMapSubmonoid A p.primeCompl)))
                  (Ideal.map (algebraMap R A) p))
                (Localization.AtPrime (Ideal.comap e₁.symm J))
                (Ideal.Quotient.mk _ (algebraMap A _ a)) := rfl
          change Localization.localRingHom (Ideal.comap e₁.symm J) J e₁.symm.toRingHom rfl
            (algebraMap SpS (Localization.AtPrime (Ideal.comap e₁.symm J))
              (Ideal.Quotient.mk (Ideal.map (algebraMap R A) p) a)) = _
          rw [hsc]
          exact (Localization.localRingHom_to_map (Ideal.comap e₁.symm J) J e₁.symm.toRingHom
            rfl _).trans
            (congrArg (algebraMap (p.Fiber A) (Localization.AtPrime J)) he₁)
        rw [haux]
        rfl
      rw [hfib_apply]
      rfl
    exact isRegular_of_ringEquiv eTot hmap hregJ
  -- Stacks 0470: lift the regular sequence from the closed fibre.
  have hreg := (Stacks.Module.Flat.isRegular_and_flat_quotient_ofList_of_isRegular_map_maximalIdeal
    hS _ hfib').1
  rw [isKoszulRegularSequence_iff_isKoszulRegular]
  exact (Stacks.Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular
    (M := Localization.AtPrime q')).2.2 hreg

end HodgeAtoms
