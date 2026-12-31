module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.W
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.hW_int
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension

@[expose] public section


open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BidegProj

open HodgeAtoms.LineIncidence

open Classical

lemma hW_dim (m n : ℕ) : topologicalKrullDim (W m n) = ((m + n : ℕ) : WithBot ℕ∞) := by
  rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
  exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (X := W m n)
    (f := W m n ↘ Spec (CommRingCat.of ℂ)) (d := m + n)

lemma hFundSingle {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    [X.Over (Spec (CommRingCat.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of ℂ))]
    (d : ℕ) (h : topologicalKrullDim X = (d : WithBot ℕ∞)) :
    HodgeAtoms.Chow.closedSubschemeCycle (𝟙 X) (d : ℤ) =
      ⟨Function.locallyFinsuppWithin.single (genericPoint X) 1,
        HodgeAtoms.Chow.single_mem_cyclesOfDimension (by
          rw [mem_pointsOfDimension]
          refine ⟨d, ?_, rfl⟩
          have hco : Order.coheight (genericPoint X) = 0 :=
            Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y
          have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim
            ℂ (genericPoint X)
          simp only [hco, WithBot.coe_zero, zero_add, h] at hsum
          exact WithBot.coe_injective hsum)⟩ := by
  classical
  have hdim := h
  have hgen_dim : genericPoint X ∈ pointsOfDimension X (d : ℤ) := by
    rw [mem_pointsOfDimension]
    refine ⟨d, ?_, rfl⟩
    have hco : Order.coheight (genericPoint X) = 0 :=
      Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y
    have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim
      ℂ (genericPoint X)
    simp only [hco, WithBot.coe_zero, zero_add, hdim] at hsum
    exact WithBot.coe_injective hsum
  apply Subtype.ext
  ext x
  rw [HodgeAtoms.Chow.closedSubschemeCycle]
  have hPushId : ∀ c : cyclesOfDimension X (d : ℤ), (cyclesPushforward (𝟙 X) c : AlgebraicCycle X ℤ) x = c.val x := by
    intro c
    rw [coe_cyclesPushforward]
    exact AlgebraicCycle.map_height_apply_of_isClosedImmersion (𝟙 X) c.val x
  rw [hPushId]
  change (if x ∈ pointsOfDimension X (d : ℤ) then
    (@SchemeFundamentalCyclePreparation.genericComponentLengthCycle X inferInstance) x else 0) =
    Function.locallyFinsuppWithin.single (genericPoint X) (1 : ℤ) x
  rw [Function.locallyFinsuppWithin.single_apply]
  by_cases hx : x = genericPoint X
  · subst hx
    rw [ite_eq_left rfl, ite_eq_left hgen_dim]
    have hg : genericPoint X ∈ genericPoints X := by
      rw [TauCeti.mem_genericPoints_iff]
      intro y hy
      exact (Specializes.antisymm hy (genericPoint_specializes y)).eq
    change (if h : genericPoint X ∈ genericPoints X then
      ((Module.length (X.presheaf.stalk (genericPoint X)) (X.presheaf.stalk (genericPoint X))).toNat : ℤ) else 0) = 1
    rw [dite_eq_left hg]
    let : Field (X.presheaf.stalk (genericPoint X)) := inferInstanceAs (Field X.functionField)
    have hLen : Module.length (X.presheaf.stalk (genericPoint X))
          (X.presheaf.stalk (genericPoint X)) = 1 :=
      Module.length_eq_one_iff.mpr inferInstance
    simp [hLen]
  · rw [ite_eq_right hx]
    split_ifs with hxd
    · have hg : x ∉ genericPoints X := by
        rw [TauCeti.mem_genericPoints_iff]
        intro h
        exact hx (h (genericPoint X) (genericPoint_specializes x)).symm
      change (if h : x ∈ genericPoints X then
        ((Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat : ℤ) else 0) = 0
      rw [dite_eq_right hg]
    · rfl

lemma hToSpec (k : ℕ) : (P k).hom = ProjectiveSpace.toSpec k ℂ := by
  change Proj.toSpecCoeff _ = ProjectiveSpace.toSpec k ℂ
  rw [Proj.toSpecCoeff_def,
    show ProjectiveSpace.toSpec k ℂ =
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℂ) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℂ 0))) from rfl]

lemma hSumPB (a' b' : ℕ) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Sum.inl : Fin a' → Fin a' ⊕ Fin b')).toRingHom))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Sum.inr : Fin b' → Fin a' ⊕ Fin b')).toRingHom))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin a') ℂ)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin b') ℂ))) := by
  let toT : MvPolynomial (Fin a' ⊕ Fin b') ℂ →ₐ[ℂ]
      TensorProduct ℂ (MvPolynomial (Fin a') ℂ) (MvPolynomial (Fin b') ℂ) :=
    MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.X i ⊗ₜ[ℂ] (1 : MvPolynomial (Fin b') ℂ))
      (fun j => (1 : MvPolynomial (Fin a') ℂ) ⊗ₜ[ℂ] MvPolynomial.X j))
  let ofT : TensorProduct ℂ (MvPolynomial (Fin a') ℂ) (MvPolynomial (Fin b') ℂ) →ₐ[ℂ]
      MvPolynomial (Fin a' ⊕ Fin b') ℂ :=
    Algebra.TensorProduct.lift (MvPolynomial.rename (R := ℂ) Sum.inl)
      (MvPolynomial.rename (R := ℂ) Sum.inr) (fun _ _ => Commute.all _ _)
  let eSum : MvPolynomial (Fin a' ⊕ Fin b') ℂ ≃+*
      TensorProduct ℂ (MvPolynomial (Fin a') ℂ) (MvPolynomial (Fin b') ℂ) :=
    (AlgEquiv.ofAlgHom toT ofT
      (by
        apply Algebra.TensorProduct.ext <;>
          (apply MvPolynomial.algHom_ext; intro i; simp [toT, ofT]))
      (by
        apply MvPolynomial.algHom_ext
        rintro (i | j) <;> simp [toT, ofT])).toRingEquiv
  let eSpec : Spec (CommRingCat.of (MvPolynomial (Fin a' ⊕ Fin b') ℂ)) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin a') ℂ))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin b') ℂ)))) :=
    (Scheme.Spec.mapIso eSum.symm.toCommRingCatIso.op) ≪≫
      (pullbackSpecIso ℂ (MvPolynomial (Fin a') ℂ) (MvPolynomial (Fin b') ℂ)).symm
  have hFst : eSpec.hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Sum.inl : Fin a' → Fin a' ⊕ Fin b')).toRingHom) := by
    dsimp only [eSpec, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, pullbackSpecIso_inv_fst]
    change Spec.map (CommRingCat.ofHom eSum.symm.toRingHom) ≫ _ = _
    rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c; simp [eSum, ofT]
    · intro i; simp [eSum, ofT]
  have hSnd : eSpec.hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Sum.inr : Fin b' → Fin a' ⊕ Fin b')).toRingHom) := by
    dsimp only [eSpec, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, pullbackSpecIso_inv_snd]
    change Spec.map (CommRingCat.ofHom eSum.symm.toRingHom) ≫ _ = _
    rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c; simp [eSum, ofT]
    · intro j; simp [eSum, ofT]
  change IsPullback _ _
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin a') ℂ))))
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin b') ℂ))))
  rw [← hFst, ← hSnd]
  exact (IsPullback.of_hasPullback _ _).of_iso eSpec.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id])
    (by simp only [Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id])
    (by simp) (by simp)


lemma hKerKillLeft (m n : ℕ) :
    RingHom.ker
      ((MvPolynomial.aeval
        (Sum.elim (Fin.lastCases 0 (fun k => MvPolynomial.X (Sum.inl k)))
          (fun k => MvPolynomial.X (Sum.inr k))) :
        MvPolynomial (Fin (m + 1) ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin m ⊕ Fin n) ℂ).toRingHom) =
      Ideal.span {MvPolynomial.X (Sum.inl (Fin.last m))} := by
  let R := MvPolynomial (Fin (m + 1) ⊕ Fin n) ℂ
  let R' := MvPolynomial (Fin m ⊕ Fin n) ℂ
  let killLeft : R →+* R' :=
    (MvPolynomial.aeval (Sum.elim (Fin.lastCases 0 (fun k => MvPolynomial.X (Sum.inl k)))
      (fun k => MvPolynomial.X (Sum.inr k))) : R →ₐ[ℂ] R').toRingHom
  let xLast : R := MvPolynomial.X (Sum.inl (Fin.last m))
  change RingHom.ker killLeft = Ideal.span {xLast}
  ext a
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  let renameLeft : R' →+* R :=
    (MvPolynomial.rename (Sum.map Fin.castSucc id) : R' →ₐ[ℂ] R).toRingHom
  have hExist : ∀ b : R, ∃ c : R, b = renameLeft (killLeft b) + xLast * c := by
    intro b
    induction b using MvPolynomial.induction_on with
    | C c =>
      refine ⟨0, ?_⟩
      change MvPolynomial.C c = MvPolynomial.rename _ (MvPolynomial.aeval _ (MvPolynomial.C c)) + xLast * 0
      simp
    | add b1 b2 h1 h2 =>
      obtain ⟨c1, hc1⟩ := h1; obtain ⟨c2, hc2⟩ := h2
      exact ⟨c1 + c2, by rw [map_add, map_add]; nth_rw 1 [hc1, hc2]; ring⟩
    | mul_X b s hb =>
      obtain ⟨c, hc⟩ := hb
      rcases s with k | k
      · induction k using Fin.lastCases with
        | last =>
          refine ⟨renameLeft (killLeft b) + c * xLast, ?_⟩
          have hx0 : killLeft (MvPolynomial.X (Sum.inl (Fin.last m))) = 0 := by
            change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl (Fin.last m))) = 0
            rw [MvPolynomial.aeval_X]; simp
          rw [map_mul, hx0, mul_zero, map_zero, zero_add]
          nth_rw 1 [hc]; dsimp only [xLast]; ring
        | cast k =>
          refine ⟨c * MvPolynomial.X (Sum.inl k.castSucc), ?_⟩
          have hxk : renameLeft (killLeft (MvPolynomial.X (Sum.inl k.castSucc))) =
              MvPolynomial.X (Sum.inl k.castSucc) := by
            change MvPolynomial.rename _ (MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl k.castSucc))) = _
            rw [MvPolynomial.aeval_X]; simp
          rw [map_mul, map_mul, hxk]
          nth_rw 1 [hc]; ring
      · refine ⟨c * MvPolynomial.X (Sum.inr k), ?_⟩
        have hxk : renameLeft (killLeft (MvPolynomial.X (Sum.inr k))) =
            MvPolynomial.X (Sum.inr k) := by
          change MvPolynomial.rename _ (MvPolynomial.aeval _ (MvPolynomial.X (Sum.inr k))) = _
          rw [MvPolynomial.aeval_X]; simp
        rw [map_mul, map_mul, hxk]
        nth_rw 1 [hc]; ring
  constructor
  · intro ha
    obtain ⟨c, hc⟩ := hExist a
    rw [ha, map_zero, zero_add] at hc
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩
    rw [map_mul]
    have hx0 : killLeft xLast = 0 := by
      change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl (Fin.last m))) = 0
      rw [MvPolynomial.aeval_X]; simp
    rw [hx0, zero_mul]

end BidegProj
end
end HodgeAtoms
end
