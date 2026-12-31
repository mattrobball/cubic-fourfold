module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.disjoint_union_ideal.union_coproduct
public import Hironaka.Resolution.Algebraic.Wlo05.ColonCoprime

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.disjoint_union_ideal"]
theorem HodgeAtoms.disjoint_union_ideal
    (X : Scheme.{u}) (r : ℕ) (hr : 1 ≤ r)
    (I : Fin r → X.IdealSheafData)
    (hdisjoint : ∀ i j, i ≠ j → (I i).support ⊓ (I j).support = ⊥) :
    (∀ i j, i ≠ j → I i + I j = 1) ∧
      (∏ i : Fin r, I i = ⨅ i, I i) ∧
      IsIso (Sigma.desc (fun i =>
        Scheme.IdealSheafData.inclusion (iInf_le I i)) :
          (∐ fun i => (I i).subscheme) ⟶ (⨅ i, I i).subscheme) := by
  have hpair : ∀ i j, i ≠ j → I i + I j = 1 := by
    intro i j hij
    have h : (I i) ⊔ (I j) = ⊤ :=
      Scheme.IdealSheafData.sup_eq_top_iff_disjoint_support.mpr
        (disjoint_iff.mpr (hdisjoint i j hij))
    simpa using h
  refine ⟨?_, ?_, ?_⟩
  · exact hpair
  · apply Scheme.IdealSheafData.ext
    funext U
    change (Finset.univ.prod I).ideal U = (⨅ i, I i).ideal U
    have hprod (s : Finset (Fin r)) :
        (s.prod I).ideal U = s.prod (fun i => (I i).ideal U) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Scheme.IdealSheafData.ideal_mul,
            Pi.mul_apply, ih, Finset.prod_insert ha]
    rw [hprod]
    rw [Scheme.IdealSheafData.ideal_iInf]
    have hp : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).Pairwise
        (fun i j => IsCoprime ((I i).ideal U) ((I j).ideal U)) := by
      intro i _ j _ hij
      apply (Ideal.isCoprime_iff_add).2
      have h := hpair i j hij
      have hU := congrArg (fun K : X.IdealSheafData => K.ideal U) h
      simpa [Scheme.IdealSheafData.add_eq_sup, Ideal.add_eq_sup] using hU
    simpa using (Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := Finset.univ) (J := fun i => (I i).ideal U) hp)
  · exact HodgeAtoms.union_coproduct X r hr I hdisjoint
