module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_polynomial_ext
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_second_variables
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_vector

public section
open MvPolynomial AlgebraicGeometry CategoryTheory
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- The stabilized deformation is a polynomial algebra on the new
second-centre symbols over the original double deformation. -/
theorem regularSpecialization_reesPolynomialEquiv {R σ : Type} [CommRing R] [Finite σ]
    (I J : Ideal R) (P Q : Ideal (MvPolynomial σ R)) (hP : I.map C = P)
    (hQ : J.map C ⊔ Ideal.span (Set.range X) = Q) :
    ∃ (a : doubleExtRees I J →+* doubleExtRees P Q)
      (e : MvPolynomial σ (doubleExtRees I J) ≃+* doubleExtRees P Q),
      (∀ x d, (a x).val.coeff d = C (x.val.coeff d)) ∧
      (∀ x, e (C x) = a x) ∧
      ∀ i, (e (X i)).val = AddMonoidAlgebra.single (0,1) (X i) := by
  subst P Q
  let P := I.map (C : R →+* MvPolynomial σ R)
  let Q := J.map C ⊔ Ideal.span (Set.range (X : σ → MvPolynomial σ R))
  obtain ⟨a, _, ca⟩ := regularSpecialization_reesSecondVariables I J P Q rfl rfl
  have hswap_coeff : ∀ {S : Type} [CommRing S] (P Q : Ideal S) (x : doubleExtRees P Q)
      (p : ℤ × ℤ),
      ((swap P Q x : doubleExtRees Q P) : AddMonoidAlgebra S (ℤ × ℤ)).coeff p =
        ((x : doubleExtRees P Q) : AddMonoidAlgebra S (ℤ × ℤ)).coeff (p.2, p.1) := by
    intro S _ P Q x p
    have hdecomp : x = ∑ q ∈ ((x : AddMonoidAlgebra S (ℤ × ℤ))).coeff.support,
        mono P Q q (((x : AddMonoidAlgebra S (ℤ × ℤ))).coeff q) (coeff_mem P Q x q) := by
      apply Subtype.ext
      have hsum := (AddMonoidAlgebra.sum_coeff_single
        ((x : doubleExtRees P Q) : AddMonoidAlgebra S (ℤ × ℤ))).symm
      simpa [Finsupp.sum] using hsum
    have hswapx : swap P Q x =
        ∑ q ∈ ((x : AddMonoidAlgebra S (ℤ × ℤ))).coeff.support,
          mono Q P (q.2, q.1) (((x : AddMonoidAlgebra S (ℤ × ℤ))).coeff q)
            (by simp [Ideal.mul_comm]) := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro q _
      exact swap_mono P Q q _ _
    rw [hswapx]
    have hval : ∀ (s : Finset (ℤ × ℤ)) (g : (ℤ × ℤ) → doubleExtRees Q P),
        ((∑ q ∈ s, g q : doubleExtRees Q P) : AddMonoidAlgebra S (ℤ × ℤ)) =
          ∑ q ∈ s, ((g q : doubleExtRees Q P) : AddMonoidAlgebra S (ℤ × ℤ)) := by
      intro s g
      simp
    rw [hval, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    simp only [mono_val, AddMonoidAlgebra.coeff_single]
    by_cases hp : (p.2, p.1) ∈ ((x : AddMonoidAlgebra S (ℤ × ℤ))).coeff.support
    · rw [Finset.sum_eq_single (p.2, p.1)]
      · simp
      · intro q _ hqne
        apply Finsupp.single_eq_of_ne'
        intro h
        exact hqne (Prod.ext_iff.mpr ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩)
      · intro hmem
        exact absurd hp hmem
    · have hcoeff0 : ((x : AddMonoidAlgebra S (ℤ × ℤ))).coeff (p.2, p.1) = 0 :=
        Finsupp.notMem_support_iff.mp hp
      rw [hcoeff0]
      apply Finset.sum_eq_zero
      intro q hq
      apply Finsupp.single_eq_of_ne'
      intro h
      apply hp
      have hqeq : q = (p.2, p.1) :=
        Prod.ext_iff.mpr ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
      rw [← hqeq]
      exact hq
  have sw : ∀ {S : Type} [CommRing S] (P Q : Ideal S) (x : doubleExtRees P Q)
      (p : ℤ × ℤ), (swap P Q x).val.coeff p = x.val.coeff (p.2, p.1) := by
    intro S _ P Q x p
    exact hswap_coeff P Q x p
  let c : doubleExtRees I J →+* MvPolynomial σ (doubleExtRees I J) := C
  obtain ⟨z, hz, fresh⟩ := regularSpecialization_reesVector (F := MvPolynomial σ (doubleExtRees I J)) J I
    (c.comp (swap I J).symm.toRingEquiv.toRingHom) σ X
  let w := z.comp (swap P Q).toRingEquiv.toRingHom
  have hw (x) : w (a x) = c x := by
    refine (hz (swap I J x) (swap P Q (a x)) ?_).trans (congrArg c ((swap I J).symm_apply_apply x))
    intro d
    rw [sw, sw, ca]
  choose b eb hb using fresh
  let l := fun i => (swap P Q).symm (b i)
  have el (i) : (l i).val = AddMonoidAlgebra.single (0,1) (X i) := by
    ext d : 2
    have h := sw P Q (l i) (d.2, d.1)
    unfold l at h
    rw [AlgEquiv.apply_symm_apply, eb] at h
    refine h.symm.trans ?_
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.ext_iff, and_comm]
  have wl (i) : w (l i) = X i := (congrArg z ((swap P Q).apply_symm_apply (b i))).trans (hb i)
  let g := eval₂Hom a l
  have left : w.comp g = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply, show g (C x) = a x from eval₂Hom_C _ _ _, hw]
      rfl
    · intro i
      rw [RingHom.comp_apply, show g (X i) = l i from eval₂Hom_X' _ _ _, wl]
      rfl
  have right : g.comp w = RingHom.id _ := by
    refine regularSpecialization_reesPolynomialExt I J P Q rfl rfl a ca _ _ ?_ ?_
    · apply RingHom.ext
      intro x
      rw [RingHom.comp_apply, RingHom.comp_apply, hw]
      exact eval₂Hom_C _ _ _
    · intro i
      refine ⟨l i, el i, ?_⟩
      rw [RingHom.comp_apply, wl]
      exact eval₂Hom_X' _ _ _
  let e : MvPolynomial σ (doubleExtRees I J) ≃+* doubleExtRees P Q :=
    { g with invFun := w, left_inv := DFunLike.congr_fun left, right_inv := DFunLike.congr_fun right }
  exact ⟨a, e, ca, fun x => eval₂Hom_C a l x, fun i =>
    (congrArg (fun y : doubleExtRees P Q => y.val) (eval₂Hom_X' a l i)).trans (el i)⟩

end HodgeAtoms.Stack
