module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_variables

public section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- Stabilizing the second centre by finitely many polynomial variables
gives a smooth map of double deformations with constant coefficient map. -/
theorem regularSpecialization_reesSecondVariables {R σ : Type} [CommRing R] [Finite σ]
    (J I : Ideal R) (K L : Ideal (MvPolynomial σ R))
    (hK : J.map C = K) (hL : I.map C ⊔ Ideal.span (Set.range X) = L) :
    ∃ φ : doubleExtRees J I →+* doubleExtRees K L,
      Smooth (Spec.map (CommRingCat.ofHom φ)) ∧
      ∀ (a : doubleExtRees J I) (d : ℤ × ℤ), (φ a).val.coeff d = C (a.val.coeff d) := by
  subst K L
  let K := J.map (C : R →+* MvPolynomial σ R)
  let L := I.map C ⊔ Ideal.span (Set.range (X : σ → MvPolynomial σ R))
  obtain ⟨ψ, hsmψ, hψc⟩ := regularSpecialization_reesVariables I J σ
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
  have hswap_coeff' : ∀ {S : Type} [CommRing S] (P Q : Ideal S) (x : doubleExtRees P Q)
      (p : ℤ × ℤ), (swap P Q x).val.coeff p = x.val.coeff (p.2, p.1) := by
    intro S _ P Q x p
    exact hswap_coeff P Q x p
  have hswap_symm_coeff : ∀ {S : Type} [CommRing S] (P Q : Ideal S)
      (y : doubleExtRees Q P) (p : ℤ × ℤ),
      ((swap P Q).symm y).val.coeff p = y.val.coeff (p.2, p.1) := by
    intro S _ P Q y p
    have h := hswap_coeff' P Q ((swap P Q).symm y) (p.2, p.1)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  let φ : doubleExtRees J I →+* doubleExtRees K L :=
    (swap K L).symm.toRingEquiv.toRingHom.comp (ψ.comp (swap J I).toRingEquiv.toRingHom)
  have hφ : ∀ x : doubleExtRees J I, φ x = (swap K L).symm (ψ (swap J I x)) :=
    fun x => rfl
  refine ⟨φ, ?_, ?_⟩
  · have : Smooth (Spec.map (CommRingCat.ofHom ψ)) := hsmψ
    have : IsIso (CommRingCat.ofHom (swap J I).toRingEquiv.toRingHom) :=
      (swap J I).toRingEquiv.toCommRingCatIso.isIso_hom
    have : IsIso (CommRingCat.ofHom (swap K L).symm.toRingEquiv.toRingHom) :=
      (swap K L).symm.toRingEquiv.toCommRingCatIso.isIso_hom
    show Smooth (Spec.map (CommRingCat.ofHom
      ((swap K L).symm.toRingEquiv.toRingHom.comp
        (ψ.comp (swap J I).toRingEquiv.toRingHom))))
    rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp]
    infer_instance
  · intro x p
    rw [hφ x, hswap_symm_coeff, hψc, hswap_coeff']

end HodgeAtoms.Stack
