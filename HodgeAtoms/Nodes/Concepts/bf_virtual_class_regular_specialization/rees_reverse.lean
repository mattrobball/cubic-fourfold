module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_coordinates
public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesBasic

public section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- Stabilization followed by an étale coordinate change, with the two
deformation parameters exchanged, is smooth on spectra and acts on each
coefficient by restriction. -/
theorem regularSpecialization_reesReverse {T Y A W : Scheme.{0}} [IsAffine Y] [IsAffine A]
    (i : T ⟶ Y) [IsClosedImmersion i] {σ : Type} [Finite σ]
    (f : A ⟶ 𝔸(σ; Y)) [Etale f] (k : W ⟶ A) (r : W ⟶ T)
    (sq : IsPullback k r f (AffineSpace.homOfVector i (fun _ : σ => 0)))
    (J : Ideal Γ(Y, ⊤)) :
    let a := (f ≫ 𝔸(σ; Y) ↘ Y).appTop.hom
    let I := RingHom.ker i.appTop.hom
    let L := RingHom.ker k.appTop.hom
    let K := J.map a
    ∃ φ : doubleExtRees J I →+* doubleExtRees K L,
      Smooth (Spec.map (CommRingCat.ofHom φ)) ∧ φ (u J I) = u K L ∧ φ (v J I) = v K L ∧
      ∀ (x : doubleExtRees J I) (p : ℤ × ℤ), (φ x).val.coeff p = a (x.val.coeff p) := by
  intro a I L K
  obtain ⟨ψ, hsmψ, hψu, hψv, hψc⟩ := regularSpecialization_reesCoordinates i f k r sq J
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
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · haveI : Smooth (Spec.map (CommRingCat.ofHom ψ)) := hsmψ
    haveI : IsIso (CommRingCat.ofHom (swap J I).toRingEquiv.toRingHom) :=
      (swap J I).toRingEquiv.toCommRingCatIso.isIso_hom
    haveI : IsIso (CommRingCat.ofHom (swap K L).symm.toRingEquiv.toRingHom) :=
      (swap K L).symm.toRingEquiv.toCommRingCatIso.isIso_hom
    show Smooth (Spec.map (CommRingCat.ofHom
      ((swap K L).symm.toRingEquiv.toRingHom.comp
        (ψ.comp (swap J I).toRingEquiv.toRingHom))))
    rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp]
    infer_instance
  · rw [hφ, swap_u, hψv, ← swap_u]
    exact AlgEquiv.symm_apply_apply (swap K L) (u K L)
  · rw [hφ, swap_v, hψu, ← swap_v]
    exact AlgEquiv.symm_apply_apply (swap K L) (v K L)
  · intro x p
    rw [hφ x, hswap_symm_coeff, hψc, hswap_coeff']

end HodgeAtoms.Stack
