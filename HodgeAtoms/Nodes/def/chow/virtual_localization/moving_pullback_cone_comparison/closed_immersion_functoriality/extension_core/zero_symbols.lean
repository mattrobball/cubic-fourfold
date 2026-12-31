module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_graded
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.rees_adjoin.api
import TauCeti.RingTheory.MvPolynomial.Ideal

public section
namespace HodgeAtoms.Stack
open Ideal.AssociatedGraded

/-- In arbitrary polynomial coordinates on an ambient ring the cone point can
be lifted over the same base, prescribing all vertical coordinates. -/
theorem coneSpecialization_zeroSymbols {R S A σ : Type} [CommRing R] [CommRing S]
    [CommRing A] [Fintype σ] (I : Ideal R) (J : Ideal S)
    (k : S ≃+* MvPolynomial σ R) (r : S →+* R) (j : R →+* S)
    (hr : ∀ s, MvPolynomial.eval (fun _ => 0) (k s) = r s)
    (hj : ∀ x, k (j x) = MvPolynomial.C x)
    (hJ : ∀ s, s ∈ J → r s ∈ I)
    (p : I.AssociatedGraded →+* A) (v : σ → A) :
    ∃ q : J.AssociatedGraded →+* A,
      (∀ s, q (algebraMap S _ s) = p (algebraMap R _ (r s))) ∧
      (∀ (x : ↥(I ^ 1)) (y : ↥(J ^ 1)), y.val = j x.val → q (mk J 1 y) = p (mk I 1 x)) ∧
      ∀ (i : σ) (y : ↥(J ^ 1)), k y.val = MvPolynomial.X i → q (mk J 1 y) = v i := by
  let K := reesTowerIdeal I σ
  let ε := MvPolynomial.eval (fun _ : σ => (0 : R))
  have mem (x : MvPolynomial σ R) : x ∈ K ↔ ε x ∈ I := by
    change x ∈ reesTowerIdeal I σ ↔ _
    rw [reesTowerIdeal_eq, sup_comm, ← MvPolynomial.mem_ker_eval_sup_map_C_iff, MvPolynomial.ker_eval]
    simp
  have hC : I ≤ K.comap MvPolynomial.C := by
    intro x hx
    exact (mem _).mpr (by simpa [ε] using hx)
  have hk : J ≤ K.comap k.toRingHom := fun x hx => (mem (k x)).mpr ((hr x).symm ▸ hJ x hx)
  obtain ⟨l,hl,hv⟩ := coneSpecialization_zeroGraded I p v
  refine ⟨l.comp (Ideal.AssociatedGraded.map k.toRingHom hk), fun s => ?_, fun x y hy => ?_, fun i y hy => ?_⟩
  · have he : k s - MvPolynomial.C (r s) ∈ K := (mem _).mpr (by
      rw [map_sub, show ε (k s) = r s from hr s, MvPolynomial.eval_C, sub_self]
      exact I.zero_mem)
    have eq := (algebraMap_eq_zero_iff (I := K) _).mpr he
    rw [map_sub, sub_eq_zero] at eq
    rw [RingHom.comp_apply, map_algebraMap, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, eq]
    have hh := DFunLike.congr_fun (hl hC) (algebraMap R _ (r s))
    rwa [RingHom.comp_apply, map_algebraMap] at hh
  · have hh := DFunLike.congr_fun (hl hC) (mk I 1 x)
    rw [RingHom.comp_apply, map_mk] at hh ⊢
    exact (congrArg (fun t => l (mk K 1 t)) (Subtype.ext ((congrArg k hy).trans (hj x.val)))).trans hh
  · rw [RingHom.comp_apply, map_mk]
    have hi : MvPolynomial.X i ∈ K ^ 1 := by rw [pow_one]; exact (mem _).mpr (by simp [ε])
    exact (congrArg (fun t => l (mk K 1 t)) (Subtype.ext hy)).trans (hv i hi)

end HodgeAtoms.Stack
