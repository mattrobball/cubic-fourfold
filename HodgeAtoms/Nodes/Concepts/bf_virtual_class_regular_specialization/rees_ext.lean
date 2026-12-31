module

public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesBasic

public section
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- Base functions, the two parameters and the two families of normal
symbols determine a point of the double deformation. -/
theorem regularSpecialization_reesExt {R F : Type} [CommRing R] [CommRing F]
    (I J : Ideal R) (x y : doubleExtRees I J →+* F)
    (hb : x.comp (algebraMap R _) = y.comp (algebraMap R _))
    (hu : x (u I J) = y (u I J)) (hv : x (v I J) = y (v I J))
    (hi : ∀ r ∈ I, ∀ z : doubleExtRees I J, z.val = AddMonoidAlgebra.single (1,0) r → x z = y z)
    (hj : ∀ r ∈ J, ∀ z : doubleExtRees I J, z.val = AddMonoidAlgebra.single (0,1) r → x z = y z) :
    x = y := by
  let P := fun (d : ℤ × ℤ) (r : R) =>
    ∃ z : doubleExtRees I J, z.val = AddMonoidAlgebra.single d r ∧ x z = y z
  have add {d : ℤ × ℤ} {r s : R} (hr : P d r) (hs : P d s) : P d (r+s) := by
    obtain ⟨a, ha, ea⟩ := hr
    obtain ⟨b, h, eb⟩ := hs
    exact ⟨a+b, by rw [Subalgebra.coe_add, ha, h, AddMonoidAlgebra.single_add],
      by rw [map_add, map_add, ea, eb]⟩
  have mul {d e : ℤ × ℤ} {r s : R} (hr : P d r) (hs : P e s) : P (d+e) (r*s) := by
    obtain ⟨a, ha, ea⟩ := hr
    obtain ⟨b, h, eb⟩ := hs
    exact ⟨a*b, by rw [Subalgebra.coe_mul, ha, h, AddMonoidAlgebra.single_mul_single],
      by rw [map_mul, map_mul, ea, eb]⟩
  have base (r : R) : P 0 r := ⟨algebraMap R _ r, rfl, DFunLike.congr_fun hb r⟩
  have pw (K : Ideal R) (d : ℤ × ℤ) (h : ∀ r ∈ K, P d r)
      (n : ℕ) : ∀ r ∈ K^n, P (n • d) r := by
    induction n with
    | zero => intro r _; rw [zero_smul]; exact base r
    | succ n ih =>
      rw [pow_succ, succ_nsmul]
      intro r hr
      exact Submodule.mul_induction_on hr (fun a ha b hbb => mul (ih a ha) (h b hbb))
        (fun _ _ ha hbb => add ha hbb)
  have hI : ∀ r ∈ I, P (1,0) r := by
    intro r hr
    let z := mono I J (1,0) r (by simpa using hr)
    exact ⟨z, mono_val _ _ _ _ _, hi r hr z (mono_val _ _ _ _ _)⟩
  have hJ : ∀ r ∈ J, P (0,1) r := by
    intro r hr
    let z := mono I J (0,1) r (by simpa using hr)
    exact ⟨z, mono_val _ _ _ _ _, hj r hr z (mono_val _ _ _ _ _)⟩
  have neg (d : ℤ × ℤ) (hd : P d 1) (n : ℕ) : P (n • d) 1 := by
    induction n with
    | zero => rw [zero_smul]; exact base 1
    | succ n ih => rw [succ_nsmul]; simpa using mul ih hd
  have all (d : ℤ × ℤ) (r : R) (hr : r ∈ I ^ d.1.toNat * J ^ d.2.toNat) : P d r := by
    have pos : P (d.1.toNat • ((1,0) : ℤ × ℤ) + d.2.toNat • ((0,1) : ℤ × ℤ)) r :=
      Submodule.mul_induction_on hr
        (fun a ha b hbb => mul (pw I _ hI _ a ha) (pw J _ hJ _ b hbb))
        (fun _ _ ha hbb => add ha hbb)
    have hn := mul (neg (-1,0) ⟨u I J, u_val I J, hu⟩ (-d.1).toNat)
      (neg (0,-1) ⟨v I J, v_val I J, hv⟩ (-d.2).toNat)
    have hh := mul pos hn
    rw [one_mul, mul_one] at hh
    refine Eq.mp (congrArg (fun e => P e r) ?_) hh
    ext <;> simp <;> omega
  apply RingHom.ext
  intro z
  have h : z = ∑ d ∈ z.val.coeff.support, mono I J d (z.val.coeff d) (coeff_mem I J z d) := by
    apply Subtype.ext
    simpa [Finsupp.sum] using (AddMonoidAlgebra.sum_coeff_single z.val).symm
  conv_lhs => rw [h, map_sum]
  conv_rhs => rw [h, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  obtain ⟨b, he, eq⟩ := all d _ (coeff_mem I J z d)
  rw [show mono I J d _ (coeff_mem I J z d) = b from
    Subtype.ext ((mono_val _ _ _ _ _).trans he.symm)]
  exact eq

end HodgeAtoms.Stack
