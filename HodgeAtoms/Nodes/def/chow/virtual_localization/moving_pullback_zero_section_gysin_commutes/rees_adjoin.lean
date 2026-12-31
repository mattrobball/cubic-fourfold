module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.ReesAlgebra.Extended
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import TauCeti.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.TensorProduct.Maps

public section

set_option quotPrecheck false

open LaurentPolynomial Ideal.extendedReesAlgebra

namespace HodgeAtoms

universe u v

/-!
# The Rees tower of a rank-one scaling

Pure algebra behind the zero-section tower.  For a commutative ring `R`, an ideal `I`,
a type `ι` of variables and `S := MvPolynomial ι R`, let

`J := I.map C ⊔ Ideal.span (Set.range X)`.

There is an `S`-algebra isomorphism between `MvPolynomial ι (I.extendedReesAlgebra)`, with
the scaling `S`-structure sending `X i ↦ C (tInv I) * X i` and `C r ↦ C (algebraMap R _ r)`,
and `J.extendedReesAlgebra`.  Geometrically: the total space of a rank-one bundle over the
Rees deformation of `Spec R / I`, with the variable coordinate mapping to `t · Xᵢ`.
-/

variable {R : Type u} [CommRing R]

/-! ### The scaling `S`-algebra structure -/

/-- The scaling map `S →+* MvPolynomial ι (I.extendedReesAlgebra)`,
`C r ↦ C (algebraMap R _ r)` and `X i ↦ C (tInv I) * X i`. -/
noncomputable def reesTowerScalingHom (I : Ideal R) (ι : Type v) [Fintype ι] :
    MvPolynomial ι R →+* MvPolynomial ι I.extendedReesAlgebra :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap R I.extendedReesAlgebra))
    (fun i => MvPolynomial.C (tInv I) * MvPolynomial.X i)

/-- The scaling `S`-algebra structure on `MvPolynomial ι (I.extendedReesAlgebra)`.  Scoped so
it does not clash with the usual algebra instances. -/
noncomputable scoped instance reesTowerScalingAlgebra (I : Ideal R) (ι : Type v) [Fintype ι] :
    Algebra (MvPolynomial ι R) (MvPolynomial ι I.extendedReesAlgebra) :=
  (reesTowerScalingHom I ι).toAlgebra

/-! ### The ideal `J` and the coefficientwise comparison maps -/

/-- `J = I.map C ⊔ Ideal.span (Set.range X)`, the ideal of `F ×_M Spec R` in
`R[x₁,…,xₙ]` when `F = Spec R / I`. -/
noncomputable def reesTowerIdeal (I : Ideal R) (ι : Type v) [Fintype ι] :
    Ideal (MvPolynomial ι R) :=
  I.map MvPolynomial.C ⊔ Ideal.span (Set.range fun i => MvPolynomial.X i)

/-- The coefficientwise map `Φ` on Laurent polynomials over `R`:
each coefficient is mapped by `C : R →+* S`. -/
noncomputable def reesTowerLaurentHom (ι : Type v) :
    LaurentPolynomial R →+* LaurentPolynomial (MvPolynomial ι R) :=
  AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.C : R →+* MvPolynomial ι R)

theorem reesTowerLaurentHom_T (ι : Type v) [Fintype ι] (n : ℤ) :
    reesTowerLaurentHom ι (T n) =
      (T n : LaurentPolynomial (MvPolynomial ι R)) := by
  show AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single n (1 : R)) =
    (T n : LaurentPolynomial (MvPolynomial ι R))
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]
  rfl

theorem reesTowerLaurentHom_C (ι : Type v) [Fintype ι] (a : R) :
    reesTowerLaurentHom ι (C a) =
      LaurentPolynomial.C (MvPolynomial.C a) := by
  show AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single (0 : ℤ) a) =
    LaurentPolynomial.C (MvPolynomial.C a)
  rw [AddMonoidAlgebra.mapRingHom_single]
  rfl

theorem reesTowerLaurentHom_C_mul_T (ι : Type v) [Fintype ι] (a : R) (n : ℤ) :
    reesTowerLaurentHom ι (C a * T n) =
      LaurentPolynomial.C (MvPolynomial.C a) *
        (T n : LaurentPolynomial (MvPolynomial ι R)) := by
  rw [map_mul, reesTowerLaurentHom_C, reesTowerLaurentHom_T]

/-- The global map into Laurent polynomials over `S`: coefficientwise `C` composed with the
inclusion of the extended Rees algebra, with `X i ↦ C (X i) * T 1`. -/
noncomputable def reesTowerGlobal (I : Ideal R) (ι : Type v) [Fintype ι] :
    MvPolynomial ι I.extendedReesAlgebra →+* LaurentPolynomial (MvPolynomial ι R) :=
  MvPolynomial.eval₂Hom
    ((reesTowerLaurentHom ι).comp
      (I.extendedReesAlgebra.val.toRingHom :
        I.extendedReesAlgebra →+* LaurentPolynomial R))
    (fun i => LaurentPolynomial.C (MvPolynomial.X i : MvPolynomial ι R) *
      (T 1 : LaurentPolynomial (MvPolynomial ι R)))

theorem reesTowerGlobal_C (I : Ideal R) (ι : Type v) [Fintype ι]
    (r : I.extendedReesAlgebra) :
    reesTowerGlobal I ι (MvPolynomial.C r) =
      reesTowerLaurentHom ι (r : LaurentPolynomial R) := by
  exact MvPolynomial.eval₂Hom_C _ _ r

theorem reesTowerGlobal_X (I : Ideal R) (ι : Type v) [Fintype ι] (i : ι) :
    reesTowerGlobal I ι (MvPolynomial.X i) =
      LaurentPolynomial.C (MvPolynomial.X i : MvPolynomial ι R) *
        (T 1 : LaurentPolynomial (MvPolynomial ι R)) := by
  exact MvPolynomial.eval₂Hom_X' _ _ i

/-- The global map lands in `J.extendedReesAlgebra`, because its generators do:
`Φ` sends `T (-1)` to `T (-1)` and `C b * T 1` (with `b ∈ I`) to `C (C b) * T 1` with
`C b ∈ J`. -/
theorem reesTowerGlobal_mem (I : Ideal R) (ι : Type v) [Fintype ι]
    {p : MvPolynomial ι I.extendedReesAlgebra} :
    reesTowerGlobal I ι p ∈ (reesTowerIdeal I ι).extendedReesAlgebra := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      rw [reesTowerGlobal_C]
      have hr : (r : LaurentPolynomial R) ∈
          Algebra.adjoin R (insert (T (-1)) ((fun a ↦ C a * T 1) '' I)) := by
        rw [I.adjoin_eq_extendedReesAlgebra]
        exact r.property
      refine Algebra.adjoin_induction
        (p := fun x _ => reesTowerLaurentHom ι x ∈ (reesTowerIdeal I ι).extendedReesAlgebra)
        ?_ ?_ ?_ ?_ hr
      · rintro x (rfl | ⟨a, ha, rfl⟩)
        · rw [reesTowerLaurentHom_T]
          exact Ideal.T_mem_extendedReesAlgebra_of_nonpos
            (I := reesTowerIdeal I ι) (by norm_num)
        · rw [reesTowerLaurentHom_C_mul_T]
          refine Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr ?_
          have ha' : MvPolynomial.C a ∈ reesTowerIdeal I ι :=
            Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha)
          simpa using ha'
      · intro r₀
        rw [show algebraMap R (LaurentPolynomial R) r₀ = C r₀ from by
          simp [LaurentPolynomial.algebraMap_apply]]
        rw [reesTowerLaurentHom_C]
        exact Subalgebra.algebraMap_mem _ _
      · intro x y _ _ hx hy
        rw [map_add]
        exact add_mem hx hy
      · intro x y _ _ hx hy
        rw [map_mul]
        exact mul_mem hx hy
  | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
  | mul_X p n hp =>
      rw [map_mul, reesTowerGlobal_X]
      refine mul_mem hp ?_
      refine Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr ?_
      have hX : MvPolynomial.X n ∈ reesTowerIdeal I ι :=
        Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self n))
      simpa using hX

/-! ### S-linearity of the global map -/

theorem reesTowerScalingHom_C (I : Ideal R) (ι : Type v) [Fintype ι] (r : R) :
    reesTowerScalingHom I ι (MvPolynomial.C r) =
      MvPolynomial.C (algebraMap R I.extendedReesAlgebra r) := by
  simp only [reesTowerScalingHom, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]

theorem reesTowerScalingHom_X (I : Ideal R) (ι : Type v) [Fintype ι] (i : ι) :
    reesTowerScalingHom I ι (MvPolynomial.X i) =
      MvPolynomial.C (tInv I) * MvPolynomial.X i := by
  simp only [reesTowerScalingHom, MvPolynomial.eval₂Hom_X']

theorem reesTowerGlobal_scalingHom (I : Ideal R) (ι : Type v) [Fintype ι] :
    (reesTowerGlobal I ι).comp (reesTowerScalingHom I ι) =
      (LaurentPolynomial.C : MvPolynomial ι R →+* LaurentPolynomial (MvPolynomial ι R)) := by
  refine MvPolynomial.ringHom_ext ?_ ?_
  · intro r
    rw [RingHom.comp_apply, reesTowerScalingHom_C, reesTowerGlobal_C,
      Subalgebra.coe_algebraMap, LaurentPolynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact reesTowerLaurentHom_C ι r
  · intro i
    rw [RingHom.comp_apply, reesTowerScalingHom_X, map_mul,
      reesTowerGlobal_C, reesTowerGlobal_X, Ideal.extendedReesAlgebra.coe_tInv,
      reesTowerLaurentHom_T]
    rw [mul_comm (T (-1) : LaurentPolynomial (MvPolynomial ι R)) _, mul_assoc,
      ← T_add, show (1 : ℤ) + -1 = 0 by norm_num, T_zero, mul_one]

theorem reesTowerGlobal_scalingHom_apply (I : Ideal R) (ι : Type v) [Fintype ι]
    (s : MvPolynomial ι R) :
    reesTowerGlobal I ι (reesTowerScalingHom I ι s) =
      LaurentPolynomial.C s :=
  DFunLike.congr_fun (reesTowerGlobal_scalingHom I ι) s

theorem reesTowerGlobal_tInv (I : Ideal R) (ι : Type v) [Fintype ι] :
    reesTowerGlobal I ι (MvPolynomial.C (tInv I)) =
      (T (-1) : LaurentPolynomial (MvPolynomial ι R)) := by
  rw [reesTowerGlobal_C, Ideal.extendedReesAlgebra.coe_tInv, reesTowerLaurentHom_T]
