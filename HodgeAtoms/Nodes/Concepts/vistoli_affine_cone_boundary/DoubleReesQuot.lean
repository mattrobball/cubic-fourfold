module

public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesMap
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import HodgeAtoms.Nodes.Concepts.normal_cone_base_change_algebra
import HodgeAtoms.Nodes.Concepts.normal_cone_base_change_homogeneous

public section

open scoped TensorProduct

namespace HodgeAtoms
namespace doubleExtRees

universe v

variable {R : Type v} [CommRing R]

private lemma int_toNat_sub_neg (n : ℤ) :
    (n.toNat : ℤ) - ((-n).toNat : ℤ) = n := by
  rcases le_or_gt 0 n with hn | hn
  · have hn' : -n ≤ 0 := by omega
    rw [Int.toNat_of_nonneg hn, Int.toNat_of_nonpos hn']
    ring
  · have hn' : 0 ≤ -n := by omega
    rw [Int.toNat_of_nonpos (by omega : n ≤ 0), Int.toNat_of_nonneg hn']
    ring

private def coordLeft : ℤ →+ ℤ × ℤ where
  toFun n := (n, 0)
  map_zero' := rfl
  map_add' a b := by
    ext <;> simp

private def coordRight : ℤ →+ ℤ × ℤ where
  toFun n := (0, n)
  map_zero' := rfl
  map_add' a b := by
    ext <;> simp

private lemma coordLeft_neg_one : coordLeft (-1) = ((-1 : ℤ), (0 : ℤ)) := rfl
private lemma coordRight_neg_one : coordRight (-1) = ((0 : ℤ), (-1 : ℤ)) := rfl
private lemma coordLeft_apply (n : ℤ) : (coordLeft n : ℤ × ℤ) = ((n : ℤ), (0 : ℤ)) := rfl
private lemma coordRight_apply (n : ℤ) : (coordRight n : ℤ × ℤ) = ((0 : ℤ), (n : ℤ)) := rfl

/-- The map `R[It;t⁻¹] → B(I,J)` sending `t` to `s`. -/
private noncomputable def toBLeft (I J : Ideal R) :
    I.extendedReesAlgebra →ₐ[R] doubleExtRees I J :=
  AlgHom.codRestrict
    ((AddMonoidAlgebra.mapDomainAlgHom R R coordLeft).comp I.extendedReesAlgebra.val)
    (doubleExtRees I J) (by
      intro f
      classical
      have hval : (f : LaurentPolynomial R) =
          ∑ n ∈ (f : LaurentPolynomial R).coeff.support,
            AddMonoidAlgebra.single n ((f : LaurentPolynomial R).coeff n) := by
        have h := (AddMonoidAlgebra.sum_coeff_single (f : LaurentPolynomial R)).symm
        simpa [Finsupp.sum] using h
      change ((AddMonoidAlgebra.mapDomainAlgHom R R coordLeft)
          (f : LaurentPolynomial R)) ∈ doubleExtRees I J
      rw [hval]
      have hmapsum : (AddMonoidAlgebra.mapDomainAlgHom R R coordLeft)
          (∑ n ∈ (f : LaurentPolynomial R).coeff.support,
            AddMonoidAlgebra.single n ((f : LaurentPolynomial R).coeff n)) =
          ∑ n ∈ (f : LaurentPolynomial R).coeff.support,
            AddMonoidAlgebra.single (coordLeft n) ((f : LaurentPolynomial R).coeff n) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
      rw [hmapsum]
      refine (doubleExtRees I J).sum_mem fun n hn => ?_
      have hc : ((f : LaurentPolynomial R).coeff n) ∈
          I ^ ((n : ℤ).toNat) * J ^ ((0 : ℤ).toNat) := by
        have hmem := (Ideal.mem_extendedReesAlgebra_iff (I := I)).mp f.property n
        simpa using hmem
      rw [coordLeft_apply, mem_iff]
      intro p
      by_cases hp : p = ((n : ℤ), (0 : ℤ))
      · subst hp
        simpa using hc
      · simp [AddMonoidAlgebra.coeff_single, Ne.symm hp])

/-- The map `R[Jt;t⁻¹] → B(I,J)` sending `t` to `t`. -/
private noncomputable def toBRight (I J : Ideal R) :
    J.extendedReesAlgebra →ₐ[R] doubleExtRees I J :=
  AlgHom.codRestrict
    ((AddMonoidAlgebra.mapDomainAlgHom R R coordRight).comp J.extendedReesAlgebra.val)
    (doubleExtRees I J) (by
      intro f
      classical
      have hval : (f : LaurentPolynomial R) =
          ∑ n ∈ (f : LaurentPolynomial R).coeff.support,
            AddMonoidAlgebra.single n ((f : LaurentPolynomial R).coeff n) := by
        have h := (AddMonoidAlgebra.sum_coeff_single (f : LaurentPolynomial R)).symm
        simpa [Finsupp.sum] using h
      change ((AddMonoidAlgebra.mapDomainAlgHom R R coordRight)
          (f : LaurentPolynomial R)) ∈ doubleExtRees I J
      rw [hval]
      have hmapsum : (AddMonoidAlgebra.mapDomainAlgHom R R coordRight)
          (∑ n ∈ (f : LaurentPolynomial R).coeff.support,
            AddMonoidAlgebra.single n ((f : LaurentPolynomial R).coeff n)) =
          ∑ n ∈ (f : LaurentPolynomial R).coeff.support,
            AddMonoidAlgebra.single (coordRight n) ((f : LaurentPolynomial R).coeff n) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
      rw [hmapsum]
      refine (doubleExtRees I J).sum_mem fun n hn => ?_
      have hc : ((f : LaurentPolynomial R).coeff n) ∈
          I ^ ((0 : ℤ).toNat) * J ^ ((n : ℤ).toNat) := by
        have hmem := (Ideal.mem_extendedReesAlgebra_iff (I := J)).mp f.property n
        simpa using hmem
      rw [coordRight_apply, mem_iff]
      intro p
      by_cases hp : p = ((0 : ℤ), (n : ℤ))
      · subst hp
        simpa using hc
      · simp [AddMonoidAlgebra.coeff_single, Ne.symm hp])

private lemma toBLeft_coe (I J : Ideal R) (f : I.extendedReesAlgebra) :
    ((toBLeft I J f : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)) =
      (AddMonoidAlgebra.mapDomainAlgHom R R coordLeft) (f : LaurentPolynomial R) := rfl

private lemma toBLeft_tInv (I J : Ideal R) :
    toBLeft I J (Ideal.extendedReesAlgebra.tInv I) = u I J := by
  apply Subtype.ext
  rw [toBLeft_coe, u_val, Ideal.extendedReesAlgebra.coe_tInv,
    show LaurentPolynomial.T (-1) = AddMonoidAlgebra.single (-1 : ℤ) (1 : R) from rfl,
    AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

private lemma toBRight_coe (I J : Ideal R) (f : J.extendedReesAlgebra) :
    ((toBRight I J f : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)) =
      (AddMonoidAlgebra.mapDomainAlgHom R R coordRight) (f : LaurentPolynomial R) := rfl

private lemma toBRight_tInv (I J : Ideal R) :
    toBRight I J (Ideal.extendedReesAlgebra.tInv J) = v I J := by
  apply Subtype.ext
  rw [toBRight_coe, v_val, Ideal.extendedReesAlgebra.coe_tInv,
    show LaurentPolynomial.T (-1) = AddMonoidAlgebra.single (-1 : ℤ) (1 : R) from rfl,
    AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

private noncomputable def extToQuotI (I J : Ideal R) :
    I.extendedReesAlgebra →ₐ[R] doubleExtRees I J ⧸
      Ideal.span {u I J, v I J} :=
  (Ideal.Quotient.mkₐ R (Ideal.span {u I J, v I J})).comp (toBLeft I J)

private noncomputable def extToQuotJ (I J : Ideal R) :
    J.extendedReesAlgebra →ₐ[R] doubleExtRees I J ⧸
      Ideal.span {u I J, v I J} :=
  (Ideal.Quotient.mkₐ R (Ideal.span {u I J, v I J})).comp (toBRight I J)

private lemma extToQuotI_tInv (I J : Ideal R) :
    extToQuotI I J (Ideal.extendedReesAlgebra.tInv I) = 0 := by
  change Ideal.Quotient.mk (Ideal.span {u I J, v I J})
    (toBLeft I J (Ideal.extendedReesAlgebra.tInv I)) = 0
  rw [toBLeft_tInv, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

private lemma extToQuotJ_tInv (I J : Ideal R) :
    extToQuotJ I J (Ideal.extendedReesAlgebra.tInv J) = 0 := by
  change Ideal.Quotient.mk (Ideal.span {u I J, v I J})
    (toBRight I J (Ideal.extendedReesAlgebra.tInv J)) = 0
  rw [toBRight_tInv, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

private noncomputable def liftI (I J : Ideal R) :
    (I.extendedReesAlgebra ⧸ Ideal.span {Ideal.extendedReesAlgebra.tInv I}) →ₐ[R]
      doubleExtRees I J ⧸ Ideal.span {u I J, v I J} :=
  Ideal.Quotient.liftₐ _ (extToQuotI I J) (by
    intro a ha
    rw [Ideal.mem_span_singleton'] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [map_mul, extToQuotI_tInv, mul_zero])

private noncomputable def liftJ (I J : Ideal R) :
    (J.extendedReesAlgebra ⧸ Ideal.span {Ideal.extendedReesAlgebra.tInv J}) →ₐ[R]
      doubleExtRees I J ⧸ Ideal.span {u I J, v I J} :=
  Ideal.Quotient.liftₐ _ (extToQuotJ I J) (by
    intro a ha
    rw [Ideal.mem_span_singleton'] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [map_mul, extToQuotJ_tInv, mul_zero])

private noncomputable def alphaI (I J : Ideal R) :
    I.AssociatedGraded →ₐ[R] doubleExtRees I J ⧸ Ideal.span {u I J, v I J} :=
  (liftI I J).comp (Ideal.extendedReesAlgebra.quotientEquivAssociatedGraded I).symm.toAlgHom

private noncomputable def alphaJ (I J : Ideal R) :
    J.AssociatedGraded →ₐ[R] doubleExtRees I J ⧸ Ideal.span {u I J, v I J} :=
  (liftJ I J).comp (Ideal.extendedReesAlgebra.quotientEquivAssociatedGraded J).symm.toAlgHom

/-- The map `G_I ⊗_R G_J → B(I,J) / (u,v)` from the two degenerations. -/
noncomputable def tensorToQuot (I J : Ideal R) :
    I.AssociatedGraded ⊗[R] J.AssociatedGraded →ₐ[R]
      doubleExtRees I J ⧸ Ideal.span {u I J, v I J} :=
  Algebra.TensorProduct.lift (S := R) (alphaI I J) (alphaJ I J)
    (fun x y => (mul_comm ((alphaI I J) x) ((alphaJ I J) y) :
      Commute ((alphaI I J) x) ((alphaJ I J) y)))

private lemma tensorToQuot_tmul (I J : Ideal R) (x : I.AssociatedGraded) (y : J.AssociatedGraded) :
    tensorToQuot I J (x ⊗ₜ[R] y) = alphaI I J x * alphaJ I J y :=
  Algebra.TensorProduct.lift_tmul _ _ _ x y

private lemma toBLeft_C_mul_T_one (I J : Ideal R) {a : R} (ha : a ∈ I) :
    toBLeft I J
        ⟨LaurentPolynomial.C a * LaurentPolynomial.T 1,
          Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simpa using ha)⟩ =
      mono I J ((1 : ℤ), (0 : ℤ)) a (by
        have h : a ∈ I ^ ((1 : ℤ).toNat) * J ^ ((0 : ℤ).toNat) := by
          simpa using ha
        exact h) := by
  apply Subtype.ext
  have hmv : ((⟨LaurentPolynomial.C a * LaurentPolynomial.T 1,
        Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simpa using ha)⟩ :
      I.extendedReesAlgebra) : LaurentPolynomial R) =
      LaurentPolynomial.C a * LaurentPolynomial.T 1 := rfl
  rw [toBLeft_coe, hmv, mono_val, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
    coordLeft_apply]

private lemma toBRight_C_mul_T_one (I J : Ideal R) {b : R} (hb : b ∈ J) :
    toBRight I J
        ⟨LaurentPolynomial.C b * LaurentPolynomial.T 1,
          Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simpa using hb)⟩ =
      mono I J ((0 : ℤ), (1 : ℤ)) b (by
        have h : b ∈ I ^ ((0 : ℤ).toNat) * J ^ ((1 : ℤ).toNat) := by
          simpa using hb
        exact h) := by
  apply Subtype.ext
  have hmv : ((⟨LaurentPolynomial.C b * LaurentPolynomial.T 1,
        Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simpa using hb)⟩ :
      J.extendedReesAlgebra) : LaurentPolynomial R) =
      LaurentPolynomial.C b * LaurentPolynomial.T 1 := rfl
  rw [toBRight_coe, hmv, mono_val, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
    coordRight_apply]

private lemma tensorToQuot_mkI (I J : Ideal R) (a : R) (ha : a ∈ I) :
    tensorToQuot I J (Ideal.AssociatedGraded.mk I 1 ⟨a, by simpa using ha⟩ ⊗ₜ[R] (1 : J.AssociatedGraded)) =
      Ideal.Quotient.mk (Ideal.span {u I J, v I J})
        (mono I J ((1 : ℤ), (0 : ℤ)) a (by simpa using ha)) := by
  rw [tensorToQuot_tmul, map_one, mul_one]
  change liftI I J ((Ideal.extendedReesAlgebra.quotientEquivAssociatedGraded I).symm
    (Ideal.AssociatedGraded.mk I 1 ⟨a, by simpa using ha⟩)) = _
  rw [Ideal.extendedReesAlgebra.quotientEquivAssociatedGraded_symm_mk]
  change extToQuotI I J _ = _
  change Ideal.Quotient.mk (Ideal.span {u I J, v I J})
    (toBLeft I J _) = _
  exact congrArg _ (toBLeft_C_mul_T_one I J ha)

private lemma tensorToQuot_mkJ (I J : Ideal R) (b : R) (hb : b ∈ J) :
    tensorToQuot I J ((1 : I.AssociatedGraded) ⊗ₜ[R] Ideal.AssociatedGraded.mk J 1 ⟨b, by simpa using hb⟩) =
      Ideal.Quotient.mk (Ideal.span {u I J, v I J})
        (mono I J ((0 : ℤ), (1 : ℤ)) b (by simpa using hb)) := by
  rw [tensorToQuot_tmul, map_one, one_mul]
  change liftJ I J ((Ideal.extendedReesAlgebra.quotientEquivAssociatedGraded J).symm
    (Ideal.AssociatedGraded.mk J 1 ⟨b, by simpa using hb⟩)) = _
  rw [Ideal.extendedReesAlgebra.quotientEquivAssociatedGraded_symm_mk]
  change extToQuotJ I J _ = _
  change Ideal.Quotient.mk (Ideal.span {u I J, v I J})
    (toBRight I J _) = _
  exact congrArg _ (toBRight_C_mul_T_one I J hb)

/-- The formal generators of the double extended Rees algebra. -/
private noncomputable def genSet (I J : Ideal R) : Set (doubleExtRees I J) :=
  ({u I J, v I J} ∪
    {x : doubleExtRees I J | ∃ a ∈ I,
      (x : AddMonoidAlgebra R (ℤ × ℤ)) =
        AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) a}) ∪
    {x : doubleExtRees I J | ∃ b ∈ J,
      (x : AddMonoidAlgebra R (ℤ × ℤ)) =
        AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) b}

private lemma adjoin_genSet_eq_top (I J : Ideal R) :
    Algebra.adjoin R (genSet I J) = ⊤ := by
  classical
  let S : Set (doubleExtRees I J) := genSet I J
  let A : Subalgebra R (doubleExtRees I J) := Algebra.adjoin R S
  let Ab : Subalgebra R (AddMonoidAlgebra R (ℤ × ℤ)) :=
    A.map (doubleExtRees I J).val
  have hgenI : ∀ a ∈ I,
      AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) a ∈ Ab := by
    intro a ha
    have hc : a ∈ I ^ ((1 : ℤ).toNat) * J ^ ((0 : ℤ).toNat) := by
      simpa using ha
    let x : doubleExtRees I J := mono I J ((1 : ℤ), (0 : ℤ)) a hc
    have hxS : x ∈ S := by
      have hmemI : x ∈ {x : doubleExtRees I J | ∃ a ∈ I,
          (x : AddMonoidAlgebra R (ℤ × ℤ)) =
            AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) a} :=
        ⟨a, ha, by simp [x, mono_val]⟩
      exact Set.mem_union_left _ (Set.mem_union_right _ hmemI)
    have hxAb : (x : AddMonoidAlgebra R (ℤ × ℤ)) ∈ Ab :=
      (Subalgebra.mem_map (f := (doubleExtRees I J).val)).mpr
        ⟨x, Algebra.subset_adjoin hxS, rfl⟩
    simpa [x] using hxAb
  have hgenJ : ∀ b ∈ J,
      AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) b ∈ Ab := by
    intro b hb
    have hc : b ∈ I ^ ((0 : ℤ).toNat) * J ^ ((1 : ℤ).toNat) := by
      simpa using hb
    let x : doubleExtRees I J := mono I J ((0 : ℤ), (1 : ℤ)) b hc
    have hxS : x ∈ S := by
      have hmemJ : x ∈ {x : doubleExtRees I J | ∃ b ∈ J,
          (x : AddMonoidAlgebra R (ℤ × ℤ)) =
            AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) b} :=
        ⟨b, hb, by simp [x, mono_val]⟩
      exact Set.mem_union_right _ hmemJ
    have hxAb : (x : AddMonoidAlgebra R (ℤ × ℤ)) ∈ Ab :=
      (Subalgebra.mem_map (f := (doubleExtRees I J).val)).mpr
        ⟨x, Algebra.subset_adjoin hxS, rfl⟩
    simpa [x] using hxAb
  have hIpow : ∀ (m : ℕ) (r : R), r ∈ I ^ m →
      AddMonoidAlgebra.single ((m : ℤ), (0 : ℤ)) r ∈ Ab := by
    intro m
    induction m with
    | zero =>
      intro r hr
      have hsingle : AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) r ∈ Ab := by
        change AddMonoidAlgebra.single (0 : ℤ × ℤ) r ∈ Ab
        exact (Subalgebra.mem_map (f := (doubleExtRees I J).val)).mpr
          ⟨algebraMap R (doubleExtRees I J) r, A.algebraMap_mem r, by simp⟩
      exact hsingle
    | succ m ih =>
      intro r hr
      have hr' : r ∈ I ^ m * I := by
        simpa [pow_succ] using hr
      refine Submodule.mul_induction_on (M := I ^ m) (N := I) hr' ?_ ?_
      · intro x hxI y hyI
        have hxy : AddMonoidAlgebra.single (((m + 1 : ℕ) : ℤ), (0 : ℤ)) (x * y) =
            AddMonoidAlgebra.single ((m : ℤ), (0 : ℤ)) x *
              AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) y := by
          rw [AddMonoidAlgebra.single_mul_single]
          simp [Nat.cast_add]
        rw [hxy]
        exact Ab.mul_mem (ih x hxI) (hgenI y hyI)
      · intro x y hx hy
        rw [AddMonoidAlgebra.single_add]
        exact Ab.add_mem hx hy
  have hJpow : ∀ (n : ℕ) (r : R), r ∈ J ^ n →
      AddMonoidAlgebra.single ((0 : ℤ), (n : ℤ)) r ∈ Ab := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have hsingle : AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) r ∈ Ab := by
        change AddMonoidAlgebra.single (0 : ℤ × ℤ) r ∈ Ab
        exact (Subalgebra.mem_map (f := (doubleExtRees I J).val)).mpr
          ⟨algebraMap R (doubleExtRees I J) r, A.algebraMap_mem r, by simp⟩
      exact hsingle
    | succ n ih =>
      intro r hr
      have hr' : r ∈ J ^ n * J := by
        simpa [pow_succ] using hr
      refine Submodule.mul_induction_on (M := J ^ n) (N := J) hr' ?_ ?_
      · intro x hxJ y hyJ
        have hxy : AddMonoidAlgebra.single ((0 : ℤ), ((n + 1 : ℕ) : ℤ)) (x * y) =
            AddMonoidAlgebra.single ((0 : ℤ), (n : ℤ)) x *
              AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) y := by
          rw [AddMonoidAlgebra.single_mul_single]
          simp [Nat.cast_add]
        rw [hxy]
        exact Ab.mul_mem (ih x hxJ) (hgenJ y hyJ)
      · intro x y hx hy
        rw [AddMonoidAlgebra.single_add]
        exact Ab.add_mem hx hy
  have hmix : ∀ (a b : ℕ) (x : R), x ∈ I ^ a * J ^ b →
      AddMonoidAlgebra.single ((a : ℤ), (b : ℤ)) x ∈ Ab := by
    intro a b x hx
    refine Submodule.mul_induction_on (M := I ^ a) (N := J ^ b) hx ?_ ?_
    · intro u hu v hv
      have hxy : AddMonoidAlgebra.single ((a : ℤ), (b : ℤ)) (u * v) =
          AddMonoidAlgebra.single ((a : ℤ), (0 : ℤ)) u *
            AddMonoidAlgebra.single ((0 : ℤ), (b : ℤ)) v := by
        rw [AddMonoidAlgebra.single_mul_single]
        simp
      rw [hxy]
      exact Ab.mul_mem (hIpow a u hu) (hJpow b v hv)
    · intro x y hx hy
      rw [AddMonoidAlgebra.single_add]
      exact Ab.add_mem hx hy
  have huA : u I J ∈ A := Algebra.subset_adjoin (by
    simp [S, genSet])
  have hvA : v I J ∈ A := Algebra.subset_adjoin (by
    simp [S, genSet])
  have hmono_mem : ∀ (p : ℤ × ℤ) (c : R) (hc : c ∈ I ^ p.1.toNat * J ^ p.2.toNat),
      mono I J p c hc ∈ A := by
    intro p c hc
    let pos1 := p.1.toNat
    let pos2 := p.2.toNat
    let neg1 := (-p.1).toNat
    let neg2 := (-p.2).toNat
    have hmix_mem : AddMonoidAlgebra.single ((pos1 : ℤ), (pos2 : ℤ)) c ∈ Ab :=
      hmix pos1 pos2 c hc
    have hu_pow_Ab : (((u I J) ^ neg1 : doubleExtRees I J) :
        AddMonoidAlgebra R (ℤ × ℤ)) ∈ Ab :=
      (Subalgebra.mem_map (f := (doubleExtRees I J).val)).mpr
        ⟨(u I J) ^ neg1, A.pow_mem huA neg1, rfl⟩
    have hv_pow_Ab : (((v I J) ^ neg2 : doubleExtRees I J) :
        AddMonoidAlgebra R (ℤ × ℤ)) ∈ Ab :=
      (Subalgebra.mem_map (f := (doubleExtRees I J).val)).mpr
        ⟨(v I J) ^ neg2, A.pow_mem hvA neg2, rfl⟩
    have hprod_Ab : (((u I J) ^ neg1 : doubleExtRees I J) :
          AddMonoidAlgebra R (ℤ × ℤ)) *
        (((v I J) ^ neg2 : doubleExtRees I J) :
          AddMonoidAlgebra R (ℤ × ℤ)) *
        AddMonoidAlgebra.single ((pos1 : ℤ), (pos2 : ℤ)) c ∈ Ab :=
      Ab.mul_mem (Ab.mul_mem hu_pow_Ab hv_pow_Ab) hmix_mem
    have hval : (((u I J) ^ neg1 : doubleExtRees I J) :
          AddMonoidAlgebra R (ℤ × ℤ)) *
        (((v I J) ^ neg2 : doubleExtRees I J) :
          AddMonoidAlgebra R (ℤ × ℤ)) *
        AddMonoidAlgebra.single ((pos1 : ℤ), (pos2 : ℤ)) c =
          AddMonoidAlgebra.single p c := by
      rw [u_pow_val, v_pow_val, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single]
      congr 1
      · ext
        · dsimp only [pos1, pos2, neg1, neg2]
          have h1 := int_toNat_sub_neg p.1
          simp only [Prod.fst_add]
          omega
        · dsimp only [pos1, pos2, neg1, neg2]
          have h2 := int_toNat_sub_neg p.2
          simp only [Prod.snd_add]
          omega
      · simp
    have hsingle_Ab : AddMonoidAlgebra.single p c ∈ Ab := by
      rw [← hval]
      exact hprod_Ab
    obtain ⟨b, hbA, hbval⟩ := Subalgebra.mem_map.mp hsingle_Ab
    have hb_eq : mono I J p c hc = b := by
      apply Subtype.ext
      rw [mono_val]
      simpa using hbval.symm
    rw [hb_eq]
    exact hbA
  have hdecomp : ∀ f : doubleExtRees I J,
      f = ∑ p ∈ ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff.support,
        mono I J p (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p) (coeff_mem I J f p) := by
    intro f
    apply Subtype.ext
    have hsum : (f : AddMonoidAlgebra R (ℤ × ℤ)) =
        ∑ p ∈ ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff.support,
          AddMonoidAlgebra.single p (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p) := by
      have h := (AddMonoidAlgebra.sum_coeff_single
        (f : AddMonoidAlgebra R (ℤ × ℤ))).symm
      simpa [Finsupp.sum] using h
    have hcoe : ((∑ p ∈ ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff.support,
        mono I J p (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p) (coeff_mem I J f p)) :
          doubleExtRees I J) =
        ∑ p ∈ ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff.support,
          AddMonoidAlgebra.single p (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p) := by
      change (doubleExtRees I J).val
        (∑ p ∈ ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff.support,
          mono I J p (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p) (coeff_mem I J f p)) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun p hp => mono_val I J p _ _
    exact hsum.trans hcoe.symm
  rw [eq_top_iff]
  intro f _
  rw [hdecomp f]
  exact A.sum_mem fun p hp => hmono_mem p (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p)
    (coeff_mem I J f p)

lemma tensorToQuot_surjective (I J : Ideal R) :
    Function.Surjective (tensorToQuot I J) := by
  classical
  let π : doubleExtRees I J →ₐ[R] doubleExtRees I J ⧸ Ideal.span {u I J, v I J} :=
    Ideal.Quotient.mkₐ R (Ideal.span {u I J, v I J})
  have hSsub : ∀ x ∈ genSet I J, π x ∈ (tensorToQuot I J).range := by
    intro x hx
    rcases hx with hx | hx
    · rcases hx with hx | hx
      · rcases hx with hx | hx
        · subst hx
          refine (AlgHom.mem_range _).mpr ⟨0, ?_⟩
          rw [map_zero]
          change (0 : doubleExtRees I J ⧸ Ideal.span {u I J, v I J}) =
            Ideal.Quotient.mk _ (u I J)
          exact (Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (by simp))).symm
        · subst hx
          refine (AlgHom.mem_range _).mpr ⟨0, ?_⟩
          rw [map_zero]
          change (0 : doubleExtRees I J ⧸ Ideal.span {u I J, v I J}) =
            Ideal.Quotient.mk _ (v I J)
          exact (Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (by simp))).symm
      · obtain ⟨a, ha, hxval⟩ := hx
        have hc : a ∈ I ^ ((1 : ℤ).toNat) * J ^ ((0 : ℤ).toNat) := by
          simpa using ha
        have hxmono : x = mono I J ((1 : ℤ), (0 : ℤ)) a hc := by
          apply Subtype.ext
          rw [hxval, mono_val]
        refine (AlgHom.mem_range _).mpr
          ⟨Ideal.AssociatedGraded.mk I 1 ⟨a, by simpa using ha⟩ ⊗ₜ[R] (1 : J.AssociatedGraded), ?_⟩
        rw [tensorToQuot_mkI I J a ha, hxmono]
        rfl
    · obtain ⟨b, hb, hxval⟩ := hx
      have hc : b ∈ I ^ ((0 : ℤ).toNat) * J ^ ((1 : ℤ).toNat) := by
        simpa using hb
      have hxmono : x = mono I J ((0 : ℤ), (1 : ℤ)) b hc := by
        apply Subtype.ext
        rw [hxval, mono_val]
      refine (AlgHom.mem_range _).mpr
        ⟨(1 : I.AssociatedGraded) ⊗ₜ[R] Ideal.AssociatedGraded.mk J 1 ⟨b, by simpa using hb⟩, ?_⟩
      rw [tensorToQuot_mkJ I J b hb, hxmono]
      rfl
  have hadj : Algebra.adjoin R (genSet I J) = ⊤ := adjoin_genSet_eq_top I J
  have hle : Algebra.adjoin R (genSet I J) ≤
      Subalgebra.comap π (tensorToQuot I J).range :=
    Algebra.adjoin_le fun x hx => hSsub x hx
  have htop : (⊤ : Subalgebra R (doubleExtRees I J)) ≤
      Subalgebra.comap π (tensorToQuot I J).range := by
    rw [← hadj]
    exact hle
  intro y
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective y
  have hfπ : π f = y := hf
  have hfmem : f ∈ Subalgebra.comap π (tensorToQuot I J).range :=
    htop (Set.mem_univ f)
  have hmem : π f ∈ (tensorToQuot I J).range := hfmem
  rw [hfπ] at hmem
  exact (AlgHom.mem_range _).mp hmem

private lemma single_zero_mem_extRees (I J : Ideal R) (z : J.AssociatedGraded) :
    AddMonoidAlgebra.single (0 : ℤ) z ∈
      (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra := by
  rw [Ideal.mem_extendedReesAlgebra_iff]
  intro n
  by_cases hn : n = 0
  · subst hn
    rw [AddMonoidAlgebra.coeff_single_apply, if_pos rfl]
    simp
  · rw [AddMonoidAlgebra.coeff_single_apply, if_neg (Ne.symm hn)]
    simp

private lemma single_mem_extRees (I J : Ideal R) (n : ℤ) {z : J.AssociatedGraded}
    (hz : z ∈ (I.map (algebraMap R J.AssociatedGraded)) ^ n.toNat) :
    AddMonoidAlgebra.single n z ∈
      (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra := by
  rw [Ideal.mem_extendedReesAlgebra_iff]
  intro m
  by_cases hm : m = n
  · subst hm
    rw [AddMonoidAlgebra.coeff_single_apply, if_pos rfl]
    exact hz
  · rw [AddMonoidAlgebra.coeff_single_apply, if_neg (Ne.symm hm)]
    exact zero_mem _

private lemma mk_mem_map_pow_toNat (I J : Ideal R) (n : ℤ) (b : ℕ) (c : R)
    (hc : c ∈ I ^ n.toNat * J ^ b) :
    Ideal.AssociatedGraded.mk J b ⟨c, Ideal.mul_le_right hc⟩ ∈
      (I.map (algebraMap R J.AssociatedGraded)) ^ n.toNat := by
  have h := mk_mem_map_pow_of_mem_mul (I := I) (J := J) (n := n.toNat) (b := b) hc
  simpa [mkOfMem_of_mem (Ideal.mul_le_right hc)] using h

private lemma toRightExtRees_mono_nat (I J : Ideal R) (n : ℤ) (b : ℕ) (c : R)
    (hc : c ∈ I ^ n.toNat * J ^ b) :
    toRightExtRees I J (mono I J (n, (b : ℤ)) c (by simpa using hc)) =
      (⟨AddMonoidAlgebra.single n
          (Ideal.AssociatedGraded.mk J b ⟨c, Ideal.mul_le_right hc⟩),
        single_mem_extRees I J n (mk_mem_map_pow_toNat I J n b c hc)⟩ :
        (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) := by
  apply Subtype.ext
  rw [toRightExtRees_apply_val, phiFun_mono, term_of_nonneg J _ (by simp) _]
  simp only [Prod.fst, Prod.snd, Int.toNat_natCast]
  rw [mkOfMem_of_mem (Ideal.mul_le_right hc)]

private lemma tInv_pow_coe (I J : Ideal R) (m : ℕ) :
    (((Ideal.extendedReesAlgebra.tInv
        (I.map (algebraMap R J.AssociatedGraded))) ^ m :
      (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) :
        LaurentPolynomial J.AssociatedGraded) =
      LaurentPolynomial.T (-(m : ℤ)) := by
  induction m with
  | zero =>
      change (1 : LaurentPolynomial J.AssociatedGraded) =
        LaurentPolynomial.T (-((0 : ℕ) : ℤ))
      rw [show (-((0 : ℕ) : ℤ)) = 0 from rfl, LaurentPolynomial.T_zero]
  | succ m ih =>
      rw [pow_succ, Subalgebra.coe_mul, ih, Ideal.extendedReesAlgebra.coe_tInv]
      rw [show LaurentPolynomial.T (-(m : ℤ)) * LaurentPolynomial.T (-1) =
          LaurentPolynomial.T (-(m : ℤ) + -1) from (LaurentPolynomial.T_add _ _).symm]
      congr 1
      push_cast
      ring

private lemma toRightExtRees_u_pow_coe (I J : Ideal R) (m : ℕ) :
    ((toRightExtRees I J ((u I J) ^ m) :
        (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) :
          LaurentPolynomial J.AssociatedGraded) =
      LaurentPolynomial.T (-(m : ℤ)) := by
  rw [map_pow, toRightExtRees_u]
  exact tInv_pow_coe I J m

private lemma single_zero_mem_range (I J : Ideal R) (z : J.AssociatedGraded) :
    (⟨AddMonoidAlgebra.single (0 : ℤ) z, single_zero_mem_extRees I J z⟩ :
      (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) ∈
        (toRightExtRees I J).range := by
  classical
  induction z using DirectSum.induction_on with
  | zero =>
      refine (AlgHom.mem_range _).mpr ⟨0, ?_⟩
      apply Subtype.ext
      rw [map_zero]
      change (0 : LaurentPolynomial J.AssociatedGraded) =
        AddMonoidAlgebra.single (0 : ℤ) (0 : J.AssociatedGraded)
      simp
  | of b y =>
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ y
      have hmk : Ideal.AssociatedGraded.mk J b x = DirectSum.of J.GradedPiece b y := by
        rw [Ideal.AssociatedGraded.mk_apply, hx]
      let hc : (x : R) ∈ I ^ ((0 : ℤ).toNat) * J ^ b := by
        simpa using x.property
      refine (AlgHom.mem_range _).mpr
        ⟨mono I J ((0 : ℤ), (b : ℤ)) (x : R) (by simpa using hc), ?_⟩
      apply Subtype.ext
      rw [toRightExtRees_apply_val, phiFun_mono, term_of_nonneg J _ (by simp) _]
      simp only [Prod.fst, Prod.snd, Int.toNat_natCast]
      rw [mkOfMem_of_mem (Ideal.mul_le_right hc)]
      change AddMonoidAlgebra.single (0 : ℤ)
          (Ideal.AssociatedGraded.mk J b ⟨x, Ideal.mul_le_right hc⟩) =
        AddMonoidAlgebra.single (0 : ℤ) (DirectSum.of J.GradedPiece b y)
      rw [hmk]
  | add x y hx hy =>
      have hxmem : (⟨AddMonoidAlgebra.single (0 : ℤ) x,
          single_zero_mem_extRees I J x⟩ :
            (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) ∈
              (toRightExtRees I J).range := hx
      have hymem : (⟨AddMonoidAlgebra.single (0 : ℤ) y,
          single_zero_mem_extRees I J y⟩ :
            (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) ∈
              (toRightExtRees I J).range := hy
      have hsum : (⟨AddMonoidAlgebra.single (0 : ℤ) (x + y),
          single_zero_mem_extRees I J (x + y)⟩ :
            (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) =
          (⟨AddMonoidAlgebra.single (0 : ℤ) x,
            single_zero_mem_extRees I J x⟩ :
              (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) +
          (⟨AddMonoidAlgebra.single (0 : ℤ) y,
            single_zero_mem_extRees I J y⟩ :
              (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) := by
        apply Subtype.ext
        change AddMonoidAlgebra.single (0 : ℤ) (x + y) =
          AddMonoidAlgebra.single (0 : ℤ) x + AddMonoidAlgebra.single (0 : ℤ) y
        exact AddMonoidAlgebra.single_add 0 x y
      rw [hsum]
      exact (toRightExtRees I J).range.add_mem hxmem hymem

private lemma single_algebraMap_mem_range (I J : Ideal R) (n : ℤ) {r : R}
    (hr : r ∈ I ^ n.toNat) :
    (⟨AddMonoidAlgebra.single n (algebraMap R J.AssociatedGraded r),
      single_mem_extRees I J n (by
        change algebraMap R J.AssociatedGraded r ∈
          (I.map (algebraMap R J.AssociatedGraded)) ^ n.toNat
        have hpow := Ideal.map_pow (algebraMap R J.AssociatedGraded) I n.toNat
        rw [← hpow]
        exact Ideal.mem_map_of_mem (algebraMap R J.AssociatedGraded : R →+* J.AssociatedGraded) hr)⟩ :
      (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) ∈
        (toRightExtRees I J).range := by
  let hz : algebraMap R J.AssociatedGraded r ∈
      (I.map (algebraMap R J.AssociatedGraded)) ^ n.toNat := by
    change algebraMap R J.AssociatedGraded r ∈
      (I.map (algebraMap R J.AssociatedGraded)) ^ n.toNat
    have hpow := Ideal.map_pow (algebraMap R J.AssociatedGraded) I n.toNat
    rw [← hpow]
    exact Ideal.mem_map_of_mem (algebraMap R J.AssociatedGraded : R →+* J.AssociatedGraded) hr
  let hc : r ∈ I ^ n.toNat * J ^ ((0 : ℤ).toNat) := by
    simpa using hr
  refine (AlgHom.mem_range _).mpr
    ⟨mono I J ((n : ℤ), (0 : ℤ)) r (by simpa using hc), ?_⟩
  apply Subtype.ext
  rw [toRightExtRees_apply_val, phiFun_mono, term_of_nonneg J _ (by simp) _]
  simp only [Prod.fst, Prod.snd, Int.toNat_zero]
  rw [mkOfMem_mk_zero]

private lemma single_n_mem_range (I J : Ideal R) (n : ℤ) {z : J.AssociatedGraded}
    (hz : z ∈ (I.map (algebraMap R J.AssociatedGraded)) ^ n.toNat) :
    (⟨AddMonoidAlgebra.single n z, single_mem_extRees I J n hz⟩ :
      (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) ∈
        (toRightExtRees I J).range := by
  classical
  by_cases hneg : n < 0
  · let m : ℕ := (-n).toNat
    have hm : (-(m : ℤ)) = n := by
      dsimp only [m]
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    let z1 : J.AssociatedGraded := 1
    have hC := single_zero_mem_range I J z
    have hTmem : toRightExtRees I J ((u I J) ^ m) ∈
        (toRightExtRees I J).range :=
      AlgHom.mem_range_self (toRightExtRees I J) _
    have hprod : (⟨AddMonoidAlgebra.single n z,
        single_mem_extRees I J n hz⟩ :
          (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) =
        (⟨AddMonoidAlgebra.single (0 : ℤ) z,
          single_zero_mem_extRees I J z⟩ :
            (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) *
          toRightExtRees I J ((u I J) ^ m) := by
      apply Subtype.ext
      change AddMonoidAlgebra.single n z =
        AddMonoidAlgebra.single (0 : ℤ) z *
          ((toRightExtRees I J ((u I J) ^ m) :
            (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) :
              LaurentPolynomial J.AssociatedGraded)
      rw [toRightExtRees_u_pow_coe, hm]
      rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.single_eq_C_mul_T,
        LaurentPolynomial.T_zero, mul_one]
    rw [hprod]
    exact (toRightExtRees I J).range.mul_mem hC hTmem
  · have hn : 0 ≤ n := by omega
    have hzmap : z ∈ Ideal.map (algebraMap R J.AssociatedGraded) (I ^ n.toNat) := by
      have hmap : Ideal.map (algebraMap R J.AssociatedGraded) (I ^ n.toNat) =
          (I.map (algebraMap R J.AssociatedGraded)) ^ n.toNat :=
        Ideal.map_pow (algebraMap R J.AssociatedGraded) I n.toNat
      rw [hmap]
      exact hz
    obtain ⟨t, ht, c, hsum⟩ :=
      (Ideal.mem_map_iff_exists_sum_mul_map
        (f := (algebraMap R J.AssociatedGraded : R →+* J.AssociatedGraded))
        (I := I ^ n.toNat) (z := z)).mp hzmap
    have hterm_mem : ∀ i : t,
        (⟨AddMonoidAlgebra.single (0 : ℤ) (c i),
            single_zero_mem_extRees I J (c i)⟩ :
              (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) *
          (⟨AddMonoidAlgebra.single n (algebraMap R J.AssociatedGraded (i : R)),
            single_mem_extRees I J n (by
              change algebraMap R J.AssociatedGraded (i : R) ∈
                (I.map (algebraMap R J.AssociatedGraded)) ^ n.toNat
              have hpow := Ideal.map_pow (algebraMap R J.AssociatedGraded) I n.toNat
              rw [← hpow]
              exact Ideal.mem_map_of_mem (algebraMap R J.AssociatedGraded : R →+* J.AssociatedGraded) (ht i.property))⟩ :
            (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) ∈
          (toRightExtRees I J).range := by
      intro i
      exact (toRightExtRees I J).range.mul_mem
        (single_zero_mem_range I J (c i))
        (single_algebraMap_mem_range I J n (ht i.property))
    have hsum_eq : (⟨AddMonoidAlgebra.single n z,
        single_mem_extRees I J n hz⟩ :
          (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) =
        ∑ i : t,
          (⟨AddMonoidAlgebra.single (0 : ℤ) (c i),
              single_zero_mem_extRees I J (c i)⟩ :
                (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) *
            (⟨AddMonoidAlgebra.single n (algebraMap R J.AssociatedGraded (i : R)),
              single_mem_extRees I J n (by
                change algebraMap R J.AssociatedGraded (i : R) ∈
                  (I.map (algebraMap R J.AssociatedGraded)) ^ n.toNat
                have hpow := Ideal.map_pow (algebraMap R J.AssociatedGraded) I n.toNat
                rw [← hpow]
                exact Ideal.mem_map_of_mem (algebraMap R J.AssociatedGraded : R →+* J.AssociatedGraded) (ht i.property))⟩ :
              (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) := by
      apply Subtype.ext
      change AddMonoidAlgebra.single n z =
        (((I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra).val
          (∑ i : t,
            (⟨AddMonoidAlgebra.single (0 : ℤ) (c i),
                single_zero_mem_extRees I J (c i)⟩ :
                  (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) *
              (⟨AddMonoidAlgebra.single n (algebraMap R J.AssociatedGraded (i : R)),
                single_mem_extRees I J n (by
                  change algebraMap R J.AssociatedGraded (i : R) ∈
                    (I.map (algebraMap R J.AssociatedGraded)) ^ n.toNat
                  have hpow := Ideal.map_pow (algebraMap R J.AssociatedGraded) I n.toNat
                  rw [← hpow]
                  exact Ideal.mem_map_of_mem (algebraMap R J.AssociatedGraded : R →+* J.AssociatedGraded) (ht i.property))⟩ :
                (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra)))
      rw [map_sum]
      have hvals : ∀ i : t,
          (((⟨AddMonoidAlgebra.single (0 : ℤ) (c i),
              single_zero_mem_extRees I J (c i)⟩ :
                (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) *
            (⟨AddMonoidAlgebra.single n (algebraMap R J.AssociatedGraded (i : R)),
              single_mem_extRees I J n (by
                change algebraMap R J.AssociatedGraded (i : R) ∈
                  (I.map (algebraMap R J.AssociatedGraded)) ^ n.toNat
                have hpow := Ideal.map_pow (algebraMap R J.AssociatedGraded) I n.toNat
                rw [← hpow]
                exact Ideal.mem_map_of_mem (algebraMap R J.AssociatedGraded : R →+* J.AssociatedGraded) (ht i.property))⟩ :
              (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra)) :
              LaurentPolynomial J.AssociatedGraded) =
          AddMonoidAlgebra.single n (c i * algebraMap R J.AssociatedGraded (i : R)) := by
        intro i
        change AddMonoidAlgebra.single (0 : ℤ) (c i) *
            AddMonoidAlgebra.single n (algebraMap R J.AssociatedGraded (i : R)) =
          AddMonoidAlgebra.single n (c i * algebraMap R J.AssociatedGraded (i : R))
        rw [AddMonoidAlgebra.single_mul_single, Int.zero_add]
      have hsum_single : (∑ i : t,
          AddMonoidAlgebra.single n (c i * algebraMap R J.AssociatedGraded (i : R))) =
          AddMonoidAlgebra.single n z := by
        rw [← hsum, ← AddMonoidAlgebra.singleAddHom_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ =>
          (AddMonoidAlgebra.singleAddHom_apply n
            (c i * algebraMap R J.AssociatedGraded (i : R))).symm
      simp only [Subalgebra.val_apply]
      exact ((Finset.sum_congr rfl fun i _ => hvals i).trans hsum_single).symm
    rw [hsum_eq]
    exact (toRightExtRees I J).range.sum_mem fun i hi => hterm_mem i

lemma toRightExtRees_surjective (I J : Ideal R) :
    Function.Surjective (toRightExtRees I J) := by
  classical
  intro y
  have hy := Ideal.extendedReesAlgebra.as_sum_support y
  have hmem : y ∈ (toRightExtRees I J).range := by
    rw [hy]
    refine (toRightExtRees I J).range.sum_mem fun n hn => ?_
    have hz : (y : LaurentPolynomial J.AssociatedGraded).coeff n ∈
        (I.map (algebraMap R J.AssociatedGraded)) ^ n.toNat := by
      have hp := (Ideal.mem_extendedReesAlgebra_iff
        (I := I.map (algebraMap R J.AssociatedGraded))).mp y.property n
      exact hp
    -- the summand is the target element for single n (coeff n)
    have hsummand : (⟨LaurentPolynomial.C
          ((y : LaurentPolynomial J.AssociatedGraded).coeff n) *
          LaurentPolynomial.T n,
          Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr hz⟩ :
        (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) =
        (⟨AddMonoidAlgebra.single n
            ((y : LaurentPolynomial J.AssociatedGraded).coeff n),
          single_mem_extRees I J n hz⟩ :
          (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) := by
      apply Subtype.ext
      exact (LaurentPolynomial.single_eq_C_mul_T _ _).symm
    rw [hsummand]
    exact single_n_mem_range I J n hz
  exact (AlgHom.mem_range _).mp hmem

/-- The symmetric left map `B(I,J) → (J G_I)[t;t⁻¹]` sending `s` to `t`. -/
noncomputable def toLeftExtRees (I J : Ideal R) :
    doubleExtRees I J →ₐ[R]
      (J.map (algebraMap R I.AssociatedGraded)).extendedReesAlgebra :=
  (toRightExtRees J I).comp (swap I J).toAlgHom

lemma toLeftExtRees_u (I J : Ideal R) :
    toLeftExtRees I J (u I J) = 0 := by
  change toRightExtRees J I (swap I J (u I J)) = 0
  rw [swap_u, toRightExtRees_v]

lemma toLeftExtRees_v (I J : Ideal R) :
    toLeftExtRees I J (v I J) =
      Ideal.extendedReesAlgebra.tInv (J.map (algebraMap R I.AssociatedGraded)) := by
  change toRightExtRees J I (swap I J (v I J)) = _
  rw [swap_v, toRightExtRees_u]

lemma toLeftExtRees_surjective (I J : Ideal R) :
    Function.Surjective (toLeftExtRees I J) := by
  intro y
  obtain ⟨x, hx⟩ := toRightExtRees_surjective J I y
  refine ⟨(swap I J).symm x, ?_⟩
  change toRightExtRees J I (swap I J ((swap I J).symm x)) = y
  rw [AlgEquiv.apply_symm_apply]
  exact hx

/-- Reduction of `toRightExtRees` modulo its parameter, landing in the associated
graded ring of the extended ideal. -/
noncomputable def toRightAssocGraded (I J : Ideal R) :
    let GJ := J.AssociatedGraded
    letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
    letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
    letI : Algebra R (I.map (algebraMap R GJ)).AssociatedGraded :=
      Algebra.compHom _ (algebraMap R GJ)
    doubleExtRees I J →+* (I.map (algebraMap R GJ)).AssociatedGraded := by
  let GJ := J.AssociatedGraded
  letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
  letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
  letI : CommRing (I.map (algebraMap R GJ)).AssociatedGraded :=
    inferInstanceAs (CommRing (I.map (algebraMap R GJ)).AssociatedGraded)
  exact (Ideal.extendedReesAlgebra.toAssociatedGraded
    (I.map (algebraMap R GJ))).toRingHom.comp (toRightExtRees I J).toRingHom

@[simp]
lemma toRightAssocGraded_u (I J : Ideal R) :
    toRightAssocGraded I J (u I J) = 0 := by
  let GJ := J.AssociatedGraded
  letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
  letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
  letI : CommRing (I.map (algebraMap R GJ)).AssociatedGraded :=
    inferInstanceAs (CommRing (I.map (algebraMap R GJ)).AssociatedGraded)
  change (Ideal.extendedReesAlgebra.toAssociatedGraded
      (I.map (algebraMap R GJ))).toRingHom
      (toRightExtRees I J (u I J)) = 0
  rw [toRightExtRees_u]
  exact Ideal.extendedReesAlgebra.toAssociatedGraded_tInv _

@[simp]
lemma toRightAssocGraded_v (I J : Ideal R) :
    toRightAssocGraded I J (v I J) = 0 := by
  let GJ := J.AssociatedGraded
  letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
  letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
  letI : CommRing (I.map (algebraMap R GJ)).AssociatedGraded :=
    inferInstanceAs (CommRing (I.map (algebraMap R GJ)).AssociatedGraded)
  change (Ideal.extendedReesAlgebra.toAssociatedGraded
      (I.map (algebraMap R GJ))).toRingHom
      (toRightExtRees I J (v I J)) = 0
  rw [toRightExtRees_v, map_zero]

private lemma toRightAssocGraded_algebraMap (I J : Ideal R) (r : R) :
    let GJ := J.AssociatedGraded
    letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
    letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
    letI : Algebra R (I.map (algebraMap R GJ)).AssociatedGraded :=
      Algebra.compHom _ (algebraMap R GJ)
    toRightAssocGraded I J (algebraMap R (doubleExtRees I J) r) =
      algebraMap GJ (I.map (algebraMap R GJ)).AssociatedGraded (algebraMap R GJ r) := by
  let GJ := J.AssociatedGraded
  letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
  letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
  letI : CommRing (I.map (algebraMap R GJ)).AssociatedGraded :=
    inferInstanceAs (CommRing (I.map (algebraMap R GJ)).AssociatedGraded)
  have h1 : algebraMap R (doubleExtRees I J) r =
      mono I J ((0 : ℤ), (0 : ℤ)) r (by simp) := by
    apply Subtype.ext
    rw [mono_val]
    change algebraMap R (AddMonoidAlgebra R (ℤ × ℤ)) r =
      AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) r
    rw [show ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) from rfl]
    exact congrFun (AddMonoidAlgebra.coe_algebraMap (R := R) (A := R) (M := ℤ × ℤ)) r
  rw [h1]
  change (Ideal.extendedReesAlgebra.toAssociatedGraded
      (I.map (algebraMap R GJ))).toRingHom
      (toRightExtRees I J (mono I J ((0 : ℤ), (0 : ℤ)) r (by simp))) = _
  have hmono := toRightExtRees_mono_nat I J (0 : ℤ) 0 r (by simp)
  rw [show toRightExtRees I J (mono I J ((0 : ℤ), (0 : ℤ)) r (by simp)) = _ from hmono]
  let z : GJ := Ideal.AssociatedGraded.mk J 0 ⟨r, J.mem_pow_zero r⟩
  have hz : z = algebraMap R GJ r := by
    change Ideal.AssociatedGraded.mk J 0 ⟨r, J.mem_pow_zero r⟩ = _
    exact Ideal.AssociatedGraded.mk_zero ⟨r, J.mem_pow_zero r⟩
  have hmem : z ∈ (I.map (algebraMap R GJ)) ^ ((0 : ℤ).toNat) := by simp
  have hCT := Ideal.extendedReesAlgebra.toAssociatedGraded_C_mul_T_natCast
    (I := I.map (algebraMap R GJ)) (n := 0) (r := z) hmem
  refine (Eq.trans ?_ hCT).trans ?_
  · exact congrArg (Ideal.extendedReesAlgebra.toAssociatedGraded
      (I.map (algebraMap R GJ)))
      (Subtype.ext (LaurentPolynomial.single_eq_C_mul_T z 0))
  · rw [Ideal.AssociatedGraded.mk_zero]
    exact congrArg (algebraMap GJ (I.map (algebraMap R GJ)).AssociatedGraded) hz

private lemma toRightAssocGraded_mono_fst (I J : Ideal R) (a : R)
    (hc : a ∈ I ^ ((1 : ℤ).toNat) * J ^ ((0 : ℤ).toNat)) :
    let GJ := J.AssociatedGraded
    letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
    letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
    letI : Algebra R (I.map (algebraMap R GJ)).AssociatedGraded :=
      Algebra.compHom _ (algebraMap R GJ)
    toRightAssocGraded I J (mono I J ((1 : ℤ), (0 : ℤ)) a hc) =
      Ideal.AssociatedGraded.mk (I.map (algebraMap R GJ)) 1
        ⟨algebraMap R GJ a, by
          rw [pow_one]
          exact Ideal.mem_map_of_mem (algebraMap R GJ) (by simpa using hc)⟩ := by
  let GJ := J.AssociatedGraded
  letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
  letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
  letI : CommRing (I.map (algebraMap R GJ)).AssociatedGraded :=
    inferInstanceAs (CommRing (I.map (algebraMap R GJ)).AssociatedGraded)
  change (Ideal.extendedReesAlgebra.toAssociatedGraded
      (I.map (algebraMap R GJ))).toRingHom
      (toRightExtRees I J (mono I J ((1 : ℤ), (0 : ℤ)) a hc)) = _
  have hmono := toRightExtRees_mono_nat I J (1 : ℤ) 0 a (by simpa using hc)
  rw [show toRightExtRees I J (mono I J ((1 : ℤ), (0 : ℤ)) a hc) = _ from hmono]
  let z : GJ := Ideal.AssociatedGraded.mk J 0 ⟨a, J.mem_pow_zero a⟩
  have hz : z = algebraMap R GJ a := by
    change Ideal.AssociatedGraded.mk J 0 ⟨a, J.mem_pow_zero a⟩ = _
    exact Ideal.AssociatedGraded.mk_zero ⟨a, J.mem_pow_zero a⟩
  have hmem : z ∈ (I.map (algebraMap R GJ)) ^ (1 : ℕ) := by
    rw [pow_one, show z = algebraMap R GJ a from hz]
    exact Ideal.mem_map_of_mem (algebraMap R GJ) (by simpa using hc)
  have hCT := Ideal.extendedReesAlgebra.toAssociatedGraded_C_mul_T_natCast
    (I := I.map (algebraMap R GJ)) (n := 1) (r := z) hmem
  refine (Eq.trans ?_ hCT).trans ?_
  · exact congrArg (Ideal.extendedReesAlgebra.toAssociatedGraded
      (I.map (algebraMap R GJ)))
      (Subtype.ext (LaurentPolynomial.single_eq_C_mul_T z 1))
  · exact congrArg (Ideal.AssociatedGraded.mk (I.map (algebraMap R GJ)) 1)
      (Subtype.ext hz)

private lemma toRightAssocGraded_mono_snd (I J : Ideal R) (b : R)
    (hc : b ∈ I ^ ((0 : ℤ).toNat) * J ^ ((1 : ℤ).toNat)) :
    let GJ := J.AssociatedGraded
    letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
    letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
    letI : Algebra R (I.map (algebraMap R GJ)).AssociatedGraded :=
      Algebra.compHom _ (algebraMap R GJ)
    toRightAssocGraded I J (mono I J ((0 : ℤ), (1 : ℤ)) b hc) =
      algebraMap GJ (I.map (algebraMap R GJ)).AssociatedGraded
        (Ideal.AssociatedGraded.mk J 1 ⟨b, by simpa using hc⟩) := by
  let GJ := J.AssociatedGraded
  letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
  letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
  letI : CommRing (I.map (algebraMap R GJ)).AssociatedGraded :=
    inferInstanceAs (CommRing (I.map (algebraMap R GJ)).AssociatedGraded)
  change (Ideal.extendedReesAlgebra.toAssociatedGraded
      (I.map (algebraMap R GJ))).toRingHom
      (toRightExtRees I J (mono I J ((0 : ℤ), (1 : ℤ)) b hc)) = _
  have hmono := toRightExtRees_mono_nat I J (0 : ℤ) 1 b (by simpa using hc)
  rw [show toRightExtRees I J (mono I J ((0 : ℤ), (1 : ℤ)) b hc) = _ from hmono]
  let z : GJ := Ideal.AssociatedGraded.mk J 1 ⟨b, by simpa using hc⟩
  have hmem : z ∈ (I.map (algebraMap R GJ)) ^ ((0 : ℤ).toNat) := by simp
  have hCT := Ideal.extendedReesAlgebra.toAssociatedGraded_C_mul_T_natCast
    (I := I.map (algebraMap R GJ)) (n := 0) (r := z) hmem
  refine (Eq.trans ?_ hCT).trans ?_
  · exact congrArg (Ideal.extendedReesAlgebra.toAssociatedGraded
      (I.map (algebraMap R GJ)))
      (Subtype.ext (LaurentPolynomial.single_eq_C_mul_T z 0))
  · exact Ideal.AssociatedGraded.mk_zero ⟨z, hmem⟩

/-- The quotient by `(u, v)` of the right reduction map. -/
noncomputable def toRightAssocGradedLift (I J : Ideal R) :
    let GJ := J.AssociatedGraded
    letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
    letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
    letI : Algebra R (I.map (algebraMap R GJ)).AssociatedGraded :=
      Algebra.compHom _ (algebraMap R GJ)
    doubleExtRees I J ⧸ Ideal.span {u I J, v I J} →+*
      (I.map (algebraMap R GJ)).AssociatedGraded := by
  let GJ := J.AssociatedGraded
  letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
  letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
  letI : CommRing (I.map (algebraMap R GJ)).AssociatedGraded :=
    inferInstanceAs (CommRing (I.map (algebraMap R GJ)).AssociatedGraded)
  exact Ideal.Quotient.lift (Ideal.span {u I J, v I J}) (toRightAssocGraded I J) (by
    intro x hx
    rw [Ideal.mem_span_pair] at hx
    obtain ⟨r, s, rfl⟩ := hx
    simp only [map_add, map_mul, toRightAssocGraded_u, toRightAssocGraded_v, mul_zero,
      add_zero])

@[simp]
lemma toRightAssocGradedLift_mk (I J : Ideal R) (x : doubleExtRees I J) :
    toRightAssocGradedLift I J (Ideal.Quotient.mk _ x) = toRightAssocGraded I J x := by
  let GJ := J.AssociatedGraded
  letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
  letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
  letI : CommRing (I.map (algebraMap R GJ)).AssociatedGraded :=
    inferInstanceAs (CommRing (I.map (algebraMap R GJ)).AssociatedGraded)
  change Ideal.Quotient.lift (Ideal.span {u I J, v I J}) (toRightAssocGraded I J) _
    (Ideal.Quotient.mk _ x) = _
  rw [Ideal.Quotient.lift_mk]

/-- The symmetric reduction of `toLeftExtRees` modulo its parameter. -/
noncomputable def toLeftAssocGraded (I J : Ideal R) :
    let GI := I.AssociatedGraded
    letI : CommRing GI := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R GI := inferInstanceAs (Algebra R I.AssociatedGraded)
    letI : Algebra R (J.map (algebraMap R GI)).AssociatedGraded :=
      Algebra.compHom _ (algebraMap R GI)
    doubleExtRees I J →+* (J.map (algebraMap R GI)).AssociatedGraded := by
  let GI := I.AssociatedGraded
  letI : CommRing GI := inferInstanceAs (CommRing I.AssociatedGraded)
  letI : Algebra R GI := inferInstanceAs (Algebra R I.AssociatedGraded)
  letI : CommRing (J.map (algebraMap R GI)).AssociatedGraded :=
    inferInstanceAs (CommRing (J.map (algebraMap R GI)).AssociatedGraded)
  exact (toRightAssocGraded J I).comp (swap I J).toAlgHom.toRingHom

@[simp]
lemma toLeftAssocGraded_u (I J : Ideal R) :
    toLeftAssocGraded I J (u I J) = 0 := by
  let GI := I.AssociatedGraded
  letI : CommRing GI := inferInstanceAs (CommRing I.AssociatedGraded)
  letI : Algebra R GI := inferInstanceAs (Algebra R I.AssociatedGraded)
  letI : CommRing (J.map (algebraMap R GI)).AssociatedGraded :=
    inferInstanceAs (CommRing (J.map (algebraMap R GI)).AssociatedGraded)
  change toRightAssocGraded J I (swap I J (u I J)) = 0
  rw [swap_u]
  exact toRightAssocGraded_v J I

@[simp]
lemma toLeftAssocGraded_v (I J : Ideal R) :
    toLeftAssocGraded I J (v I J) = 0 := by
  let GI := I.AssociatedGraded
  letI : CommRing GI := inferInstanceAs (CommRing I.AssociatedGraded)
  letI : Algebra R GI := inferInstanceAs (Algebra R I.AssociatedGraded)
  letI : CommRing (J.map (algebraMap R GI)).AssociatedGraded :=
    inferInstanceAs (CommRing (J.map (algebraMap R GI)).AssociatedGraded)
  change toRightAssocGraded J I (swap I J (v I J)) = 0
  rw [swap_v]
  exact toRightAssocGraded_u J I

private lemma toLeftAssocGraded_algebraMap (I J : Ideal R) (r : R) :
    let GI := I.AssociatedGraded
    letI : CommRing GI := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R GI := inferInstanceAs (Algebra R I.AssociatedGraded)
    letI : Algebra R (J.map (algebraMap R GI)).AssociatedGraded :=
      Algebra.compHom _ (algebraMap R GI)
    toLeftAssocGraded I J (algebraMap R (doubleExtRees I J) r) =
      algebraMap GI (J.map (algebraMap R GI)).AssociatedGraded (algebraMap R GI r) := by
  let GI := I.AssociatedGraded
  letI : CommRing GI := inferInstanceAs (CommRing I.AssociatedGraded)
  letI : Algebra R GI := inferInstanceAs (Algebra R I.AssociatedGraded)
  letI : CommRing (J.map (algebraMap R GI)).AssociatedGraded :=
    inferInstanceAs (CommRing (J.map (algebraMap R GI)).AssociatedGraded)
  change toRightAssocGraded J I ((swap I J).toAlgHom.toRingHom
    (algebraMap R (doubleExtRees I J) r)) = _
  rw [show (swap I J).toAlgHom.toRingHom (algebraMap R (doubleExtRees I J) r) =
      algebraMap R (doubleExtRees J I) r from (swap I J).toAlgHom.commutes r]
  exact toRightAssocGraded_algebraMap J I r

/-- The quotient by `(u, v)` of the left reduction map. -/
noncomputable def toLeftAssocGradedLift (I J : Ideal R) :
    let GI := I.AssociatedGraded
    letI : CommRing GI := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R GI := inferInstanceAs (Algebra R I.AssociatedGraded)
    letI : Algebra R (J.map (algebraMap R GI)).AssociatedGraded :=
      Algebra.compHom _ (algebraMap R GI)
    doubleExtRees I J ⧸ Ideal.span {u I J, v I J} →+*
      (J.map (algebraMap R GI)).AssociatedGraded := by
  let GI := I.AssociatedGraded
  letI : CommRing GI := inferInstanceAs (CommRing I.AssociatedGraded)
  letI : Algebra R GI := inferInstanceAs (Algebra R I.AssociatedGraded)
  letI : CommRing (J.map (algebraMap R GI)).AssociatedGraded :=
    inferInstanceAs (CommRing (J.map (algebraMap R GI)).AssociatedGraded)
  exact Ideal.Quotient.lift (Ideal.span {u I J, v I J}) (toLeftAssocGraded I J) (by
    intro x hx
    rw [Ideal.mem_span_pair] at hx
    obtain ⟨r, s, rfl⟩ := hx
    simp only [map_add, map_mul, toLeftAssocGraded_u, toLeftAssocGraded_v, mul_zero,
      add_zero])

@[simp]
lemma toLeftAssocGradedLift_mk (I J : Ideal R) (x : doubleExtRees I J) :
    toLeftAssocGradedLift I J (Ideal.Quotient.mk _ x) = toLeftAssocGraded I J x := by
  let GI := I.AssociatedGraded
  letI : CommRing GI := inferInstanceAs (CommRing I.AssociatedGraded)
  letI : Algebra R GI := inferInstanceAs (Algebra R I.AssociatedGraded)
  letI : CommRing (J.map (algebraMap R GI)).AssociatedGraded :=
    inferInstanceAs (CommRing (J.map (algebraMap R GI)).AssociatedGraded)
  change Ideal.Quotient.lift (Ideal.span {u I J, v I J}) (toLeftAssocGraded I J) _
    (Ideal.Quotient.mk _ x) = _
  rw [Ideal.Quotient.lift_mk]

private lemma ringHom_ext_associatedGraded {I : Ideal R} {C : Type v} [CommRing C]
    (φ : R →+* C) {f g : I.AssociatedGraded →+* C}
    (hf : ∀ r : R, f (algebraMap R I.AssociatedGraded r) = φ r)
    (hg : ∀ r : R, g (algebraMap R I.AssociatedGraded r) = φ r)
    (h : ∀ a : I, f (Ideal.AssociatedGraded.mk I 1
        ⟨(a : R), by rw [pow_one]; exact a.property⟩) =
      g (Ideal.AssociatedGraded.mk I 1
        ⟨(a : R), by rw [pow_one]; exact a.property⟩)) :
    f = g := by
  let a : I → R := fun i => (i : R)
  have ha : ∀ i : I, a i ∈ I := fun i => i.property
  have hspan : I ≤ Ideal.span (Set.range a) :=
    fun x hx => Ideal.subset_span ⟨⟨x, hx⟩, rfl⟩
  have hsurj : Function.Surjective (Ideal.AssociatedGraded.mvPolynomialHom
      (I := I) (a := a) ha) :=
    Ideal.AssociatedGraded.mvPolynomialHom_surjective (I := I) (a := a) ha hspan
  apply RingHom.ext
  intro z
  obtain ⟨F, rfl⟩ := hsurj z
  induction F using MvPolynomial.induction_on with
  | C c =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hC : (Ideal.AssociatedGraded.mvPolynomialHom (I := I) (a := a) ha)
          (MvPolynomial.C (Ideal.Quotient.mk I r)) = algebraMap R I.AssociatedGraded r := by
        rw [Ideal.AssociatedGraded.mvPolynomialHom_def, MvPolynomial.aeval_C,
          Ideal.AssociatedGraded.algebraMap_quotient_mk]
      rw [hC, hf r, hg r]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
      have hmp : (Ideal.AssociatedGraded.mvPolynomialHom (I := I) (a := a) ha)
          (p * MvPolynomial.X i) =
          (Ideal.AssociatedGraded.mvPolynomialHom (I := I) (a := a) ha) p *
            Ideal.AssociatedGraded.mk I 1 ⟨a i, by rw [pow_one]; exact ha i⟩ := by
        rw [map_mul, Ideal.AssociatedGraded.mvPolynomialHom_X]
      rw [hmp]
      have hhi : f (Ideal.AssociatedGraded.mk I 1
          ⟨a i, by rw [pow_one]; exact ha i⟩) =
          g (Ideal.AssociatedGraded.mk I 1
          ⟨a i, by rw [pow_one]; exact ha i⟩) := h i
      simp only [map_mul, hp, hhi]

/-- Compatibility of the right reduction map with the right leg of the cospan. -/
theorem toRightAssocGradedLift_comp_tensorToQuot (I J : Ideal R) :
    let GJ := J.AssociatedGraded
    letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
    letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
    letI : Algebra R (I.map (algebraMap R GJ)).AssociatedGraded :=
      Algebra.compHom _ (algebraMap R GJ)
    (toRightAssocGradedLift I J).comp (tensorToQuot I J).toRingHom =
      (normalConeBaseChangeAlgebra GJ I).toRingHom.comp
        (Algebra.TensorProduct.comm R I.AssociatedGraded GJ).toRingHom := by
  let GJ := J.AssociatedGraded
  letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
  letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
  letI : CommRing (I.map (algebraMap R GJ)).AssociatedGraded :=
    inferInstanceAs (CommRing (I.map (algebraMap R GJ)).AssociatedGraded)
  let φ : R →+* (I.map (algebraMap R GJ)).AssociatedGraded :=
    (algebraMap GJ (I.map (algebraMap R GJ)).AssociatedGraded).comp (algebraMap R GJ)
  apply Algebra.TensorProduct.ringHom_ext
  · apply ringHom_ext_associatedGraded (I := I) (φ := φ)
    · intro r
      simp only [RingHom.comp_apply]
      rw [Algebra.TensorProduct.includeLeftRingHom_apply,
        ← Algebra.TensorProduct.algebraMap_apply]
      change (toRightAssocGradedLift I J) (tensorToQuot I J
        (algebraMap R (I.AssociatedGraded ⊗[R] J.AssociatedGraded) r)) = φ r
      rw [AlgHom.commutes, ← Ideal.Quotient.mk_algebraMap,
        toRightAssocGradedLift_mk]
      exact (toRightAssocGraded_algebraMap I J r).trans rfl
    · intro r
      simp only [RingHom.comp_apply]
      change normalConeBaseChangeAlgebra GJ I
          ((Algebra.TensorProduct.comm R I.AssociatedGraded GJ)
            (Algebra.TensorProduct.includeLeftRingHom
              (algebraMap R I.AssociatedGraded r))) = φ r
      rw [Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.comm_tmul]
      have hz : algebraMap R I.AssociatedGraded r =
          Ideal.AssociatedGraded.mk I 0 ⟨r, I.mem_pow_zero r⟩ := by
        rw [Ideal.AssociatedGraded.mk_zero]
      rw [hz]
      rw [normalConeBaseChangeHomogeneous (A := GJ) (I := I) 0
        ⟨r, I.mem_pow_zero r⟩ (1 : GJ), one_smul,
        Ideal.AssociatedGraded.mk_zero]
      rfl
    · intro a
      simp only [RingHom.comp_apply]
      rw [Algebra.TensorProduct.includeLeftRingHom_apply]
      change (toRightAssocGradedLift I J) (tensorToQuot I J
        (Ideal.AssociatedGraded.mk I 1
          ⟨(a : R), by rw [pow_one]; exact a.property⟩ ⊗ₜ[R]
            (1 : J.AssociatedGraded))) =
        (normalConeBaseChangeAlgebra GJ I)
          ((Algebra.TensorProduct.comm R I.AssociatedGraded GJ)
            (Ideal.AssociatedGraded.mk I 1
              ⟨(a : R), by rw [pow_one]; exact a.property⟩ ⊗ₜ[R]
                (1 : J.AssociatedGraded)))
      rw [tensorToQuot_mkI I J a a.property, toRightAssocGradedLift_mk]
      refine (toRightAssocGraded_mono_fst I J a (by simpa using a.property)).trans ?_
      rw [Algebra.TensorProduct.comm_tmul]
      rw [normalConeBaseChangeHomogeneous (A := GJ) (I := I) 1
        ⟨(a : R), by simpa using a.property⟩ (1 : GJ), one_smul]
  · apply ringHom_ext_associatedGraded (I := J) (φ := φ)
    · intro r
      simp only [RingHom.comp_apply]
      change (toRightAssocGradedLift I J) (tensorToQuot I J
        (Algebra.TensorProduct.includeRight (algebraMap R GJ r))) = φ r
      rw [Algebra.TensorProduct.includeRight_apply,
        ← Algebra.TensorProduct.algebraMap_apply']
      rw [AlgHom.commutes, ← Ideal.Quotient.mk_algebraMap,
        toRightAssocGradedLift_mk]
      exact (toRightAssocGraded_algebraMap I J r).trans rfl
    · intro r
      simp only [RingHom.comp_apply]
      change normalConeBaseChangeAlgebra GJ I
          ((Algebra.TensorProduct.comm R I.AssociatedGraded GJ)
            (Algebra.TensorProduct.includeRight (algebraMap R GJ r))) = φ r
      rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.comm_tmul]
      have hy : algebraMap R GJ r =
          Ideal.AssociatedGraded.mk J 0 ⟨r, J.mem_pow_zero r⟩ := by
        rw [Ideal.AssociatedGraded.mk_zero]
      have h1 : (1 : I.AssociatedGraded) =
          Ideal.AssociatedGraded.mk I 0 ⟨1, I.mem_pow_zero 1⟩ := by
        rw [Ideal.AssociatedGraded.mk_zero, map_one]
      rw [hy, h1]
      rw [normalConeBaseChangeHomogeneous (A := GJ) (I := I) 0
        ⟨1, I.mem_pow_zero 1⟩
        (Ideal.AssociatedGraded.mk J 0 ⟨r, J.mem_pow_zero r⟩)]
      have h1' : Ideal.AssociatedGraded.mk (I.map (algebraMap R GJ)) 0
          ⟨algebraMap R GJ 1,
            Ideal.map_mem_pow_of_le_comap _ Ideal.le_comap_map (I.mem_pow_zero 1)⟩ =
          (1 : (I.map (algebraMap R GJ)).AssociatedGraded) := by
        rw [Ideal.AssociatedGraded.mk_zero]
        simp
      rw [h1', Algebra.smul_def, mul_one, Ideal.AssociatedGraded.mk_zero]
      rfl
    · intro b
      simp only [RingHom.comp_apply]
      change (toRightAssocGradedLift I J) (tensorToQuot I J
        (Algebra.TensorProduct.includeRight (Ideal.AssociatedGraded.mk J 1
          ⟨(b : R), by rw [pow_one]; exact b.property⟩))) =
        (normalConeBaseChangeAlgebra GJ I)
          ((Algebra.TensorProduct.comm R I.AssociatedGraded GJ)
            (Algebra.TensorProduct.includeRight (Ideal.AssociatedGraded.mk J 1
              ⟨(b : R), by rw [pow_one]; exact b.property⟩)))
      rw [Algebra.TensorProduct.includeRight_apply, tensorToQuot_mkJ I J b b.property,
        toRightAssocGradedLift_mk]
      refine (toRightAssocGraded_mono_snd I J b (by simpa using b.property)).trans ?_
      rw [Algebra.TensorProduct.comm_tmul]
      have h1 : (1 : I.AssociatedGraded) =
          Ideal.AssociatedGraded.mk I 0 ⟨1, I.mem_pow_zero 1⟩ := by
        rw [Ideal.AssociatedGraded.mk_zero, map_one]
      rw [h1]
      rw [normalConeBaseChangeHomogeneous (A := GJ) (I := I) 0
        ⟨1, I.mem_pow_zero 1⟩
        (Ideal.AssociatedGraded.mk J 1 ⟨(b : R), by simpa using b.property⟩)]
      have h1' : Ideal.AssociatedGraded.mk (I.map (algebraMap R GJ)) 0
          ⟨algebraMap R GJ 1,
            Ideal.map_mem_pow_of_le_comap _ Ideal.le_comap_map (I.mem_pow_zero 1)⟩ =
          (1 : (I.map (algebraMap R GJ)).AssociatedGraded) := by
        rw [Ideal.AssociatedGraded.mk_zero]
        simp
      rw [h1', Algebra.smul_def, mul_one]

/-- Compatibility of the left reduction map with the left leg of the cospan. -/
theorem toLeftAssocGradedLift_comp_tensorToQuot (I J : Ideal R) :
    let GI := I.AssociatedGraded
    letI : CommRing GI := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R GI := inferInstanceAs (Algebra R I.AssociatedGraded)
    letI : Algebra R (J.map (algebraMap R GI)).AssociatedGraded :=
      Algebra.compHom _ (algebraMap R GI)
    (toLeftAssocGradedLift I J).comp (tensorToQuot I J).toRingHom =
      (normalConeBaseChangeAlgebra GI J).toRingHom := by
  let GI := I.AssociatedGraded
  letI : CommRing GI := inferInstanceAs (CommRing I.AssociatedGraded)
  letI : Algebra R GI := inferInstanceAs (Algebra R I.AssociatedGraded)
  letI : CommRing (J.map (algebraMap R GI)).AssociatedGraded :=
    inferInstanceAs (CommRing (J.map (algebraMap R GI)).AssociatedGraded)
  let φ : R →+* (J.map (algebraMap R GI)).AssociatedGraded :=
    (algebraMap GI (J.map (algebraMap R GI)).AssociatedGraded).comp (algebraMap R GI)
  apply Algebra.TensorProduct.ringHom_ext
  · apply ringHom_ext_associatedGraded (I := I) (φ := φ)
    · intro r
      simp only [RingHom.comp_apply]
      rw [Algebra.TensorProduct.includeLeftRingHom_apply,
        ← Algebra.TensorProduct.algebraMap_apply]
      change (toLeftAssocGradedLift I J) (tensorToQuot I J
        (algebraMap R (I.AssociatedGraded ⊗[R] J.AssociatedGraded) r)) = φ r
      rw [AlgHom.commutes, ← Ideal.Quotient.mk_algebraMap,
        toLeftAssocGradedLift_mk]
      exact (toLeftAssocGraded_algebraMap I J r).trans rfl
    · intro r
      simp only [RingHom.comp_apply]
      change normalConeBaseChangeAlgebra GI J
          (Algebra.TensorProduct.includeLeftRingHom
            (algebraMap R I.AssociatedGraded r)) = φ r
      rw [Algebra.TensorProduct.includeLeftRingHom_apply]
      have h1 : (1 : J.AssociatedGraded) =
          Ideal.AssociatedGraded.mk J 0 ⟨1, J.mem_pow_zero 1⟩ := by
        rw [Ideal.AssociatedGraded.mk_zero, map_one]
      rw [h1]
      rw [normalConeBaseChangeHomogeneous (A := GI) (I := J) 0
        ⟨1, J.mem_pow_zero 1⟩ (algebraMap R GI r)]
      have h1' : Ideal.AssociatedGraded.mk (J.map (algebraMap R GI)) 0
          ⟨algebraMap R GI 1,
            Ideal.map_mem_pow_of_le_comap _ Ideal.le_comap_map (J.mem_pow_zero 1)⟩ =
          (1 : (J.map (algebraMap R GI)).AssociatedGraded) := by
        rw [Ideal.AssociatedGraded.mk_zero]
        simp
      rw [h1', Algebra.smul_def, mul_one]
      rfl
    · intro a
      simp only [RingHom.comp_apply]
      rw [Algebra.TensorProduct.includeLeftRingHom_apply]
      change (toLeftAssocGradedLift I J) (tensorToQuot I J
        (Ideal.AssociatedGraded.mk I 1
          ⟨(a : R), by rw [pow_one]; exact a.property⟩ ⊗ₜ[R]
            (1 : J.AssociatedGraded))) =
        normalConeBaseChangeAlgebra GI J
          (Ideal.AssociatedGraded.mk I 1
            ⟨(a : R), by rw [pow_one]; exact a.property⟩ ⊗ₜ[R]
              (1 : J.AssociatedGraded))
      rw [tensorToQuot_mkI I J a a.property, toLeftAssocGradedLift_mk]
      change toRightAssocGraded J I
        (swap I J (mono I J ((1 : ℤ), (0 : ℤ)) a (by simpa using a.property))) = _
      rw [swap_mono I J ((1 : ℤ), (0 : ℤ)) a (by simpa using a.property)]
      refine (toRightAssocGraded_mono_snd J I a (by simpa using a.property)).trans ?_
      have h1 : (1 : J.AssociatedGraded) =
          Ideal.AssociatedGraded.mk J 0 ⟨1, J.mem_pow_zero 1⟩ := by
        rw [Ideal.AssociatedGraded.mk_zero, map_one]
      rw [h1]
      rw [normalConeBaseChangeHomogeneous (A := GI) (I := J) 0
        ⟨1, J.mem_pow_zero 1⟩
        (Ideal.AssociatedGraded.mk I 1 ⟨(a : R), by simpa using a.property⟩)]
      have h1' : Ideal.AssociatedGraded.mk (J.map (algebraMap R GI)) 0
          ⟨algebraMap R GI 1,
            Ideal.map_mem_pow_of_le_comap _ Ideal.le_comap_map (J.mem_pow_zero 1)⟩ =
          (1 : (J.map (algebraMap R GI)).AssociatedGraded) := by
        rw [Ideal.AssociatedGraded.mk_zero]
        simp
      rw [h1', Algebra.smul_def, mul_one]
  · apply ringHom_ext_associatedGraded (I := J) (φ := φ)
    · intro r
      simp only [RingHom.comp_apply]
      change (toLeftAssocGradedLift I J) (tensorToQuot I J
        (Algebra.TensorProduct.includeRight (algebraMap R J.AssociatedGraded r))) = φ r
      rw [Algebra.TensorProduct.includeRight_apply,
        ← Algebra.TensorProduct.algebraMap_apply']
      rw [AlgHom.commutes, ← Ideal.Quotient.mk_algebraMap,
        toLeftAssocGradedLift_mk]
      exact (toLeftAssocGraded_algebraMap I J r).trans rfl
    · intro r
      simp only [RingHom.comp_apply]
      change normalConeBaseChangeAlgebra GI J
          (Algebra.TensorProduct.includeRight (algebraMap R J.AssociatedGraded r)) = φ r
      rw [Algebra.TensorProduct.includeRight_apply]
      have hy : algebraMap R J.AssociatedGraded r =
          Ideal.AssociatedGraded.mk J 0 ⟨r, J.mem_pow_zero r⟩ := by
        rw [Ideal.AssociatedGraded.mk_zero]
      rw [hy]
      rw [normalConeBaseChangeHomogeneous (A := GI) (I := J) 0
        ⟨r, J.mem_pow_zero r⟩ (1 : GI), one_smul,
        Ideal.AssociatedGraded.mk_zero]
      rfl
    · intro b
      simp only [RingHom.comp_apply]
      change (toLeftAssocGradedLift I J) (tensorToQuot I J
        (Algebra.TensorProduct.includeRight (Ideal.AssociatedGraded.mk J 1
          ⟨(b : R), by rw [pow_one]; exact b.property⟩))) =
        normalConeBaseChangeAlgebra GI J
          (Algebra.TensorProduct.includeRight (Ideal.AssociatedGraded.mk J 1
            ⟨(b : R), by rw [pow_one]; exact b.property⟩))
      rw [Algebra.TensorProduct.includeRight_apply, tensorToQuot_mkJ I J b b.property,
        toLeftAssocGradedLift_mk]
      change toRightAssocGraded J I
        (swap I J (mono I J ((0 : ℤ), (1 : ℤ)) b (by simpa using b.property))) = _
      rw [swap_mono I J ((0 : ℤ), (1 : ℤ)) b (by simpa using b.property)]
      refine (toRightAssocGraded_mono_fst J I b (by simpa using b.property)).trans ?_
      rw [normalConeBaseChangeHomogeneous (A := GI) (I := J) 1
        ⟨(b : R), by simpa using b.property⟩ (1 : GI), one_smul]

end doubleExtRees
end HodgeAtoms

