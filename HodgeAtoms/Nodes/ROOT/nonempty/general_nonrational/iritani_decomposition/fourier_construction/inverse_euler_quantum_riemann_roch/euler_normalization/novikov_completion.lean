module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness
import HodgeAtoms.Nodes.Concepts.NonnegativeZCoefficientSubring
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Field.NegOnePow
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.RingTheory.GradedAlgebra.Quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
public import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.Algebra.Module.GradedModule.Finsupp

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms.QRR

section LaurentFiltration

variable {Γ J : Type} [AddCommMonoid Γ]

/-- The superalgebra `ℂ[λ, λ⁻¹][Γ] ⊗_ℂ ℂ[x]`, where `(a, d) : ℤ × Γ` represents
`λ^a Q^d` and the generator `x_j` enters only through the parity of `degx j`. No total
ℤ-grading is included; see `laurentPolyGrading`. -/
def LaurentPoly (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) : Type :=
  AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx

/-- The ring structure of `LaurentPoly Γ degx`, that of the tensor product. -/
instance laurentPolyRing (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) :
    Ring (LaurentPoly Γ degx) :=
  inferInstanceAs (Ring (AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx))

/-- The `ℂ`-algebra structure of `LaurentPoly Γ degx`, that of the tensor product. -/
instance laurentPolyAlgebra (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) :
    Algebra ℂ (LaurentPoly Γ degx) :=
  inferInstanceAs (Algebra ℂ (AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx))

/-- The monomial `λ^a Q^d` of `LaurentPoly Γ degx`. -/
def laurentPolyMonomial (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) (a : ℤ) (d : Γ) :
    LaurentPoly Γ degx :=
  (AddMonoidAlgebra.single (a, d) (1 : ℂ) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx) :
    AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx)

/-- The formal parameter `x_j` of `LaurentPoly Γ degx`. -/
def laurentPolyVar (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) (j : J) :
    LaurentPoly Γ degx :=
  ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j :
    AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx)

/-- Transparent renaming of the index set of the monomial basis of `LaurentPoly Γ degx`. -/
abbrev LaurentPolyIndex (Γ : Type) {J : Type} (degx : J → ℤ) : Type :=
  (ℤ × Γ) × (({j : J // Even (degx j)} →₀ ℕ) × Finset {j : J // Odd (degx j)})

/-- The monomial basis of `LaurentPoly Γ degx`. -/
def laurentPolyBasis (Γ : Type) [AddCommMonoid Γ] {J : Type} [LinearOrder J] (degx : J → ℤ) :
    Module.Basis (LaurentPolyIndex Γ degx) ℂ (LaurentPoly Γ degx) :=
  (AddMonoidAlgebra.basis (ℤ × Γ) ℂ).tensorProduct
    ((MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra)

/-- The degree of a basis monomial of `LaurentPoly Γ degx`: `deg λ = 2`, `deg Q^d = degΓ d`,
`deg x_j = degx j`. -/
def laurentPolyDegree (degΓ : Γ →+ ℤ) (degx : J → ℤ) (i : LaurentPolyIndex Γ degx) : ℤ :=
  2 * i.1.1 + degΓ i.1.2 + i.2.1.sum (fun j n => (n : ℤ) * degx j) + ∑ j ∈ i.2.2, degx j

/-- The total-degree internal grading of `LaurentPoly Γ degx`. -/
def laurentPolyGrading [LinearOrder J] (degΓ : Γ →+ ℤ) (degx : J → ℤ) :
    TauCeti.InternalGrading ℂ (LaurentPoly Γ degx) ℤ :=
  (TauCeti.InternalGrading.finsupp ℂ (laurentPolyDegree degΓ degx)).map
    (laurentPolyBasis Γ degx).repr.symm

/-- Generators of the `(Q, x)`-only filtration ideal `I^{eu}_N`: `Q^d` with `ω d ≥ N`, monomials of
length at least `N` in the first `N` parameters `x_j`, and all parameters with `pos j ≥ N`. The
equivariant parameter `λ` and its inverse `λ⁻¹` are not small. -/
def laurentFiltrationGenerators (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (N : ℕ) :
    Set (LaurentPoly Γ degx) :=
  {p | (∃ d : Γ, (N : ℝ) ≤ ω d ∧ p = laurentPolyMonomial Γ degx 0 d) ∨
    (∃ ℓ : List J, N ≤ ℓ.length ∧ (∀ j ∈ ℓ, pos j < N) ∧
      p = (ℓ.map (laurentPolyVar Γ degx)).prod) ∨
    ∃ j : J, N ≤ pos j ∧ p = laurentPolyVar Γ degx j}

/-- The two-sided ideal `I^{eu}_{n+1}` of `LaurentPoly Γ degx` for the `(Q, x)`-only completion. -/
def laurentFiltration (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n : ℕ) :
    Ideal (LaurentPoly Γ degx) :=
  TwoSidedIdeal.asIdeal (TwoSidedIdeal.span (laurentFiltrationGenerators ω degx pos (n + 1)))

instance laurentFiltration_isTwoSided (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n : ℕ) :
    (laurentFiltration ω degx pos n).IsTwoSided :=
  inferInstanceAs (TwoSidedIdeal.asIdeal (TwoSidedIdeal.span _)).IsTwoSided

theorem laurentFiltration_descending (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n : ℕ) :
    laurentFiltration ω degx pos (n + 1) ≤ laurentFiltration ω degx pos n := by
  set I := TwoSidedIdeal.span (laurentFiltrationGenerators ω degx pos (n + 1)) with hI
  have hsub : ∀ p ∈ laurentFiltrationGenerators ω degx pos (n + 1), p ∈ I :=
    fun p hp => TwoSidedIdeal.subset_span hp
  have hle : TwoSidedIdeal.span (laurentFiltrationGenerators ω degx pos (n + 1 + 1)) ≤ I := by
    rw [TwoSidedIdeal.span_le]
    rintro p (⟨d, hd, rfl⟩ | ⟨ℓ, hℓ, hpos, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine hsub _ (Or.inl ⟨d, le_trans ?_ hd, rfl⟩)
      push_cast
      linarith
    · by_cases h : ∀ j ∈ ℓ, pos j < n + 1
      · exact hsub _ (Or.inr (Or.inl ⟨ℓ, by omega, h, rfl⟩))
      · push Not at h
        obtain ⟨j, hj, hjn⟩ := h
        obtain ⟨u, v, rfl⟩ := List.append_of_mem hj
        rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
        exact I.mul_mem_left _ _ (I.mul_mem_right _ _
          (hsub _ (Or.inr (Or.inr ⟨j, hjn, rfl⟩))))
    · exact hsub _ (Or.inr (Or.inr ⟨j, by omega, rfl⟩))
  exact fun x hx => hle hx

end LaurentFiltration

/-- Unfolding equation for `LaurentPoly`. -/
theorem LaurentPoly_def {Γ J : Type} [AddCommMonoid Γ] (degx : J → ℤ) :
    LaurentPoly Γ degx = (AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx) := by
  rfl

theorem laurentPolyMonomial_mul {Γ J : Type} [AddCommMonoid Γ] (degx : J → ℤ) (a b : ℤ) (d e : Γ) :
    laurentPolyMonomial Γ degx a d * laurentPolyMonomial Γ degx b e =
      laurentPolyMonomial Γ degx (a + b) (d + e) := by
  change (_ : AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx) * _ = _
  unfold laurentPolyMonomial
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  simp

theorem laurentPolyMonomial_zero {Γ J : Type} [AddCommMonoid Γ] (degx : J → ℤ) :
    laurentPolyMonomial Γ degx 0 0 = 1 := by
  unfold laurentPolyMonomial
  rfl

/-- Transparent alias of `LaurentPoly Γ degx` under the name used by the Novikov completion:
the graded superalgebra `ℂ[λ, λ⁻¹][Γ] ⊗_ℂ ℂ[x]`. Declared `abbrev` so the ring and `ℂ`-algebra
instances of `LaurentPoly` apply to `EulerPoly` directly. -/
abbrev EulerPoly (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) : Type :=
  LaurentPoly Γ degx

/-- The monomial `λ^a Q^d` in `EulerPoly Γ degx`: `laurentPolyMonomial Γ degx a d`. -/
def eulerPolyMonomial (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) (a : ℤ) (d : Γ) :
    EulerPoly Γ degx :=
  laurentPolyMonomial Γ degx a d

/-- Transparent renaming of `laurentPolyVar Γ degx j`: the variable `x_j`, read in
`EulerPoly Γ degx` (the alias of `LaurentPoly Γ degx`). Declared `abbrev` so the two names
denote the same variable; there is no second construction. -/
abbrev eulerPolyVar (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) (j : J) :
    EulerPoly Γ degx :=
  laurentPolyVar Γ degx j

/-- The filtration ideal `laurentFiltration ω degx pos n` is contained in the stage-zero
filtration ideal. -/
theorem laurentFiltration_le_stageZero {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ)
    (pos : J → ℕ) (n : ℕ) :
    laurentFiltration ω degx pos n ≤ laurentFiltration ω degx pos 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans (laurentFiltration_descending ω degx pos n) ih

/-- Transparent renaming of `laurentFiltrationGenerators ω degx pos N`: the same generating
set of the Novikov-and-parameter filtration ideal `I'_N`, read in `EulerPoly Γ degx` (the
alias of `LaurentPoly Γ degx`). The set, its cutoffs, and the exclusion of powers of `λ⁻¹`
(so only `(Q, x)` is completed) are those of `laurentFiltrationGenerators`. Declared
`abbrev` so the two names denote the same generating set; there is no second construction. -/
abbrev novikovFiltrationGenerators {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ)
    (pos : J → ℕ) (N : ℕ) : Set (EulerPoly Γ degx) :=
  laurentFiltrationGenerators ω degx pos N

/-- Transparent renaming of `laurentFiltration ω degx pos n`: the same two-sided ideal
`I'_(n+1)` for the Novikov-and-parameter filtration without completion in `λ⁻¹`, read in
`EulerPoly Γ degx`. Declared `abbrev` so the two names denote the same ideal; there is no
second spanning construction. -/
abbrev novikovFiltration {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ)
    (pos : J → ℕ) (n : ℕ) : Ideal (EulerPoly Γ degx) :=
  laurentFiltration ω degx pos n

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)

/-- Every ideal `novikovFiltration ω degx pos n` is two-sided. -/
instance novikovFiltration_isTwoSided (n : ℕ) : (novikovFiltration ω degx pos n).IsTwoSided :=
  laurentFiltration_isTwoSided ω degx pos n

/-- The filtration ideals `novikovFiltration ω degx pos n` are descending in `n`. -/
theorem novikovFiltration_descending (n : ℕ) :
    novikovFiltration ω degx pos (n + 1) ≤ novikovFiltration ω degx pos n :=
  laurentFiltration_descending ω degx pos n

/-- The filtration ideal at stage `n` is contained in the stage-zero filtration ideal. -/
theorem novikovFiltration_le_stageZero (n : ℕ) :
    novikovFiltration ω degx pos n ≤ novikovFiltration ω degx pos 0 :=
  laurentFiltration_le_stageZero ω degx pos n

/-- Transparent renaming of the `(n+1)`-th stage `EulerPoly Γ degx ⧸ I'_(n+1)` of the
Novikov-and-parameter completion over `ℂ[λ, λ⁻¹]`: the `(Q, x)`-only stage. Declared `abbrev`
so ring and `ℂ`-algebra quotient instances are inherited transparently. -/
abbrev LaurentStage (n : ℕ) : Type := EulerPoly Γ degx ⧸ novikovFiltration ω degx pos n

/-- Transparent renaming of `LaurentStage ω degx pos n`, the `(n+1)`-th stage of the
Novikov-and-parameter completion over `ℂ[λ, λ⁻¹]`. -/
abbrev EulerStage (n : ℕ) : Type := LaurentStage ω degx pos n

/-- The transition algebra homomorphism `EulerStage (n + 1) →ₐ[ℂ] EulerStage n`. -/
def eulerStageTransition (n : ℕ) : EulerStage ω degx pos (n + 1) →ₐ[ℂ] EulerStage ω degx pos n :=
  Ideal.Quotient.factorₐ ℂ (novikovFiltration_descending ω degx pos n)

/-- The canonical `ℂ`-algebra map `ℂ[λ, λ⁻¹] →ₐ[ℂ] EulerPoly Γ degx`, sending `λ^k` to
`eulerPolyMonomial Γ degx k 0`. -/
def laurentToEulerPoly (Γ : Type) [AddCommMonoid Γ] {J : Type} (degx : J → ℤ) :
    LaurentPolynomial ℂ →ₐ[ℂ] EulerPoly Γ degx :=
  Algebra.TensorProduct.includeLeft.comp
    (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ Γ))

/-- The canonical `ℂ`-algebra map `ℂ[λ, λ⁻¹] →ₐ[ℂ] EulerStage ω degx pos n`. -/
def laurentToEulerStage (n : ℕ) : LaurentPolynomial ℂ →ₐ[ℂ] EulerStage ω degx pos n :=
  (Ideal.Quotient.mkₐ ℂ (novikovFiltration ω degx pos n)).comp (laurentToEulerPoly Γ degx)

/-- The Koszul sign automorphism on `EulerPoly Γ degx` for degree `q`: multiplies `λ^a Q^d` by
`(-1)^(q * degΓ d)` and each odd variable `x_j` by `(-1)^q`, fixing even variables. -/
def eulerKoszulTwist (degΓ : Γ →+ ℤ) (q : ℤ) : EulerPoly Γ degx →ₐ[ℂ] EulerPoly Γ degx :=
  let χ : Multiplicative (ℤ × Γ) →* ℂˣ :=
    { toFun := fun x => (-1 : ℂˣ) ^ (q * degΓ x.toAdd.2)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.snd_add, map_add, mul_add, zpow_add] }
  let fMon : AddMonoidAlgebra ℂ (ℤ × Γ) →ₐ[ℂ] AddMonoidAlgebra ℂ (ℤ × Γ) :=
    (((AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (ℤ × Γ)).trans
      (MonoidAlgebra.charTwist χ)).trans
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (ℤ × Γ)).symm).toAlgHom
  let fExt : ExteriorAlgebra ℂ ({j : J // Odd (degx j)} →₀ ℂ) →ₐ[ℂ]
      ExteriorAlgebra ℂ ({j : J // Odd (degx j)} →₀ ℂ) :=
    ExteriorAlgebra.map (((-1 : ℂ) ^ q) • LinearMap.id)
  Algebra.TensorProduct.map fMon
    (Algebra.TensorProduct.map (AlgHom.id ℂ _) fExt)

/-- The sign from the total grading agrees with the Euler Koszul algebra map. -/
theorem laurentPolyGrading_koszulTwist [LinearOrder J] (degΓ : Γ →+ ℤ) (q : ℤ) :
    (laurentPolyGrading degΓ degx).koszulTwist q =
      (eulerKoszulTwist degx degΓ q).toLinearMap := by
  classical
  apply (laurentPolyBasis Γ degx).ext
  intro i
  have hmem : laurentPolyBasis Γ degx i ∈
      (laurentPolyGrading degΓ degx).piece (laurentPolyDegree degΓ degx i) := by
    rw [laurentPolyGrading, TauCeti.InternalGrading.mem_map_piece_iff]
    simpa using
      (TauCeti.InternalGrading.single_mem_finsupp_piece
        (g := laurentPolyDegree degΓ degx) i (1 : ℂ))
  rw [TauCeti.InternalGrading.koszulTwist_apply_of_mem _ hmem]
  have heven : Even (i.2.1.sum (fun j n => (n : ℤ) * degx j)) := by
    exact Finset.even_sum _ fun j _ => j.property.mul_left _
  have hodd : Even ((∑ j ∈ i.2.2, degx j) - (i.2.2.card : ℤ)) := by
    have h := Finset.even_sum (s := i.2.2) (fun j => degx j - 1) (by
      intro j _
      obtain ⟨k, hk⟩ := j.property
      exact ⟨k, by omega⟩)
    simpa [Finset.sum_sub_distrib] using h
  have hLambda : Even (2 * i.1.1) := ⟨i.1.1, by ring⟩
  have hparity : Even (laurentPolyDegree degΓ degx i -
      (degΓ i.1.2 + (i.2.2.card : ℤ))) := by
    unfold laurentPolyDegree
    convert hLambda.add (heven.add hodd) using 1 <;> ring
  have hsign : (q * laurentPolyDegree degΓ degx i).negOnePow =
      (q * (degΓ i.1.2 + (i.2.2.card : ℤ))).negOnePow :=
    (Int.negOnePow_eq_iff _ _).2 (by
      rw [← mul_sub]
      exact hparity.mul_left q)
  rw [hsign, Int.cast_negOnePow, mul_add, zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
    zpow_mul (-1 : ℂ) q (i.2.2.card : ℤ), zpow_natCast]
  let be := MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ
  let bo := Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})
  have hext :
      ExteriorAlgebra.map (((-1 : ℂ) ^ q) • LinearMap.id) (bo.ExteriorAlgebra i.2.2) =
        ((-1 : ℂ) ^ q) ^ i.2.2.card • bo.ExteriorAlgebra i.2.2 := by
    rw [ExteriorAlgebra.basis_apply_ofCard bo (s := i.2.2) rfl]
    let v : Fin i.2.2.card → ({j : J // Odd (degx j)} →₀ ℂ) :=
      bo ∘ Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (s := i.2.2) rfl)
    change ExteriorAlgebra.map (((-1 : ℂ) ^ q) • LinearMap.id)
      (ExteriorAlgebra.ιMulti ℂ _ v) = _
    rw [ExteriorAlgebra.map_apply_ιMulti]
    change ExteriorAlgebra.ιMulti ℂ _ (fun j => ((-1 : ℂ) ^ q) • v j) =
      ((-1 : ℂ) ^ q) ^ i.2.2.card • ExteriorAlgebra.ιMulti ℂ _ v
    rw [AlternatingMap.map_smul_univ]
    simp
  have hbasis : laurentPolyBasis Γ degx i =
      AddMonoidAlgebra.single i.1 (1 : ℂ) ⊗ₜ[ℂ] (be i.2.1 ⊗ₜ[ℂ] bo.ExteriorAlgebra i.2.2) := by
    change ((AddMonoidAlgebra.basis (ℤ × Γ) ℂ).tensorProduct
      (be.tensorProduct bo.ExteriorAlgebra)) i = _
    rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply',
      AddMonoidAlgebra.basis_apply]
  rw [hbasis]
  change _ = Algebra.TensorProduct.map _ _
    (AddMonoidAlgebra.single i.1 (1 : ℂ) ⊗ₜ[ℂ] (be i.2.1 ⊗ₜ[ℂ] bo.ExteriorAlgebra i.2.2))
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    hext, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AddMonoidAlgebra.toMultiplicativeAlgEquiv_single, MonoidAlgebra.charTwist_single,
    AddMonoidAlgebra.toMultiplicativeAlgEquiv_symm_single]
  change _ = AddMonoidAlgebra.single i.1
      (↑(((-1 : ℂˣ) ^ (q * degΓ i.1.2))) * 1 : ℂ) ⊗ₜ[ℂ]
        (be i.2.1 ⊗ₜ[ℂ] (((-1 : ℂ) ^ q) ^ i.2.2.card • bo.ExteriorAlgebra i.2.2))
  simp only [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one, mul_one]
  have hsingle :
      ((-1 : ℂ) ^ (q * degΓ i.1.2)) • AddMonoidAlgebra.single i.1 (1 : ℂ) =
        AddMonoidAlgebra.single i.1 ((-1 : ℂ) ^ (q * degΓ i.1.2)) := by
    simp [AddMonoidAlgebra.smul_single]
  rw [← hsingle, TensorProduct.tmul_smul]
  exact (TensorProduct.smul_tmul_smul _ _ _ _).symm

theorem eulerKoszulTwist_mem_novikovFiltration (degΓ : Γ →+ ℤ) (q : ℤ) (n : ℕ)
    (x : EulerPoly Γ degx) (hx : x ∈ novikovFiltration ω degx pos n) :
    eulerKoszulTwist degx degΓ q x ∈ novikovFiltration ω degx pos n := by
  set I := TwoSidedIdeal.span (novikovFiltrationGenerators ω degx pos (n + 1)) with hI
  have hsmul : ∀ (c : ℂ) {y : EulerPoly Γ degx}, y ∈ I → c • y ∈ I := fun c y hy => by
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ _ hy
  have hgen : ∀ p ∈ novikovFiltrationGenerators ω degx pos (n + 1),
      eulerKoszulTwist degx degΓ q p ∈ I := by
    rintro p (⟨d, hd, rfl⟩ | ⟨ℓ, hℓ, hpos, rfl⟩ | ⟨j, hj, rfl⟩)
    · have h : eulerKoszulTwist degx degΓ q (laurentPolyMonomial Γ degx 0 d) =
          ((-1 : ℂ) ^ (q * degΓ d)) • laurentPolyMonomial Γ degx 0 d := by
        change Algebra.TensorProduct.map _ _
          (AddMonoidAlgebra.single (0, d) (1 : ℂ) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx)) = _
        rw [Algebra.TensorProduct.map_tmul, map_one,
          AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
          AddMonoidAlgebra.toMultiplicativeAlgEquiv_single,
          MonoidAlgebra.charTwist_single, AddMonoidAlgebra.toMultiplicativeAlgEquiv_symm_single]
        simp [laurentPolyMonomial]
        show AddMonoidAlgebra.single (0, d) ((-1 : ℂ) ^ (q * degΓ d)) ⊗ₜ[ℂ]
              (1 : BulkSuperPolynomialAlgebra ℂ degx) =
            ((-1 : ℂ) ^ (q * degΓ d)) •
              (AddMonoidAlgebra.single (0, d) (1 : ℂ) ⊗ₜ[ℂ]
                (1 : BulkSuperPolynomialAlgebra ℂ degx))
        simp [TensorProduct.smul_tmul', AddMonoidAlgebra.smul_single]
      rw [h]
      exact hsmul _ (TwoSidedIdeal.subset_span (Or.inl ⟨d, hd, rfl⟩))
    · have hvar : ∀ j : J, ∃ c : ℂ,
          eulerKoszulTwist degx degΓ q (laurentPolyVar Γ degx j) = c • laurentPolyVar Γ degx j := by
        intro j
        by_cases hj : Even (degx j)
        · refine ⟨1, ?_⟩
          change Algebra.TensorProduct.map _ _
            ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j) = _
          rw [Algebra.TensorProduct.map_tmul, map_one, bulkGenerator, dite_eq_left hj,
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, one_smul]
          simp only [laurentPolyVar, bulkGenerator, dite_eq_left hj]
        · refine ⟨(-1 : ℂ) ^ q, ?_⟩
          change Algebra.TensorProduct.map _ _
            ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j) = _
          rw [Algebra.TensorProduct.map_tmul, map_one, bulkGenerator, dite_eq_right hj,
            Algebra.TensorProduct.map_tmul, map_one, ExteriorAlgebra.map_apply_ι]
          simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, TensorProduct.tmul_smul,
            laurentPolyVar, bulkGenerator, dite_eq_right hj]
          rfl
      have hprod : ∀ m : List J, ∃ c : ℂ,
          eulerKoszulTwist degx degΓ q (m.map (laurentPolyVar Γ degx)).prod =
            c • (m.map (laurentPolyVar Γ degx)).prod := by
        intro m
        induction m with
        | nil => exact ⟨1, by simp⟩
        | cons j m ih =>
          obtain ⟨c₁, hc₁⟩ := hvar j
          obtain ⟨c₂, hc₂⟩ := ih
          refine ⟨c₁ * c₂, ?_⟩
          simp only [List.map_cons, List.prod_cons, map_mul, hc₁, hc₂, smul_mul_smul_comm]
      obtain ⟨c, hc⟩ := hprod ℓ
      rw [hc]
      exact hsmul _ (TwoSidedIdeal.subset_span (Or.inr (Or.inl ⟨ℓ, hℓ, hpos, rfl⟩)))
    · by_cases hev : Even (degx j)
      · have h : eulerKoszulTwist degx degΓ q (laurentPolyVar Γ degx j) = laurentPolyVar Γ degx j := by
          change Algebra.TensorProduct.map _ _
            ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j) = _
          rw [Algebra.TensorProduct.map_tmul, map_one, bulkGenerator, dite_eq_left hev,
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
          simp only [laurentPolyVar, bulkGenerator, dite_eq_left hev]
        rw [h]
        exact TwoSidedIdeal.subset_span (Or.inr (Or.inr ⟨j, hj, rfl⟩))
      · have h : eulerKoszulTwist degx degΓ q (laurentPolyVar Γ degx j) =
            ((-1 : ℂ) ^ q) • laurentPolyVar Γ degx j := by
          change Algebra.TensorProduct.map _ _
            ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j) = _
          rw [Algebra.TensorProduct.map_tmul, map_one, bulkGenerator, dite_eq_right hev,
            Algebra.TensorProduct.map_tmul, map_one, ExteriorAlgebra.map_apply_ι]
          simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, TensorProduct.tmul_smul,
            laurentPolyVar, bulkGenerator, dite_eq_right hev]
          rfl
        rw [h]
        exact hsmul _ (TwoSidedIdeal.subset_span (Or.inr (Or.inr ⟨j, hj, rfl⟩)))
  have hle : I ≤ TwoSidedIdeal.comap (eulerKoszulTwist degx degΓ q).toRingHom I := by
    rw [TwoSidedIdeal.span_le]
    exact hgen
  exact hle hx

/-- The Koszul sign algebra automorphism on `EulerStage ω degx pos n`. -/
def eulerStageTwist (degΓ : Γ →+ ℤ) (q : ℤ) (n : ℕ) :
    EulerStage ω degx pos n →ₐ[ℂ] EulerStage ω degx pos n :=
  Ideal.quotientMapₐ (novikovFiltration ω degx pos n) (eulerKoszulTwist degx degΓ q)
    (fun x hx => Ideal.mem_comap.mpr
      (eulerKoszulTwist_mem_novikovFiltration ω degx pos degΓ q n x hx))

/-- Transparent renaming of the `(n+1)`-th stage `(LaurentStage ω degx pos n)((z)) ⊗_ℂ H` of
the loop module over the `(Q, x)`-only completion. -/
abbrev LaurentLoopStage (H : Type) [AddCommGroup H] [Module ℂ H] (n : ℕ) : Type :=
  LaurentSeries (LaurentStage ω degx pos n) ⊗[ℂ] H

/-- Transparent renaming of `LaurentLoopStage ω degx pos H n`. -/
abbrev EulerLoopStage (H : Type) [AddCommGroup H] [Module ℂ H] (n : ℕ) : Type :=
  LaurentLoopStage ω degx pos H n

/-- The coefficientwise transition map on Laurent series in `z` for `EulerStage`: the linear
part of `HahnSeries.mapAlgHom` applied to `eulerStageTransition`. -/
def eulerLaurentTransition (n : ℕ) :
    LaurentSeries (EulerStage ω degx pos (n + 1)) →ₗ[ℂ] LaurentSeries (EulerStage ω degx pos n) :=
  (HahnSeries.mapAlgHom (Γ := ℤ) (eulerStageTransition ω degx pos n)).toLinearMap

/-- The transition map between stages of `EulerLoopStage`. -/
def eulerLoopTransition (H : Type) [AddCommGroup H] [Module ℂ H] (n : ℕ) :
    EulerLoopStage ω degx pos H (n + 1) →ₗ[ℂ] EulerLoopStage ω degx pos H n :=
  TensorProduct.map (eulerLaurentTransition ω degx pos n) LinearMap.id

/-- The part of `EulerLoopStage` with nonnegative powers of `z`. -/
def eulerLoopStagePositive (H : Type) [AddCommGroup H] [Module ℂ H] (n : ℕ) :
    Submodule ℂ (EulerLoopStage ω degx pos H n) :=
  Submodule.span ℂ {t | ∃ (φ : H) (f : LaurentSeries (EulerStage ω degx pos n)),
    f ∈ Nodes.Concepts.nonnegativeZCoefficientSubring (EulerStage ω degx pos n) ∧ t = f ⊗ₜ[ℂ] φ}

/-- The coefficient of `z^k` in an element of `LaurentLoopStage ω degx pos H n`. -/
def laurentLoopCoeff {H : Type} [AddCommGroup H] [Module ℂ H] (n : ℕ) (k : ℤ) :
    LaurentLoopStage ω degx pos H n →ₗ[ℂ] LaurentStage ω degx pos n ⊗[ℂ] H :=
  LinearMap.rTensor H (HahnSeries.coeff.linearMap k)

/-- Transparent renaming of `laurentLoopCoeff ω degx pos n k`: the coefficient of `z^k`,
with `EulerLoopStage` and `EulerStage` read through their aliases of `LaurentLoopStage` and
`LaurentStage`. Declared `abbrev` so the two names denote the same linear map; there is no
second coefficient extraction. -/
abbrev eulerLoopCoeff (H : Type) [AddCommGroup H] [Module ℂ H] (n : ℕ) (k : ℤ) :
    EulerLoopStage ω degx pos H n →ₗ[ℂ] EulerStage ω degx pos n ⊗[ℂ] H :=
  laurentLoopCoeff ω degx pos n k

/-- Extension of `ℂ[λ, λ⁻¹]`-valued correlators `corr` (indexed by curve classes `d : Γ₀`) to
insertions in `EulerStage ω degx pos n ⊗_ℂ H`, with Koszul signs for a homogeneous basis `φ` of `H`. -/
def eulerStageCorrelator {Γ₀ : Type} {H : Type} [AddCommGroup H] [Module ℂ H]
    {I : Type} [Fintype I] (degΓ : Γ →+ ℤ)
    (corr : ∀ m : ℕ, Γ₀ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (n : ℕ) {m : ℕ} (d : Γ₀)
    (t : Fin m → EulerStage ω degx pos n ⊗[ℂ] H) (k : Fin m → ℕ) : EulerStage ω degx pos n :=
  ∑ i : Fin m → I,
    (List.ofFn fun j : Fin m =>
      eulerStageTwist ω degx pos degΓ (∑ l : Fin m, if l < j then (deg (i l) : ℤ) else 0) n
        ((φ.baseChange (EulerStage ω degx pos n)).repr (t j) (i j))).prod *
      laurentToEulerStage ω degx pos n (corr m d (fun j => φ (i j)) k)

/-- Multiply a `ℂ[λ, λ⁻¹]`-valued cohomology class by `z^(-k₀ - 1) · g` in `EulerLoopStage`. -/
def insertLaurentClass {H : Type} [AddCommGroup H] [Module ℂ H] (n : ℕ) (k₀ : ℕ)
    (g : EulerStage ω degx pos n) :
    LaurentPolynomial ℂ ⊗[ℂ] H →ₗ[ℂ] EulerLoopStage ω degx pos H n :=
  let singleLM : EulerStage ω degx pos n →ₗ[ℂ] LaurentSeries (EulerStage ω degx pos n) :=
    { toFun := fun s => HahnSeries.single (-(k₀ : ℤ) - 1) s
      map_add' := fun a b => by ext m; simp [HahnSeries.coeff_single]
      map_smul' := fun c a => by ext m; simp [HahnSeries.coeff_single] }
  TensorProduct.map
    (singleLM.comp ((LinearMap.mulRight ℂ g).comp (laurentToEulerStage ω degx pos n).toLinearMap))
    LinearMap.id

/-- The `ℂ[λ, λ⁻¹][x]`-algebra endomorphism of `EulerPoly Γ degx` induced by a multiplicative
rescaling `Q^d ↦ Q^d · w d` with `w : Multiplicative Γ →* LaurentPolynomial ℂ`. -/
def eulerPolyShift (w : Multiplicative Γ →* LaurentPolynomial ℂ) :
    EulerPoly Γ degx →ₐ[ℂ] EulerPoly Γ degx :=
  let fMon : AddMonoidAlgebra ℂ (ℤ × Γ) →ₐ[ℂ] AddMonoidAlgebra ℂ (ℤ × Γ) :=
    AddMonoidAlgebra.lift ℂ (AddMonoidAlgebra ℂ (ℤ × Γ)) (ℤ × Γ)
      ((AddMonoidAlgebra.of ℂ (ℤ × Γ)) *
        (((AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ Γ) :
            AddMonoidAlgebra ℂ ℤ →* AddMonoidAlgebra ℂ (ℤ × Γ)).comp w).comp
          (AddMonoidHom.toMultiplicative (AddMonoidHom.snd ℤ Γ))))
  Algebra.TensorProduct.map fMon (AlgHom.id ℂ _)

theorem eulerPolyShift_mem_novikovFiltration (w : Multiplicative Γ →* LaurentPolynomial ℂ)
    (n : ℕ) (x : EulerPoly Γ degx) (hx : x ∈ novikovFiltration ω degx pos n) :
    eulerPolyShift degx w x ∈ novikovFiltration ω degx pos n := by
  set I := TwoSidedIdeal.span (novikovFiltrationGenerators ω degx pos (n + 1)) with hI
  have hvar : ∀ j : J, eulerPolyShift degx w (laurentPolyVar Γ degx j) =
      laurentPolyVar Γ degx j := by
    intro j
    change Algebra.TensorProduct.map _ (AlgHom.id ℂ _)
      ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j) = _
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    rfl
  have hgen : ∀ p ∈ novikovFiltrationGenerators ω degx pos (n + 1),
      eulerPolyShift degx w p ∈ I := by
    rintro p (⟨d, hd, rfl⟩ | ⟨ℓ, hℓ, hpos, rfl⟩ | ⟨j, hj, rfl⟩)
    · have h : eulerPolyShift degx w (laurentPolyMonomial Γ degx 0 d) =
          laurentPolyMonomial Γ degx 0 d *
            laurentToEulerPoly Γ degx (w (Multiplicative.ofAdd d)) := by
        change Algebra.TensorProduct.map _ (AlgHom.id ℂ _)
          (AddMonoidAlgebra.single (0, d) (1 : ℂ) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx)) = _
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AddMonoidAlgebra.lift_single]
        simp only [one_smul]
        have hmul :
            (AddMonoidAlgebra.single (0, d) (1 : ℂ) ⊗ₜ[ℂ]
                (1 : BulkSuperPolynomialAlgebra ℂ degx) :
              AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx) *
            (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ Γ)
                (w (Multiplicative.ofAdd d)) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx)) =
            (AddMonoidAlgebra.single (0, d) (1 : ℂ) *
              AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.inl ℤ Γ)
                (w (Multiplicative.ofAdd d))) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        exact hmul.symm
      rw [h]
      exact I.mul_mem_right _ _ (TwoSidedIdeal.subset_span (Or.inl ⟨d, hd, rfl⟩))
    · have hprod : ∀ m : List J, eulerPolyShift degx w (m.map (laurentPolyVar Γ degx)).prod =
          (m.map (laurentPolyVar Γ degx)).prod := by
        intro m
        induction m with
        | nil => simp
        | cons j m ih => rw [List.map_cons, List.prod_cons, map_mul, hvar j, ih]
      rw [hprod ℓ]
      exact TwoSidedIdeal.subset_span (Or.inr (Or.inl ⟨ℓ, hℓ, hpos, rfl⟩))
    · change eulerPolyShift degx w (laurentPolyVar Γ degx j) ∈ I
      rw [hvar j]
      exact TwoSidedIdeal.subset_span (Or.inr (Or.inr ⟨j, hj, rfl⟩))
  have hle : I ≤ TwoSidedIdeal.comap (eulerPolyShift degx w).toRingHom I := by
    rw [TwoSidedIdeal.span_le]
    exact hgen
  exact hle hx

/-- The induced stage endomorphism `Q^d ↦ Q^d · w d` on `EulerStage ω degx pos n`. -/
def eulerStageShift (w : Multiplicative Γ →* LaurentPolynomial ℂ) (n : ℕ) :
    EulerStage ω degx pos n →ₐ[ℂ] EulerStage ω degx pos n :=
  Ideal.Quotient.liftₐ (novikovFiltration ω degx pos n)
    ((Ideal.Quotient.mkₐ ℂ (novikovFiltration ω degx pos n)).comp (eulerPolyShift degx w))
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr
      (eulerPolyShift_mem_novikovFiltration ω degx pos w n x hx))

/-- The induced map on `EulerLoopStage` applying `eulerStageShift w n` coefficientwise in `z`. -/
def eulerLoopShift (H : Type) [AddCommGroup H] [Module ℂ H]
    (w : Multiplicative Γ →* LaurentPolynomial ℂ) (n : ℕ) :
    EulerLoopStage ω degx pos H n →ₗ[ℂ] EulerLoopStage ω degx pos H n :=
  TensorProduct.map
    { toFun := fun f => f.map (eulerStageShift ω degx pos w n)
      map_add' := fun f g => by ext k; simp
      map_smul' := fun c f => by ext k; simp }
    LinearMap.id

/-- The `ℂ`-algebra homomorphism on `EulerPoly` induced by an additive monoid homomorphism
`f : Γ₁ →+ Γ₂` on the Novikov monoid. -/
def eulerPolyMapMonoid {Γ₁ Γ₂ : Type} [AddCommMonoid Γ₁] [AddCommMonoid Γ₂]
    (f : Γ₁ →+ Γ₂) : EulerPoly Γ₁ degx →ₐ[ℂ] EulerPoly Γ₂ degx :=
  Algebra.TensorProduct.map
    (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.prodMap (AddMonoidHom.id ℤ) f))
    (AlgHom.id ℂ _)

theorem eulerPolyMapMonoid_mem_novikovFiltration {Γ₁ Γ₂ : Type} [AddCommMonoid Γ₁]
    [AddCommMonoid Γ₂] (ω₁ : Γ₁ → ℝ) (ω₂ : Γ₂ → ℝ) (f : Γ₁ →+ Γ₂)
    (hf : ∀ d, ω₁ d ≤ ω₂ (f d)) (n : ℕ) (x : EulerPoly Γ₁ degx)
    (hx : x ∈ novikovFiltration ω₁ degx pos n) :
    eulerPolyMapMonoid degx f x ∈ novikovFiltration ω₂ degx pos n := by
  set I := TwoSidedIdeal.span (novikovFiltrationGenerators ω₂ degx pos (n + 1)) with hI
  have hvar : ∀ j : J, eulerPolyMapMonoid degx f (laurentPolyVar Γ₁ degx j) =
      laurentPolyVar Γ₂ degx j := by
    intro j
    change Algebra.TensorProduct.map _ (AlgHom.id ℂ _)
      ((1 : AddMonoidAlgebra ℂ (ℤ × Γ₁)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j) = _
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    rfl
  have hgen : ∀ p ∈ novikovFiltrationGenerators ω₁ degx pos (n + 1),
      eulerPolyMapMonoid degx f p ∈ I := by
    rintro p (⟨d, hd, rfl⟩ | ⟨ℓ, hℓ, hpos, rfl⟩ | ⟨j, hj, rfl⟩)
    · have h : eulerPolyMapMonoid degx f (laurentPolyMonomial Γ₁ degx 0 d) =
          laurentPolyMonomial Γ₂ degx 0 (f d) := by
        change Algebra.TensorProduct.map _ (AlgHom.id ℂ _)
          (AddMonoidAlgebra.single (0, d) (1 : ℂ) ⊗ₜ[ℂ] (1 : BulkSuperPolynomialAlgebra ℂ degx)) = _
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
        rfl
      rw [h]
      exact TwoSidedIdeal.subset_span (Or.inl ⟨f d, le_trans hd (hf d), rfl⟩)
    · have hprod : ∀ m : List J, eulerPolyMapMonoid degx f (m.map (laurentPolyVar Γ₁ degx)).prod =
          (m.map (laurentPolyVar Γ₂ degx)).prod := by
        intro m
        induction m with
        | nil => simp
        | cons j m ih => rw [List.map_cons, List.prod_cons, map_mul, hvar j, ih]; rfl
      rw [hprod ℓ]
      exact TwoSidedIdeal.subset_span (Or.inr (Or.inl ⟨ℓ, hℓ, hpos, rfl⟩))
    · change eulerPolyMapMonoid degx f (laurentPolyVar Γ₁ degx j) ∈ I
      rw [hvar j]
      exact TwoSidedIdeal.subset_span (Or.inr (Or.inr ⟨j, hj, rfl⟩))
  have hle : TwoSidedIdeal.span (novikovFiltrationGenerators ω₁ degx pos (n + 1)) ≤
      TwoSidedIdeal.comap (eulerPolyMapMonoid degx f).toRingHom I := by
    rw [TwoSidedIdeal.span_le]
    exact hgen
  exact hle hx

/-- The induced stage map `EulerStage ω₁ →ₐ[ℂ] EulerStage ω₂` for an energy-nondecreasing
homomorphism `f : Γ₁ →+ Γ₂`. -/
def eulerStageMapMonoid {Γ₁ Γ₂ : Type} [AddCommMonoid Γ₁] [AddCommMonoid Γ₂]
    (ω₁ : Γ₁ → ℝ) (ω₂ : Γ₂ → ℝ) (f : Γ₁ →+ Γ₂) (hf : ∀ d, ω₁ d ≤ ω₂ (f d)) (n : ℕ) :
    EulerStage ω₁ degx pos n →ₐ[ℂ] EulerStage ω₂ degx pos n :=
  Ideal.Quotient.liftₐ (novikovFiltration ω₁ degx pos n)
    ((Ideal.Quotient.mkₐ ℂ (novikovFiltration ω₂ degx pos n)).comp (eulerPolyMapMonoid degx f))
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr
      (eulerPolyMapMonoid_mem_novikovFiltration degx pos ω₁ ω₂ f hf n x hx))

/-- The induced map on `EulerLoopStage` for an energy-nondecreasing homomorphism `f : Γ₁ →+ Γ₂`. -/
def eulerLoopMapMonoid {Γ₁ Γ₂ : Type} [AddCommMonoid Γ₁] [AddCommMonoid Γ₂]
    (ω₁ : Γ₁ → ℝ) (ω₂ : Γ₂ → ℝ) (H : Type) [AddCommGroup H] [Module ℂ H]
    (f : Γ₁ →+ Γ₂) (hf : ∀ d, ω₁ d ≤ ω₂ (f d)) (n : ℕ) :
    EulerLoopStage ω₁ degx pos H n →ₗ[ℂ] EulerLoopStage ω₂ degx pos H n :=
  TensorProduct.map
    { toFun := fun s => s.map (eulerStageMapMonoid degx pos ω₁ ω₂ f hf n)
      map_add' := fun s₁ s₂ => by ext k; simp
      map_smul' := fun c s => by ext k; simp }
    LinearMap.id

end HodgeAtoms.QRR
