module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficientLevel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_embedding
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degreewise_completion_alg_hom
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_poly_map.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower.api

public section

open CategoryTheory
open scoped TensorProduct DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

/-- The degreewise completion map sends a homogeneous class to its image in the same degree. -/
theorem degreewiseCompletionAlgHom_apply_of
    {R : Type} [CommRing R]
    {P₁ : Type} [Ring P₁] [Algebra R P₁]
    {G₁ : ℤ → Submodule R P₁}
    {K₁ : ∀ w : ℤ, ℕ → Submodule R (G₁ w)} {J₁ : ℕ → Ideal P₁}
    {alg_mem₁ : ∀ a : R, algebraMap R P₁ a ∈ G₁ 0}
    {hmul₁ : ∀ a b (x : G₁ a) (y : G₁ b), (x : P₁) * (y : P₁) ∈ G₁ (a + b)}
    (d₁ : QuotientComponentProductData G₁ K₁ J₁ alg_mem₁ hmul₁)
    {P₂ : Type} [Ring P₂] [Algebra R P₂]
    {G₂ : ℤ → Submodule R P₂}
    {K₂ : ∀ w : ℤ, ℕ → Submodule R (G₂ w)} {J₂ : ℕ → Ideal P₂}
    {alg_mem₂ : ∀ a : R, algebraMap R P₂ a ∈ G₂ 0}
    {hmul₂ : ∀ a b (x : G₂ a) (y : G₂ b), (x : P₂) * (y : P₂) ∈ G₂ (a + b)}
    (d₂ : QuotientComponentProductData G₂ K₂ J₂ alg_mem₂ hmul₂)
    (f : ∀ w : ℤ, (d₁.quotientTower w).lim →ₗ[R] (d₂.quotientTower w).lim)
    (hscalar : ∀ c : R, f 0 (d₁.scalarSequence c) = d₂.scalarSequence c)
    (hmul : ∀ (u v : ℤ) (x : (d₁.quotientTower u).lim) (y : (d₁.quotientTower v).lim),
      f (u + v) (d₁.coordinatewiseProduct u v x y) =
        d₂.coordinatewiseProduct u v (f u x) (f v y))
    (w : ℤ) (x : (d₁.quotientTower w).lim) :
    (degreewiseCompletionAlgHom d₁ d₂ f hscalar hmul).hom (degreewiseCompletionOf d₁ w x) =
      degreewiseCompletionOf d₂ w (f w x) := by
  letI : ∀ w : ℤ, AddCommGroup ↥((d₁.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  letI : ∀ w : ℤ, AddCommGroup ↥((d₂.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  change DirectSum.toModule R ℤ _
    (fun w => (DirectSum.lof R ℤ (fun j => ↥((d₂.quotientTower j).lim)) w).comp (f w))
    (DirectSum.lof R ℤ (fun j => ↥((d₁.quotientTower j).lim)) w x) =
    DirectSum.lof R ℤ (fun j => ↥((d₂.quotientTower j).lim)) w (f w x)
  rw [DirectSum.toModule_lof, LinearMap.comp_apply]

/-- The polynomial substitution moves the coefficient at `(c, mb)` to the coefficient at
`(π c, mb)` in Laurent degree `ν c`, and nothing else reaches that position. -/
theorem coneTensorCoefficient_coneToLaurentPolyMap
    (R : Type) [CommRing R]
    (M_src M_tgt : Type) [AddCommMonoid M_src] [AddCommMonoid M_tgt]
    (π : M_src →+ M_tgt) (ν : M_src →+ ℤ)
    (hinj : Function.Injective (fun c => (π c, ν c)))
    (d : {a : ℕ // 0 < a} → ℕ)
    (q : M_tgt) (k : ℤ) (mb : BulkIndex[d]) (j : ℕ)
    (p : (Polynomial R ⊗[R] AddMonoidAlgebra R M_src) ⊗[R] BulkPoly[R, d]) :
    letI : Ring BulkPoly[R, d] := Algebra.TensorProduct.instRing
    letI : Algebra R BulkPoly[R, d] := Algebra.TensorProduct.instAlgebra
    (∀ c, π c = q → ν c = k →
      ((coneTensorCoefficient (S := LaurentPolynomial (Polynomial R)) d q mb
        (coneToLaurentPolyMap R π ν BulkPoly[R, d] p)).coeff k).coeff j =
      (coneTensorCoefficient (S := Polynomial R) d c mb p).coeff j) ∧
    ((∀ c, π c = q → ν c ≠ k) →
      ((coneTensorCoefficient (S := LaurentPolynomial (Polynomial R)) d q mb
        (coneToLaurentPolyMap R π ν BulkPoly[R, d] p)).coeff k).coeff j = 0) := by
  classical
  let : Ring BulkPoly[R, d] := Algebra.TensorProduct.instRing
  let : Algebra R BulkPoly[R, d] := Algebra.TensorProduct.instAlgebra
  let B : Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
    (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra
  let A := ((Polynomial.basisMonomials R).tensorProduct
    (AddMonoidAlgebra.basis M_src R)).tensorProduct B
  have coeff_tmul {U : Type} [AddCommGroup U] [Module R U]
      {M : Type} [AddCommMonoid M] (c : M) (mb : BulkIndex[d])
      (p : U) (m : AddMonoidAlgebra R M) (b : BulkPoly[R, d]) :
      coneTensorCoefficient d c mb ((p ⊗ₜ[R] m) ⊗ₜ[R] b) =
        (B.repr b mb) • (m.coeff c • p) := by
    simp [coneTensorCoefficient, B, TensorProduct.map_tmul]
  let laurentCoeff : LaurentPolynomial (Polynomial R) →ₗ[R] Polynomial R :=
    (Finsupp.lapply k).comp (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
  let left := (Polynomial.lcoeff R j).comp
    (laurentCoeff.comp ((coneTensorCoefficient d q mb).comp
      (coneToLaurentPolyMap R π ν BulkPoly[R, d]).toLinearMap))
  have hbasis (i : ℕ) (c' : M_src) (mb' : BulkIndex[d]) :
      left (A ((i, c'), mb')) =
        (B.repr (B mb') mb • (if π c' = q then (1 : R) else 0) •
          (if ν c' = k then Polynomial.basisMonomials R i else 0)).coeff j := by
    change (laurentCoeff (coneTensorCoefficient d q mb
      (coneToLaurentPolyMap R π ν BulkPoly[R, d] (A ((i, c'), mb'))))).coeff j = _
    simp only [A, Module.Basis.tensorProduct_apply, AddMonoidAlgebra.basis_apply,
      coneToLaurentPolyMap_tmul_single, coeff_tmul, ← LaurentPolynomial.single_eq_C_mul_T]
    rw [map_smul, map_smul]
    congr 2
    have h1 : (AddMonoidAlgebra.single (π c') (1 : R)).coeff q =
        if π c' = q then (1 : R) else 0 := by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have h2 : laurentCoeff (AddMonoidAlgebra.single (ν c') (Polynomial.basisMonomials R i)) =
        if ν c' = k then Polynomial.basisMonomials R i else 0 := by
      change (AddMonoidAlgebra.single (ν c') (Polynomial.basisMonomials R i)).coeff k = _
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [h1, h2]
  have hsrc (c : M_src) (i : ℕ) (c' : M_src) (mb' : BulkIndex[d]) :
      (coneTensorCoefficient (S := Polynomial R) d c mb (A ((i, c'), mb'))) =
        B.repr (B mb') mb • (if c' = c then (1 : R) else 0) • Polynomial.basisMonomials R i := by
    simp only [A, Module.Basis.tensorProduct_apply, AddMonoidAlgebra.basis_apply, coeff_tmul]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  constructor
  · intro c hπ hν
    suffices h : left = (Polynomial.lcoeff R j).comp (coneTensorCoefficient d c mb) from
      LinearMap.congr_fun h p
    apply A.ext
    rintro ⟨⟨i, c'⟩, mb'⟩
    rw [hbasis, LinearMap.comp_apply, hsrc]
    change _ = (B.repr (B mb') mb • (if c' = c then (1 : R) else 0) •
      Polynomial.basisMonomials R i).coeff j
    congr 2
    by_cases hc : c' = c
    · subst c'
      simp [hπ, hν]
    · have hne : ¬(π c' = q ∧ ν c' = k) := fun h =>
        hc (hinj (Prod.ext (h.1.trans hπ.symm) (h.2.trans hν.symm)))
      by_cases h1 : π c' = q
      · rw [ite_eq_right (fun h2 : ν c' = k => hne ⟨h1, h2⟩), ite_eq_right hc]
        simp
      · rw [ite_eq_right h1, ite_eq_right hc]
        simp
  · intro hno
    suffices h : left = 0 from LinearMap.congr_fun h p
    apply A.ext
    rintro ⟨⟨i, c'⟩, mb'⟩
    rw [hbasis, LinearMap.zero_apply]
    by_cases h1 : π c' = q
    · rw [ite_eq_right (hno c' h1)]
      simp
    · rw [ite_eq_right h1]
      simp

/-- A representative of a homogeneous class at one level also represents it at every lower
level. -/
theorem degreewiseCompletion_rep_of_le
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (Q : QuotientComponentProductData G K J alg_mem hmul) (w : ℤ)
    (x : (Q.quotientTower w).lim) {n N : ℕ} (hnN : n ≤ N) (a : G w)
    (ha : TauCeti.ModuleTower.quotientsObjEquiv (K w) (Q.kernel_antitone w) N (x.val N) =
      Submodule.Quotient.mk a) :
    TauCeti.ModuleTower.quotientsObjEquiv (K w) (Q.kernel_antitone w) n (x.val n) =
      Submodule.Quotient.mk a := by
  have hx : x.val N = TauCeti.ModuleTower.quotientsπ (K w) (Q.kernel_antitone w) N a := by
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K w) (Q.kernel_antitone w) N).injective
    rw [ha, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
  have h := TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le
    (J := K w) (hJ := Q.kernel_antitone w) (x := x) (b := a) hnN
    (hx.symm.trans (TauCeti.ModuleTower.limπ_apply _ N x).symm)
  have h' := h.trans (TauCeti.ModuleTower.limπ_apply _ n x)
  exact (congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K w) (Q.kernel_antitone w) n)
    h'.symm).trans (TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ _ _ _ _)

/-- A level lift of a homogeneous class is read on any representative taken at a level at
least the level of the lift. -/
theorem degreewiseCompletionLevelLift_of_rep
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (Q : QuotientComponentProductData G K J alg_mem hmul)
    {T : Type} [AddCommGroup T] [Module R T] (n : ℕ) (f : P →ₗ[R] T) (hf : ∀ y ∈ J n, f y = 0)
    (w : ℤ) (x : (Q.quotientTower w).lim) {N : ℕ} (hnN : n ≤ N) (a : G w)
    (ha : TauCeti.ModuleTower.quotientsObjEquiv (K w) (Q.kernel_antitone w) N (x.val N) =
      Submodule.Quotient.mk a) :
    degreewiseCompletionLevelLift Q n f hf (degreewiseCompletionOf Q w x) = f a.1 :=
  degreewiseCompletionLevelLift_of Q n f hf w x a
    (degreewiseCompletion_rep_of_le Q w x hnN a ha)

/-- The cone-to-Laurent embedding reads the source coefficient at `(c, mb)` as the target
coefficient at `(π c, mb)` in Laurent degree `ν c`, and every other target coefficient of an
embedded element vanishes. -/
theorem coneToLaurentEmbedding_coefficient
    (R : Type) [CommRing R]
    (degZ : ℤ) (hdegZ : 0 < degZ)
    (degA : ℤ) (hdegA : degA < 0)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ w (p : Polynomial R), p ∈ GPoly w ↔ ∀ j : ℕ, p.coeff j ≠ 0 → (j : ℤ) * degZ = w)
    (M_src : Type) [AddCommMonoid M_src]
    (degSrc : M_src →+ ℤ) (wtSrc : M_src →+ ℝ)
    (M_tgt : Type) [AddCommMonoid M_tgt]
    (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (src : ConeBulkCompletionData R (Polynomial R) GPoly M_src degSrc wtSrc d)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (hfin_tgt : ∀ B : ℝ, ({q : M_tgt | wtTgt q < B}).Finite)
    (π : M_src →+ M_tgt) (ν : M_src →+ ℤ)
    (hinj : Function.Injective (fun c => (π c, ν c)))
    (hdeg : ∀ c : M_src, degTgt (π c) + ν c * degA = degSrc c)
    (hcutoff : ∀ (w : ℤ) (N M : ℕ), ∃ K : ℕ,
      ∀ (j : ℕ) (c : M_src) (mb : BulkIndex[d]),
        (j : ℤ) * degZ + degSrc c + (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w →
        ((∀ a : EvenIdx[d],
            (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
         (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        wtTgt (π c) < ((N + 1 : ℕ) : ℝ) →
        ν c < (M : ℤ) →
        wtSrc c < ((K + 1 : ℕ) : ℝ))
    (x : src.algebra) (y : degreewiseBulkCoordinateCompletion src.quotData) (hy : HEq x y)
    (y' : degreewiseBulkCoordinateCompletion tgt.quotData)
    (hy' : HEq ((coneToLaurentEmbedding R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly
      M_src degSrc wtSrc M_tgt degTgt wtTgt src tgt hfin_tgt π ν hinj hdeg hcutoff).1.hom x) y')
    (q : M_tgt) (mb : BulkIndex[d]) (j : ℕ) (k : ℤ) :
    (∀ c, π c = q → ν c = k →
      laur.coefficient j k (coneBulkCoefficient tgt q mb y') =
        (coneBulkCoefficient src c mb y).coeff j) ∧
    ((∀ c, π c = q → ν c ≠ k) →
      laur.coefficient j k (coneBulkCoefficient tgt q mb y') = 0) := by
  classical
  have hext := coneToLaurentExtension R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly
    M_src degSrc wtSrc M_tgt degTgt wtTgt src tgt hfin_tgt π ν hdeg hcutoff
  have hspec := Classical.choose_spec hext
  have hmap : y' = (degreewiseCompletionAlgHom src.quotData tgt.quotData (Classical.choose hext)
      hspec.1 hspec.2.1).hom y := by
    apply eq_of_heq
    refine hy'.symm.trans ?_
    clear hy'
    cases src
    cases tgt
    subst_vars
    unfold coneToLaurentEmbedding
    rfl
  subst hmap
  clear hy hy'
  induction y using degreewiseCompletion_induction src.quotData with
  | h0 => simp
  | hadd a b ha hb =>
    constructor
    · intro c hπ hν
      rw [map_add, map_add, map_add, map_add, Polynomial.coeff_add, ha.1 c hπ hν, hb.1 c hπ hν]
    · intro hno
      rw [map_add, map_add, map_add, ha.2 hno, hb.2 hno, add_zero]
  | hof w u =>
    rw [degreewiseCompletionAlgHom_apply_of]
    let N := coneBulkCoefficientLevel wtTgt q mb + 1
    have hfloor : Nat.floor (max 0 (wtTgt q)) ≤ coneBulkCoefficientLevel wtTgt q mb :=
      le_max_left _ _
    have hq : wtTgt q < ((N + 1 : ℕ) : ℝ) := by
      refine lt_of_le_of_lt (le_max_right 0 (wtTgt q)) ?_
      refine lt_of_lt_of_le (Nat.lt_floor_add_one _) ?_
      exact_mod_cast (show Nat.floor (max 0 (wtTgt q)) + 1 ≤ N + 1 by omega)
    have heven (a : EvenIdx[d]) (ha : mb.1 a ≠ 0) :
        a.1.1 + 1 ≤ coneBulkCoefficientLevel wtTgt q mb ∧
          mb.1 a + 1 ≤ coneBulkCoefficientLevel wtTgt q mb := by
      have h1 : max a.1.1 (mb.1 a) ≤ mb.1.support.sup (fun a => max a.1.1 (mb.1 a)) :=
        Finset.le_sup (f := fun a : EvenIdx[d] => max a.1.1 (mb.1 a)) (Finsupp.mem_support_iff.mpr ha)
      have h2 : mb.1.support.sup (fun a => max a.1.1 (mb.1 a)) + 1 ≤
          coneBulkCoefficientLevel wtTgt q mb :=
        le_trans (Nat.add_le_add_right (le_max_left _ _) 1) (le_max_right _ _)
      omega
    have hodd (a : OddIdx[d]) (ha : a ∈ mb.2) :
        a.1.1 + 1 ≤ coneBulkCoefficientLevel wtTgt q mb := by
      have h1 : a.1.1 ≤ mb.2.sup (fun a => a.1.1) := Finset.le_sup (f := fun a : OddIdx[d] => a.1.1) ha
      have h2 : mb.2.sup (fun a => a.1.1) + 1 ≤ coneBulkCoefficientLevel wtTgt q mb :=
        le_trans (Nat.add_le_add_right (le_max_right _ _) 1) (le_max_right _ _)
      omega
    have hb : (∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
          (N + 1 < a.1.1 → mb.1 a = 0)) ∧ (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N) := by
      refine ⟨fun a => ⟨fun _ => ?_, fun h => ?_⟩, fun a ha => ⟨?_, by omega⟩⟩
      · by_cases h0 : mb.1 a = 0
        · omega
        · have := (heven a h0).2
          omega
      · by_contra h0
        have := (heven a h0).1
        omega
      · have := hodd a ha
        omega
    obtain ⟨K₀, hK⟩ := hspec.2.2 w N j k q mb hq hb
    have key (c : M_src) :
        ∃ (a : src.grading w) (b : tgt.grading w),
          coneBulkCoefficient src c mb (degreewiseCompletionOf src.quotData w u) =
            coneTensorCoefficient d c mb a.1 ∧
          coneBulkCoefficient tgt q mb (degreewiseCompletionOf tgt.quotData w
              (Classical.choose hext w u)) = coneTensorCoefficient d q mb b.1 ∧
          laur.coefficient j k (coneTensorCoefficient d q mb b.1) =
            letI : Ring BulkPoly[R, d] := Algebra.TensorProduct.instRing
            letI : Algebra R BulkPoly[R, d] := Algebra.TensorProduct.instAlgebra
            ((coneTensorCoefficient (S := LaurentPolynomial (Polynomial R)) d q mb
              (coneToLaurentPolyMap R π ν BulkPoly[R, d] a.1)).coeff k).coeff j := by
      let M := max K₀ (coneBulkCoefficientLevel wtSrc c mb)
      obtain ⟨a, ha⟩ := degreewiseCompletion_exists_rep src.quotData M w u
      obtain ⟨b, hb'⟩ := degreewiseCompletion_exists_rep tgt.quotData N w
        (Classical.choose hext w u)
      have h1 : coneBulkCoefficient src c mb (degreewiseCompletionOf src.quotData w u) =
          coneTensorCoefficient d c mb a.1 := by
        rw [coneBulkCoefficient_eq_levelLift]
        exact degreewiseCompletionLevelLift_of_rep src.quotData _ _ _ w u (le_max_right _ _) a ha
      have h2 : coneBulkCoefficient tgt q mb (degreewiseCompletionOf tgt.quotData w
          (Classical.choose hext w u)) = coneTensorCoefficient d q mb b.1 := by
        rw [coneBulkCoefficient_eq_levelLift]
        exact degreewiseCompletionLevelLift_of_rep tgt.quotData _ _ _ w _ (Nat.le_succ _) b hb'
      have haK := degreewiseCompletion_rep_of_le src.quotData w u
        (show K₀ ≤ M from le_max_left _ _) a ha
      refine ⟨a, b, h1, h2, ?_⟩
      refine hK (src.quotData.quotientTowerLimEquiv w u) a b ?_ ?_
      · rw [HodgeAtoms.QuotientComponentProductData.quotientTowerLimEquiv_apply]
        exact haK
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply,
          HodgeAtoms.QuotientComponentProductData.quotientTowerLimEquiv_apply]
        exact hb'
    constructor
    · intro c hπ hν
      obtain ⟨a, b, h1, h2, h3⟩ := key c
      rw [h1, h2, h3]
      exact (coneTensorCoefficient_coneToLaurentPolyMap R M_src M_tgt π ν hinj d q k mb j a.1).1
        c hπ hν
    · intro hno
      obtain ⟨a, b, _, h2, h3⟩ := key 0
      rw [h2, h3]
      exact (coneTensorCoefficient_coneToLaurentPolyMap R M_src M_tgt π ν hinj d q k mb j a.1).2 hno

end HodgeAtoms.BlowupCoefficientRings
