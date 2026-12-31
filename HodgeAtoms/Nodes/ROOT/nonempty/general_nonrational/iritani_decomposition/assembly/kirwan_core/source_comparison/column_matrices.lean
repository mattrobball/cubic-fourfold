module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.ring_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.chamber_laurent
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api

/-!
The matrices over the completed cone-bulk ring whose columns are given families of elements of the
three Fourier targets.
-/

public section

open scoped DirectSum BigOperators TensorProduct
open HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

set_option cleanup.letToHave false

namespace HodgeAtoms

local notation "Idx[" d "]" =>
  (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
local notation "expo[" enum "," ν "]" =>
  (Prod.fst ν).sum (fun n m => Finsupp.single (enum n.val) m) +
    ∑ n ∈ (Prod.snd ν), Finsupp.single (enum n.val) 1
local notation "sgn[" θ "," enum "," ν "]" =>
  bulkKoszulSign θ ((Finset.sort (Prod.snd ν)).map fun n => enum n.val).get

/-- An element of the Fourier target of the blowup chamber gives a column over the completed
cone-bulk ring: its entries are the coordinates of the coefficients at the only chamber exponent
over a given one, and the column is the expansion of the element after the substitution of the
exceptional variable. -/
theorem exists_coneBulk_column_of_chamberPiece {du : ℤ} (hdu : du < 0)
    (laur : LaurentGradedCompletionData ℂ 2 du) {A F J M K : Type} [AddCommGroup A]
    [TopologicalSpace F] [Fintype K] [LinearOrder J] [AddCommMonoid M] {degM : M →+ ℤ}
    {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ} (hfin : ∀ B : ℝ, {β | wt β < B}.Finite)
    (s : ℕ) (hs : s ≠ 0) (C D : A × (Fin 3 → ℤ) → Prop)
    (hsub : ∀ x, C x → D ((blowupSubstitutionCoordinates A s).1 x)) (hD : ∀ x, D x → x.2 2 = 0)
    (wtL : A × (Fin 3 → ℤ) → ℤ)
    (hwt : ∀ x, wtL ((blowupSubstitutionCoordinates A s).1 x) +
      (blowupSubstitutionCoordinates A s).2 x * du = wtL x) (θ : J → ℤ) (w : ℤ)
    (val : M → A × (Fin 3 → ℤ)) (hvalD : ∀ β, D (val β)) (hval : ∀ β, wtL (val β) = degM β)
    (enum : {n : ℕ // 0 < n} ≃ J) (hθ : ∀ n, θ (enum n) = 2 - (d n : ℤ))
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing F ℂ)) (deg : K → ℕ)
    (hb : ∀ i, ∃ α, b i = DirectSum.of _ (deg i) α)
    (v : fourierTargetPositivePiece F (A × (Fin 3 → ℤ)) J (fun l => C l.1 ∧ l.2 = 0)
      (fun l => wtL l.1) θ w) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ data : ConeBulkCompletionData ℂ laur.carrier laur.grading M degM wt d,
      ∃ x : K → degreewiseBulkCoordinateCompletion data.quotData,
        (∀ i β (ν : Idx[d]) z k,
          laur.presentation.coefficient z k (coneBulkCoefficient data β ν (x i)) =
            sgn[θ, enum, ν] • b.repr ((if (s : ℤ) ∣ k then
              v.val (((val β).1, ![(val β).2 0, (val β).2 1 - k / s, k / s]), 0) (expo[enum, ν])
                else 0).coeff z) i) ∧
        ∀ aT : ((A × (Fin 3 → ℤ)) × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ),
          FourierCoefficientReindex (fun l : (A × (Fin 3 → ℤ)) × ℤ =>
            ((blowupSubstitutionCoordinates A s).1 l.1, (blowupSubstitutionCoordinates A s).2 l.1))
            v.val aT →
          ∀ β (ν : Idx[d]) z k, (aT (val β, k) (expo[enum, ν])).coeff z =
            sgn[θ, enum, ν] •
              ∑ i, laur.presentation.coefficient z k (coneBulkCoefficient data β ν (x i)) • b i := by
  let _ : CommRing laur.carrier := laur.commRing
  let _ : Algebra ℂ laur.carrier := laur.algebra
  intro data
  obtain ⟨a, ha, hav⟩ := exists_laurentPiece_of_chamberPiece s hs {x | C x} {x | D x} hsub hD wtL hdu hwt θ w v
  obtain ⟨x, hx1, hx2⟩ := exists_coneBulk_column_of_target hdu laur hfin (fun l => D l.1) wtL θ w
    val hval enum hθ b deg hb a data
  refine ⟨x, fun i β ν z k => ?_, fun aT haT β ν z k => ?_⟩
  · refine (hx1 i β ν z k).trans ?_
    rw [hav _ (hvalD β)]
  · rw [fourierCoefficientReindex_unique haT ha]
    exact hx2 β ν z k

/-- Families of elements of the three Fourier targets, indexed by the basis of the source, are the
columns of two matrices over the completed cone-bulk ring. The first matrix is the expansion of the
elements of the blowup target after the substitution of the exceptional variable, and the second
one collects the base target and the center targets. -/
theorem exists_fourierMatrices_of_columns {du : ℤ} (hdu : du < 0)
    (laur : LaurentGradedCompletionData ℂ 2 du) {A FT FX FC J M IX IZ : Type} {n : ℕ}
    [AddCommGroup A] [TopologicalSpace FT] [TopologicalSpace FX] [TopologicalSpace FC]
    [Fintype IX] [Fintype IZ] [LinearOrder J] [AddCommMonoid M] {degM : M →+ ℤ}
    {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ} (hfin : ∀ B : ℝ, {β | wt β < B}.Finite)
    (s : ℕ) (hs : s ≠ 0) (C D : A × (Fin 3 → ℤ) → Prop)
    (hsub : ∀ x, C x → D ((blowupSubstitutionCoordinates A s).1 x)) (hD : ∀ x, D x → x.2 2 = 0)
    (wtL : A × (Fin 3 → ℤ) → ℤ)
    (hwt : ∀ x, wtL ((blowupSubstitutionCoordinates A s).1 x) +
      (blowupSubstitutionCoordinates A s).2 x * du = wtL x) (θ : J → ℤ)
    (val : M → A × (Fin 3 → ℤ)) (hvalD : ∀ β, D (val β)) (hval : ∀ β, wtL (val β) = degM β)
    (enum : {n : ℕ // 0 < n} ≃ J) (hθ : ∀ n, θ (enum n) = 2 - (d n : ℤ))
    (ex : Idx[d] → J →₀ ℕ) (hex : ∀ ν, ex ν = expo[enum, ν])
    (sg : Idx[d] → ℤ) (hsg : ∀ ν, sg ν = sgn[θ, enum, ν])
    (bT : Module.Basis (IX ⊕ Fin n × IZ) ℂ (OrdinaryCohomologyRing FT ℂ))
    (degT : IX ⊕ Fin n × IZ → ℕ) (hbT : ∀ i, ∃ α, bT i = DirectSum.of _ (degT i) α)
    (bX : Module.Basis IX ℂ (OrdinaryCohomologyRing FX ℂ)) (degX : IX → ℕ)
    (hbX : ∀ i, ∃ α, bX i = DirectSum.of _ (degX i) α)
    (bC : Module.Basis IZ ℂ (OrdinaryCohomologyRing FC ℂ)) (degC : IZ → ℕ)
    (hbC : ∀ i, ∃ α, bC i = DirectSum.of _ (degC i) α)
    (φX : IX → OrdinaryCohomologyRing FX ℂ) (hφX : ∀ i, bX i = φX i)
    (φC : IZ → OrdinaryCohomologyRing FC ℂ) (hφC : ∀ i, bC i = φC i)
    (cX : OrdinaryCohomologyRing FX ℂ → IX → ℂ) (hcX : ∀ y i, bX.repr y i = cX y i)
    (cC : OrdinaryCohomologyRing FC ℂ → IZ → ℂ) (hcC : ∀ y i, bC.repr y i = cC y i)
    (w wC : IX ⊕ Fin n × IZ → ℤ)
    (vT : ∀ inp, fourierTargetPositivePiece FT (A × (Fin 3 → ℤ)) J (fun l => C l.1 ∧ l.2 = 0)
      (fun l => wtL l.1) θ (w inp))
    (vX : ∀ inp, fourierTargetPositivePiece FX (A × (Fin 3 → ℤ)) J (fun l => D l.1)
      (fun l => wtL l.1 + l.2 * du) θ (w inp))
    (vC : ∀ inp, Fin n → fourierTargetPositivePiece FC (A × (Fin 3 → ℤ)) J (fun l => D l.1)
      (fun l => wtL l.1 + l.2 * du) θ (wC inp)) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let R₀ := laur.carrier
    let coeff₀ := laur.presentation.coefficient
    ∀ data : ConeBulkCompletionData ℂ R₀ laur.grading M degM wt d,
      let 𝓡 := degreewiseBulkCoordinateCompletion data.quotData
      let coeff := coneBulkCoefficient data
      ∃ P Q : Module.End 𝓡 (IX ⊕ Fin n × IZ → 𝓡),
        (∀ (inp i : IX ⊕ Fin n × IZ) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
          coeff₀ z k (coeff β ν (P (Pi.basisFun 𝓡 (IX ⊕ Fin n × IZ) inp) i)) =
            sg ν • bT.repr ((if (s : ℤ) ∣ k then
              (vT inp).val (((val β).1, ![(val β).2 0, (val β).2 1 - k / s, k / s]), 0)
                (ex ν) else 0).coeff z) i) ∧
        (∀ (inp : IX ⊕ Fin n × IZ) (i : IX) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
          coeff₀ z k (coeff β ν (Q (Pi.basisFun 𝓡 (IX ⊕ Fin n × IZ) inp) (.inl i))) =
            sg ν • cX (((vX inp).val (val β, k) (ex ν)).coeff z) i) ∧
        (∀ (inp : IX ⊕ Fin n × IZ) (j : Fin n) (i : IZ) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
          coeff₀ z k (coeff β ν (Q (Pi.basisFun 𝓡 (IX ⊕ Fin n × IZ) inp) (.inr (j, i)))) =
            sg ν • cC (((vC inp j).val (val β, k) (ex ν)).coeff z) i) ∧
        (∀ (inp : IX ⊕ Fin n × IZ) (aT : ((A × (Fin 3 → ℤ)) × ℤ) → (J →₀ ℕ) →
            Polynomial (OrdinaryCohomologyRing FT ℂ)),
          FourierCoefficientReindex (fun l : (A × (Fin 3 → ℤ)) × ℤ =>
            ((blowupSubstitutionCoordinates A s).1 l.1, (blowupSubstitutionCoordinates A s).2 l.1))
            (vT inp).val aT →
          ∀ (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ), (aT (val β, k) (ex ν)).coeff z =
            sg ν • ∑ i : IX ⊕ Fin n × IZ, coeff₀ z k (coeff β ν (P (Pi.basisFun 𝓡 (IX ⊕ Fin n × IZ) inp) i)) • bT i) ∧
        (∀ (inp : IX ⊕ Fin n × IZ) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ), ((vX inp).val (val β, k) (ex ν)).coeff z =
          sg ν • ∑ i : IX, coeff₀ z k (coeff β ν (Q (Pi.basisFun 𝓡 (IX ⊕ Fin n × IZ) inp) (.inl i))) • φX i) ∧
        ∀ (inp : IX ⊕ Fin n × IZ) (j : Fin n) (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ), ((vC inp j).val (val β, k) (ex ν)).coeff z =
          sg ν • ∑ i : IZ, coeff₀ z k (coeff β ν (Q (Pi.basisFun 𝓡 (IX ⊕ Fin n × IZ) inp) (.inr (j, i)))) • φC i := by
  obtain rfl := funext hex
  obtain rfl := funext hsg
  let _ : CommRing laur.carrier := laur.commRing
  let _ : Algebra ℂ laur.carrier := laur.algebra
  intro R₀ coeff₀ data 𝓡 coeff
  let b𝓡 := Pi.basisFun 𝓡 (IX ⊕ Fin n × IZ)
  refine (Classical.skolem.mp fun inp => exists_coneBulk_column_of_chamberPiece hdu laur
    hfin s hs C D hsub hD wtL hwt θ (w inp) val hvalD hval enum hθ bT degT hbT (vT inp)
    data).elim fun xT hT => ?_
  refine (Classical.skolem.mp fun inp => exists_coneBulk_column_of_target hdu laur hfin
    (fun l => D l.1) wtL θ (w inp) val hval enum hθ bX degX hbX (vX inp) data).elim
    fun xX hX => ?_
  refine (Classical.skolem.mp fun inp => Classical.skolem.mp fun j =>
    exists_coneBulk_column_of_target hdu laur hfin
      (fun l => D l.1) wtL θ (wC inp) val hval enum hθ bC degC hbC (vC inp j) data).elim
    fun xC hC => ?_
  have hP0 : ∃ P : Module.End 𝓡 (IX ⊕ Fin n × IZ → 𝓡), ∀ inp, P (b𝓡 inp) = xT inp :=
    ⟨b𝓡.constr ℕ xT, fun inp => b𝓡.constr_basis _ _ _⟩
  refine hP0.elim fun P hP => ?_
  have hQ0 : ∃ Q : Module.End 𝓡 (IX ⊕ Fin n × IZ → 𝓡),
      ∀ inp, Q (b𝓡 inp) = Sum.elim (xX inp) fun i => xC inp i.1 i.2 :=
    ⟨b𝓡.constr ℕ fun inp => Sum.elim (xX inp) fun i => xC inp i.1 i.2,
      fun inp => b𝓡.constr_basis _ _ _⟩
  refine hQ0.elim fun Q hQ => ?_
  have hQX : ∀ inp i, Q (b𝓡 inp) (.inl i) = xX inp i := fun inp i => by rw [hQ, Sum.elim_inl]
  have hQC : ∀ inp j i, Q (b𝓡 inp) (.inr (j, i)) = xC inp j i :=
    fun inp j i => by rw [hQ, Sum.elim_inr]
  refine ⟨P, Q, fun inp i β ν z k => ?_, fun inp i β ν z k => ?_, fun inp j i β ν z k => ?_,
    fun inp aT haT β ν z k => ?_, fun inp β ν z k => ?_, fun inp j β ν z k => ?_⟩
  · rw [hP]
    exact (hT inp).1 i β ν z k
  · rw [hQX, ← hcX]
    exact (hX inp).1 i β ν z k
  · rw [hQC, ← hcC]
    exact (hC inp j).1 i β ν z k
  · rw [hP]
    exact (hT inp).2 aT haT β ν z k
  · refine ((hX inp).2 β ν z k).trans (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    rw [hQX, hφX]
  · refine ((hC inp j).2 β ν z k).trans (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    rw [hQC, hφC]

end HodgeAtoms
