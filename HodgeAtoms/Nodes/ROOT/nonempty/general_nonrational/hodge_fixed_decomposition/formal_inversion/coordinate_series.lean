module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.GradedAlgebra.FiniteType
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.TensorProduct.IsDomain
import Mathlib.Tactic.DefEqTransformations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.bulk_derivative_substitution_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.novikov_centered_coordinate_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.surviving_bulk_coefficient

public section

open CategoryTheory
open scoped Classical

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- Coordinate series for the Hodge formal inversion: the surviving target coordinates of `σ₀(τ)`
and `σ₀(ς)`, read by `coneBulkCoefficient`, form power series `f` over the Novikov ring whose linear
part at `Q = 0` is bijective over the Laurent scalars; the centered series `f - f(0)` have zero
constant terms and a linear part that is bijective over the Novikov ring itself. -/
@[blueprint "HodgeAtoms.hodgeFixed_formalInversion_coordinateSeries"]
theorem hodgeFixed_formalInversion_coordinateSeries
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (hlaur : laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA)
    {C : Type} [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (hwt_pos : ∀ q : C, q ≠ 0 → 0 < wt q)
    (hwt_fin : ∀ R : ℝ, {q : C | wt q ≤ R}.Finite)
    {d : {k : ℕ // 0 < k} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt d)
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ T) inferInstance z a Q b)
    (e : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      T ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    (he : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      ∀ x : T, e x = (eqToIso hcoords.1.symm).toAlgEquiv x)
    {J JX JZ : Type} {m : ℕ}
    (j : J → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (S : Finset J) (SX : Finset JX) (SZ : Finset JZ)
    (heven : ∀ α : S, Even (d (j α)))
    (σ₀ : T →ₐ[ℂ] T)
    (hσ₀ : IsBulkFreeSubstitution ops σ₀ (fun k => if ∃ α ∉ S, j α = k then 0 else b k))
    (τc : JX → T) (ςc : Fin m → JZ → T)
    (hJ : letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      Function.Bijective (fun v : S → laur.1 =>
        ((fun i : SX =>
            ∑ α : S, coneBulkZeroRestriction data (e (ops.bulkDerivative (j α) (τc i))) * v α,
          fun j' (l : SZ) =>
            ∑ α : S, coneBulkZeroRestriction data (e (ops.bulkDerivative (j α) (ςc j' l))) * v α) :
          (SX → laur.1) × (Fin m → SZ → laur.1)))) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let B := TauCeti.NovikovSeries laur.1 C wt
    let Out := SX ⊕ (Fin m × SZ)
    let coord : Out → T := Sum.elim (fun i => τc i) (fun p => ςc p.1 p.2)
    let idx (α : S) : {k : {n : ℕ // 0 < n} // Even (d k)} := ⟨j α, heven α⟩
    ∃ f : Out → MvPowerSeries S B,
      (∀ i I q, (MvPowerSeries.coeff I (f i)).coeff q =
        coneBulkCoefficient data q (I.mapDomain idx, ∅) (e (σ₀ (coord i)))) ∧
      Function.Bijective (fun v : S → laur.1 => fun i : Out =>
        ∑ α : S, (MvPowerSeries.coeff (Finsupp.single α 1) (f i)).coeff 0 * v α) ∧
      (∀ i, MvPowerSeries.constantCoeff
        (f i - MvPowerSeries.C (MvPowerSeries.constantCoeff (f i))) = 0) ∧
      Function.Bijective (fun v : S → B => fun i : Out =>
        ∑ α : S, MvPowerSeries.coeff (Finsupp.single α 1)
          (f i - MvPowerSeries.C (MvPowerSeries.constantCoeff (f i))) * v α) := by
  let _ := laur.2.1
  let _ := laur.2.2.1
  intro B Out coord idx
  let c (i : Out) (I : S →₀ ℕ) (q : C) : laur.1 :=
    coneBulkCoefficient data q (I.mapDomain idx, ∅) (e (σ₀ (coord i)))
  have reindex {R U V W M X Y Z : Type} [CommRing R] [Fintype U]
      (x : V → X) (y : M → W → X) (ι : U → Y)
      (K : (Y →₀ ℕ) → X → R) (D : U → X → R)
      (c₀ : V ⊕ (M × W) → (U →₀ ℕ) → Z → R) (q₀ : Z)
      (θ : V ⊕ (M × W) → X) (κ : U → Y)
      (hθ : θ = Sum.elim x (fun p => y p.1 p.2)) (hκ : κ = ι)
      (hc : ∀ i I, c₀ i I q₀ = K (I.mapDomain κ) (θ i))
      (hKD : ∀ α t, K (Finsupp.single (ι α) 1) t = D α t)
      (h : Function.Bijective (fun v : U → R =>
        ((fun i : V => ∑ α, D α (x i) * v α),
         (fun j' : M => fun l : W => ∑ α, D α (y j' l) * v α)))) :
      Function.Bijective (fun v : U → R => fun i : V ⊕ (M × W) =>
        ∑ α, c₀ i (Finsupp.single α 1) q₀ * v α) := by
    let Ψ := (Equiv.sumArrowEquivProdArrow V (M × W) R).trans
      (Equiv.prodCongr (Equiv.refl (V → R)) (Equiv.curry M W R))
    simp only [hc, hθ, hκ, Finsupp.mapDomain_single, hKD]
    exact (Ψ.bijective.of_comp_iff' (fun v : U → R => fun i =>
      ∑ α, D α (Sum.elim x (fun p : M × W => y p.1 p.2) i) * v α)).mp h
  have hb (l : {k : ℕ // 0 < k}) :
      (if ∃ β ∉ S, j β = l then (0 : T) else b l) = 0 ∨
      (if ∃ β ∉ S, j β = l then (0 : T) else b l) = b l := by
    by_cases hl : ∃ β ∉ S, j β = l
    · exact Or.inl (ite_eq_left hl)
    · exact Or.inr (ite_eq_right hl)
  have hlin (α : S) (y : T) :=
    surviving_bulk_coefficient degA hdegA laur degC wt hwt_pos data
      (T := T) (z := z) (a := a) (Q := Q) (b := b) ops hcoords e he
      (j α) (heven α) σ₀ (b' := fun l => if ∃ β ∉ S, j β = l then 0 else b l) hσ₀ hb
      (bulkDerivative_bulkFreeSubstitution_diagonal ops j hj S hσ₀ α.val α.property) y
  have hbij := @reindex laur.1 S SX SZ (Fin m) T
    {k : {n : ℕ // 0 < n} // Even (d k)} C laur.2.1 inferInstance
    (fun i => τc i) (fun j' l => ςc j' l) (fun α => ⟨j α, heven α⟩)
    (fun I t => coneBulkCoefficient data 0 (I, ∅) (e (σ₀ t)))
    (fun α t => coneBulkZeroRestriction data (e (ops.bulkDerivative (j α) t)))
    c 0 coord idx rfl rfl (by
      intro i I
      beta_reduce
      rfl)
    (by beta_reduce; exact hlin) (by beta_reduce; exact hJ)
  exact novikov_centered_coordinate_series (R := laur.1) (U := S) (V := Out)
    wt hwt_pos hwt_fin c hbij

end HodgeAtoms
