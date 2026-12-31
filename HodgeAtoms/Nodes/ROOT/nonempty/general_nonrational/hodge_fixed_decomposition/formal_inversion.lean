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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.formal_inverse_function
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series

public section

open CategoryTheory
open scoped Classical

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- Formal inversion in the Hodge coordinates: on a degreewise completed Laurent cone-and-bulk
algebra `T` with presented coordinates `(z, a, Q, b)`, strictly positive curve energy `wt` with
finite sublevel sets, and a bulk-free substitution `σ₀` zeroing out the bulk coordinates `j α` for
`α ∉ S` and fixing the rest, assume every `α ∈ S` has even bulk degree `d (j α)` and the
`S`-block of the Jacobian at `Q = b = 0` (`coneBulkZeroRestriction`) is bijective over the Laurent
scalar ring `L`. Then the surviving target coordinates of `σ₀(τ)` and `σ₀(ς)` are read by
`coneBulkCoefficient` into formal power series `f` over the Novikov ring `TauCeti.NovikovSeries L C wt`
whose linear part at `Q = 0` is bijective and which admit a two-sided formal substitution inverse
centered at the image of the source origin. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion"]
theorem hodgeFixed_formalInversion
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
      let forward := fun i => f i - MvPowerSeries.C (MvPowerSeries.constantCoeff (f i))
      ∃ (hforward : MvPowerSeries.HasSubst forward) (inverse : S → MvPowerSeries Out B)
        (hinverse : MvPowerSeries.HasSubst inverse),
        (∀ α, MvPowerSeries.constantCoeff (inverse α) = 0) ∧
        (MvPowerSeries.substAlgHom (R := B) hforward).comp
          (MvPowerSeries.substAlgHom (R := B) hinverse) = AlgHom.id B _ ∧
        (MvPowerSeries.substAlgHom (R := B) hinverse).comp
          (MvPowerSeries.substAlgHom (R := B) hforward) = AlgHom.id B _ := by
  obtain ⟨f, hcoeff, hlin, hzero, hlinB⟩ :=
    hodgeFixed_formalInversion_coordinateSeries degA hdegA laur hlaur degC wt hwt_pos hwt_fin data
      ops hcoords e he j hj S SX SZ heven σ₀ hσ₀ τc ςc hJ
  exact ⟨f, hcoeff, hlin,
    mvPowerSeries_formalInverse
      (fun i => f i - MvPowerSeries.C (MvPowerSeries.constantCoeff (f i))) hzero hlinB⟩

end HodgeAtoms
