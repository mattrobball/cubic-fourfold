module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.leading_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.initial_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.combined_jacobian.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.composed_mirror_maps.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution_linear_part
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

attribute [local irreducible] Scheme.IdealSheafData.blowUp

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The conclusion clauses of the finite slice, in abstract coefficient
form. `K = IH ⊕ E` is the blowup index type (`IH` the base classes,
`E` the exceptional classes, `branchOf`/`centerOf` extracting branch and
center class from an exceptional index), `maps = (T, t, ηⱼ)` in the
common Novikov/super coefficient ring (coefficients
`(((·).coeff d).coeff n).coeff k`, with `k` the exponent of
`𝔮^(-1/(r-1))`), `degK α` the degree of the class `c_α` (so the bulk
coordinate dual to it has degree `2 - degK α`), `κrepr α β` the `α`-coefficient of
`κ_X̃(c_β)` for `α, β : K`, `tauOriginCoeff i` the origin coefficient
at `s` of the base input map `t` (per `i : IH`; not identified in this
predicate with a `[Z]`-coefficient) and `zetaOriginCoeff j m` the
Laurent-`0` origin coefficient of the center input map `ηⱼ` (per branch
`j` and center index `m`; not identified here with an `hⱼ`-coefficient),
`resCoeff m i` the `m`-coefficient of `ι*φ_X,i`,
`kcolE e` the leading Laurent exponent of
exceptional column `e`, `s` the `𝔮⁻¹` exponent. The clauses are: the
formal inverse `V`, indexed by all of `K`, of `T` (homogeneous for
every index in `K`, `IsAdmissibleCoordinateInverse parity energy T V`
— the joint zero-curve, zero-bulk coefficient of `V` vanishes and
both compositions are the identity on every index in `K` by admissible
substitution — `dV|₀` inverse to the full coefficient matrix `κrepr`
on `K`); `τ = t ∘ V`, `ςⱼ = ηⱼ ∘ V` homogeneous of degree two;
the origin values: `τ|₀` vanishes at Laurent exponents `< s` and its
coefficient at `s` is pinned to `tauOriginCoeff` (the `t`-origin
coefficient; no `[Z]` identification is made in this predicate), and
`ςⱼ|₀` vanishes at exponents `k < -stride`, `-stride < k < 0`, and
`0 < k < stride`, its Laurent-`0` coefficients are pinned to
`zetaOriginCoeff` (the `ηⱼ`-origin coefficients; no `hⱼ` identification
is made here), and its coefficient at `-stride` on a unit center index
is `-(r-1)λⱼ`; and the order and leading-entry
conditions on the combined square Jacobian at the origin and `IsUnit`
of its leading matrix and of the Fourier matrix `Fmat` (including
`r = 2`). The `Ψ_H` clauses are not in this abstract predicate: in
`iritaniFiniteSlice` they are stated in the restricted-isometry
formulation (Ψ̄ = ΦA⁻¹ pinned by `LaurentFourierComparison`, `σ : R → Rτ`
with `Ψ_H` entries `σ (Ψ̄ entries)` in `A(τ̃)`, isometry for the
extended Poincaré pairings, intertwining of the pulled-back quantum
connections in the bulk, divisor and `z∂_z` directions, and base/center
degree `0`/`−r` landing), together with the reduced-ring
String/Divisor pullback (`iritaniFiniteSliceStringDivisorStatement`); no unrestricted substitution
of `V` into an unpinned `Ψ̄` over the `z`-less ring is asserted.
Homogeneity is the support condition for the total degree
`latdeg d + du·k + ∑ n_α·(2 − degK α)` of the monomial: the `α`-coordinate
of `V`, and the coefficient of a class of degree `q` in `τ` and `ςⱼ`, are
supported in degree `2 − degK α` and `2 − q`. -/
def iritaniFiniteSliceConclusion
    {IH E IZ D : Type} [Fintype IH] [Fintype (IH ⊕ E)] [LinearOrder (IH ⊕ E)] [AddCommMonoid D]
    (r : ℕ)
    (parity : IH ⊕ E → ZMod 2) (energy : D →+ ℝ)
    (degK : IH ⊕ E → ℤ) (degZ : IZ → ℤ) (latdeg : D → ℤ) (du stride s : ℤ)
    (branchOf : E → Fin (r - 1)) (centerOf : E → IZ)
    (kcolE : E → ℤ)
    (κrepr : (IH ⊕ E) → (IH ⊕ E) → ℂ) (resCoeff : IZ → IH → ℂ)
    (tauOriginCoeff : IH → ℂ) (zetaOriginCoeff : Fin (r - 1) → IZ → ℂ)
    (lambdaPhaseVal : Fin (r - 1) → ℂ) (unitZ : IZ → Prop)
    (Fmat : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ)
    (maps : ((IH ⊕ E) → TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy) ×
      (IH → TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy) ×
      (Fin (r - 1) → IZ → TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)) :
    Prop :=
  let R := TauCeti.NovikovSeries
    (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy
  let wdeg (d : D) (n : (IH ⊕ E) →₀ ℕ) (k : ℤ) : ℤ :=
    latdeg d + du * k + n.sum (fun α m => (m : ℤ) * (2 - degK α))
  ∃ (V : (IH ⊕ E) → R) (τmap : IH → R) (ςmap : Fin (r - 1) → IZ → R),
  let composed : (IH ⊕ E) → R := Sum.elim τmap (fun e => ςmap (branchOf e) (centerOf e))
  let kcol : (IH ⊕ E) → ℤ := Sum.elim (fun _ => 0) kcolE
  let Jlead : Matrix (IH ⊕ E) (IH ⊕ E) ℂ := Matrix.of fun a β =>
    (((composed a).coeff 0).coeff (Finsupp.single β 1)).coeff (kcol β)
  (∀ a d n k, (((V a).coeff d).coeff n).coeff k ≠ 0 →
    wdeg d n k = 2 - degK a) ∧
  IsAdmissibleCoordinateInverse parity energy maps.1 V ∧
  (∀ a β, ∑ gam : IH ⊕ E, ((((V a).coeff 0).coeff (Finsupp.single gam 1)).coeff 0) *
      (κrepr gam β) = if a = β then 1 else 0) ∧
  (∀ a β, ∑ gam : IH ⊕ E, (κrepr a gam) *
      ((((V gam).coeff 0).coeff (Finsupp.single β 1)).coeff 0) = if a = β then 1 else 0) ∧
  (∀ α β, (((maps.1 α).coeff 0).coeff (Finsupp.single β 1)).coeff 0 =
    κrepr α β) ∧
  (∀ i, NovikovSuperSubstitution parity energy V (maps.2.1 i) (τmap i)) ∧
  (∀ j i, NovikovSuperSubstitution parity energy V (maps.2.2 j i) (ςmap j i)) ∧
  (∀ i d n k, (((τmap i).coeff d).coeff n).coeff k ≠ 0 →
    wdeg d n k = 2 - degK (Sum.inl i)) ∧
  (∀ j i d n k, (((ςmap j i).coeff d).coeff n).coeff k ≠ 0 →
    wdeg d n k = 2 - degZ i) ∧
  (∀ i k, k < s → (((τmap i).coeff 0).coeff 0).coeff k = 0) ∧
  (∀ i, (((τmap i).coeff 0).coeff 0).coeff s = tauOriginCoeff i) ∧
  (∀ j i k, (k < -stride ∨ (-stride < k ∧ k < 0) ∨ (0 < k ∧ k < stride)) →
    (((ςmap j i).coeff 0).coeff 0).coeff k = 0) ∧
  (∀ j i, (((ςmap j i).coeff 0).coeff 0).coeff 0 = zetaOriginCoeff j i) ∧
  (∀ j i, unitZ i →
    (((ςmap j i).coeff 0).coeff 0).coeff (-stride) =
      -(((r - 1 : ℕ) : ℂ)) * lambdaPhaseVal j) ∧
  (∀ i j, Jlead (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0) ∧
  (∀ i e, Jlead (Sum.inl i) (Sum.inr e) = 0) ∧
  (∀ e i, Jlead (Sum.inr e) (Sum.inl i) = resCoeff (centerOf e) i) ∧
  (∀ e e', Jlead (Sum.inr e) (Sum.inr e') =
    (-1 : ℂ) ^ (branchOf e').val * (lambdaPhaseVal (branchOf e)) ^ ((branchOf e').val + 1) *
      (if centerOf e = centerOf e' then 1 else 0)) ∧
  (∀ i j k, (k < 0 ∨ (0 < k ∧ k < s)) →
    (((τmap i).coeff 0).coeff (Finsupp.single (Sum.inl j) 1)).coeff k = 0) ∧
  (∀ i e k, k < s →
    (((τmap i).coeff 0).coeff (Finsupp.single (Sum.inr e) 1)).coeff k = 0) ∧
  (∀ e i k, (k < 0 ∨ (0 < k ∧ k < stride)) →
    (((ςmap (branchOf e) (centerOf e)).coeff 0).coeff
      (Finsupp.single (Sum.inl i) 1)).coeff k = 0) ∧
  (∀ e e' k, k < kcolE e' →
    (((ςmap (branchOf e) (centerOf e)).coeff 0).coeff
      (Finsupp.single (Sum.inr e') 1)).coeff k = 0) ∧
  IsUnit Jlead ∧ IsUnit Fmat ∧ (r = 2 → Fmat = 1)

/-- The pullback of the unit has coordinate one at a basis element equal to the unit. -/
theorem repr_pullback_one {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {κ : ℕ → Type} (b : ∀ q, Module.Basis (κ q) ℂ (Hℂ (TopCat.of Z) q)) (q : ℕ) (m : κ q)
    (hm : ∃ hq : q = 0, b 0 (hq ▸ m) = TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z))
    (f : C(Z, Y)) :
    (b q).repr ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom f) q).hom
        ((1 : OrdinaryCohomologyRing Y ℂ) q)) m = 1 := by
  obtain ⟨hq, hm⟩ := hm
  subst hq
  have h1 : (1 : OrdinaryCohomologyRing Y ℂ) 0 =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y) :=
    (congrArg (fun x : OrdinaryCohomologyRing Y ℂ => x 0) (one_ordinaryCohomologyRing Y)).trans
      (DirectSum.of_eq_same _ _)
  rw [h1]
  refine (congrArg (fun x => (b 0).repr x m)
    ((TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ℂ) (TopCat.ofHom f)).trans
      hm.symm)).trans ?_
  rw [Module.Basis.repr_self, Finsupp.single_eq_same]

/-- The clauses of `iritaniFiniteSliceConclusion`, for `𝔮⁻¹`-exponent `r - 1` and slice degrees
`deg 𝔮^(-1/(r-1)) = -2`, follow from the inverse `V` of a map `T` whose linear part at the origin
is the identity, the degrees and origin values of `V`, `τ = t ∘ V` and `ςⱼ = ηⱼ ∘ V`, and the
first-order terms of `τ` and `ςⱼ` at the origin. -/
theorem iritaniFiniteSliceConclusion_of_jets
    {IH E IZ D : Type} [Fintype IH] [Fintype (IH ⊕ E)] [LinearOrder (IH ⊕ E)] [AddCommMonoid D]
    (r : ℕ) (hr : 2 ≤ r)
    (parity : IH ⊕ E → ZMod 2) (energy : D →+ ℝ) (hpos : ∀ β : D, β ≠ 0 → 0 < energy β)
    (degK : IH ⊕ E → ℤ) (degZ : IZ → ℤ) (latdeg : D → ℤ)
    (branchOf : E → Fin (r - 1)) (centerOf : E → IZ) (φ : Fin (r - 1) × IZ ≃ E)
    (hφ1 : ∀ p, branchOf (φ p) = p.1) (hφ2 : ∀ p, centerOf (φ p) = p.2)
    (κrepr : (IH ⊕ E) → (IH ⊕ E) → ℂ) (hκ : ∀ α β, κrepr α β = if α = β then 1 else 0)
    (resCoeff : IZ → IH → ℂ) (unitZ : IZ → Prop)
    (maps : ((IH ⊕ E) → TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy) ×
      (IH → TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy) ×
      (Fin (r - 1) → IZ → TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy))
    (hT : ∀ α β, ((maps.1 α).coeff 0).coeff (Finsupp.single β 1) = if α = β then 1 else 0)
    (V : (IH ⊕ E) → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (hV0 : ∀ i, ((V i).coeff 0).coeff 0 = 0)
    (hV : ∀ i, NovikovSuperSubstitution parity energy V (maps.1 i)
        (TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)) ∧
      NovikovSuperSubstitution parity energy maps.1 (V i)
        (TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)))
    (hVdeg : ∀ α d n k, latdeg d - 2 * k + n.sum (fun α m => (m : ℤ) * (2 - degK α)) ≠
      2 - degK α → (((V α).coeff d).coeff n).coeff k = 0)
    (τ : IH → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (ς : Fin (r - 1) → IZ → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
    (hτ : ∀ i, NovikovSuperSubstitution parity energy V (maps.2.1 i) (τ i))
    (hς : ∀ j i, NovikovSuperSubstitution parity energy V (maps.2.2 j i) (ς j i))
    (hτdeg : ∀ i d n k, latdeg d - 2 * k + n.sum (fun α m => (m : ℤ) * (2 - degK α)) ≠
      2 - degK (Sum.inl i) → (((τ i).coeff d).coeff n).coeff k = 0)
    (hςdeg : ∀ j i d n k, latdeg d - 2 * k + n.sum (fun α m => (m : ℤ) * (2 - degK α)) ≠
      2 - degZ i → (((ς j i).coeff d).coeff n).coeff k = 0)
    (hτ0 : ∀ i (k : ℤ), k < (r : ℤ) - 1 → (((τ i).coeff 0).coeff 0).coeff k = 0)
    (hς0 : ∀ j i (k : ℤ), k ≤ -2 → (((ς j i).coeff 0).coeff 0).coeff k = 0)
    (hς1 : ∀ j i, unitZ i → (((ς j i).coeff 0).coeff 0).coeff (-1) =
      -(((r - 1 : ℕ) : ℂ)) * lambdaPhase r j.val)
    (h11 : ∀ (i' i : IH) (k : ℤ), k < ((r - 1 : ℕ) : ℤ) →
      (((τ i').coeff 0).coeff (Finsupp.single (Sum.inl i) 1)).coeff k =
        if k = 0 then (if i' = i then (1 : ℂ) else 0) else 0)
    (h12 : ∀ (i' : IH) (e : E) (k : ℤ), k < ((r - 1 : ℕ) : ℤ) →
      (((τ i').coeff 0).coeff (Finsupp.single (Sum.inr e) 1)).coeff k = 0)
    (h21 : ∀ (j : Fin (r - 1)) (m : IZ) (i : IH) (k : ℤ), k < 1 →
      (((ς j m).coeff 0).coeff (Finsupp.single (Sum.inl i) 1)).coeff k =
        if k = 0 then resCoeff m i else 0)
    (h22 : ∀ (j : Fin (r - 1)) (m : IZ) (e : E) (k : ℤ), k < -((branchOf e).val : ℤ) →
      (((ς j m).coeff 0).coeff (Finsupp.single (Sum.inr e) 1)).coeff k =
        if k = -(((branchOf e).val : ℤ) + 1) then
          (-1 : ℂ) ^ (branchOf e).val * lambdaPhase r j.val ^ ((branchOf e).val + 1) *
            (if m = centerOf e then (1 : ℂ) else 0)
        else 0) :
    iritaniFiniteSliceConclusion r parity energy degK degZ latdeg (-2) 1 ((r : ℤ) - 1)
      branchOf centerOf (fun e => -1 * (((branchOf e).val : ℤ) + 1)) κrepr resCoeff
      (fun i => (((maps.2.1 i).coeff 0).coeff 0).coeff ((r : ℤ) - 1))
      (fun j m => (((maps.2.2 j m).coeff 0).coeff 0).coeff 0)
      (fun j => lambdaPhase r j.val) unitZ
      (Matrix.of fun j l : Fin (r - 1) =>
        (Complex.exp (2 * Real.pi * Complex.I / (((r - 1 : ℕ) : ℂ))) ^
          (j.val * (l.val + 1)))⁻¹)
      maps := by
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  have hwt {G : ℤ} {d : D} {n : (IH ⊕ E) →₀ ℕ} {k : ℤ} {x : ℂ}
      (h : latdeg d - 2 * k + n.sum (fun α m => (m : ℤ) * (2 - degK α)) ≠ G → x = 0)
      (hx : x ≠ 0) :
      latdeg d + -2 * k + n.sum (fun α m => (m : ℤ) * (2 - degK α)) = G := by
    by_contra hc
    refine hx (h fun h1 => hc ?_)
    rw [← h1, neg_mul, sub_eq_add_neg]
  have hVlin (a β : IH ⊕ E) :
      ((V a).coeff 0).coeff (Finsupp.single β 1) = if a = β then 1 else 0 := by
    have h := NovikovSuperSubstitution_linear_matrix_inverse parity energy hpos maps.1 V hV0
      (fun a => (hV a).1) a β
    rw [Finset.sum_eq_single a (fun c _ hc => ?_) (fun hc => absurd (Finset.mem_univ _) hc)] at h
    · rw [hT a a, ite_eq_left rfl, one_mul] at h
      refine h.trans ?_
      by_cases hab : a = β
      · rw [ite_eq_left hab, ite_eq_left hab]
      · rw [ite_eq_right hab, ite_eq_right hab]
    · rw [hT a c, ite_eq_right (Ne.symm hc), zero_mul]
  have hVlin0 (a β : IH ⊕ E) :
      (((V a).coeff 0).coeff (Finsupp.single β 1)).coeff 0 = if a = β then (1 : ℂ) else 0 := by
    rw [hVlin]
    by_cases hab : a = β
    · rw [ite_eq_left hab, ite_eq_left hab]
      exact HahnSeries.coeff_single_same 0 1
    · rw [ite_eq_right hab, ite_eq_right hab]
      rfl
  obtain ⟨hphase, hF, hF2⟩ := lambdaPhase_block_isUnit r hr
  unfold iritaniFiniteSliceConclusion
  intro R wdeg
  refine ⟨V, τ, ς, ?_⟩
  intro composed kcol Jlead
  have hJ11 (i j : IH) : Jlead (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 :=
    (h11 i j 0 (by omega)).trans (ite_eq_left rfl)
  have hJ12 (i : IH) (e : E) : Jlead (Sum.inl i) (Sum.inr e) = 0 :=
    h12 i e (-1 * (((branchOf e).val : ℤ) + 1)) (by omega)
  have hJ21 (e : E) (i : IH) : Jlead (Sum.inr e) (Sum.inl i) = resCoeff (centerOf e) i :=
    (h21 (branchOf e) (centerOf e) i 0 (by omega)).trans (ite_eq_left rfl)
  have hJ22 (e e' : E) : Jlead (Sum.inr e) (Sum.inr e') =
      (-1 : ℂ) ^ (branchOf e').val * (lambdaPhase r (branchOf e).val) ^ ((branchOf e').val + 1) *
        (if centerOf e = centerOf e' then 1 else 0) :=
    (h22 (branchOf e) (centerOf e) e' (-1 * (((branchOf e').val : ℤ) + 1)) (by omega)).trans (ite_eq_left (by omega))
  have hunit : IsUnit Jlead := by
    refine isUnit_of_block_copies _ hphase φ Jlead (fun i => ?_) (fun i j hij => ?_) hJ12
      (fun j l z => ?_) fun j l z w hzw => ?_
    · rw [hJ11, ite_eq_left rfl]
    · rw [hJ11, ite_eq_right hij]
    · rw [hJ22, hφ1, hφ1, hφ2, hφ2, ite_eq_left rfl, mul_one]
      rfl
    · rw [hJ22, hφ2, hφ2, ite_eq_right hzw, mul_zero]
  refine ⟨fun a d n k => hwt (hVdeg a d n k),
    (isAdmissibleCoordinateInverse_iff _ _ _ _).mpr fun i => ⟨hV0 i, hV i⟩, fun a β => ?_, fun a β => ?_, fun α β => ?_,
    hτ, hς, fun i d n k => hwt (hτdeg i d n k), fun j i d n k => hwt (hςdeg j i d n k), hτ0,
    fun i => ?_, fun j i k hk => hς0 j i k (by omega), fun j i => ?_, hς1, hJ11, hJ12, hJ21, hJ22,
    fun i j k hk => ?_, fun i e k hk => h12 i e k (by omega), fun e i k hk => ?_,
    fun e e' k hk => ?_, hunit, hF, hF2⟩
  · rw [Finset.sum_eq_single a (fun c _ hc => ?_) (fun hc => absurd (Finset.mem_univ _) hc)]
    · rw [hVlin0, ite_eq_left rfl, one_mul, hκ]
    · rw [hVlin0, ite_eq_right (Ne.symm hc), zero_mul]
  · rw [Finset.sum_eq_single a (fun c _ hc => ?_) (fun hc => absurd (Finset.mem_univ _) hc)]
    · rw [hκ, ite_eq_left rfl, one_mul, hVlin0]
    · rw [hκ, ite_eq_right (Ne.symm hc), zero_mul]
  · rw [hT, hκ]
    by_cases hab : α = β
    · rw [ite_eq_left hab, ite_eq_left hab]
      exact HahnSeries.coeff_single_same 0 1
    · rw [ite_eq_right hab, ite_eq_right hab]
      rfl
  · exact congrArg (fun x : LaurentSeries ℂ => x.coeff ((r : ℤ) - 1))
      (novikovSuperSubstitution_origin hpos hV0 (hτ i))
  · exact congrArg (fun x : LaurentSeries ℂ => x.coeff 0)
      (novikovSuperSubstitution_origin hpos hV0 (hς j i))
  · rw [h11 i j k (by omega), ite_eq_right (by omega)]
  · rw [h21 (branchOf e) (centerOf e) i k (by omega), ite_eq_right (by omega)]
  · have hk' : k < -1 * (((branchOf e').val : ℤ) + 1) := hk
    rw [h22 (branchOf e) (centerOf e) e' k (by omega), ite_eq_right (by omega)]

/-- The mirror-map part of the finite slice for a geometric Fourier factorisation `P`: the clauses
of `iritaniFiniteSliceConclusion` for the actual maps `T, t, ηⱼ` of `finiteSliceNormalizedSeries`,
the Kirwan classes of all indices, the restriction coefficients in the bases `bZ`, `λⱼ` from
`lambdaPhase`, and the origin coefficients of `t` at `r - 1` and of `ηⱼ` at `0`. These are the
formal inverse `V` of `T`, the composed maps `τ = t ∘ V` and `ςⱼ = ηⱼ ∘ V` with their degrees and
origin values, and the combined square Jacobian with its full Fourier block. The Laurent variable
is `𝔮^(-1/(r-1))`, of degree `-2`; the slice class of an exceptional index `(q, l, m)` has degree
`q + 2l + 2`. -/
theorem iritaniFiniteSlice_mirrorConclusion
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ)
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [instHX : Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)] :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    (b : Module.Basis (Fin N) A H) → (one : Fin N) → (degree : Fin N → ℕ) →
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)) →
      (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P) →
      let K := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
      (bXt : Module.Basis K ℂ (OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) →
      (∀ α, bXt α = finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ α) →
      (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp) →
      let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
      let D := lattice.2.1.1
      let energy : D →+ ℝ := masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
      let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
      let R := TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy
      let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ hUnitX hUnitZ N
        b one degree hb1 hbdeg P hP bXt ω
      let κ := finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ
      let stride : ℤ := 1
      let du : ℤ := -2
      let s : ℤ := (r : ℤ) - 1
      let degK : K → ℤ := Sum.elim (fun i => (i.1 : ℤ))
        (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
      let latdeg : D → ℤ := fun d => lattice.1.2.2.2 d.val
      let inclZ : Z[X.over,I] ⟶ X.over := Over.homMk I.subschemeι rfl
      let resCoeff (m : Σ q, ιZ q) (i : Σ q, ιX q) : ℂ :=
        if hmi : i.1 = m.1 then
          (bZ m.1).repr
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (Point.continuousMap inclZ)) m.1).hom
              (hmi ▸ bX i.1 i.2)) m.2
        else 0
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (((r - 1 : ℕ) : ℂ)))
      let Fmat : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ :=
        Matrix.of fun j l => (ζ ^ (j.val * (l.val + 1)))⁻¹
      iritaniFiniteSliceConclusion r parity energy degK (fun i => (i.1 : ℤ)) latdeg
        du stride s
        (fun jm : Σ q, Fin (r - 1) × ιZ q => jm.2.1)
        (fun jm : Σ q, Fin (r - 1) × ιZ q => (⟨jm.1, jm.2.2⟩ : Σ q, ιZ q))
        (fun jm : Σ q, Fin (r - 1) × ιZ q => -stride * ((jm.2.1.val : ℤ) + 1))
        (fun α β => bXt.repr (κ β) α)
        resCoeff
        (fun i => (((maps.2.1 i).coeff 0).coeff 0).coeff s)
        (fun j m => (((maps.2.2 j m).coeff 0).coeff 0).coeff 0)
        (fun j => lambdaPhase r j.val)
        (fun i => ∃ hi : i.1 = 0, bZ 0 (hi ▸ i.2) =
          TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
        Fmat
        maps := by
  classical
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective X.over.hom := X.projective
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
      (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro F A H J bulk b one degree hb1 hbdeg P hP K bXt hbXt ω lattice D energy parity R maps κ
    stride du s degK latdeg inclZ resCoeff ζ Fmat
  obtain ⟨-, V, hV, huniq, hV0, hex, hVdeg, hout⟩ := finiteSliceNormalizedSeries_blowup_inverse
    X I r hr codimension g h bX bZ hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt hbXt ω
  obtain ⟨htdeg, hηdeg, -⟩ := iritaniFiniteSliceComposedMirrorMapsHomogeneous
    X I r hr codimension g h bX bZ hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt hbXt ω
  have hT1 := (finiteSliceNormalizedSeries_blowup_initial
    X I r hr codimension g h bX bZ hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt hbXt ω).2
  have hen := (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω).1
  choose τ hτ using fun i => hex (maps.2.1 i)
  choose ς hς using fun j i => hex (maps.2.2 j i)
  obtain ⟨zClass, -, hiv⟩ := finiteSliceInitialValues X I r hr codimension g h bX bZ hUnitX hUnitZ N
  obtain ⟨V1, ⟨hV1, -, -, hiv1, hiv2⟩, -⟩ := hiv b one degree hb1 hbdeg P hP bXt hbXt ω
  obtain rfl : V1 = V := huniq V1 fun α => (hV1 α).2
  obtain ⟨h11, h21, h21', h12, h22⟩ := iritaniFiniteSliceCombinedJacobianChild1
    X I r hr codimension g h bX bZ hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt hbXt ω V1
    (fun α => (hV α).1) (fun α => (hV α).2) τ ς hτ hς
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  refine iritaniFiniteSliceConclusion_of_jets r hr parity energy hen degK (fun i => (i.1 : ℤ))
    latdeg (fun jm : Σ q, Fin (r - 1) × ιZ q => jm.2.1)
    (fun jm : Σ q, Fin (r - 1) × ιZ q => (⟨jm.1, jm.2.2⟩ : Σ q, ιZ q))
    { toFun := fun p => ⟨p.2.1, p.1, p.2.2⟩
      invFun := fun e => (e.2.1, ⟨e.1, e.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun _ => rfl) (fun _ => rfl)
    (fun α β => bXt.repr (κ β) α) (fun α β => ?_) resCoeff _ maps
    (fun α β => (hT1 α β).trans ?_) V1
    hV0 hV hVdeg τ ς hτ hς
    (fun i => hout _ _ _ (htdeg i) (hτ i)) (fun j i => hout _ _ _ (hηdeg j i) (hς j i))
    (fun i k hk => ?_) (fun j i k hk => ?_) (fun j i hi => ?_)
    (fun i' i k hk => (h11 i' i k hk).trans ?_)
    (fun i' e k hk => h12 i' e.1 e.2.1 e.2.2 k hk) (fun j m i k hk => ?_)
    fun j m e k hk => (h22 j e.1 e.2.1 e.2.2 m k hk).trans ?_
  · refine (congrArg (fun x => bXt.repr x α) (hbXt β).symm).trans ?_
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hab : α = β
    · rw [ite_eq_left hab, ite_eq_left hab.symm]
    · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab)]
  · by_cases hab : α = β
    · rw [ite_eq_left hab, ite_eq_left hab]
    · rw [ite_eq_right hab, ite_eq_right hab]
  · obtain ⟨out, h1, -, h3⟩ := hiv1 i
    rw [NovikovSuperSubstitution_unique_output parity energy V1 _ _ _ (hτ i) h1]
    exact h3 k (by omega) (by omega)
  · obtain ⟨out, h1, -, -, h3⟩ := hiv2 j i
    rw [NovikovSuperSubstitution_unique_output parity energy V1 _ _ _ (hς j i) h1]
    exact h3 k hk
  · obtain ⟨out, h1, h2, -⟩ := hiv2 j i
    rw [NovikovSuperSubstitution_unique_output parity energy V1 _ _ _ (hς j i) h1]
    refine h2.trans ?_
    refine (congrArg (_ * ·) ?_).trans (mul_one _) |>.trans (neg_mul _ _).symm
    exact repr_pullback_one bZ i.1 i.2 hi _
  · by_cases hk0 : k = 0
    · rw [ite_eq_left hk0, ite_eq_left hk0]
      by_cases hi : i' = i
      · rw [ite_eq_left hi, ite_eq_left hi]
      · rw [ite_eq_right hi, ite_eq_right hi]
    · rw [ite_eq_right hk0, ite_eq_right hk0]
  · obtain ⟨q, m⟩ := m
    obtain ⟨q', x⟩ := i
    by_cases hq : q' = q
    · subst hq
      rw [h21 j ⟨q', x⟩ m k hk]
      by_cases hk0 : k = 0
      · rw [ite_eq_left hk0, ite_eq_left hk0]
        symm
        show dite (q' = q') _ _ = _
        exact dif_pos rfl
      · rw [ite_eq_right hk0, ite_eq_right hk0]
    · rw [h21' j ⟨q, m⟩ ⟨q', x⟩ k (Ne.symm hq) hk]
      by_cases hk0 : k = 0
      · rw [ite_eq_left hk0]
        symm
        show dite (q' = q) _ _ = _
        exact dif_neg hq
      · rw [ite_eq_right hk0]
  · obtain ⟨q, l, m'⟩ := e
    by_cases hk0 : k = -((l.val : ℤ) + 1)
    · rw [ite_eq_left hk0, ite_eq_left hk0]
      by_cases hm : m = ⟨q, m'⟩
      · rw [ite_eq_left hm, ite_eq_left hm]
      · rw [ite_eq_right hm, ite_eq_right hm]
    · rw [ite_eq_right hk0, ite_eq_right hk0]

end HodgeAtoms
