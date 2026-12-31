module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.matrix_package

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.slice_matrices
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_isometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining

public import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.matrix_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.row_represents

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The signed matrix formula on the slice follows from the three polynomial
column restrictions and the action and parity of the source comparison. -/
theorem kirwanFiniteSliceCoefficient
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    {N : ℕ} (degree : Fin N → ℕ) (enum : {n : ℕ // 0 < n} ≃ Fin N ×ₗ ℕ)
    (coords : Idx(ιX,ιZ,r) → (Fin N ×ₗ ℕ) →₀ ℂ)
    (dτ : {n : ℕ // 0 < n} → ℕ) (τIndex : Idx(ιX,ιZ,r) ↪ {n : ℕ // 0 < n})
    (hmono : StrictMono τIndex) :
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let deg : K → ℕ := Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2)
    let IX := Σ q, ιX q
    let IZ := Σ q, ιZ q
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    (∀ i a, coords i a ≠ 0 → degree a.1 + 2 * a.2 = deg i) →
    (∀ i, dτ (τIndex i) = deg i) →
      let J := Fin N ×ₗ ℕ
      let bulk (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let D := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
      let du : ℤ := if Even (r : ℤ) then -2 else -1
      let laur := blowupLaurent ℂ (r : ℤ)
      letI : CommRing laur.carrier := laur.commRing
      letI : Algebra ℂ laur.carrier := laur.algebra
      let energy := masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
      let d (n : {n : ℕ // 0 < n}) : ℕ := degree (enum n).1 + 2 * (enum n).2
      let source := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d
      let target := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ
      let data := source.2.2.2
      let dataτ := target.2.2.2
      let R := coneBulkCompletedAlgebra data
      let Rτ := coneBulkCompletedAlgebra dataτ
      let EvenIndex := {n : {n : ℕ // 0 < n} // Even (d n)}
      let OddIndex := {n : {n : ℕ // 0 < n} // Odd (d n)}
      let Bulk := (EvenIndex →₀ ℕ) × Finset OddIndex
      let exponent (ν : Bulk) : J →₀ ℕ :=
        ν.1.sum (fun n m => Finsupp.single (enum n.val) m) + ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1
      let sign (ν : Bulk) : ℤ :=
        let word := (ν.2.sort).map (fun n => enum n.val)
        bulkKoszulSign bulk word.get
      let Bulkτ := ({n : {n : ℕ // 0 < n} // Even (dτ n)} →₀ ℕ) × Finset {n : {n : ℕ // 0 < n} // Odd (dτ n)}
      let coeffτ (y : Rτ) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) : ℂ :=
        laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν y)
      let mon (n : K →₀ ℕ) : Bulkτ :=
        ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
          (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j)))
      let sourceGenerators := laurentConeBulkGenerators du laur source.1 source.2.1 source.2.2.1 d data
      let targetGenerators := laurentConeBulkGenerators du laur target.1 target.2.1 target.2.2.1 dτ dataτ
      ∀ (u : K → TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy) (v : K → Rτ) (σ : R →ₐ[ℂ] Rτ),
        (∀ i, ((u i).coeff 0).coeff 0 = 0) →
        (∀ i β n, ((u i).coeff β).coeff n ≠ 0 → (TauCeti.oddDegree p n : ZMod 2) = p i) →
        (∀ i, v i ∈ finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)) →
        (∀ i (β : D) n z k, (∀ l, Odd (dτ (τIndex l)) → n l ≤ 1) →
          coeffτ (v i) β (mon n) z k = if z = 0 then (((u i).coeff β).coeff n).coeff k else 0) →
        (∀ x, σ (laurentConeBulkScalar du laur source.1 source.2.1 source.2.2.1 d data x) =
          laurentConeBulkScalar du laur target.1 target.2.1 target.2.2.1 dτ dataτ x) →
        (∀ β : D, σ (sourceGenerators.2.2.1 β) = targetGenerators.2.2.1 β) →
        (∀ a, σ (sourceGenerators.2.2.2 a) = ∑ i : K, coords i (enum a) • v i) →
        (∀ n, ∃ m, ∀ x : R, ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x)) →
        let B : Module.Basis K R (K → R) := Pi.basisFun R K
        let L := TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))) D energy
        let cf (x : R) (β : D) (ν : Bulk) (z : ℕ) (k : ℤ) := laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)
        let coefW (a : L) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
        let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
        ∀ (Ψ : (K → R) ≃ₗ[R] (K → R)) (a φ : K → K → R)
          (Aθ Φθ W : Matrix K K L),
          (∀ j, Ψ (a j) = φ j) →
          (∀ (j i : K) (β : D) (ν : Bulk) (z : ℕ) (k : ℤ), cf (a j i) β ν z k ≠ 0 ∨ cf (φ j i) β ν z k ≠ 0 ∨
            cf (Ψ (B j) i) β ν z k ≠ 0 → (ν.2.card : ZMod 2) = p j + p i) →
          ∀ (A : K → D → (K →₀ ℕ) → ℤ → Polynomial HT)
            (BX : K → D → (K →₀ ℕ) → ℤ → Polynomial HX)
            (C : Fin (r - 1) → K → D → (K →₀ ℕ) → ℤ → Polynomial HC)
            {cT : K → D → (J →₀ ℕ) → ℤ → Polynomial HT}
            {cX : K → D → (J →₀ ℕ) → ℤ → Polynomial HX}
            {cZ : Fin (r - 1) → K → D → (J →₀ ℕ) → ℤ → Polynomial HC},
          (∀ j β n k,
            A j β n k = finiteSliceRestrictionCoefficient p coords (fun m => cT j β m k) n ∧
            BX j β n k = finiteSliceRestrictionCoefficient p coords (fun m => cX j β m k) n ∧
            ∀ l, C l j β n k = finiteSliceRestrictionCoefficient p coords (fun m => cZ l j β m k) n) →
      (∀ j i β ν z k, cf (a j i) β ν z k =
        sign ν • bXt.repr ((cT j β (exponent ν) k).coeff z) i) →
      (∀ j (i : IX) β ν z k, cf (φ j (.inl i)) β ν z k =
        sign ν • (bX i.1).repr (((cX j β (exponent ν) k).coeff z) i.1) i.2) →
      (∀ j l (i : IZ) β ν z k, cf (φ j (.inr ⟨i.1, (l, i.2)⟩)) β ν z k =
        sign ν • (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((cZ l j β (exponent ν) k).coeff z)) i.1) i.2) →
      (∀ i j d m k z, coefW (Aθ i j) d m k z =
        if 0 ≤ z then sgn m (Sum.elim (fun a => a.1) (fun a => a.1) i) *
          bXt.repr ((A j d m k).coeff z.toNat) i else 0) →
      (∀ (i : IX) j d m k z, coefW (Φθ (.inl i) j) d m k z =
        if 0 ≤ z then sgn m i.1 *
          (bX i.1).repr (((BX j d m k).coeff z.toNat) i.1) i.2 else 0) →
      (∀ (l : Fin (r - 1)) (i : IZ) j d m k z, coefW (Φθ (.inr ⟨i.1,l,i.2⟩) j) d m k z =
        if 0 ≤ z then sgn m i.1 *
          (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            ((C l j d m k).coeff z.toNat)) i.1) i.2 else 0) →
          IsUnit Aθ → (∀ i j, IsLoopBulkSubstitution p energy u ((Φθ * Ring.inverse Aθ) i j) (W i j)) →
          ∀ (i j : K) (β : D) (n : K →₀ ℕ) (z : ℕ) (k : ℤ), (∀ l, Odd (dτ (τIndex l)) → n l ≤ 1) →
            laur.presentation.coefficient z k (coneBulkCoefficient dataτ β (mon n) (σ (Ψ (B j) i))) =
              (-1 : ℂ) ^ (TauCeti.oddDegree p n * (p i).val) *
                ((((W i j).coeff β).coeff n).coeff k).coeff (z : ℤ) := by
  intro K p deg IX IZ Xt cn HT HX HC hcoorddeg hdeg
    J bulk D du laur energy d source target data dataτ R Rτ EvenIndex OddIndex Bulk exponent
    sign Bulkτ coeffτ mon sourceGenerators targetGenerators u v σ hu hpar hvfin hv hσs hσQ hσb htr
    B L cf coefW sgn Ψ a φ Aθ Φθ W hact hparity A BX C cT cX cZ hres ha hφX hφZ hA hX hZ hunit hloop
  have hp : ∀ i, p i = (deg i : ZMod 2) := by
    rintro (i | ⟨q,l,i⟩) <;> simp [p, deg, show (2 : ZMod 2) = 0 from by decide]
  have ht := kirwanMatrixEntry_blowup X I r hr codimension g ω p deg hp degree enum
    coords hcoorddeg dτ τIndex hmono hdeg
  have ht1 := ht u (by with_reducible exact v) (by with_reducible exact σ)
  have ht2 := ht1 hu hpar (by with_reducible exact hvfin) (by with_reducible exact hv)
  have hentry := ht2 (by with_reducible exact hσs) (by with_reducible exact hσQ)
    (by with_reducible exact hσb) (by with_reducible exact htr)
  have ht3 := hentry (by with_reducible exact Ψ) (by with_reducible exact a)
    (by with_reducible exact φ) Aθ Φθ W
  have hfull := ht3 (by with_reducible exact hact) (by
    intro j i β ν z k hh
    exact hparity j i β ν z k (by with_reducible exact hh))
  let HZ := OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ
  let pull : HC →ₐ[ℂ] HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
  let coef (H : Type) [Ring H] [Algebra ℂ H] (z : ℕ) : Polynomial H →ₗ[ℂ] H :=
    { toFun := fun f => f.coeff z
      map_add' := fun f g => Polynomial.coeff_add f g z
      map_smul' := fun a f => AddMonoidAlgebra.coeff_smul_apply a f z }
  let hAcoord (i : K) (z : ℕ) := (bXt.coord i).comp (coef HT z)
  let LX (i : Σ q, ιX q) (z : ℕ) : Polynomial HX →ₗ[ℂ] ℂ :=
    ((bX i.1).coord i.2).comp ((DirectSum.component ℂ ℕ (fun q => ↥(Hℂ (TopCat.of (ComplexPoint X.over)) q)) i.1).comp (coef HX z))
  let LZ (i : Σ q, ιZ q) (z : ℕ) : Polynomial HC →ₗ[ℂ] ℂ :=
    ((bZ i.1).coord i.2).comp ((DirectSum.component ℂ ℕ (fun q => ↥(Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q)) i.1).comp
      (pull.toLinearMap.comp (coef HC z)))
  have evalA (i : K) (z : ℕ) (f : Polynomial HT) :
      hAcoord i z f = bXt.repr (f.coeff z) i := rfl
  have evalX (i : IX) (z : ℕ) (f : Polynomial HX) :
      LX i z f = (bX i.1).repr ((f.coeff z) i.1) i.2 := rfl
  have evalZ (i : IZ) (z : ℕ) (f : Polynomial HC) :
      LZ i z f = (bZ i.1).repr ((pull (f.coeff z)) i.1) i.2 := rfl
  have hdec (dx : DecidableEq (Σ q, ιX q)) (dz : DecidableEq (Σ q, Fin (r - 1) × ιZ q)) :
      @instDecidableEqSum _ _ dx dz = (LinearOrder.toDecidableEq : DecidableEq K) :=
    Subsingleton.elim _ _
  simp +instances only [hdec] at hunit hloop
  have hmatrix := hfull (by
    intro i j
    have hrow := kirwanRow_represents D p coords exponent sign
      (Sum.elim (fun a => a.1) (fun a => a.1) i) i (by cases i <;> rfl) (hAcoord i)
      (C := cT j) (A := A j) (cf := cf (a j i)) (F := coefW (Aθ i j))
      (fun b n k => (hres j b n k).1)
        (by simp only [evalA]; with_reducible exact ha j i)
        (by simp only [evalA]; with_reducible exact hA i j)
    with_reducible refine hrow.elim fun r hr => hr.elim fun c hc => ?_
    with_reducible refine ⟨r, c, hc.1, ?_, hc.2.2⟩
    intro b b' hb ν z k
    have key : b' = b := Subtype.ext hb
    subst b'
    with_reducible exact hc.2.1 b b rfl ν z k
    ) (by
    with_reducible refine Sum.forall.mpr ⟨?_, ?_⟩
    · intro i j
      have hrow := kirwanRow_represents D p coords exponent sign i.1 (.inl i) rfl (LX i)
        (C := cX j) (A := BX j) (cf := cf (φ j (.inl i))) (F := coefW (Φθ (.inl i) j))
        (fun b n k => (hres j b n k).2.1)
        (by simp only [evalX]; with_reducible exact hφX j i)
        (by simp only [evalX]; with_reducible exact hX i j)
      with_reducible refine hrow.elim fun r hr => hr.elim fun c hc => ?_
      with_reducible refine ⟨r, c, hc.1, ?_, hc.2.2⟩
      intro b b' hb ν z k
      have key : b' = b := Subtype.ext hb
      subst b'
      with_reducible exact hc.2.1 b b rfl ν z k
    · intro t j
      let q := t.1
      let l := t.2.1
      let i := t.2.2
      have hrow := kirwanRow_represents D p coords exponent sign q (.inr t) rfl (LZ ⟨q,i⟩)
        (C := cZ l j) (A := C l j) (cf := cf (φ j (.inr t)))
        (F := coefW (Φθ (.inr t) j)) (fun b n k => (hres j b n k).2.2 l)
        (by simp only [evalZ]; with_reducible exact hφZ j l ⟨q,i⟩)
        (by simp only [evalZ]; with_reducible exact hZ l ⟨q,i⟩ j)
      with_reducible refine hrow.elim fun r hr => hr.elim fun c hc => ?_
      with_reducible refine ⟨r, c, hc.1, ?_, hc.2.2⟩
      intro b b' hb ν z k
      have key : b' = b := Subtype.ext hb
      subst b'
      with_reducible exact hc.2.1 b b rfl ν z k

    ) (by with_reducible exact hunit) (by
      intro i j
      with_reducible exact hloop i j)
  intro i j β n z k hn
  let bτ : target.1 := β
  have he : bτ.val = β.val := rfl
  have eq := hmatrix i j β bτ he n z k hn
  with_reducible exact eq
end HodgeAtoms
