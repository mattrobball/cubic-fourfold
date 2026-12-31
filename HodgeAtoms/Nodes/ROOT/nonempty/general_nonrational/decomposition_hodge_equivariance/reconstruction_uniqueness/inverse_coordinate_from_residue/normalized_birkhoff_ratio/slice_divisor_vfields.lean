module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_polynomial

public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The coordinates of the master blowup slice organize the atoms of the comparison matrix into
polynomial families over the cohomology of the base and of the center branches. For every bulk
class j there is a polynomial over the base ring whose coefficient of degree n is the signed
sum, over the basis of the even cohomology of the base, of the atoms of the comparison matrix
at the classes of the master blowup; the same for the branches. The support is bounded below
uniformly in the labels, so the families are polynomials over the ordinary cohomology. -/
theorem exists_vXZ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (base : Module.Basis (Σ q, ιX q) ℂ
      (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
    (center : Module.Basis (Σ q, ιZ q) ℂ
      (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (hb : ∀ i, base i = DirectSum.of _ i.1 (bX i.1 i.2))
    (hc : ∀ i, center i = ordinaryCohomologyPullback ℂ
      (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))) :
    let K := Idx(ιX,ιZ,r)
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let stride : ℕ := if Even r then 1 else 2
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    ∀ (ΨW : Matrix K K RW),
    ∃ (vX : K → L → (K →₀ ℕ) → Polynomial HX) (vZ : Fin (r - 1) → K → L → (K →₀ ℕ) → Polynomial HZ),
      (∀ j l m n, (vX j l m).coeff n = ∑ i : IX,
        (if hl : l.1 ∈ Wdeg then sgn m i.1 * coefW (ΨW (.inl i) j) ⟨l.1, hl⟩ m l.2 (n : ℤ) else 0)
          • φX i) ∧
      ∀ t j l m n, (vZ t j l m).coeff n = ∑ i : IZ,
        (if hl : l.1 ∈ Wdeg then sgn m i.1 * coefW (ΨW (.inr ⟨i.1, t, i.2⟩) j) ⟨l.1, hl⟩ m l.2 (n : ℤ)
          else 0) • φZ i := by
  classical
  intro K IX IZ p deg Xt cn Wdeg eW stride S₀W RW coefW sgn L HX HZ φX φZ ΨW
  -- the support of a Laurent polynomial is bounded above, uniformly in the index
  have hfin : ∀ (a : LaurentPolynomial ℂ), ∃ M : ℕ, ∀ n : ℕ, M ≤ n → a.coeff (n : ℤ) = 0 := by
    intro a
    refine ⟨a.coeff.support.sup (fun z => z.toNat + 1), fun n hn => ?_⟩
    by_contra hne
    have hmem : (n : ℤ) ∈ a.coeff.support := Finsupp.mem_support_iff.mpr hne
    have hle : (n : ℤ).toNat + 1 ≤ a.coeff.support.sup (fun z => z.toNat + 1) :=
      Finset.le_sup (s := a.coeff.support) (f := fun z : ℤ => z.toNat + 1) hmem
    have hnn : (n : ℤ).toNat = n := Int.toNat_natCast n
    omega
  -- the uniform bound for the base branch
  have hboundX : ∀ (j : K) (l : L) (m : K →₀ ℕ), ∃ M : ℕ, ∀ n : ℕ, M ≤ n → ∀ i : IX,
      (if hl : l.1 ∈ Wdeg then sgn m i.1 *
        ((((ΨW (.inl i) j).coeff ⟨l.1, hl⟩).coeff m).coeff l.2).coeff (n : ℤ)
        else 0) = 0 := by
    intro j l m
    by_cases hl : l.1 ∈ Wdeg
    · have hM : ∀ i : IX, ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
          ((((ΨW (.inl i) j).coeff ⟨l.1, hl⟩).coeff m).coeff l.2).coeff (n : ℤ) = 0 :=
        fun i => hfin _
      choose M hM using hM
      refine ⟨(Finset.univ : Finset IX).sup M, fun n hn i => ?_⟩
      have hsup : M i ≤ n := le_trans (Finset.le_sup (Finset.mem_univ i)) hn
      rw [dif_pos hl, hM i n hsup, mul_zero]
    · exact ⟨0, fun n _ i => by simp [hl]⟩
  -- the uniform bound for the center branches
  have hboundZ : ∀ (t : Fin (r - 1)) (j : K) (l : L) (m : K →₀ ℕ), ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      ∀ i : IZ,
      (if hl : l.1 ∈ Wdeg then sgn m i.1 *
        ((((ΨW (.inr ⟨i.1, t, i.2⟩) j).coeff ⟨l.1, hl⟩).coeff m).coeff l.2).coeff (n : ℤ)
        else 0) = 0 := by
    intro t j l m
    by_cases hl : l.1 ∈ Wdeg
    · have hM : ∀ i : IZ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
          ((((ΨW (.inr ⟨i.1, t, i.2⟩) j).coeff ⟨l.1, hl⟩).coeff m).coeff l.2).coeff (n : ℤ) = 0 :=
        fun i => hfin _
      choose M hM using hM
      refine ⟨(Finset.univ : Finset IZ).sup M, fun n hn i => ?_⟩
      have hsup : M i ≤ n := le_trans (Finset.le_sup (Finset.mem_univ i)) hn
      rw [dif_pos hl, hM i n hsup, mul_zero]
    · exact ⟨0, fun n _ i => by simp [hl]⟩
  have hvX : ∀ j : K, ∃ vX : L → (K →₀ ℕ) → Polynomial HX, ∀ l m n,
      (vX l m).coeff n = ∑ i : IX,
        (if hl : l.1 ∈ Wdeg then sgn m i.1 *
          ((((ΨW (.inl i) j).coeff ⟨l.1, hl⟩).coeff m).coeff l.2).coeff (n : ℤ)
          else 0) • φX i := by
    intro j
    have hW : ∀ s : L × (K →₀ ℕ), ∃ M : ℕ, ∀ k : ℕ, M ≤ k → ∀ o : IX,
        (if hl : s.1.1 ∈ Wdeg then sgn s.2 o.1 *
          ((((ΨW (.inl o) j).coeff ⟨s.1.1, hl⟩).coeff s.2).coeff s.1.2).coeff (k : ℤ)
          else 0) = 0 := by
      rintro ⟨l, m⟩
      exact hboundX j l m
    obtain ⟨v, hv⟩ := exists_polynomial_of_coordinates base
      (fun (n : ℕ) (o : IX) (s : L × (K →₀ ℕ)) => if hl : s.1.1 ∈ Wdeg then sgn s.2 o.1 *
        ((((ΨW (.inl o) j).coeff ⟨s.1.1, hl⟩).coeff s.2).coeff s.1.2).coeff (n : ℤ)
        else 0) hW
    refine ⟨fun l m => v (l, m), fun l m n => ?_⟩
    have hsum : (v (l, m)).coeff n = ∑ o : IX, base.repr ((v (l, m)).coeff n) o • base o :=
      (Module.Basis.sum_repr base ((v (l, m)).coeff n)).symm
    rw [hsum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [hv (l, m) n o, hb o]
  have hvZ : ∀ (t : Fin (r - 1)) (j : K), ∃ vZ : L → (K →₀ ℕ) → Polynomial HZ, ∀ l m n,
      (vZ l m).coeff n = ∑ i : IZ,
        (if hl : l.1 ∈ Wdeg then sgn m i.1 *
          ((((ΨW (.inr ⟨i.1, t, i.2⟩) j).coeff ⟨l.1, hl⟩).coeff m).coeff l.2).coeff (n : ℤ)
          else 0) • φZ i := by
    intro t j
    have hW : ∀ s : L × (K →₀ ℕ), ∃ M : ℕ, ∀ k : ℕ, M ≤ k → ∀ o : IZ,
        (if hl : s.1.1 ∈ Wdeg then sgn s.2 o.1 *
          ((((ΨW (.inr ⟨o.1, t, o.2⟩) j).coeff ⟨s.1.1, hl⟩).coeff s.2).coeff s.1.2).coeff (k : ℤ)
          else 0) = 0 := by
      rintro ⟨l, m⟩
      exact hboundZ t j l m
    obtain ⟨v, hv⟩ := exists_polynomial_of_coordinates center
      (fun (n : ℕ) (o : IZ) (s : L × (K →₀ ℕ)) => if hl : s.1.1 ∈ Wdeg then sgn s.2 o.1 *
        ((((ΨW (.inr ⟨o.1, t, o.2⟩) j).coeff ⟨s.1.1, hl⟩).coeff s.2).coeff s.1.2).coeff (n : ℤ)
        else 0) hW
    refine ⟨fun l m => v (l, m), fun l m n => ?_⟩
    have hsum : (v (l, m)).coeff n = ∑ o : IZ, center.repr ((v (l, m)).coeff n) o • center o :=
      (Module.Basis.sum_repr center ((v (l, m)).coeff n)).symm
    rw [hsum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [hv (l, m) n o, hc o]
  refine ⟨fun j => (hvX j).choose, fun t j => (hvZ t j).choose, fun j l m n => (hvX j).choose_spec l m n,
    fun t j l m n => (hvZ t j).choose_spec l m n⟩

end HodgeAtoms
