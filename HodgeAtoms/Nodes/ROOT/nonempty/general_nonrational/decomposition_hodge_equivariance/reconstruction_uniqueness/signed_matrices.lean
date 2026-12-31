module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.comparison_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.signed_realization
import HodgeAtoms.Nodes.«def».iritani.graded_basis_component
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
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

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections


local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)

/-- Realize the signed blowup and combined comparison columns in the full master loop ring. -/
theorem IritaniFiniteSliceComparisonColumns.signedMatrices
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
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
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    (A : Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 → (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (B : Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 → (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
    (C : Fin (r - 1) → Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 →
      (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (hcols : IritaniFiniteSliceComparisonColumns X I r hr codimension g ampleW h bX bZ
      hUnitX hUnitZ frame P A B C)
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hbXt : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ
      (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
      (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) i) :
    let K := Idx(ιX,ιZ,r)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let L := LaurentSeries (LaurentPolynomial ℂ)
    let R := TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p (AlgHom.id L L)) _ eW
    let coef (x : R) d m k z := (((x.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    let cn := masterCenterNormalData X I r hr codimension
    ∃ Aθ Φθ : Matrix K K R,
      (∀ i j d m k z, coef (Aθ i j) d m k z =
        if 0 ≤ z then sgn m (Sum.elim (fun a => a.1) (fun a => a.1) i) *
          bXt.repr ((A j d m k).coeff z.toNat) i else 0) ∧
      (∀ (i : Σ q, ιX q) j d m k z, coef (Φθ (.inl i) j) d m k z =
        if 0 ≤ z then sgn m i.1 *
          (bX i.1).repr (((B j d m k).coeff z.toNat) i.1) i.2 else 0) ∧
      ∀ (l : Fin (r - 1)) (i : Σ q, ιZ q) j d m k z, coef (Φθ (.inr ⟨i.1,l,i.2⟩) j) d m k z =
        if 0 ≤ z then sgn m i.1 *
          (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            ((C l j d m k).coeff z.toNat)) i.1) i.2 else 0 := by
  intro K lat p eW L R coef sgn cn
  let D := lat.2.1.1
  let deg : K → ℕ := Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2)
  let plain : K → ℕ := Sum.elim (fun i => i.1) (fun i => i.1)
  let u : ℤ := if Even (r : ℤ) then -2 else -1
  have hu : u < 0 := by unfold u; split <;> decide
  let w (i : K) := 2 - (deg i : ℤ)
  let gr (d : D) := lat.1.2.2.2 d.val
  have hfin : ∀ c : ℝ, {d : D | eW d < c}.Finite :=
    (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW).2
  have hw := IritaniFiniteSliceComparisonColumns.weight X I r hr codimension g ampleW h bX bZ
    hUnitX hUnitZ frame P A B C hcols
  have hb (i : K) (q : ℕ) (hne : q ≠ deg i) : (bXt i) q = 0 := by
    rw [hbXt]
    exact finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ _ _ i q hne
  -- The sign uses unshifted cohomological parity, even in exceptional rows.
  have ha (i j : K) : ∃ x : R, ∀ d m k z, coef x d m k z =
      if 0 ≤ z then sgn m (plain i) * bXt.repr ((A j d m k).coeff z.toNat) i else 0 := by
    refine exists_signedLoopEntry p eW hfin u hu gr w (plain i)
      ((deg j : ℤ) - deg i + plain i) (fun d m k z => bXt.repr ((A j d m k).coeff z) i) ?_
    intro d m k z hn
    have hn' := directSum_component_ne_zero_of_repr_ne_zero bXt deg hb _ i hn
    obtain ⟨ho, he⟩ := (hw j d m k z (deg i)).1 hn'
    refine ⟨ho, ?_⟩
    change gr d + k * u + m.sum (fun t n => (n : ℤ) * w t) + 2 * (z : ℤ) + deg i =
      (deg j : ℤ) at he
    omega
  have hx (i : Σ q, ιX q) (j : K) : ∃ x : R, ∀ d m k z, coef x d m k z =
      if 0 ≤ z then sgn m i.1 * (bX i.1).repr (((B j d m k).coeff z.toNat) i.1) i.2 else 0 := by
    refine exists_signedLoopEntry p eW hfin u hu gr w i.1 (deg j)
      (fun d m k z => (bX i.1).repr (((B j d m k).coeff z) i.1) i.2) ?_
    intro d m k z hn
    apply (hw j d m k z i.1).2.1
    intro he
    apply hn
    rw [he, map_zero]
    rfl
  have hz (l : Fin (r-1)) (i : Σ q, ιZ q) (j : K) : ∃ x : R, ∀ d m k z, coef x d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((C l j d m k).coeff z.toNat)) i.1) i.2 else 0 := by
    refine exists_signedLoopEntry p eW hfin u hu gr w i.1 ((deg j : ℤ) - r)
      (fun d m k z => (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((C l j d m k).coeff z)) i.1) i.2) ?_
    intro d m k z hn
    apply (hw j d m k z i.1).2.2 l
    intro he
    apply hn
    have hq := Stack.ordinaryCohomologyPullback_apply ℂ
      (TopCat.ofHom (Point.continuousMap cn.2.1.inv)) ((C l j d m k).coeff z) i.1
    refine (congrArg (fun y => (bZ i.1).repr y i.2) hq).trans ?_
    rw [he, map_zero, map_zero]
    rfl
  choose a ha' using ha
  choose x hx' using hx
  choose y hy' using hz
  let Φ : Matrix K K R := Matrix.of (Sum.elim x (fun i => y i.2.1 ⟨i.1,i.2.2⟩))
  exact ⟨Matrix.of a, Φ, ha', hx', hy'⟩

end HodgeAtoms
