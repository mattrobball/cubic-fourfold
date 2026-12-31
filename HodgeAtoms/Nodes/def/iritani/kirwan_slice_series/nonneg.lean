module
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.regular_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.signed_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_origin
import HodgeAtoms.Nodes.def.iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
public noncomputable section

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

set_option linter.unusedSectionVars false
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

/-- The comparison matrix of the finite slice series has no negative powers of the
ramified Laurent variable. -/
theorem IsKirwanSliceSeries.comparison_nonneg
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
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
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (V U : Idx(ιX,ιZ,r) → 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        Idx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW),LaurentSeries ℂ))
    (ΨW : Matrix (Idx(ιX,ιZ,r)) (Idx(ιX,ιZ,r))
      𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        Idx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW),
        LaurentSeries (LaurentPolynomial ℂ)))
    (hS : IsKirwanSliceSeries X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt V U ΨW)
    (hXt : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ
      (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
      (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) i) :
    ∀ (i j : Idx(ιX,ιZ,r))
      (d : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1)
      (m : Idx(ιX,ιZ,r) →₀ ℕ) (k : ℤ) (y : ℤ), y < 0 →
      ((((ΨW i j).coeff d).coeff m).coeff k).coeff y = 0 := by
  let p : (Idx(ιX,ιZ,r)) → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
  let eW := masterEffectiveEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW
  obtain ⟨A, B, C, Aθ, Φθ, Tθ, Vθ, hc, -, -, ha, hΦx, hΦz, -, hsub⟩ := hS.comparison
  have ha0 := IritaniFiniteSliceComparisonColumns.blowupOrigin X I r hr codimension g ampleW h
    bX bZ hUnitX hUnitZ frame one hOne P A B C hc
  have hu := signedBlowup_isUnit
    (inst := (‹LinearOrder (Idx(ιX,ιZ,r))›).toDecidableEq)
    p eW hen.1 hen.2 bXt (Sum.elim (fun i => i.1) (fun i => i.1))
    (fun j k => A j 0 0 k)
    (by intro j k; rw [hXt]; exact ha0 j k)
    Aθ (fun i j k z => ha i j 0 0 k z)
  have hposA : ∀ i j d m k (z : ℤ), z < 0 →
      ((((Aθ i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro i j d m k z hz
    have h := ha i j d m k z
    rw [ite_eq_right (not_le.mpr hz)] at h
    exact h
  have hposΦ : ∀ i j d m k (z : ℤ), z < 0 →
      ((((Φθ i j).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro i j d m k z hz
    cases i with
    | inl i =>
        have h := hΦx i j d m k z
        rw [ite_eq_right (not_le.mpr hz)] at h
        exact h
    | inr i =>
        cases i with
        | mk q t =>
          cases t with
          | mk l i' =>
            have h := hΦz l ⟨q, i'⟩ j d m k z
            rw [ite_eq_right (not_le.mpr hz)] at h
            exact h
  have transport {f g : DecidableEq (Idx(ιX,ιZ,r))} (hfg : f = g)
      (x : ∀ i j, IsLoopBulkSubstitution p eW Vθ
        ((Φθ * @Ring.inverse _ (@Semiring.toMonoidWithZero _ (@Matrix.semiring _ _ _ _ f)) Aθ) i j)
        (ΨW i j)) :
      ∀ i j, IsLoopBulkSubstitution p eW Vθ
        ((Φθ * @Ring.inverse _ (@Semiring.toMonoidWithZero _ (@Matrix.semiring _ _ _ _ g)) Aθ) i j)
        (ΨW i j) := by
    subst hfg
    exact x
  have hsub' : ∀ i j, IsLoopBulkSubstitution p eW Vθ
      ((Φθ * @Ring.inverse _ (@Semiring.toMonoidWithZero _ (@Matrix.semiring _ _ _ _
        (‹LinearOrder (Idx(ιX,ιZ,r))›).toDecidableEq)) Aθ) i j) (ΨW i j) :=
    transport (Subsingleton.elim _ _) hsub
  exact loopComparison_nonneg p eW hen.1 hen.2 Vθ Aθ Φθ ΨW hu.1 hu.2 hposA hposΦ hsub'

end HodgeAtoms

