module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns.api
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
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

/-- The leading base unit column at nonpositive loop degrees: if the curve-class-zero,
bulk-monomial-zero coefficient of `ΨW` agrees with that of `Φθ`, then the unit base column of a
comparison family `vX` is the constant polynomial `1` at loop degree zero and vanishes at all
negative loop degrees. -/
theorem comparisonCurveSupport_leadingX
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ uX uZ N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
    let target := Sum.elim maps.2.1 (fun i : Σ d, Fin (r - 1) × ιZ d =>
      maps.2.2 i.2.1 ⟨i.1, i.2.2⟩)
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ A B C, ∀ (Aθ Φθ ΨW : Matrix K K RW) (Tθ Vθ : K → S₀W),
    IritaniFiniteSliceComparisonColumns X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C →
    (∀ i d m k, (((Tθ i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((maps.1 i).coeff d).coeff m).coeff (k / stride) else 0) →
    IsAdmissibleCoordinateInverse p eW Tθ Vθ →
    (∀ i j d m k z, coefW (Aθ i j) d m k z =
      if 0 ≤ z then sgn m (Sum.elim (fun a => a.1) (fun a => a.1) i) *
        bXt.repr ((A j d m k).coeff z.toNat) i else 0) →
    (∀ (i : IX) j d m k z, coefW (Φθ (.inl i) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bX i.1).repr (((B j d m k).coeff z.toNat) i.1) i.2 else 0) →
    (∀ (l : Fin (r - 1)) (i : IZ) j d m k z, coefW (Φθ (.inr ⟨i.1,l,i.2⟩) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((C l j d m k).coeff z.toNat)) i.1) i.2 else 0) →
    IsUnit Aθ →
    (∀ i j, IsLoopBulkSubstitution p eW Vθ ((Φθ * Ring.inverse Aθ) i j) (ΨW i j)) →
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : IsProjective X.over.hom := X.projective
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
    let chow := (cycleClass (X := X.over.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.over.left ≤ cyclesOfDimension X.over.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl := (projectiveCycleClass X.over 1).toAddMonoidHom.comp (rationalize.comp chow)
    let mk := QuotientAddGroup.mk' (⨅ L, (oneCyclePairing X.over.hom L).ker)
    -- the coordinates of the points of the base and of the center branches
    ∀ V U UW : K → S₀W, IsAdmissibleCoordinateInverse p eW maps.1 V →
    (∀ i, NovikovSuperSubstitution p eW V (target i) (U i)) →
    (∀ i d m k, (((UW i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((U i).coeff d).coeff m).coeff (k / stride) else 0) →
    -- the points, with the constant divisor of a branch moved into the character
    let point (i : K) (l : L) (m : K →₀ ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then (((UW i).coeff ⟨l.1, hl⟩).coeff m).coeff l.2 else 0
    let τY (l : L) (m : K →₀ ℕ) : HY := if l = 0 then ∑ a, if m = Finsupp.single a 1 then bXt a else 0 else 0
    let τX (l : L) (m : K →₀ ℕ) : HX := ∑ i, point (.inl i) l m • φX i
    let τZ (j : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      ∑ i : IZ, point (.inr ⟨i.1, j, i.2⟩) l m • φZ i +
        (if l = (0, -(stride : ℤ)) ∧ m = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) • 1 else 0) -
        (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension j) else 0)
    -- the comparison in families: the bulk monomial is to the left of the class
    let entry (i j : K) (q : ℕ) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then sgn m q * coefW (ΨW i j) ⟨l.1, hl⟩ m l.2 n else 0
    ∀ (vX : K → L → (K →₀ ℕ) → Polynomial HX) (vZ : Fin (r - 1) → K → L → (K →₀ ℕ) → Polynomial HZ),
    (∀ j l m n, (vX j l m).coeff n = ∑ i : IX, entry (.inl i) j i.1 l m n • φX i) →
    (∀ t j l m n, (vZ t j l m).coeff n = ∑ i : IZ, entry (.inr ⟨i.1, t, i.2⟩) j i.1 l m n • φZ i) →
    (∀ i j, ((ΨW i j).coeff 0).coeff 0 = ((Φθ i j).coeff 0).coeff 0) →
    ∀ i₀ : ιX 0, bX 0 i₀ = unitClass (TopCat.of (ComplexPoint X.over)) →
      ∀ k : ℤ, k ≤ 0 →
        vX (.inl ⟨(0 : ℕ), i₀⟩)
          (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 =
          if k = 0 then Polynomial.C 1 else 0 := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HY HZ φX φZ
  intro hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ hAθ hΦinl hΦinr hIsUnit hSubLoop
  intro chow rationalize cl mk V0 U0 UW0 adm nsub
  intro hUW point τY τX τZ entry
  intro vX vZ hvX hvZ horigin i₀ hi₀ k hk
  classical
  have hodd0 : TauCeti.oddDegree p (0 : K →₀ ℕ) = 0 := map_zero _
  have hsgn0 (i : ℕ) : sgn (0 : K →₀ ℕ) i = 1 := by
    show (-1 : ℂ) ^ (TauCeti.oddDegree p 0 * i) = 1
    rw [hodd0, zero_mul, pow_zero]
  have hφ1 : φX ⟨(0 : ℕ), i₀⟩ = 1 := by
    rw [one_ordinaryCohomologyRing (ComplexPoint X.over)]
    exact congrArg (DirectSum.of (fun n : ℕ =>
      ((TopCat.of (ComplexPoint X.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type _)) 0)
      (hi₀.trans (TopCat.singularCohomologyZeroOne_def _).symm)
  have hu0 : (φX ⟨(0 : ℕ), i₀⟩) 0 = bX 0 i₀ := by
    show (DirectSum.of (fun n : ℕ =>
      ((TopCat.of (ComplexPoint X.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type _)) 0 (bX 0 i₀)) 0 = bX 0 i₀
    rw [DirectSum.of_apply]
    simp
  have hBpoly : B (.inl ⟨(0 : ℕ), i₀⟩) (0 : Wdeg) (0 : K →₀ ℕ) k =
      if k = 0 then Polynomial.C (φX ⟨(0 : ℕ), i₀⟩) else 0 := by
    obtain ⟨maps', word, hmaps, hword, hcols3⟩ :=
      (iritaniFiniteSliceComparisonColumns_iff X I r hr codimension g ampleW h bX bZ
        hUnitX hUnitZ frame P A B C).mp hcols
    have hs : (0 : ℤ) < ((ramification_index.ramificationIndex (r : ℤ)
        (by exact_mod_cast hr) : ℕ) : ℤ) := by
      exact_mod_cast ramification_index.ramificationIndex_pos (r : ℤ) (by exact_mod_cast hr)
    have hlt : k < ((ramification_index.ramificationIndex (r : ℤ)
        (by exact_mod_cast hr) : ℕ) : ℤ) := by omega
    have hB := (fourierBCInitialColumns X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
      frame one hOne P hP maps' word hmaps hword).1 ⟨(0 : ℕ), i₀⟩ k hlt
    have hBformula := (hcols3 (.inl ⟨(0 : ℕ), i₀⟩) (0 : Wdeg)
      (0 : K →₀ ℕ) k).2.1
    rw [finiteSliceRestrictionCoefficient_zero] at hBformula
    rw [hBformula]
    exact hB
  have hΦ (i : IX) (n : ℕ) :
      coefW (Φθ (.inl i) (.inl ⟨(0 : ℕ), i₀⟩)) (0 : Wdeg) (0 : K →₀ ℕ) k (n : ℤ) =
        (bX i.1).repr
          (((B (.inl ⟨(0 : ℕ), i₀⟩) (0 : Wdeg) (0 : K →₀ ℕ) k).coeff n) i.1) i.2 := by
    have h := hΦinl i (.inl ⟨(0 : ℕ), i₀⟩) (0 : Wdeg) 0 k (n : ℤ)
    rw [h]
    have hnn : (0 : ℤ) ≤ (n : ℤ) := by omega
    rw [if_pos hnn, hsgn0 (i.1), one_mul, Int.toNat_natCast]
  apply Polynomial.ext_iff.mpr
  intro n
  rw [hvX (.inl ⟨(0 : ℕ), i₀⟩) (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 n]
  have hcoefW (i : IX) :
      entry (.inl i) (.inl ⟨(0 : ℕ), i₀⟩) i.1
          (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 n =
        (bX i.1).repr
          (((B (.inl ⟨(0 : ℕ), i₀⟩) (0 : Wdeg) (0 : K →₀ ℕ) k).coeff n) i.1) i.2 := by
    have hmem : (0 : N₁[X.over] × (Fin 3 → ℤ)) ∈ Wdeg := by
      simpa using AddSubmonoid.zero_mem Wdeg
    show (if hl : (0 : N₁[X.over] × (Fin 3 → ℤ)) ∈ Wdeg then sgn (0 : K →₀ ℕ) i.1 *
        coefW (ΨW (.inl i) (.inl ⟨(0 : ℕ), i₀⟩)) ⟨0, hl⟩ (0 : K →₀ ℕ) k n else 0) = _
    have hzero : (⟨(0 : N₁[X.over] × (Fin 3 → ℤ)), hmem⟩ : Wdeg) = 0 := Subtype.ext rfl
    rw [dif_pos hmem, hsgn0 (i.1), one_mul, hzero]
    have hΨ := congrArg (fun s : LaurentSeries (LaurentPolynomial ℂ) =>
      (s.coeff k).coeff (n : ℤ)) (horigin (.inl i) (.inl ⟨(0 : ℕ), i₀⟩))
    have hΨcoef : coefW (ΨW (.inl i) (.inl ⟨(0 : ℕ), i₀⟩))
        (0 : Wdeg) (0 : K →₀ ℕ) k (n : ℤ) =
        coefW (Φθ (.inl i) (.inl ⟨(0 : ℕ), i₀⟩)) (0 : Wdeg) (0 : K →₀ ℕ) k (n : ℤ) := by
      simpa [coefW] using hΨ
    rw [hΨcoef]
    exact hΦ i n
  have hBcoeff : (B (.inl ⟨(0 : ℕ), i₀⟩) (0 : Wdeg) (0 : K →₀ ℕ) k).coeff n =
      if k = 0 ∧ n = 0 then φX ⟨(0 : ℕ), i₀⟩ else 0 := by
    rw [hBpoly]
    by_cases hk0 : k = 0
    · rw [if_pos hk0, Polynomial.coeff_C]
      by_cases hn0 : n = 0
      · rw [if_pos hn0, if_pos ⟨hk0, hn0⟩]
      · rw [if_neg hn0, if_neg (fun h => hn0 h.2)]
    · rw [if_neg hk0, Polynomial.coeff_zero, if_neg (fun h => hk0 h.1)]
  have hsum :
      (∑ i : IX, entry (.inl i) (.inl ⟨(0 : ℕ), i₀⟩) i.1
          (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 n • φX i) =
        ∑ i : IX, (bX i.1).repr
          (((B (.inl ⟨(0 : ℕ), i₀⟩) (0 : Wdeg) (0 : K →₀ ℕ) k).coeff n) i.1) i.2 • φX i :=
    Finset.sum_congr rfl fun i _ => by rw [hcoefW i]
  have hterm0 (i : IX) :
      (bX i.1).repr ((φX ⟨(0 : ℕ), i₀⟩) i.1) i.2 • φX i =
        if i = ⟨(0 : ℕ), i₀⟩ then 1 else 0 := by
    by_cases hq : i.1 = 0
    · obtain ⟨q, i2⟩ := i
      simp only at hq
      subst q
      rw [hu0, Module.Basis.repr_self_apply]
      by_cases hi2 : i2 = i₀
      · subst hi2
        simpa using hφ1
      · have hne : (⟨(0 : ℕ), i2⟩ : Σ d, ιX d) ≠ ⟨(0 : ℕ), i₀⟩ := by
          intro h
          injection h with hq' hi2'
          exact hi2 hi2'
        simp [Ne.symm hi2, hne]
    · have hz : (φX ⟨(0 : ℕ), i₀⟩) i.1 = 0 := by
        show (DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint X.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type _)) 0 (bX 0 i₀)) i.1 = 0
        exact DirectSum.of_eq_of_ne (β := fun n : ℕ =>
          ((TopCat.of (ComplexPoint X.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type _))
          (0 : ℕ) i.1 (bX 0 i₀) hq
      have hne : i ≠ ⟨(0 : ℕ), i₀⟩ := fun h => hq (by simp [h])
      simp [hz, hne]
  have hunitSum :
      (∑ i : IX, (bX i.1).repr ((φX ⟨(0 : ℕ), i₀⟩) i.1) i.2 • φX i) = 1 := by
    rw [Finset.sum_congr rfl (fun i _ => hterm0 i)]
    rw [Finset.sum_eq_single ⟨(0 : ℕ), i₀⟩ (fun i _ hi => by rw [if_neg hi])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [if_pos rfl]
  rw [hsum, hBcoeff]
  by_cases hkn : k = 0 ∧ n = 0
  · rw [if_pos hkn]
    rw [hkn.1, if_pos rfl, Polynomial.coeff_C, if_pos hkn.2]
    exact hunitSum
  · rw [if_neg hkn]
    simp only [DFinsupp.zero_apply, map_zero, Finsupp.zero_apply, zero_smul,
      Finset.sum_const_zero]
    by_cases hk0 : k = 0
    · rw [if_pos hk0, Polynomial.coeff_C, if_neg (fun hn => hkn ⟨hk0, hn⟩)]
    · rw [if_neg hk0, Polynomial.coeff_zero]

end HodgeAtoms
