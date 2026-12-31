module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps.values
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.slice_divisor_vprime
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_column_transport_coordinates
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.divisor_derivative.common_weight
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.bulk_derivative.zero_word
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.center_bound.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.exponent_facts
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.finite_cone
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_phi
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_rho
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.cone_finite
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit.pole_submonoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.pullback_base_weight_congruence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.single_degree

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))
local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)

/-- Pulling back `finite_lists_prod_cone` along an injective additive homomorphism `e : Λ →+ L`. -/
theorem finite_lists_prod_cone_map {Λ L J : Type} [AddCommGroup Λ] [AddCommGroup L] [LinearOrder J]
    (cone : AddSubmonoid Λ) (φ : Λ →+ ℝ)
    (hφp : ∀ l ∈ cone, l ≠ 0 → 0 < φ l)
    (hφf : ∀ B : ℝ, {l : Λ | l ∈ cone ∧ φ l ≤ B}.Finite)
    (e : Λ →+ L) (he : Function.Injective e)
    (x : L × (J →₀ ℕ)) (hx : x ∈ (cone.map e).prod (⊤ : AddSubmonoid (J →₀ ℕ))) :
    {fs : List (L × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ (cone.map e).prod (⊤ : AddSubmonoid (J →₀ ℕ)) ∧ y ≠ 0) ∧
      fs.sum = x}.Finite := by
  obtain ⟨l0, hl0, rfl_l⟩ := AddSubmonoid.mem_map.mp (AddSubmonoid.mem_prod.mp hx).1
  have hbase := finite_lists_prod_cone (J := J) cone φ hφp hφf (l0, x.2)
    (AddSubmonoid.mem_prod.mpr ⟨hl0, trivial⟩)
  refine (hbase.image (List.map fun y : Λ × (J →₀ ℕ) => (e y.1, y.2))).subset ?_
  rintro fs ⟨hfs_all, hfs_sum⟩
  have hex_pre : ∀ (L' : List (L × (J →₀ ℕ))),
      (∀ y ∈ L', y ∈ (cone.map e).prod (⊤ : AddSubmonoid (J →₀ ℕ)) ∧ y ≠ 0) →
      ∃ M' : List (Λ × (J →₀ ℕ)),
        (∀ z ∈ M', z ∈ cone.prod (⊤ : AddSubmonoid (J →₀ ℕ)) ∧ z ≠ 0) ∧
        M'.map (fun z => (e z.1, z.2)) = L' := by
    intro L'
    induction L' with
    | nil => intro _; exact ⟨[], (fun _ h => nomatch h), rfl⟩
    | cons y ys ih =>
      intro hy
      obtain ⟨hymem, hyne⟩ := hy y List.mem_cons_self
      obtain ⟨a, ha, hae⟩ := AddSubmonoid.mem_map.mp (AddSubmonoid.mem_prod.mp hymem).1
      obtain ⟨M', hM', hM'eq⟩ := ih fun z hz => hy z (List.mem_cons_of_mem y hz)
      refine ⟨(a, y.2) :: M', fun z hz => ?_, by simp [hae, hM'eq]⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · refine ⟨AddSubmonoid.mem_prod.mpr ⟨ha, trivial⟩, fun h0 => hyne ?_⟩
        have ha0 : a = 0 := congrArg Prod.fst h0
        have hy20 : y.2 = 0 := congrArg Prod.snd h0
        exact Prod.ext (by rw [← hae, ha0, map_zero]; rfl) hy20
      · exact hM' z hz'
  obtain ⟨M', hM'all, hM'map⟩ := hex_pre fs hfs_all
  refine ⟨M', ⟨hM'all, ?_⟩, hM'map⟩
  have hmap_sum : ∀ L' : List (Λ × (J →₀ ℕ)),
      (L'.map fun z => (e z.1, z.2)).sum = (e L'.sum.1, L'.sum.2) := by
    intro L'; induction L' with
    | nil => exact Prod.ext (map_zero e).symm rfl
    | cons z zs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, map_add]
  have hsum_eq : (e M'.sum.1, M'.sum.2) = x := by rw [← hmap_sum M', hM'map, hfs_sum]
  exact Prod.ext (he ((congrArg (Prod.fst : L × (J →₀ ℕ) → L) hsum_eq).trans rfl_l.symm))
    (congrArg (Prod.snd : L × (J →₀ ℕ) → (J →₀ ℕ)) hsum_eq)

/-- Blowup target restriction of the divisor derivative of a homogeneous Fourier source word. -/
theorem comparison_divisor_restrict_blowup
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
    (one : Fin N)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))] :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Wdeg := lat.2.1.1
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let L := Λ × ℤ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let J := Fin N ×ₗ ℕ
    let θ (a : J) : ℤ := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let chamber (l : L) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
    let laurent (l : L) := l.1 ∈ Wdeg
    let chamberDegree (l : L) := lat.1.2.2.2 l.1
    let laurentDegree (l : L) := lat.1.2.2.2 l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
    let coordinates := finiteSliceMasterCoordinates X I r hr codimension g h bX bZ uX uZ N frame.basis
    let sRam : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)
    let aExp : Λ := (0, ![0, -1, 1])
    let exY (d : effectiveNumericalCurveClasses Xt.structureMap) : L :=
      (((ex.2.1 d).1, 0), (stride : ℤ) * ((r : ℤ) - 1) * (ex.2.1 d).2 2)
    let τY_slice (l : L) (m : K →₀ ℕ) : HY :=
      if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then
        finiteSliceBlowupMap X I r hr codimension g h bX bZ uX uZ N frame.basis frame.degree P
          inferInstance inferInstance (l.1 + (l.2 / sRam) • aExp) m
      else 0
    ∀ (maps : FourierProjectionMaps G
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree θ)
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree θ)
        (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree θ) r),
      CompletedFourierProjections X I r hr codimension g ampleW h N frame.basis frame.degree P maps →
    ∀ (w : ℤ) (p₀ p' : effectiveNumericalCurveClasses (W[X.over,I]).hom → (J →₀ ℕ) → ((Fin N × ℕ) →₀ Polynomial ℂ))
      (R₀ R' : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW)
      (t₀ : G.1 w) (t' : G.1 (w + 2)),
      MasterFourierHomogeneousInput X I r hr codimension g ampleW N frame.basis frame.degree w p₀ R₀ →
      MasterFourierHomogeneousInput X I r hr codimension g ampleW N frame.basis frame.degree (w + 2) p' R' →
      t₀.val = masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R₀ →
      t'.val = masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R' →
    ∀ (vY₀ : L → (K →₀ ℕ) → Polynomial HY),
      (∀ (d : Wdeg) n k, vY₀ (d.val, k) n =
        if sRam ∣ k then finiteSliceRestrictionCoefficient p coordinates
          (maps.blowupValue w t₀ (d.val + (k / sRam) • aExp, 0)) n else 0) →
      (∀ l n, l.1 ∉ Wdeg → vY₀ l n = 0) →
    ∀ (nY : ℕ) (cY : Module.Basis (Fin nY) ℂ HY) (dY : Fin nY → ℕ)
      (BY : HY ≃ₗ[ℂ] Module.Dual ℂ HY)
      (corY : effectiveNumericalCurveClasses Xt.structureMap → ℕ → List HY → Module.Dual ℂ HY),
      OrdinaryFundamentalSolutionInputs Xt BY corY →
    ∀ (dη wt : L →+ ℂ) (ξY : HY),
      (∀ l : L, l.1 ∈ Wdeg → dη l = wt l) →
      dη (0, sRam) = -dη ((0, ![0, 1, -1]), 0) →
      (∀ τ, FourierCoefficientReindex (fun l : Λ => (l, (0 : ℤ))) P.blowup.primary τ →
        maps.blowupValue (w + 2) t' =
          divisorVPrime Xt θ (fun d => (ex.2.1 d, 0)) (fun _ => 1) cY dY BY corY dη ξY τ
            (maps.blowupValue w t₀)) →
    ∀ (d : Wdeg) m k,
      let chamberIndex : Λ := (d.val.1, ![d.val.2 0, d.val.2 1 - k / sRam, k / sRam])
      divisorVPrime Xt deg exY (fun _ => 1) cY dY BY corY wt ξY τY_slice vY₀ (d.val, k) m =
        if sRam ∣ k then finiteSliceRestrictionCoefficient p coordinates
          (maps.blowupValue (w + 2) t' (chamberIndex, 0)) m else 0 := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro F H K p deg uX uZ Xt cn Λ lat Wdeg stride ex L HY J θ chamber laurent
    chamberDegree laurentDegree G coordinates sRam aExp exY τY_slice
    maps hmaps w p₀ p' R₀ R' t₀ t' hR₀ hR' ht₀ ht' vY₀ hvY_in hvY_out
    nY cY dY BY corY hiY dη wt ξY hdη_eq_wt hdη_s hdivT
  obtain ⟨_, hcoord_par, hla_inj, _, hla_chamberIndex, hla_eq_iff, _, hd_last_zero, _, _⟩ :=
    comparison_column_transport_coordinates X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame
  have hdeg_par : ∀ i : K, Odd (deg i) ↔ p i = 1 := by
    rintro (i | i) <;>
    · change Odd (i.1 : ℤ) ↔ (i.1 : ZMod 2) = 1
      rw [Int.odd_natCast, ZMod.natCast_eq_one_iff_odd]
  let sNat : ℕ := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let sub := blowupSubstitutionCoordinates N₁[X.over] sNat
  let la : Λ →+ L := sub.1.prod sub.2
  let incl : Λ →+ L := AddMonoidHom.inl Λ ℤ
  have hincl_inj : Function.Injective incl := fun _ _ h => congrArg Prod.fst h
  have hstride_mul : (stride : ℤ) * ((r : ℤ) - 1) = sRam := by
    have hnat := ramificationIndex_natCast (r : ℤ) (by exact_mod_cast hr)
    change sRam = if Even (r : ℤ) then (r : ℤ) - 1 else 2 * ((r : ℤ) - 1) at hnat
    have hev : Even (r : ℤ) ↔ Even r := by
      constructor <;> rintro ⟨m, hm⟩
      · exact ⟨m.toNat, by omega⟩
      · exact ⟨m, by omega⟩
    rw [hnat]
    by_cases hrE : Even r
    · change ((if Even r then (1 : ℕ) else 2 : ℕ) : ℤ) * ((r : ℤ) - 1) = _
      rw [ite_eq_left hrE, ite_eq_left (hev.mpr hrE), Nat.cast_one, one_mul]
    · change ((if Even r then (1 : ℕ) else 2 : ℕ) : ℤ) * ((r : ℤ) - 1) = _
      rw [ite_eq_right hrE, ite_eq_right (mt hev.mp hrE), Nat.cast_ofNat]
  have hchamber_eq : ∀ (d : Wdeg) (k : ℤ),
      d.val + (k / sRam) • aExp = (d.val.1, ![d.val.2 0, d.val.2 1 - k / sRam, k / sRam]) := by
    intro d k
    have hz : d.val.2 2 = 0 := hd_last_zero d
    refine Prod.ext (by show d.val.1 + (k / sRam) • (0 : N₁[X.over]) = d.val.1; rw [smul_zero, add_zero])
      (funext fun idx => ?_)
    fin_cases idx
    · show d.val.2 0 + (k / sRam) * 0 = d.val.2 0; ring
    · show d.val.2 1 + (k / sRam) * (-1) = d.val.2 1 - k / sRam; ring
    · show d.val.2 2 + (k / sRam) * 1 = k / sRam; rw [hz]; ring
  have hFib := blowupFiberClasses_mem_qW ℂ X.over I r hr codimension _ g
  have hsub1_Ct : ∀ l ∈ lat.2.1.2.2, sub.1 l ∈ Wdeg := by
    intro l hl
    obtain ⟨q, hq, m, n, rfl⟩ := blowupCt_decomp X I r hr codimension g l hl
    rw [map_add, map_add, map_zsmul, map_zsmul]
    have hq_eq : sub.1 q = q := by
      have hq2 : q.2 2 = 0 := hd_last_zero ⟨q, hq⟩
      rw [(blowupSubstitutionCoordinates_apply N₁[X.over] sNat q).1]
      refine Prod.ext rfl (funext fun idx => ?_)
      fin_cases idx <;> simp [hq2]
    have hg1 : sub.1 (0, ![0, 1, -1]) = 0 := by
      rw [(blowupSubstitutionCoordinates_apply N₁[X.over] sNat _).1]
      refine Prod.ext rfl (funext fun idx => ?_); fin_cases idx <;> simp
    have hg2 : sub.1 (0, ![0, 0, 1]) = (0, ![0, 1, 0]) := by
      rw [(blowupSubstitutionCoordinates_apply N₁[X.over] sNat _).1]
      refine Prod.ext rfl (funext fun idx => ?_); fin_cases idx <;> simp
    rw [hq_eq, hg1, hg2, smul_zero, add_zero, natCast_zsmul]
    exact Wdeg.add_mem hq (Wdeg.nsmul_mem hFib.2 n)
  have hmk_la : ∀ {A : Type} [AddCommGroup A] (f : Λ → (J →₀ ℕ) → A),
      (∀ l m, l ∉ lat.2.1.2.2 → f l m = 0) →
      FourierCoefficientReindex la f
        (fun l m => if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then f (l.1 + (l.2 / sRam) • aExp) m else 0) := by
    intro A _ f hf
    obtain ⟨out, hout⟩ := fourierCoefficientReindex_exists_of_fibre_finite (exponent := la) (v := f)
      fun l m => ((Set.finite_singleton l).preimage hla_inj.injOn).subset fun d hd => hd.1
    have heq : out = fun l m => if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then
        f (l.1 + (l.2 / sRam) • aExp) m else 0 := by
      funext l m
      by_cases hl : l.1 ∈ Wdeg ∧ sRam ∣ l.2
      · rw [ite_eq_left hl]
        have hch : la (l.1 + (l.2 / sRam) • aExp) = l := by
          rw [hchamber_eq ⟨l.1, hl.1⟩ l.2]; exact hla_chamberIndex ⟨l.1, hl.1⟩ l.2 hl.2
        calc out l m = out (la (l.1 + (l.2 / sRam) • aExp)) m := by rw [hch]
          _ = _ := fourierCoefficientReindex_apply_of_injective hout hla_inj _ m
      · rw [ite_eq_right hl]
        refine fourierCoefficientReindex_eq_zero hout l m fun d hd => ?_
        by_contra hne
        have hd_c : d ∈ lat.2.1.2.2 := by by_contra hnot; exact hne (hf d m hnot)
        have h1 : l.1 ∈ Wdeg := by rw [← congrArg Prod.fst hd]; exact hsub1_Ct d hd_c
        exact hl ⟨h1, ((hla_eq_iff d ⟨l.1, h1⟩ l.2).mp hd).1⟩
    rwa [← heq]
  obtain ⟨_, _, _, _, vt, _, _, _, _, hvt, _, _, _, hrT, _, _⟩ :=
    completedFourierProjections_zero_word X I r hr codimension g ampleW h N
      frame.basis frame.degree P maps hmaps w p₀ R₀ hR₀ t₀ ht₀
  obtain ⟨_, _, _, _, vt', _, _, _, _, hvt', _, _, _, hrT', _, _⟩ :=
    completedFourierProjections_zero_word X I r hr codimension g ampleW h N
      frame.basis frame.degree P maps hmaps (w + 2) p' R' hR' t' ht'
  obtain ⟨_, hP0T, _⟩ :=
    geometricFourierUnitFactorization_primary_zero X I r hr codimension g ampleW N
      frame.basis one frame.degree frame.homogeneous P hP
  obtain ⟨_, φXt, _, _, hφXtpos, hφXtfin⟩ := coneWeights_exists X I r hr codimension g
  let tauY_incl : L → (J →₀ ℕ) → HY := fun l m => if l.2 = 0 then P.blowup.primary l.1 m else 0
  have htauY_incl : FourierCoefficientReindex incl P.blowup.primary tauY_incl := by
    obtain ⟨out, hout, hout0, houtne⟩ := fourierCoefficientReindex_exists_inclusion P.blowup.primary
    have heq : out = tauY_incl := by
      funext ⟨l1, k⟩ m
      dsimp only [tauY_incl]
      by_cases hk : k = 0
      · subst hk; rw [ite_eq_left rfl, hout0]
      · rw [ite_eq_right hk, houtne l1 k m hk]
    rwa [← heq]
  let tauY_la : L → (J →₀ ℕ) → HY := fun l m =>
    if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then P.blowup.primary (l.1 + (l.2 / sRam) • aExp) m else 0
  have htauY_la : FourierCoefficientReindex la P.blowup.primary tauY_la :=
    hmk_la P.blowup.primary fun l m hl => (P.blowup.support l m (Or.inl hl)).1
  let vY_la : L → (J →₀ ℕ) → Polynomial HY := fun l m =>
    if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then maps.blowupValue w t₀ (l.1 + (l.2 / sRam) • aExp, 0) m else 0
  have hvY_la : FourierCoefficientReindex la vt vY_la := by
    have heq : vY_la = fun l m =>
        if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then vt (l.1 + (l.2 / sRam) • aExp) m else 0 := by
      funext l m
      dsimp only [vY_la]
      by_cases hl : l.1 ∈ Wdeg ∧ sRam ∣ l.2
      · rw [ite_eq_left hl, ite_eq_left hl]
        exact fourierCoefficientReindex_apply_of_injective hrT hincl_inj _ m
      · rw [ite_eq_right hl, ite_eq_right hl]
    rw [heq]; exact hmk_la vt fun l m hl => (hvt l m hl).1
  let vY'_la : L → (J →₀ ℕ) → Polynomial HY := fun l m =>
    if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then maps.blowupValue (w + 2) t' (l.1 + (l.2 / sRam) • aExp, 0) m else 0
  have hvY'_la : FourierCoefficientReindex la vt' vY'_la := by
    have heq : vY'_la = fun l m =>
        if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then vt' (l.1 + (l.2 / sRam) • aExp) m else 0 := by
      funext l m
      dsimp only [vY'_la]
      by_cases hl : l.1 ∈ Wdeg ∧ sRam ∣ l.2
      · rw [ite_eq_left hl, ite_eq_left hl]
        exact fourierCoefficientReindex_apply_of_injective hrT' hincl_inj _ m
      · rw [ite_eq_right hl, ite_eq_right hl]
    rw [heq]; exact hmk_la vt' fun l m hl => (hvt' l m hl).1
  have hvt_odd : ∀ l m, (∃ a, Odd (θ a) ∧ 1 < m a) → vt l m = 0 := by
    intro l m hm
    rw [← fourierCoefficientReindex_apply_of_injective hrT hincl_inj l m]
    exact (mem_fourierTargetPositivePiece_iff.mp (maps.blowupValue_mem w t₀)).1 (l, 0) m (Or.inr hm)
  have hdivT' := hdivT tauY_incl htauY_incl
  have hvt'_eq : vt' = divisorVPrime Xt θ ex.2.1 (fun _ => 1) cY dY BY corY
      (dη.comp incl) ξY P.blowup.primary vt := by
    obtain ⟨out, hout⟩ := fourierCoefficientReindex_exists_of_fibre_finite (exponent := incl)
      (v := divisorVPrime Xt θ ex.2.1 (fun _ => 1) cY dY BY corY (dη.comp incl) ξY P.blowup.primary vt)
      fun l m => ((Set.finite_singleton l).preimage hincl_inj.injOn).subset fun d hd => hd.1
    have hre1 : ∀ l m, out l m = divisorVPrime Xt θ (fun d => incl (ex.2.1 d)) (fun _ => 1)
        cY dY BY corY dη ξY tauY_incl (maps.blowupValue w t₀) l m := by
      intro l m
      have h1 := divisorVPrime_reindex Xt θ ex.2.1 (fun _ => 1) cY dY BY corY hiY
        P.blowup.primary vt hvt_odd (dη.comp incl) ξY incl hincl_inj 0 1 dη (fun _ => rfl)
        tauY_incl (maps.blowupValue w t₀) htauY_incl
        ((congrArg₂ (fun e f => FourierCoefficientReindex e f (maps.blowupValue w t₀))
          (funext fun l => add_zero (incl l)) (by funext l m; exact one_smul ℂ _)).mpr hrT)
        out
        ((congrArg₂ (fun e f => FourierCoefficientReindex e f out)
          (funext fun l => add_zero (incl l)) (by funext l m; exact one_smul ℂ _)).mpr hout) l m
      simpa only [map_zero, zero_smul, add_zero] using h1
    funext l m
    rw [← fourierCoefficientReindex_apply_of_injective hrT' hincl_inj l m,
      ← fourierCoefficientReindex_apply_of_injective hout hincl_inj l m, hre1]
    exact congrFun (congrFun hdivT' (l, 0)) m
  have hexY_eq : (fun d => la (ex.2.1 d)) = exY := by
    funext d
    have hbl := masterFourierNovikovExponents_blowup_apply X I r hr codimension g d
    have h20 : (ex.2.1 d).2 0 = 0 := by rw [hbl]; rfl
    have h21 : (ex.2.1 d).2 1 = -(ex.2.1 d).2 2 := by rw [hbl]; rfl
    have hsub := blowupSubstitutionCoordinates_apply N₁[X.over] sNat (ex.2.1 d)
    refine Prod.ext (Prod.ext rfl (funext fun idx => ?_)) ?_
    · change (sub.1 (ex.2.1 d)).2 idx = _
      rw [hsub.1]
      fin_cases idx
      · exact h20
      · change (ex.2.1 d).2 1 + (ex.2.1 d).2 2 = 0; rw [h21]; ring
      · rfl
    · change sub.2 (ex.2.1 d) = _
      rw [hsub.2]; dsimp only [exY]; rw [hstride_mul]
  have hvY'_div : ∀ l m, vY'_la l m =
      divisorVPrime Xt θ exY (fun _ => 1) cY dY BY corY wt ξY tauY_la vY_la l m := by
    intro l m
    have hre2 := divisorVPrime_reindex Xt θ ex.2.1 (fun _ => 1) cY dY BY corY hiY
      P.blowup.primary vt hvt_odd (dη.comp incl) ξY la hla_inj 0 1 dη
      (fun l0 => fourierCommonWeight_substitution sNat dη hdη_s l0)
      tauY_la vY_la htauY_la
      ((congrArg₂ (fun e f => FourierCoefficientReindex e f vY_la)
        (funext fun l => add_zero (la l)) (by funext l m; exact one_smul ℂ _)).mpr hvY_la)
      vY'_la
      ((congrArg₂ (fun e f => FourierCoefficientReindex e f vY'_la)
        (funext fun l => add_zero (la l)) (by funext l m; rw [one_smul, ← hvt'_eq])).mpr hvY'_la) l m
    simp only [map_zero, zero_smul, add_zero] at hre2
    rw [hexY_eq] at hre2
    rw [hre2]
    refine divisorVPrime_congr_weight Xt θ exY (fun _ => 1) cY dY BY corY dη wt ξY tauY_la vY_la l m
      (fun l' m' hne => hdη_eq_wt l' (by by_contra hnot; exact hne (ite_eq_right fun h => hnot h.1)))
      (fun hne => hdη_eq_wt l (by by_contra hnot; exact hne (ite_eq_right fun h => hnot h.1)))
  obtain ⟨_, _, hfibY, hmemY, _⟩ := blowupExponentFacts X I r hr codimension g
  have hfinY : ∀ (l : L) (m : J →₀ ℕ),
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (J →₀ ℕ)) ×
          (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) |
        (exY s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        vY_la s.2.1.1 s.2.1.2 ≠ 0 ∧
        divisorLetterFamily wt ξY tauY_la s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2.2, tauY_la y.1 y.2 ≠ 0}.Finite := fun l m =>
    divisorStarBlocks_finite_of_submonoid Xt exY wt ξY tauY_la vY_la
      ((lat.2.1.2.2.map la).prod ⊤)
      (finite_lists_prod_cone_map lat.2.1.2.2 φXt hφXtpos hφXtfin la hla_inj)
      (fun d => AddSubmonoid.mem_prod.mpr
        ⟨by rw [← hexY_eq]; exact AddSubmonoid.mem_map.mpr ⟨ex.2.1 d, hmemY d, rfl⟩, trivial⟩)
      (fun x => by
        rw [← hexY_eq]
        by_cases hx : ∃ a, la a = x
        · obtain ⟨a, rfl⟩ := hx; exact (hfibY a).subset fun d hd => hla_inj hd
        · exact Set.finite_empty.subset fun d hd => hx ⟨ex.2.1 d, hd⟩)
      (fun l' m' hne => AddSubmonoid.mem_prod.mpr ⟨by
        by_contra hnot; apply hne
        refine fourierCoefficientReindex_eq_zero htauY_la l' m' fun d hd =>
          (P.blowup.support d m' (Or.inl fun hm => hnot (AddSubmonoid.mem_map.mpr ⟨d, hm, hd⟩))).1,
        trivial⟩)
      (by
        have h0 : la 0 = 0 := map_zero la
        rw [← h0, fourierCoefficientReindex_apply_of_injective htauY_la hla_inj 0 0, hP0T])
      0
      (fun l' m' hne => by
        rw [add_zero]
        exact AddSubmonoid.mem_prod.mpr ⟨by
          by_contra hnot; apply hne
          refine fourierCoefficientReindex_eq_zero hvY_la l' m' fun d hd =>
            (hvt d m' fun hm => hnot (AddSubmonoid.mem_map.mpr ⟨d, hm, hd⟩)).1,
          trivial⟩)
      l m
  have hτY_res : (fun l' n' => finiteSliceRestrictionCoefficient p coordinates (tauY_la l') n') =
      τY_slice := by
    funext l' n'
    dsimp only [tauY_la, τY_slice]
    by_cases hl : l'.1 ∈ Wdeg ∧ sRam ∣ l'.2
    · rw [ite_eq_left hl]
      have hfun : (fun m => if l'.1 ∈ Wdeg ∧ sRam ∣ l'.2 then
          P.blowup.primary (l'.1 + (l'.2 / sRam) • aExp) m else 0) =
          P.blowup.primary (l'.1 + (l'.2 / sRam) • aExp) := funext fun m => ite_eq_left hl
      rw [hfun, finiteSliceBlowupMap_def]
    · rw [ite_eq_right hl]
      have hfun : (fun m => if l'.1 ∈ Wdeg ∧ sRam ∣ l'.2 then
          P.blowup.primary (l'.1 + (l'.2 / sRam) • aExp) m else 0) = 0 :=
        funext fun m => ite_eq_right hl
      rw [hfun]; exact finiteSliceRestrictionCoefficient_zero_family p coordinates _
  have hvY_res : (fun l' n' => finiteSliceRestrictionCoefficient p coordinates (vY_la l') n') =
      vY₀ := by
    funext l' n'
    dsimp only [vY_la]
    by_cases hl1 : l'.1 ∈ Wdeg
    · rw [hvY_in ⟨l'.1, hl1⟩ n' l'.2]
      by_cases hl2 : sRam ∣ l'.2
      · rw [ite_eq_left hl2]; congr 1; funext m; exact ite_eq_left ⟨hl1, hl2⟩
      · rw [ite_eq_right hl2]
        have hfun : (fun m => if l'.1 ∈ Wdeg ∧ sRam ∣ l'.2 then
            maps.blowupValue w t₀ (l'.1 + (l'.2 / sRam) • aExp, 0) m else 0) = 0 :=
          funext fun m => ite_eq_right fun h => hl2 h.2
        rw [hfun]; exact finiteSliceRestrictionCoefficient_zero_family p coordinates _
    · rw [hvY_out l' n' hl1]
      have hfun : (fun m => if l'.1 ∈ Wdeg ∧ sRam ∣ l'.2 then
          maps.blowupValue w t₀ (l'.1 + (l'.2 / sRam) • aExp, 0) m else 0) = 0 :=
        funext fun m => ite_eq_right fun h => hl1 h.1
      rw [hfun]; exact finiteSliceRestrictionCoefficient_zero_family p coordinates _
  intro d m k
  have hstep := finiteSliceRestrictionCoefficient_divisorVPrime Xt p deg θ hdeg_par coordinates
    hcoord_par exY (fun _ => 1) cY dY BY corY hiY wt ξY tauY_la vY_la (d.val, k) m (hfinY (d.val, k))
  rw [hτY_res, hvY_res] at hstep
  rw [← hstep]
  have hv_eq : divisorVPrime Xt θ exY (fun _ => 1) cY dY BY corY wt ξY tauY_la vY_la (d.val, k) =
      vY'_la (d.val, k) := funext fun mJ => (hvY'_div (d.val, k) mJ).symm
  rw [hv_eq]
  dsimp only [vY'_la]
  by_cases hk : sRam ∣ k
  · rw [ite_eq_left hk]; congr 1; funext mJ
    rw [ite_eq_left ⟨d.property, hk⟩, hchamber_eq d k]
  · rw [ite_eq_right hk]
    have hfun : (fun mJ => if d.val ∈ Wdeg ∧ sRam ∣ k then
        maps.blowupValue (w + 2) t' (d.val + (k / sRam) • aExp, 0) mJ else 0) = 0 :=
      funext fun mJ => ite_eq_right fun h => hk h.2
    rw [hfun]; exact finiteSliceRestrictionCoefficient_zero_family p coordinates _

/-- Base target restriction of the divisor derivative of a homogeneous Fourier source word. -/
theorem comparison_divisor_restrict_base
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
    (one : Fin N)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))] :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Wdeg := lat.2.1.1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let L := Λ × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let J := Fin N ×ₗ ℕ
    let θ (a : J) : ℤ := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let chamber (l : L) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
    let laurent (l : L) := l.1 ∈ Wdeg
    let chamberDegree (l : L) := lat.1.2.2.2 l.1
    let laurentDegree (l : L) := lat.1.2.2.2 l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
    let coordinates := finiteSliceMasterCoordinates X I r hr codimension g h bX bZ uX uZ N frame.basis
    let sNat : ℕ := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let sRam : ℤ := (sNat : ℤ)
    let sub := blowupSubstitutionCoordinates N₁[X.over] sNat
    let la (l : Λ) : L := (sub.1 l, sub.2 l)
    let aExp : Λ := (0, ![0, -1, 1])
    let exX (d : effectiveNumericalCurveClasses X.structureMap) : L := ((d.val, 0), 0)
    let τX_slice (l : L) (m : K →₀ ℕ) : HX :=
      if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then
        finiteSliceBaseMap X I r hr codimension g h bX bZ uX uZ N frame.basis frame.degree P
          inferInstance inferInstance (l.1 + (l.2 / sRam) • aExp) m
      else 0
    ∀ (maps : FourierProjectionMaps G
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree θ)
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree θ)
        (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree θ) r),
      CompletedFourierProjections X I r hr codimension g ampleW h N frame.basis frame.degree P maps →
    ∀ (w : ℤ) (p₀ : effectiveNumericalCurveClasses (W[X.over,I]).hom → (J →₀ ℕ) → ((Fin N × ℕ) →₀ Polynomial ℂ))
      (R₀ : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW)
      (t₀ : G.1 w) (t' : G.1 (w + 2)),
      MasterFourierHomogeneousInput X I r hr codimension g ampleW N frame.basis frame.degree w p₀ R₀ →
      t₀.val = masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R₀ →
    ∀ (vX₀ : L → (K →₀ ℕ) → Polynomial HX),
      (∀ (d : Wdeg) n k, vX₀ (d.val, k) n =
        finiteSliceRestrictionCoefficient p coordinates (maps.baseValue w t₀ (d.val, k)) n) →
      (∀ l n, l.1 ∉ Wdeg → vX₀ l n = 0) →
    ∀ (nX : ℕ) (cX' : Module.Basis (Fin nX) ℂ HX) (dX : Fin nX → ℕ)
      (BX : HX ≃ₗ[ℂ] Module.Dual ℂ HX)
      (corX : effectiveNumericalCurveClasses X.structureMap → ℕ → List HX → Module.Dual ℂ HX),
      OrdinaryFundamentalSolutionInputs X BX corX →
    ∀ (dη wt : L →+ ℂ) (ξX : HX),
      (∀ l : L, l.1 ∈ Wdeg → dη l = wt l) →
      (∀ τ, FourierCoefficientReindex la P.source.primary τ →
        maps.baseValue (w + 2) t' =
          divisorVPrime X θ (fun d => la (ex.1 d)) (fun _ => 1) cX' dX BX corX dη ξX τ
            (maps.baseValue w t₀)) →
    ∀ (d : Wdeg) m k,
      divisorVPrime X deg exX (fun _ => 1) cX' dX BX corX wt ξX τX_slice vX₀ (d.val, k) m =
        finiteSliceRestrictionCoefficient p coordinates (maps.baseValue (w + 2) t' (d.val, k)) m := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro F H K p deg uX uZ Xt cn Λ lat Wdeg ex L HX J θ chamber laurent
    chamberDegree laurentDegree G coordinates sNat sRam sub la aExp exX τX_slice
    maps hmaps w p₀ R₀ t₀ t' hR₀ ht₀ vX₀ hvX_in hvX_out
    nX cX' dX BX corX hiX dη wt ξX hdη_eq_wt hdivX
  obtain ⟨_, hcoord_par, hla_inj, _, hla_chamberIndex, hla_eq_iff, _, hd_last_zero, _, _⟩ :=
    comparison_column_transport_coordinates X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame
  have hdeg_par : ∀ i : K, Odd (deg i) ↔ p i = 1 := by
    rintro (i | i) <;>
    · change Odd (i.1 : ℤ) ↔ (i.1 : ZMod 2) = 1
      rw [Int.odd_natCast, ZMod.natCast_eq_one_iff_odd]
  let laHom : Λ →+ L := sub.1.prod sub.2
  have hchamber_eq : ∀ (d : Wdeg) (k : ℤ),
      d.val + (k / sRam) • aExp = (d.val.1, ![d.val.2 0, d.val.2 1 - k / sRam, k / sRam]) := by
    intro d k
    have hz : d.val.2 2 = 0 := hd_last_zero d
    refine Prod.ext (by show d.val.1 + (k / sRam) • (0 : N₁[X.over]) = d.val.1; rw [smul_zero, add_zero])
      (funext fun idx => ?_)
    fin_cases idx
    · show d.val.2 0 + (k / sRam) * 0 = d.val.2 0; ring
    · show d.val.2 1 + (k / sRam) * (-1) = d.val.2 1 - k / sRam; ring
    · show d.val.2 2 + (k / sRam) * 1 = k / sRam; rw [hz]; ring
  have hFib := blowupFiberClasses_mem_qW ℂ X.over I r hr codimension _ g
  have hsub1_CX : ∀ l ∈ lat.2.1.2.1, sub.1 l ∈ Wdeg := by
    intro l hl
    have hCX := fourierInputCX_eq X I r hr codimension g
    change l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 at hl
    rw [hCX] at hl
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubmonoid.mem_sup.mp hl
    obtain ⟨q, hq, w1, hw1, rfl⟩ := AddSubmonoid.mem_sup.mp hu
    obtain ⟨a, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hw1
    obtain ⟨b, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hv
    rw [map_add, map_add, map_nsmul, map_nsmul]
    have hq_eq : sub.1 q = q := by
      have hq2 : q.2 2 = 0 := hd_last_zero ⟨q, hq⟩
      rw [(blowupSubstitutionCoordinates_apply N₁[X.over] sNat q).1]
      refine Prod.ext rfl (funext fun idx => ?_)
      fin_cases idx <;> simp [hq2]
    have hg1 : sub.1 (0, ![1, 0, -1]) = (0, ![1, -1, 0]) := by
      rw [(blowupSubstitutionCoordinates_apply N₁[X.over] sNat _).1]
      refine Prod.ext rfl (funext fun idx => ?_); fin_cases idx <;> simp
    have hg2 : sub.1 ((0, ![0, -1, 1]) : Λ) = 0 := by
      rw [(blowupSubstitutionCoordinates_apply N₁[X.over] sNat _).1]
      refine Prod.ext rfl (funext fun idx => ?_); fin_cases idx <;> simp
    rw [hq_eq, hg1, hg2, smul_zero, add_zero]
    exact Wdeg.add_mem hq (Wdeg.nsmul_mem hFib.1 a)
  obtain ⟨_, _, _, vx, _, _, _, _, hvx, _, _, _, _, _, hrB, _⟩ :=
    completedFourierProjections_zero_word X I r hr codimension g ampleW h N
      frame.basis frame.degree P maps hmaps w p₀ R₀ hR₀ t₀ ht₀
  obtain ⟨hP0X, _, _⟩ :=
    geometricFourierUnitFactorization_primary_zero X I r hr codimension g ampleW N
      frame.basis one frame.degree frame.homogeneous P hP
  obtain ⟨φX, _, hφXpos, hφXfin, _, _⟩ := coneWeights_exists X I r hr codimension g
  let tauX_la : L → (J →₀ ℕ) → HX := fun l m =>
    if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then P.source.primary (l.1 + (l.2 / sRam) • aExp) m else 0
  have htauX_la : FourierCoefficientReindex la P.source.primary tauX_la := by
    obtain ⟨out, hout⟩ := fourierCoefficientReindex_exists_of_fibre_finite (exponent := la)
      (v := P.source.primary)
      fun l m => ((Set.finite_singleton l).preimage hla_inj.injOn).subset fun d hd => hd.1
    have heq : out = tauX_la := by
      funext l m
      dsimp only [tauX_la]
      by_cases hl : l.1 ∈ Wdeg ∧ sRam ∣ l.2
      · rw [ite_eq_left hl]
        have hch : la (l.1 + (l.2 / sRam) • aExp) = l := by
          rw [hchamber_eq ⟨l.1, hl.1⟩ l.2]; exact hla_chamberIndex ⟨l.1, hl.1⟩ l.2 hl.2
        calc out l m = out (la (l.1 + (l.2 / sRam) • aExp)) m := by rw [hch]
          _ = _ := fourierCoefficientReindex_apply_of_injective hout hla_inj _ m
      · rw [ite_eq_right hl]
        refine fourierCoefficientReindex_eq_zero hout l m fun d hd => ?_
        by_contra hne
        have hd_c : d ∈ lat.2.1.2.1 := by
          by_contra hnot; exact hne (P.source.support d m (Or.inl hnot)).1
        have h1 : l.1 ∈ Wdeg := by rw [← congrArg Prod.fst hd]; exact hsub1_CX d hd_c
        exact hl ⟨h1, ((hla_eq_iff d ⟨l.1, h1⟩ l.2).mp hd).1⟩
    rwa [← heq]
  have hdivX' := hdivX tauX_la htauX_la
  have hexX_eq : (fun d => la (ex.1 d)) = exX := funext fun d => by
    change (sub.1 (ex.1 d), sub.2 (ex.1 d)) = ((d.val, 0), 0)
    rw [masterFourierNovikovExponents_fst X I r hr codimension g d]
    have hb := blowupSubstitutionCoordinates_base N₁[X.over] sNat d.val
    exact Prod.ext hb.1 hb.2
  rw [hexX_eq] at hdivX'
  have hvX'_div : ∀ l m, maps.baseValue (w + 2) t' l m =
      divisorVPrime X θ exX (fun _ => 1) cX' dX BX corX wt ξX tauX_la (maps.baseValue w t₀) l m := by
    intro l m
    rw [hdivX']
    refine divisorVPrime_congr_weight X θ exX (fun _ => 1) cX' dX BX corX dη wt ξX tauX_la
      (maps.baseValue w t₀) l m
      (fun l' m' hne => hdη_eq_wt l' (by by_contra hnot; exact hne (ite_eq_right fun h => hnot h.1)))
      (fun hne => hdη_eq_wt l (by
        by_contra hnot
        exact hne ((mem_fourierTargetPositivePiece_iff.mp (maps.baseValue_mem w t₀)).1 l m (Or.inl hnot))))
  obtain ⟨_, _, hfibX, hmemX, _⟩ := sourceExponentFacts X I r hr codimension g
  have hfinX : ∀ (l : L) (m : J →₀ ℕ),
      {s : effectiveNumericalCurveClasses X.structureMap × (L × (J →₀ ℕ)) ×
          (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) |
        (exX s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        maps.baseValue w t₀ s.2.1.1 s.2.1.2 ≠ 0 ∧
        divisorLetterFamily wt ξX tauX_la s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2.2, tauX_la y.1 y.2 ≠ 0}.Finite := fun l m =>
    divisorStarBlocks_finite_of_submonoid X exX wt ξX tauX_la (maps.baseValue w t₀)
      ((lat.2.1.2.1.map laHom).prod ⊤)
      (finite_lists_prod_cone_map lat.2.1.2.1 φX hφXpos hφXfin laHom hla_inj)
      (fun d => AddSubmonoid.mem_prod.mpr
        ⟨by rw [← hexX_eq]; exact AddSubmonoid.mem_map.mpr ⟨ex.1 d, hmemX d, rfl⟩, trivial⟩)
      (fun x => by
        rw [← hexX_eq]
        by_cases hx : ∃ a, la a = x
        · obtain ⟨a, rfl⟩ := hx; exact (hfibX a).subset fun d hd => hla_inj hd
        · exact Set.finite_empty.subset fun d hd => hx ⟨ex.1 d, hd⟩)
      (fun l' m' hne => AddSubmonoid.mem_prod.mpr ⟨by
        by_contra hnot; apply hne
        refine fourierCoefficientReindex_eq_zero htauX_la l' m' fun d hd =>
          (P.source.support d m' (Or.inl fun hm => hnot (AddSubmonoid.mem_map.mpr ⟨d, hm, hd⟩))).1,
        trivial⟩)
      (by
        have h0 : laHom 0 = 0 := map_zero laHom
        rw [← h0]; exact (fourierCoefficientReindex_apply_of_injective htauX_la hla_inj 0 0).trans hP0X)
      0
      (fun l' m' hne => by
        rw [add_zero]
        exact AddSubmonoid.mem_prod.mpr ⟨by
          by_contra hnot; apply hne
          refine fourierCoefficientReindex_eq_zero hrB l' m' fun d hd =>
            (hvx d m' fun hm => hnot (AddSubmonoid.mem_map.mpr ⟨d, hm, hd⟩)).1,
          trivial⟩)
      l m
  have hτX_res : (fun l' n' => finiteSliceRestrictionCoefficient p coordinates (tauX_la l') n') =
      τX_slice := by
    funext l' n'
    dsimp only [tauX_la, τX_slice]
    by_cases hl : l'.1 ∈ Wdeg ∧ sRam ∣ l'.2
    · rw [ite_eq_left hl]
      have hfun : (fun m => if l'.1 ∈ Wdeg ∧ sRam ∣ l'.2 then
          P.source.primary (l'.1 + (l'.2 / sRam) • aExp) m else 0) =
          P.source.primary (l'.1 + (l'.2 / sRam) • aExp) := funext fun m => ite_eq_left hl
      rw [hfun, finiteSliceBaseMap_apply]
    · rw [ite_eq_right hl]
      have hfun : (fun m => if l'.1 ∈ Wdeg ∧ sRam ∣ l'.2 then
          P.source.primary (l'.1 + (l'.2 / sRam) • aExp) m else 0) = 0 :=
        funext fun m => ite_eq_right hl
      rw [hfun]; exact finiteSliceRestrictionCoefficient_zero_family p coordinates _
  have hvX_res : (fun l' n' => finiteSliceRestrictionCoefficient p coordinates
      (maps.baseValue w t₀ l') n') = vX₀ := by
    funext l' n'
    by_cases hl1 : l'.1 ∈ Wdeg
    · exact (hvX_in ⟨l'.1, hl1⟩ n' l'.2).symm
    · rw [hvX_out l' n' hl1]
      have hfun : maps.baseValue w t₀ l' = 0 := funext fun m =>
        (mem_fourierTargetPositivePiece_iff.mp (maps.baseValue_mem w t₀)).1 l' m (Or.inl hl1)
      rw [hfun]; exact finiteSliceRestrictionCoefficient_zero_family p coordinates _
  intro d m k
  have hstep := finiteSliceRestrictionCoefficient_divisorVPrime X p deg θ hdeg_par coordinates
    hcoord_par exX (fun _ => 1) cX' dX BX corX hiX wt ξX tauX_la (maps.baseValue w t₀)
    (d.val, k) m (hfinX (d.val, k))
  rw [hτX_res, hvX_res] at hstep
  rw [← hstep]
  congr 1; funext mJ
  exact (hvX'_div (d.val, k) mJ).symm

/-- Center target restriction of the divisor derivative of a homogeneous Fourier source word. -/
theorem comparison_divisor_restrict_center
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
    (one : Fin N)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))] :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Wdeg := lat.2.1.1
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let L := Λ × ℤ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let J := Fin N ×ₗ ℕ
    let θ (a : J) : ℤ := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let chamber (l : L) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
    let laurent (l : L) := l.1 ∈ Wdeg
    let chamberDegree (l : L) := lat.1.2.2.2 l.1
    let laurentDegree (l : L) := lat.1.2.2.2 l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
    let coordinates := finiteSliceMasterCoordinates X I r hr codimension g h bX bZ uX uZ N frame.basis
    let sRam : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)
    let exZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : L :=
      (((ex.2.2 d).1.1, 0), (stride : ℤ) * (ex.2.2 d).2)
    let chZ (t : Fin (r - 1)) (d : effectiveNumericalCurveClasses cn.1.structureMap) : ℂ :=
      Complex.exp (hScalar r t.val * ((ex.2.2 d).2 : ℂ))
    let τZ_slice (t : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      if l.1 ∈ Wdeg ∧ (stride : ℤ) ∣ l.2 then
        finiteSliceRestrictionCoefficient p coordinates ((P.center t).primary (l.1, l.2 / (stride : ℤ))) m
      else 0
    ∀ (maps : FourierProjectionMaps G
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree θ)
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree θ)
        (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree θ) r),
    ∀ (w : ℤ) (t₀ : G.1 w) (t' : G.1 (w + 2)) (t : Fin (r - 1)),
    ∀ (vZ₀ : L → (K →₀ ℕ) → Polynomial HZ),
      (∀ (d : Wdeg) n k, vZ₀ (d.val, k) n =
        finiteSliceRestrictionCoefficient p coordinates (maps.centerValue t w t₀ (d.val, k)) n) →
      (∀ l n, l.1 ∉ Wdeg → vZ₀ l n = 0) →
    ∀ (nZ : ℕ) (cZ' : Module.Basis (Fin nZ) ℂ HZ) (dZ : Fin nZ → ℕ)
      (BZ : HZ ≃ₗ[ℂ] Module.Dual ℂ HZ)
      (corZ : effectiveNumericalCurveClasses cn.1.structureMap → ℕ → List HZ → Module.Dual ℂ HZ),
      OrdinaryFundamentalSolutionInputs cn.1 BZ corZ →
    ∀ (dη wt : L →+ ℂ) (ξZ : HZ),
      (∀ l : L, l.1 ∈ Wdeg → dη l = wt l) →
      (let scaleDiv (l : L) : L := (l.1, (sRam : ℤ) / ((r : ℤ) - 1) * l.2)
       ∀ τ, FourierCoefficientReindex scaleDiv (P.center t).primary τ →
        maps.centerValue t (w + 2) t' =
          divisorVPrime cn.1 θ (fun d => scaleDiv (ex.2.2 d)) (chZ t) cZ' dZ BZ corZ dη ξZ τ
            (maps.centerValue t w t₀)) →
    ∀ (d : Wdeg) m k,
      divisorVPrime cn.1 deg exZ (chZ t) cZ' dZ BZ corZ wt ξZ (τZ_slice t) vZ₀ (d.val, k) m =
        finiteSliceRestrictionCoefficient p coordinates (maps.centerValue t (w + 2) t' (d.val, k)) m := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro F H K p deg uX uZ Xt cn Λ lat Wdeg stride ex L HZ J θ chamber laurent
    chamberDegree laurentDegree G coordinates sRam exZ chZ τZ_slice
    maps w t₀ t' t vZ₀ hvZ_in hvZ_out nZ cZ' dZ BZ corZ hiZ dη wt ξZ hdη_eq_wt hdivZ
  obtain ⟨_, hcoord_par, _, _, _, _, _, _, _, _⟩ :=
    comparison_column_transport_coordinates X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame
  have hdeg_par : ∀ i : K, Odd (deg i) ↔ p i = 1 := by
    rintro (i | i) <;>
    · change Odd (i.1 : ℤ) ↔ (i.1 : ZMod 2) = 1
      rw [Int.odd_natCast, ZMod.natCast_eq_one_iff_odd]
  have hstride_eq : (sRam : ℤ) / ((r : ℤ) - 1) = (stride : ℤ) := by
    have hnat := ramificationIndex_natCast (r : ℤ) (by exact_mod_cast hr)
    change sRam = if Even (r : ℤ) then (r : ℤ) - 1 else 2 * ((r : ℤ) - 1) at hnat
    have hev : Even (r : ℤ) ↔ Even r := by
      constructor <;> rintro ⟨m, hm⟩
      · exact ⟨m.toNat, by omega⟩
      · exact ⟨m, by omega⟩
    rw [hnat]
    by_cases hrE : Even r
    · rw [ite_eq_left (hev.mpr hrE)]
      change ((r : ℤ) - 1) / ((r : ℤ) - 1) = ((if Even r then (1 : ℕ) else 2 : ℕ) : ℤ)
      rw [ite_eq_left hrE, Nat.cast_one, Int.ediv_self (by omega)]
    · rw [ite_eq_right (mt hev.mp hrE)]
      change (2 * ((r : ℤ) - 1)) / ((r : ℤ) - 1) = ((if Even r then (1 : ℕ) else 2 : ℕ) : ℤ)
      rw [ite_eq_right hrE, Nat.cast_ofNat, Int.mul_ediv_cancel _ (by omega)]
  have hstride_pos : (0 : ℤ) < (stride : ℤ) := by dsimp only [stride]; split_ifs <;> omega
  let scale : L →+ L := (AddMonoidHom.id Λ).prodMap (AddMonoidHom.mulLeft (stride : ℤ))
  have hscale_inj : Function.Injective scale := fun x y hxy => by
    have h0 : (x.1, (stride : ℤ) * x.2) = (y.1, (stride : ℤ) * y.2) := hxy
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    exact Prod.ext h1 (mul_left_cancel₀ (ne_of_gt hstride_pos) h2)
  have : IsProjective cn.1.over.hom := cn.1.projective
  have : IsProper (cn.1.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper cn.1.over.hom)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left)
      (cn.1.over.left ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.of_isIntegral cn.1.over.hom
  obtain ⟨_, _, hP0Z⟩ :=
    geometricFourierUnitFactorization_primary_zero X I r hr codimension g ampleW N
      frame.basis one frame.degree frame.homogeneous P hP
  obtain ⟨ρ, -, hρpos, -, hρfin⟩ := blowup_exists_rho X I r hr codimension g ampleW N
  have hWdeg_Ct : ∀ l, l ∈ Wdeg → l ∈ lat.2.1.2.2 := fun l hl => by
    rw [fourierInputCt_eq]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left hl)
  obtain ⟨_, _, hfibZ, hmemZ, _⟩ := centerExponentFacts X I r hr codimension g
  have hexZ_eq : (fun d => scale (ex.2.2 d)) = exZ := funext fun d => by
    have hfst := masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d
    refine Prod.ext ?_ rfl
    change (ex.2.2 d).1 = ((ex.2.2 d).1.1, (0 : Fin 3 → ℤ))
    rw [hfst]
  let tauZ : L → (J →₀ ℕ) → HZ := fun l m =>
    if l.1 ∈ Wdeg ∧ (stride : ℤ) ∣ l.2 then
      (P.center t).primary (l.1, l.2 / (stride : ℤ)) m else 0
  have htauZ : FourierCoefficientReindex scale (P.center t).primary tauZ := by
    obtain ⟨out, hout⟩ := fourierCoefficientReindex_exists_of_fibre_finite (exponent := scale)
      (v := (P.center t).primary)
      fun l m => ((Set.finite_singleton l).preimage hscale_inj.injOn).subset fun d hd => hd.1
    have heq : out = tauZ := by
      funext l m
      dsimp only [tauZ]
      by_cases hl : l.1 ∈ Wdeg ∧ (stride : ℤ) ∣ l.2
      · rw [ite_eq_left hl]
        have hs_eq : scale (l.1, l.2 / (stride : ℤ)) = l :=
          Prod.ext rfl (Int.mul_ediv_cancel' hl.2)
        calc out l m = out (scale (l.1, l.2 / (stride : ℤ))) m := by rw [hs_eq]
          _ = (P.center t).primary (l.1, l.2 / (stride : ℤ)) m :=
            fourierCoefficientReindex_apply_of_injective hout hscale_inj _ m
      · rw [ite_eq_right hl]
        refine fourierCoefficientReindex_eq_zero hout l m fun d hd => ?_
        by_contra hne
        have hd1 : d.1 ∈ Wdeg := by
          by_contra hnot; exact hne ((P.center t).support d m (Or.inl fun h => hnot h.1)).1
        have h1 : l.1 ∈ Wdeg := by rw [← congrArg Prod.fst hd]; exact hd1
        exact hl ⟨h1, ⟨d.2, (congrArg Prod.snd hd).symm⟩⟩
    rwa [← heq]
  have hfn : (fun l : L => (l.1, (sRam : ℤ) / ((r : ℤ) - 1) * l.2)) = scale :=
    funext fun l => Prod.ext rfl (by rw [hstride_eq]; rfl)
  have hdivZ' := hdivZ tauZ (by rwa [hfn])
  have hvZ'_div : ∀ l m, maps.centerValue t (w + 2) t' l m =
      divisorVPrime cn.1 θ exZ (chZ t) cZ' dZ BZ corZ wt ξZ tauZ
        (maps.centerValue t w t₀) l m := by
    intro l m
    have h1 := congrFun (congrFun hdivZ' l) m
    have hex_fn : (fun d => ((ex.2.2 d).1, (sRam : ℤ) / ((r : ℤ) - 1) * (ex.2.2 d).2)) = exZ := by
      rw [← hexZ_eq]; funext d; exact Prod.ext rfl (by rw [hstride_eq]; rfl)
    rw [hex_fn] at h1
    rw [h1]
    refine divisorVPrime_congr_weight cn.1 θ exZ (chZ t) cZ' dZ BZ corZ dη wt ξZ tauZ
      (maps.centerValue t w t₀) l m
      (fun l' m' hne => hdη_eq_wt l' (by by_contra hnot; exact hne (ite_eq_right fun h => hnot h.1)))
      (fun hne => hdη_eq_wt l (by
        by_contra hnot
        exact hne ((mem_fourierTargetPositivePiece_iff.mp (maps.centerValue_mem t w t₀)).1 l m (Or.inl hnot))))
  obtain ⟨bound, hbound0, _, hpole, hexpLow, _⟩ :=
    geometricFourierUnitFactorization_center_bound X I r hr codimension g N
      frame.basis one frame.degree P hP t
  have hvZ_low_ex := (mem_fourierTargetPositivePiece_iff.mp (maps.centerValue_mem t w t₀)).2.1
  choose lowZ hlowZ using hvZ_low_ex
  obtain ⟨AZ, c₀Z, hAZfin, _, _, hAZbound, hAZv⟩ :=
    exists_poleConeSubmonoid Wdeg ρ
      (fun l m hl hne => hρpos l m (hWdeg_Ct l hl) hne)
      (fun B => (hρfin B).subset fun p hp => ⟨hWdeg_Ct _ hp.1, hp.2⟩)
      (fun l m => stride * bound l m)
      (by rw [hbound0, mul_zero])
      lowZ
  have hfinZ : ∀ (l : L) (m : J →₀ ℕ),
      {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (J →₀ ℕ)) ×
          (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) |
        (exZ s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        maps.centerValue t w t₀ s.2.1.1 s.2.1.2 ≠ 0 ∧
        divisorLetterFamily wt ξZ tauZ s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2.2, tauZ y.1 y.2 ≠ 0}.Finite := fun l m =>
    divisorStarBlocks_finite_of_submonoid cn.1 exZ wt ξZ tauZ
      (maps.centerValue t w t₀) AZ hAZfin
      (fun d => by
        have hex_d : exZ d = ((ex.2.2 d).1, (stride : ℤ) * (ex.2.2 d).2) := by
          rw [← hexZ_eq]; rfl
        rw [hex_d]
        refine hAZbound (ex.2.2 d).1 (hmemZ d) _ 0 ?_
        push_cast; have hle := hexpLow d; nlinarith [hstride_pos])
      (fun x => by
        rw [← hexZ_eq]
        by_cases hx : ∃ a, scale a = x
        · obtain ⟨a, rfl⟩ := hx; exact (hfibZ a).subset fun d hd => hscale_inj hd
        · exact Set.finite_empty.subset fun d hd => hx ⟨ex.2.2 d, hd⟩)
      (fun l' m' hne => by
        dsimp only [tauZ] at hne
        have hl : l'.1 ∈ Wdeg ∧ (stride : ℤ) ∣ l'.2 := by
          by_contra hnot; exact hne (ite_eq_right hnot)
        rw [ite_eq_left hl] at hne
        refine hAZbound l'.1 hl.1 l'.2 m' ?_
        by_contra hlt; push Not at hlt; apply hne
        refine (hpole l'.1 m' (l'.2 / (stride : ℤ)) ?_).1
        have hmul_div : (stride : ℤ) * (l'.2 / (stride : ℤ)) = l'.2 := Int.mul_ediv_cancel' hl.2
        push_cast at hlt; nlinarith [hstride_pos])
      (by
        dsimp only [tauZ]
        rw [ite_eq_left ⟨zero_mem Wdeg, dvd_zero _⟩]
        change (P.center t).primary (0, (0 : ℤ) / (stride : ℤ)) 0 = 0
        rw [Int.zero_ediv]
        exact hP0Z t)
      (0, (c₀Z : ℤ))
      (fun l' m' hne => by
        have hl1 : l'.1 ∈ Wdeg := by
          by_contra hnot
          exact hne ((mem_fourierTargetPositivePiece_iff.mp (maps.centerValue_mem t w t₀)).1 l' m' (Or.inl hnot))
        have hge : lowZ l'.1 m' ≤ l'.2 := by
          by_contra hlt; push Not at hlt; exact hne (hlowZ l'.1 m' l'.2 hlt)
        have hadd : l' + (0, (c₀Z : ℤ)) = (l'.1, l'.2 + (c₀Z : ℤ)) := Prod.ext (add_zero _) rfl
        rw [hadd]
        exact hAZv l'.1 hl1 (l'.2 + (c₀Z : ℤ)) m' (by omega))
      l m
  have hτZ_res : (fun l' n' => finiteSliceRestrictionCoefficient p coordinates (tauZ l') n') =
      τZ_slice t := by
    funext l' n'
    dsimp only [tauZ, τZ_slice]
    by_cases hl : l'.1 ∈ Wdeg ∧ (stride : ℤ) ∣ l'.2
    · rw [ite_eq_left hl]; congr 1; funext m; exact ite_eq_left hl
    · rw [ite_eq_right hl]
      have hfun : (fun m => if l'.1 ∈ Wdeg ∧ (stride : ℤ) ∣ l'.2 then
          (P.center t).primary (l'.1, l'.2 / (stride : ℤ)) m else 0) = 0 :=
        funext fun m => ite_eq_right hl
      rw [hfun]; exact finiteSliceRestrictionCoefficient_zero_family p coordinates _
  have hvZ_res : (fun l' n' => finiteSliceRestrictionCoefficient p coordinates
      (maps.centerValue t w t₀ l') n') = vZ₀ := by
    funext l' n'
    by_cases hl1 : l'.1 ∈ Wdeg
    · exact (hvZ_in ⟨l'.1, hl1⟩ n' l'.2).symm
    · rw [hvZ_out l' n' hl1]
      have hfun : maps.centerValue t w t₀ l' = 0 := funext fun m =>
        (mem_fourierTargetPositivePiece_iff.mp (maps.centerValue_mem t w t₀)).1 l' m (Or.inl hl1)
      rw [hfun]; exact finiteSliceRestrictionCoefficient_zero_family p coordinates _
  intro d m k
  have hstep := finiteSliceRestrictionCoefficient_divisorVPrime cn.1 p deg θ hdeg_par coordinates
    hcoord_par exZ (chZ t) cZ' dZ BZ corZ hiZ wt ξZ tauZ (maps.centerValue t w t₀)
    (d.val, k) m (hfinZ (d.val, k))
  rw [hτZ_res, hvZ_res] at hstep
  rw [← hstep]
  congr 1; funext mJ
  exact (hvZ'_div (d.val, k) mJ).symm

end HodgeAtoms
