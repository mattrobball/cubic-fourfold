module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.def.iritani.descendant_power_series_evaluation.api
public import HodgeAtoms.Nodes.def.iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_novikov_exponents.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.def.iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.kirwan_base_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.kirwan_center_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images_dimension
import HodgeAtoms.Nodes.def.iritani.effective_curve_energy
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.values.exponent_facts
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.values_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_first_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.finite_lists_map_cone
import HodgeAtoms.Nodes.def.iritani.master_fourier_novikov_exponents.blowup_pair_injective
import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.ample
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.values.finite_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.bulk_source_column
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.constant_star_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_source_convolution
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.pairing_push
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.low_loop_powers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary.divisor_of_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.constant_vector
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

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

open HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
namespace HodgeAtoms

set_option quotPrecheck false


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

/-- The divisor connection on the blowup gives right multiplication by
the cup matrix plus the energy derivative of the first descendant coefficient. -/
@[blueprint "HodgeAtoms.sliceDivisor_source_image"]
theorem sliceDivisor_source_image
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let sign (u m : K →₀ ℕ) : ℤ := if u ≤ m ∧ ∀ i, Odd (deg i) → m i ≤ 1 then
      bulkKoszulSign deg (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
    let stride : ℤ := if Even r then 1 else 2
    let s := stride * ((r : ℤ) - 1)
    let ex := masterFourierNovikovExponents X I r hr codimension g
    -- `z⁻¹` is the variable of the power series: the solution of the blowup has for each power
    -- of `z` a bounded below Laurent support, but no bound uniform in the power.
    let Rpow := 𝒮(p,e,PowerSeries (LaurentSeries ℂ))
    let coefPow (a : Rpow) d m k (n : ℕ) := (PowerSeries.coeff n ((a.coeff d).coeff m)).coeff k
    let blowSol := IsDescendantPowerSeriesEvaluation Xt bXt deg p DX e
      (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) (fun _ => 1)
    ∀ (IX : Type) [Fintype IX] (HX : Type) [Ring HX] [Algebra ℂ HX]
      (pick : IX → K) (φX : IX → HX),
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
    ∀ ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2,
    (∀ β, ((ampleCurveEnergy X.structureMap ampleX (mk β) : ℝ) : ℂ) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β)) →
    let loopConst (C : Matrix K K R) := ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      z ≠ 0 → coef (C i j) d m k z = 0
    let constMatrix (H : Matrix K K ℂ) : Matrix K K R := Matrix.of fun i j =>
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (H i j))))
    let cupBlowup : Matrix K K ℂ := Matrix.of fun i j =>
      bXt.repr (ordinaryCohomologyPullback ℂ (Point.continuousMap
        (Over.homMk I.blowUpπ rfl : Xt.over ⟶ X.over)) (DirectSum.of _ 2 ξ) * bXt j) i
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ Ψ : Matrix K K R,
    let gen (i : K) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
    ∀ desc : Matrix K K Rpow, blowSol gen desc →
    ∀ B : Matrix K K R, loopConst B →
      (∀ i j d m k, coef (B i j) d m k 0 = coefPow (desc i j) d m k 1) →
    let energyD (U V : Matrix K K R) := ∀ i j d m k z,
      coef (V i j) d m k z = (e d : ℂ) * coef (U i j) d m k z
    ∀ B' : Matrix K K R, energyD B B' →
    let L := N₁[X.over] × ℤ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    ∀ wt : L →+ ℂ, (∀ l, wt l = (ampleCurveEnergy X.structureMap ampleX l.1 : ℂ)) →
    let φ : Xt.over ⟶ X.over := Over.homMk I.blowUpπ rfl
    let G : HY := ordinaryCohomologyPullback ℂ (Point.continuousMap φ) (DirectSum.of _ 2 ξ)
    let δ : K → ℕ := Sum.elim (fun i => i.1) (fun i => i.1)
    let τY (l : L) (m : K →₀ ℕ) : HY :=
      if l = 0 then ∑ a, if m = Finsupp.single a 1 then bXt a else 0 else 0
    (∀ (i : IX) (j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      coef (Ψ (pick i) j) d m k z ≠ 0 →
        (TauCeti.oddDegree p m : ZMod 2) = (δ (pick i) : ZMod 2) + (δ j : ZMod 2)) →
    let entry (i : IX) (j : K) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hd : l.1 ∈ DX then
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ (pick i)) *
          (((((Ψ (pick i) j).coeff ⟨l.1,hd⟩).coeff m).coeff l.2).coeff n) else 0
    let unitColumn (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HY :=
      if l = 0 ∧ m = 0 then Polynomial.C (bXt j) else 0
    let exY (d : effectiveNumericalCurveClasses Xt.structureMap) : L :=
      ((ex.2.1 d).1, s * (ex.2.1 d).2 2)
    ∀ (base : Module.Basis IX ℂ HX), (∀ i, base i = φX i) →
    ∀ (v : K → L → (K →₀ ℕ) → Polynomial HX),
      (∀ j l m n, (v j l m).coeff n = ∑ i : IX, entry i j l m n • φX i) →
    ∀ (nY : ℕ) (cY : Module.Basis (Fin nY) ℂ HY) (dY : Fin nY → ℕ)
      (BY : HY ≃ₗ[ℂ] Module.Dual ℂ HY)
      (corY : effectiveNumericalCurveClasses Xt.structureMap → ℕ → List HY → Module.Dual ℂ HY),
      (∀ i, ∃ x, cY i = DirectSum.of _ (dY i) x) →
      OrdinaryFundamentalSolutionInputs Xt BY corY →
    ∀ (i : IX) (j : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (w : ℕ), TauCeti.OddSquarefree p m →
      let src := divisorVPrime Xt deg exY (fun _ => 1) cY dY BY corY wt G τY (unitColumn j)
      base.repr ((∑ᶠ t : L × (K →₀ ℕ), sign t.2 m •
        ∑ u, bXt.repr ((src t.1 t.2).coeff 0) u • v u (((d.val,k) : L) - t.1) (m - t.2)).coeff w) i =
          ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ (pick i)) * coef ((Ψ * (constMatrix cupBlowup + B')) (pick i) j) d m k w) := by
  intro K DX e p S₀ R ux uz coef Xt deg sign stride s ex Rpow coefPow blowSol IX _ HX _ _ pick φX chow rationalize cl mk ξ hξ loopConst constMatrix cupBlowup hbXt Ψ gen
    desc hdesc B hB0 hB energyD B' hB' L HY wt hwt φ G δ τY hpar entry unitColumn exY
    base hbase v hv nY cY dY BY corY hcY hY i j d m k w hm src
  let dSlices : K → ℕ := Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2)
  let : IsProper I.blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π I
  let : IsProper (Bl[X.over,I]).hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  set push : _ →+ _ := properNumericalCurvePushforward I.blowUpπ
    (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom) with hpushdef
  set exceptional : _ →+ ℤ := degreeOnNumericalQuotient (Bl[X.over,I]).hom
    g.ordinaryCartier.toInvertibleSheaf.dual with hexcdef
  have hexp_eq : ∀ d : effectiveNumericalCurveClasses Xt.structureMap,
      exY d = (push d.val, s * exceptional d.val) := by
    intro d
    show ((ex.2.1 d).1, s * (ex.2.1 d).2 2) = (push d.val, s * exceptional d.val)
    rw [show ex.2.1 d = (push d.val, ![0, -exceptional d.val, exceptional d.val]) from
      masterFourierNovikovExponents_blowup_apply X I r hr codimension g d]
    rfl
  let E := effectiveNumericalCurveClasses Xt.structureMap
  let f : (N₁[Xt.over] × (K →₀ ℕ)) →+ (L × (K →₀ ℕ)) :=
    { toFun := fun q => ((push q.1, s * exceptional q.1), q.2)
      map_zero' := by exact Prod.ext (Prod.ext (map_zero push) ((congrArg (s * ·) (map_zero exceptional)).trans (mul_zero _))) rfl
      map_add' := by intro u v; exact Prod.ext (Prod.ext (map_add push _ _) ((congrArg (s * ·) (map_add exceptional u.1 v.1)).trans (mul_add _ _ _))) rfl }
  have hf : Function.Injective f := by
    intro u v he
    have hs : s ≠ 0 := by
      have h1 : stride ≠ 0 := by unfold stride; split <;> decide
      exact mul_ne_zero h1 (by omega)
    have h1 : push u.1 = push v.1 := congrArg (fun y : L × (K →₀ ℕ) => y.1.1) he
    have h2 : exceptional u.1 = exceptional v.1 :=
      mul_left_cancel₀ hs (congrArg (fun y : L × (K →₀ ℕ) => y.1.2) he)
    exact Prod.ext (blowupPushforwardExceptionalDegree_injective X I r hr codimension g
      (Prod.ext h1 h2)) (congrArg (fun y : L × (K →₀ ℕ) => y.2) he)
  let A := (E.prod (⊤ : AddSubmonoid (K →₀ ℕ))).map f
  have hmem (t : E) : (exY t, 0) ∈ A := by
    rw [hexp_eq]
    exact AddSubmonoid.mem_map.mpr ⟨(t.val,0), ⟨t.property,trivial⟩,rfl⟩
  have hτ (l : L) (u : K →₀ ℕ) (hn : (l,u) ∉ A) : τY l u = 0 := by
    have hl : l ≠ 0 := by
      rintro rfl
      exact hn (AddSubmonoid.mem_map.mpr ⟨(0,u),⟨E.zero_mem,trivial⟩,by exact Prod.ext (Prod.ext (map_zero push) ((congrArg (s * ·) (map_zero exceptional)).trans (mul_zero _))) rfl⟩)
    simp [τY,hl]
  obtain ⟨ampleY⟩ := smoothProjectiveComplexVariety_exists_ample Xt
  obtain ⟨hpos,hfin⟩ := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite Xt.structureMap ampleY
  have hfinite (x) (_ : x ∈ A) :
      {fs : List (L × (K →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
    refine finite_lists_map_cone (E.prod (⊤ : AddSubmonoid (K →₀ ℕ))) f
      (finite_lists_prod_cone (J := K) E (ampleCurveEnergy Xt.structureMap ampleY) ?_ ?_) ?_ x
    · intro l hl hne
      exact hpos ⟨l,hl⟩ (fun he => hne (congrArg Subtype.val he))
    · intro b
      refine ((hfin (b+1)).image Subtype.val).subset ?_
      exact fun y hy => ⟨⟨y,hy.1⟩,lt_of_le_of_lt hy.2 (lt_add_one _),rfl⟩
    · exact fun z => Set.Subsingleton.finite (fun _ hu _ hv => hf (hu.2.trans hv.2.symm))
  have heq : unitColumn j = fun l m =>
      @ite _ (l = 0 ∧ m = 0)
        (@instDecidableAnd _ _ (Classical.propDecidable (l = 0))
          (@Finsupp.instDecidableEq.{0, 0} K ℕ _
            (fun a b => @LinearOrder.toDecidableEq.{0} K _ a b) instDecidableEqNat m 0))
        (Polynomial.C (bXt j)) 0 := by
    funext l u
    unfold unitColumn
    by_cases hh : l = 0 ∧ u = 0 <;> simp [hh]
  have hcol := (blowup_constant_firstCoefficient X I r hr codimension g ampleX h bX bZ
    hUnitX hUnitZ bXt hbXt A hmem hfinite hτ desc hdesc cY dY hcY BY corY hY j).2 wt G
  let : ConnectedSpace I.subscheme := inferInstance
  have hDim : h.ordinaryAmbientDimension = h.ordinaryDivisorDimension + 1 :=
    (kirwanBasisImagesDimension X.over I r hr codimension g h).2
  have hb' : ∀ i, ∃ x, bXt i = DirectSum.of _ (dSlices i) x := by
    intro i
    rcases i with ⟨q, a⟩ | ⟨q, l, a⟩
    · rw [hbXt]
      exact ⟨_, finiteSliceKirwanClasses_inl_kirwan X I r hr codimension g h bX bZ
        (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
        (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) q a⟩
    · rw [hbXt]
      exact ⟨_, finiteSliceKirwanClasses_inr_kirwan X I r hr codimension g h bX bZ
        (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
        (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) hDim q l a⟩
  let : IsProper (Xt.over.left ↘ Spec (.of Complex)) := inferInstanceAs (IsProper Xt.over.hom)
  let : SmoothOfRelativeDimension (TopologicalSpace.dim ↥Xt.over.left)
      (Xt.over.left ↘ Spec (.of Complex)) := SmoothOfRelativeDimension.of_isIntegral Xt.over.hom
  have hint_odd_zmod : ∀ x : ℤ, Odd x ↔ (x : ZMod 2) = 1 := by
    intro x
    rw [Int.odd_iff]
    have h2 : (2 : ZMod 2) = 0 := rfl
    have hdiv : (x : ZMod 2) = ((x % 2 : ℤ) : ZMod 2) := by
      have hq : x = 2 * (x / 2) + x % 2 := by omega
      conv_lhs => rw [hq]
      push_cast
      rw [h2, zero_mul, zero_add]
    rw [hdiv]
    rcases Int.emod_two_eq_zero_or_one x with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  have hp (t : K) : Odd (deg t) ↔ p t = 1 := by
    rw [hint_odd_zmod]
    cases t <;> simp [deg,p]
  have hδ (t : K) : (dSlices t : ZMod 2) = p t := by
    cases t <;> simp [dSlices,p,show (2 : ZMod 2) = 0 from rfl]
  let : SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left) Xt.structureMap :=
    SmoothOfRelativeDimension.of_isIntegral Xt.over.hom
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
  letI : IsProjective X.over.hom := X.projective
  letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.structureMap)
  letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
  letI : T2Space (ComplexPoint X.over) := inferInstance
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom := inferInstance
  letI : AlgebraicGeometry.IsIntegral Xt.over.left := Xt.isIntegral
  letI : IsLocallyNoetherian Xt.over.left := inferInstanceAs (IsLocallyNoetherian Xt.scheme)
  letI : IsProjective Xt.over.hom := Xt.projective
  letI : LocallyOfFiniteType (Xt.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Xt.structureMap)
  letI : SecondCountableTopology (ComplexPoint Xt.over) := ComplexPoint.secondCountableTopology Xt.over
  letI : T2Space (ComplexPoint Xt.over) := inferInstance
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left) Xt.over.hom := inferInstance
  letI : IsProper φ.left := inferInstanceAs (IsProper I.blowUpπ)
  let ξY := TopCat.singularCohomologyMap (complexAnalytification.map φ) 2 ξ
  have hG : G = DirectSum.of _ 2 ξY := ordinaryCohomologyPullback_of (Point.continuousMap φ) 2 ξ
  have hnum (y : N₁[X.over]) : (ampleCurveEnergy X.structureMap ampleX y : ℂ) =
      (numericalPairing X.over (TopologicalSpace.dim X.over.left)).2.choose ξ y := by
    refine QuotientAddGroup.induction_on y ?_
    intro z
    exact (hξ z).trans (((numericalPairing X.over (TopologicalSpace.dim X.over.left)).2.choose_spec.1 ξ z).symm)
  have hpair (q : E) : wt (exY q) =
      (numericalPairing Xt.over (TopologicalSpace.dim Xt.over.left)).2.choose ξY q.val := by
    rw [hwt, hexp_eq,hnum]
    exact numericalPairing_proper_pushforward Xt.over X.over
      (TopologicalSpace.dim Xt.over.left) (TopologicalSpace.dim X.over.left) φ ξ q.val
  have hcol_eq := hcol (by
    intro t q u n
    rw [hpair q,hG]
    exact genusZeroFundamentalSolution_divisor Xt cY dY hcY BY corY hY ξY t q u n)
  unfold blowSol at hdesc
  rw [isDescendantPowerSeriesEvaluation_iff, isDescendantCoefficientFamily_iff] at hdesc
  obtain ⟨δ_int, hHom_int, hsol⟩ := hdesc
  have hδ : δ_int = dSlices := by
    funext i
    obtain ⟨x, hx⟩ := hHom_int i
    obtain ⟨y, hy⟩ := hb' i
    by_contra hcontra
    have hcontra' : dSlices i ≠ δ_int i := fun h => hcontra h.symm
    have hbc : (bXt i) (dSlices i) = 0 := by
      rw [hx]
      exact DirectSum.of_eq_of_ne
        (β := fun n => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          (TopCat.of (ComplexPoint Xt.over)) n : Type _))
        (δ_int i) (dSlices i) x hcontra'
    have hbc2 : (bXt i) (dSlices i) = y := by
      rw [hy]
      exact DirectSum.of_eq_same
        (β := fun n => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          (TopCat.of (ComplexPoint Xt.over)) n : Type _))
        (dSlices i) y
    have hy0 : y = 0 := hbc2.symm.trans hbc
    have hb0 : bXt i = 0 := by rw [hy, hy0]; exact map_zero _
    exact Module.Basis.ne_zero bXt i hb0
  rw [hδ] at hsol
  have hex0 : exY 0 = 0 := by
    rw [hexp_eq]
    exact Prod.ext (map_zero push) (by change s * exceptional 0 = 0; rw [map_zero,mul_zero])
  let col (l : L) (u : K →₀ ℕ) (z : ℤ) : HY :=
    if h : l.1 ∈ DX then ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p u * dSlices i) *
      (if z ≤ 0 then (PowerSeries.coeff (-z).toNat (((desc i j).coeff ⟨l.1,h⟩).coeff u)).coeff l.2
       else 0)) • bXt i else 0
  have hz (l : L) (u : K →₀ ℕ) : col l u 0 = if l = 0 ∧ u = 0 then bXt j else 0 := by
    have h0 := ordinaryFourierSolutionValue_loop_zero Xt deg exY hex0 (fun _ => 1) rfl
      (fun l m => if h : l.1 ∈ DX then ∑ a, (((gen a).coeff ⟨l.1,h⟩).coeff m).coeff l.2 • bXt a else 0)
      (bXt j) col (by
        convert hsol j using 1 <;> first | rfl | (funext l m; by_cases h : l = 0 ∧ m = 0 <;> simp [h])) l u
    refine h0.trans ?_
    split <;> rfl
  let W := constMatrix cupBlowup + B'
  have hW (t r q u k z) : coef (W t r) q u k z =
      (if q = 0 ∧ u = 0 ∧ k = 0 ∧ z = 0 then bXt.repr (G * bXt r) t else 0) +
        (e q : ℂ) * coef (B t r) q u k z := by
    rw [← hB']
    unfold coef W
    rw [Matrix.add_apply, TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
      HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add]
    apply congrArg (· + coef (B' t r) q u k z)
    refine (loopConstant_coeff p e (bXt.repr (G * bXt r) t) q u k z).trans ?_
    split <;> rfl
  have hloop (u t q n l z) (hne : z ≠ 0) : coef (W u t) q n l z = 0 := by
    rw [hW,hB0 _ _ _ _ _ _ hne]
    simp [hne]
  let get (x : R) (l : L) (u : K →₀ ℕ) : LaurentPolynomial ℂ :=
    if h : l.1 ∈ DX then ((x.coeff ⟨l.1,h⟩).coeff u).coeff l.2 else 0
  have heven (t : K) (b : ℕ) :
      (-1 : ℂ) ^ (b * dSlices t) = (-1 : ℂ) ^ (b * δ t) := by
    rcases t with q|q
    · rfl
    · change (-1 : ℂ) ^ (b * (2*q.2.1.val + q.1 + 2)) = (-1 : ℂ) ^ (b*q.1)
      rw [mul_add,mul_add,pow_add,pow_add, mul_comm b 2, ← mul_assoc, mul_comm b 2]
      simp [pow_mul]
  have hs (t : K) (l : L) (u : K →₀ ℕ) :
      bXt.repr ((src l u).coeff 0) t =
        (1 : ℂ) * ((-1 : ℂ) ^ (TauCeti.oddDegree p u * δ t) * (get (W t j) l u).coeff 0) := by
    have he : (src l u).coeff 0 = wt l • col l u (-1) + G * col l u 0 := by
      unfold src
      rw [heq]
      exact hcol_eq l u
    rw [he,hz,map_add,Finsupp.add_apply,map_smul,Finsupp.smul_apply,smul_eq_mul,one_mul]
    by_cases hl : l.1 ∈ DX
    · have hz' : (⟨l.1,hl⟩ : DX) = 0 ↔ l.1 = 0 := Subtype.ext_iff
      have hW' := hW t j ⟨l.1,hl⟩ u l.2 0
      dsimp only [coef] at hW'
      simp only [col,get,dite_eq_left hl,heven,hW',hz']
      rw [hwt]
      have hB1 : (PowerSeries.coeff (-(-1 : ℤ)).toNat (((desc t j).coeff ⟨l.1,hl⟩).coeff u)).coeff l.2 =
          ((((B t j).coeff ⟨l.1,hl⟩).coeff u).coeff l.2).coeff 0 := (hB t j _ u l.2).symm
      rw [Module.Basis.repr_sum_self, ite_eq_left (by decide : (-1 : ℤ) ≤ 0), hB1]
      by_cases hh : l = 0 ∧ u = 0
      · obtain ⟨rfl,rfl⟩ := hh
        simp [e]
      have hn : ¬ (l.1 = 0 ∧ u = 0 ∧ l.2 = 0 ∧ True) :=
        fun h => hh ⟨Prod.ext h.1 h.2.2.1,h.2.1⟩
      rw [ite_eq_right hh,ite_eq_right hn]
      simp only [mul_zero,map_zero,Finsupp.zero_apply,add_zero,zero_add]
      exact mul_left_comm _ _ _
    · have hn : l ≠ 0 := by rintro rfl; exact hl DX.zero_mem
      simp [get,col,hl,hn]
  refine (slice_source_convolution p DX e deg hp δ pick base bXt Ψ W hloop hpar v
    ?_ j 1 src hs i d m k w hm).trans (one_mul _)
  intro q l u n
  simpa only [hbase] using hv q l u n
end HodgeAtoms
