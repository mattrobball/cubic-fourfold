module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.antidiagonal_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_correlator_single.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_split_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_wdvv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.split_fibre_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.split_fibre_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.split_fibre_empty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.split_fibre_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_fibre_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_pushforward_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_inclusion_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.ordinary_coordinate_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelDisjointFibreMaps
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport_degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreFromLoop_degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.curve_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- The Koszul sign of an increasing word is one. -/
private theorem koszul_sorted {n : ℕ} (d : Fin n → ℤ) (U : Finset (Fin n)) :
    bulkKoszulSign d (U.sort (· ≤ ·)).get = 1 := by
  rw [bulkKoszulSign_pow_eq, Finset.sum_eq_zero, pow_zero]
  intro a _
  refine Finset.sum_eq_zero fun b _ => if_neg ?_
  rintro ⟨hab, -, -, h⟩
  exact absurd ((Finset.sortedLT_sort U).strictMono_get hab) (not_lt.mpr h.le)

/-- Every effective numerical class has finitely many decompositions. -/
private theorem nonempty_antidiagonal (Y : SmoothProjectiveComplexVariety) :
    Nonempty (Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap)) := by
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  have : IsGrothendieckProjective (Y.scheme ↘ S) :=
    projectiveToGrothendieckProjective Y.structureMap
  obtain ⟨L, hL⟩ := projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
  exact ⟨{ antidiagonal := fun δ => (effectiveY_antidiagonal_finite Y L hL δ).toFinset
           mem_antidiagonal := fun {δ p} => Set.Finite.mem_toFinset _ }⟩

/-- The pullback to a fibre of a homogeneous class is homogeneous. -/
private theorem pullback_mem (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (x : BorelCohomologyRing Y ℂ) (n : ℕ) (hx : ∀ q, q ≠ n → x q = 0) :
    seidelFibrePullback 0 Y x ∈ (seidelFibreGrading 0 Y).piece (n : ℤ) := by
  have hC : Polynomial.C x ∈ (borelLoopIntegerGrading (R := ℂ) Y).piece (n : ℤ) := by
    rw [borelLoopIntegerGrading_piece, mem_borelLoopIntegerDegree_iff]
    intro j q hne
    rcases j with _ | j
    · rw [Polynomial.coeff_C_zero]
      apply hx q
      intro hq
      apply hne
      rw [hq]
      simp
    · rw [Polynomial.coeff_C_succ]
      simp
  have h : seidelFibreFromLoop 0 Y (Polynomial.C x) ∈ (seidelFibreGrading 0 Y).piece (n : ℤ) :=
    seidelFibreFromLoop_degree 0 Y (n : ℤ) hC
  rw [seidelFibreFromLoop_apply, Polynomial.eval₂_C] at h
  exact h

/-- Recursion of the section invariants in the length of the word. -/
@[blueprint "HodgeAtoms.seidelWordSection_recursion"]
theorem seidelWordSection_recursion (k : ℤ) (hk : k = -1 ∨ k = 1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    let sec := seidelWordSection X I r hr hcodim g k
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ {J : Type} [LinearOrder J] (cls : J → H) (deg : J → ℕ),
      (∀ j q, q ≠ deg j → cls j q = 0) →
      ∀ (a b : H) (na nb : ℕ), (∀ q, q ≠ na → a q = 0) → (∀ q, q ≠ nb → b q = 0) →
      ∀ (d : MasterCurveCoordinate N₁[X.over]), d.cocharacter = k →
      ∀ (α : J) (w : List J) (s : Finset D[X, I]),
      (∀ e, e ∉ s → ∀ a w b, sec (d - κ[e]) a w b = 0) →
      MvPolynomial.X false * sec d a (cls α :: w.map cls) b =
        ∑ e ∈ s, ∑ U : Finset (Fin w.length),
          let l := U.sort (· ≤ ·)
          let r := Uᶜ.sort (· ≤ ·)
          let u := l.map w.get
          let v := r.map w.get
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) (l ++ r).get : P) *
            (sec (d - κ[e]) (B.symm (cor e 0 (a :: cls α :: u.map cls))) (v.map cls) b -
              (-1 : P) ^ (deg α * (u.map deg).sum + nb * (deg α + (v.map deg).sum)) *
                sec (d - κ[e]) a (u.map cls) (B.symm (cor e 0 (b :: cls α :: v.map cls)))) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  intro H sec B cor hin J _ cls deg hcls a b na nb ha hb d hd α w s hs
  have act := masterTarget_action_coordinates g
  let E := seidelVarietyOf k W[X, I] act
  obtain ⟨j, j', hj, hj', -, -, -⟩ := seidelDisjointFibreMaps E
  have hJ : IsClosedImmersion j.left := seidelFibreInclusion_isClosedImmersion E seidelZeroVector j
    fun y => (hj y).trans (congrArg E.points (seidelFibreZero_apply (k := k) F[X, I] y))
  have hJ' : IsClosedImmersion j'.left :=
    seidelFibreInclusion_isClosedImmersion E seidelInfinityVector j'
      fun y => (hj' y).trans (congrArg E.points (seidelFibreInfinity_apply (k := k) F[X, I] y))
  letI := E.action
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  obtain ⟨c, cinj, c1, c2, cf, cp⟩ := seidelCurveCoordinate_exists X I r hr hcodim g k j hj
  obtain ⟨anti⟩ := nonempty_antidiagonal E.variety
  let M := effectiveNumericalCurveClasses E.variety.structureMap
  let HE := torusBorelCohomology Bool (ComplexPoint E.variety.over)
  let GW (ε : M) (v : List HE) : P := torusGromovWitten E.variety E.isLoopTorusAction v.length ε v.get
  let cl (d : MasterCurveCoordinate N₁[X.over]) : EquivariantNumericalCurveGroup (W[X, I]).over :=
    (masterCurveCoordinates X.over I r hr hcodim g).symm d
  let κ (e : D[X, I]) : MasterCurveCoordinate N₁[X.over] := κ[e]
  let g0 (x : H) : HE := E.classes (seidelGysinZero k F[X, I] (seidelFibrePullback 0 F[X, I] x))
  let gI (x : H) : HE := E.classes (seidelGysinInfinity k F[X, I]
    (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] x)))
  let F0 : HE := E.classes (seidelGysinZero k F[X, I] 1)
  let ct (i : J) : HE := E.classes (seidelBulkLift k F[X, I] (cls i))
  let f (e : D[X, I]) : M := numericalInclusionPushforward j.left (Over.w j) e
  have f' : ∀ e, f e = numericalInclusionPushforward j'.left (Over.w j') e := fun e =>
    seidelFibrePushforward_eq E j j' hj hj' e
  have cf' : ∀ e, c (f e) = (0, κ e) := cf
  have ls : ∀ (ε : M) (l q : List HE) (x : HE) (p : P),
      GW ε (l ++ ((torusBorelParameterHom Bool (ComplexPoint E.variety.over) p).val * x) :: q) =
        p * GW ε (l ++ x :: q) := fun ε l q x p =>
    torusGromovWitten_list_smul E.variety E.isLoopTorusAction ε l q x p
  have lz : ∀ (ε : M) (l q : List HE), GW ε (l ++ 0 :: q) = 0 := fun ε l q =>
    torusGromovWitten_list_zero E.variety E.isLoopTorusAction ε l q
  -- the section invariant is the invariant of the class with the given coordinate
  have lists : ∀ (x : H) (u : List J) (y : H),
      (seidelGysinZero k F[X, I] (seidelFibrePullback 0 F[X, I] x) ::
        (u.map cls).map (seidelBulkLift k F[X, I]) ++
        [seidelGysinInfinity k F[X, I]
          (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] y))]).map E.classes =
      g0 x :: u.map ct ++ [gI y] := by
    intro x u y
    rw [List.map_append, List.map_cons, List.map_map, List.map_map]
    rfl
  have secE : ∀ d' x w y, sec d' x w y = E.sectionCorrelator (cl d')
      (seidelGysinZero k F[X, I] (seidelFibrePullback 0 F[X, I] x) ::
        w.map (seidelBulkLift k F[X, I]) ++ [seidelGysinInfinity k F[X, I]
          (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] y))]) := by
    intro d' x w y
    exact congrFun (congrFun (congrFun (congrFun (seidelWordSection_eq X I r hr hcodim g k) d') x) w) y
  have sec1 : ∀ ε d', c ε = (1, d') → ∀ x (u : List J) y,
      sec d' x (u.map cls) y = GW ε (g0 x :: u.map ct ++ [gI y]) := by
    intro ε d' hε x u y
    refine (secE d' x _ y).trans ((SeidelVariety.sectionCorrelator_eq_single E (cl d') ε
      (fun ε' h => cinj ((c1 ε' d' h).trans hε.symm)) (fun h => c2 ε d' hε h) _).trans ?_)
    exact congrArg (GW ε) (lists x u y)
  have sec0 : ∀ d', (∀ ε, c ε ≠ (1, d')) → ∀ x w y, sec d' x w y = 0 := by
    intro d' h x w y
    exact (secE d' x w y).trans (SeidelVariety.sectionCorrelator_eq_zero E (cl d')
      (fun ε hε => h ε (c1 ε d' hε)) _)
  -- the fibre class can be removed
  have rem : ∀ ε d', c ε = (1, d') → ∀ x v, GW ε (x :: F0 :: v) = GW ε (x :: v) := by
    intro ε d' hε x v
    by_cases h : Nonempty (representedStableMapNumericalFiber E.variety ε)
    · exact seidelSection_fibre_divisor W[X, I] k act E ε (cl d') (c2 ε d' hε h) x v
    · rw [not_nonempty_iff] at h
      exact (torusGromovWitten_eq_zero_of_isEmpty E.variety E.isLoopTorusAction _ ε h _).trans
        (torusGromovWitten_eq_zero_of_isEmpty E.variety E.isLoopTorusAction _ ε h _).symm
  have shift : ∀ e x ε, c ε = (1, d) → f e + x = ε → c x = (1, d - κ e) := by
    intro e x ε hε h
    have h1 : c (f e) + c x = (1, d) := (map_add c _ _).symm.trans ((congrArg c h).trans hε)
    rw [cf'] at h1
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    simp only [Prod.fst_add, Prod.snd_add, zero_add] at h2 h3
    exact Prod.ext h2 (eq_sub_of_add_eq' h3)
  have shift' : ∀ e x ε, c ε = (1, d) → c x = (1, d - κ e) → f e + x = ε := by
    intro e x ε hε h
    apply cinj
    rw [map_add, cf', h, hε]
    exact Prod.ext (zero_add _) (add_sub_cancel _ _)
  let u (U : Finset (Fin w.length)) : List J := (U.sort (· ≤ ·)).map w.get
  let v (U : Finset (Fin w.length)) : List J := (Uᶜ.sort (· ≤ ·)).map w.get
  let sg (U : Finset (Fin w.length)) : P := (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
    (U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get : P)
  let T1 (e : D[X, I]) (U : Finset (Fin w.length)) : P :=
    sec (d - κ e) (B.symm (cor e 0 (a :: cls α :: (u U).map cls))) ((v U).map cls) b
  let T2 (e : D[X, I]) (U : Finset (Fin w.length)) : P :=
    sec (d - κ e) a ((u U).map cls) (B.symm (cor e 0 (b :: cls α :: (v U).map cls)))
  let nn (U : Finset (Fin w.length)) : ℕ := nb * (deg α + ((v U).map deg).sum)
  let z : P := MvPolynomial.X false
  change z * sec d a ((α :: w).map cls) b = ∑ e ∈ s, ∑ U : Finset (Fin w.length),
    sg U * (T1 e U - (-1 : P) ^ (deg α * ((u U).map deg).sum + nn U) * T2 e U)
  by_cases hε : ∃ ε, c ε = (1, d)
  swap
  · have h0 : ∀ e, ∀ ε, c ε ≠ (1, d - κ e) := by
      intro e x hx
      refine hε ⟨f e + x, ?_⟩
      rw [map_add, cf', hx]
      exact Prod.ext (zero_add _) (add_sub_cancel _ _)
    rw [sec0 d (not_exists.mp hε), mul_zero]
    symm
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun U _ => ?_
    have t1 : T1 e U = 0 := sec0 _ (h0 e) _ _ _
    have t2 : T2 e U = 0 := sec0 _ (h0 e) _ _ _
    rw [t1, t2, mul_zero, sub_zero, mul_zero]
  obtain ⟨ε, hε⟩ := hε
  have finj : Function.Injective f := by
    intro e e' h
    have h1 := congrArg (fun x => (c x).2) h
    simp only [cf'] at h1
    apply masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
    exact Subtype.ext ((MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm.injective h1)
  have hor : ∀ x y, x + y = ε → (∃ e, f e = x) ∨ ∃ e, f e = y := by
    intro x y h
    have h1 := congrArg Prod.fst ((map_add c x y).symm.trans ((congrArg c h).trans hε))
    rw [Prod.fst_add] at h1
    have hx := cp x
    have hy := cp y
    rcases (by omega : (c x).1 = 0 ∨ (c y).1 = 0) with h | h
    · exact Or.inl (hx.2 h)
    · exact Or.inr (hy.2 h)
  have hne : ∀ e e', f e + f e' ≠ ε := by
    intro e e' h
    have h1 := congrArg Prod.fst ((map_add c _ _).symm.trans ((congrArg c h).trans hε))
    rw [cf', cf'] at h1
    exact zero_ne_one ((add_zero (0 : ℤ)).symm.trans h1)
  have hκ0 : κ 0 = 0 := by
    change (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm _ = 0
    rw [masterOrdinaryCoordinate_of_zero]
    exact map_zero _
  have mm : ∀ l : List J, (l.map cls).map (fun x => E.classes (seidelBulkLift k F[X, I] x)) =
      l.map ct := fun l => List.map_map
  have hv0 : v ∅ = w := by
    simp only [v, Finset.compl_empty, Fin.sort_univ]
    exact List.map_get_finRange w
  have hu0 : ∀ U, (u U).map cls = [] → U = ∅ := by
    intro U h
    have := congrArg List.length h
    simpa only [u, List.length_map, Finset.length_sort, List.length_nil, Finset.card_eq_zero]
      using this
  -- the splitting terms of the two sides of associativity
  have left : ∀ p ∈ Finset.antidiagonal ε, ∀ U : Finset (Fin w.length), ∃ q : P,
      IsTorusSplitValue E.variety E.isLoopTorusAction p.1 p.2 (g0 a :: ct α :: (u U).map ct)
        (F0 :: (v U).map ct ++ [gI b]) q ∧ (∀ e, f e = p.1 → q = T1 e U) ∧
        ∀ e, f e = p.2 → q = 0 := by
    rintro ⟨p, p'⟩ hp U
    rw [Finset.mem_antidiagonal] at hp
    dsimp only at hp ⊢
    rcases hor p p' hp with ⟨e, he⟩ | ⟨e, he⟩
    · subst he
      have hc := shift e p' ε hε hp
      refine ⟨T1 e U, (isTorusSplitValue_iff _ _ _ _ _ _ _).mpr (Or.inl
        ⟨g0 (B.symm (cor e 0 (a :: cls α :: (u U).map cls))), fun y => ?_, ?_⟩), ?_, ?_⟩
      · exact (seidelSplit_fibre_zero W[X, I] k act E j hj B cor hin e a
          (cls α :: (u U).map cls) y).trans
          (congrArg (fun l => GW (f e) (g0 a :: ct α :: l ++ [y])) (mm (u U)))
      · exact (rem p' _ hc _ _).trans (sec1 p' _ hc _ (v U) b).symm
      · intro e' h
        rw [finj h]
      · intro e' h
        subst h
        exact absurd hp (hne _ _)
    · subst he
      refine ⟨0, (isTorusSplitValue_iff _ _ _ _ _ _ _).mpr (Or.inr ⟨0, fun y => ?_, ?_⟩), ?_, ?_⟩
      · refine (lz 0 [y] [1]).trans (Eq.symm ?_)
        have h := seidelSplit_fibre_empty W[X, I] k act E j' hj' e
          (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b))
          ((v U).map fun i => seidelBulkLift k F[X, I] (cls i)) y
        have hl : ((v U).map fun i => seidelBulkLift k F[X, I] (cls i)).map E.classes =
          (v U).map ct := List.map_map
        rw [f' e]
        exact (congrArg (fun l => GW (numericalInclusionPushforward j'.left (Over.w j') e)
          (y :: F0 :: l ++ [gI b])) hl.symm).trans h
      · exact lz p (g0 a :: ct α :: (u U).map ct) []
      · intro e' h
        subst h
        exact absurd hp (hne _ _)
      · intro e' _
        rfl
  have right : ∀ p ∈ Finset.antidiagonal ε, ∀ U : Finset (Fin w.length), ∃ q : P,
      IsTorusSplitValue E.variety E.isLoopTorusAction p.1 p.2 (g0 a :: F0 :: (u U).map ct)
        (ct α :: (v U).map ct ++ [gI b]) q ∧
        (∀ e, f e = p.1 → q = if e = 0 ∧ U = ∅ then z * sec d a ((α :: w).map cls) b else 0) ∧
        ∀ e, f e = p.2 → q = (-1 : P) ^ nn U * T2 e U := by
    rintro ⟨p, p'⟩ hp U
    rw [Finset.mem_antidiagonal] at hp
    dsimp only at hp ⊢
    rcases hor p p' hp with ⟨e, he⟩ | ⟨e, he⟩
    · subst he
      have hc := shift e p' ε hε hp
      have h2 : ∀ y, GW (f e) (g0 a :: F0 :: (u U).map ct ++ [y]) =
          if e = 0 ∧ (u U).map cls = [] then z * GW 0 [g0 a, y, 1] else 0 := fun y =>
        (congrArg (fun l => GW (f e) (g0 a :: F0 :: l ++ [y])) (mm (u U)).symm).trans
          (seidelSplit_fibre_unit W[X, I] k act E j hj e a ((u U).map cls) y)
      refine ⟨if e = 0 ∧ U = ∅ then z * sec d a ((α :: w).map cls) b else 0,
        (isTorusSplitValue_iff _ _ _ _ _ _ _).mpr (Or.inl ?_), ?_, ?_⟩
      · by_cases h : e = 0 ∧ U = ∅
        · refine ⟨(torusBorelParameterHom Bool (ComplexPoint E.variety.over) z).val * g0 a,
            fun y => ?_, ?_⟩
          · refine (ls 0 [] [y, 1] (g0 a) z).trans ((h2 y).trans (if_pos ⟨h.1, ?_⟩)).symm
            rw [h.2]
            simp only [u, Finset.sort_empty, List.map_nil]
          · rw [if_pos h]
            obtain ⟨h1, h3⟩ := h
            subst h1 h3
            rw [hκ0, sub_zero] at hc
            refine (ls p' [] (ct α :: (v ∅).map ct ++ [gI b]) (g0 a) z).trans ?_
            rw [hv0]
            exact congrArg (z * ·) (sec1 p' d hc a (α :: w) b).symm
        · refine ⟨0, fun y => ?_, ?_⟩
          · exact (lz 0 [] [y, 1]).trans ((h2 y).trans
              (if_neg fun h' => h ⟨h'.1, hu0 U h'.2⟩)).symm
          · rw [if_neg h]
            exact lz p' [] _
      · intro e' h
        rw [finj h]
      · intro e' h
        subst h
        exact absurd hp (hne _ _)
    · subst he
      have hc := shift e p ε hε ((add_comm _ _).trans hp)
      refine ⟨(-1 : P) ^ nn U * T2 e U, (isTorusSplitValue_iff _ _ _ _ _ _ _).mpr (Or.inr
        ⟨(torusBorelParameterHom Bool (ComplexPoint E.variety.over) ((-1 : P) ^ nn U)).val *
          gI (B.symm (cor e 0 (b :: cls α :: (v U).map cls))), fun y => ?_, ?_⟩), ?_, ?_⟩
      · refine (ls 0 [y] [1] _ _).trans ?_
        rw [f' e]
        exact seidelSplit_fibre_infinity W[X, I] k act E j' hj' B cor hin cls deg hcls e b nb hb
          (α :: v U) (List.cons_ne_nil _ _) y
      · refine (ls p (g0 a :: F0 :: (u U).map ct) [] _ _).trans (congrArg (_ * ·) ?_)
        exact (rem p _ hc _ _).trans (sec1 p _ hc a (u U) _).symm
      · intro e' h
        subst h
        exact absurd hp (hne _ _)
      · intro e' h
        rw [finj h]
  choose! q hq hq1 hq2 using left
  choose! q' hq' hq1' hq2' using right
  have deg0 : ∀ (x : H) (n : ℕ), (∀ q, q ≠ n → x q = 0) →
      g0 x ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) ((n + 2 : ℕ) : ℤ) := by
    intro x n hx
    have := E.classes_mem_degree (seidelGysinZero_mem_degree k F[X, I] (pullback_mem F[X, I] x n hx))
    rw [Nat.cast_add]
    exact this
  have degF : F0 ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) ((2 : ℕ) : ℤ) := by
    have h := deg0 1 0 fun q hq => DirectSum.of_eq_of_ne _ _ _ hq
    have e : g0 1 = F0 := congrArg (fun y => E.classes (seidelGysinZero k F[X, I] y)) (map_one _)
    rw [e] at h
    exact h
  have degc : ∀ i, ct i ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) (deg i : ℤ) :=
    fun i => E.classes_mem_degree (seidelBulkLift_mem_degree k F[X, I] (hcls i))
  have main := torusGromovWitten_word_wdvv E.variety E.isLoopTorusAction ct deg degc (g0 a) (ct α) F0
    (gI b) (na + 2) (deg α) 2 (deg0 a na ha) (degc α) degF ε w q q' hq hq'
  change ∑ p ∈ Finset.antidiagonal ε, ∑ U : Finset (Fin w.length),
      (-1 : P) ^ (2 * ((u U).map deg).sum) * sg U * q p U = (-1 : P) ^ (deg α * 2) *
        ∑ p ∈ Finset.antidiagonal ε, ∑ U : Finset (Fin w.length),
          (-1 : P) ^ (deg α * ((u U).map deg).sum) * sg U * q' p U at main
  have canc : ∀ x y t : M, x + y = x + t → y = t := by
    intro x y t h
    apply cinj
    have := congrArg c h
    rw [map_add, map_add] at this
    exact add_left_cancel this
  have van : ∀ e, (e ∉ s ∨ ∀ x, f e + x ≠ ε) → ∀ x (l : List J) y,
      sec (d - κ e) x (l.map cls) y = 0 := by
    rintro e (h | h) x l y
    · exact hs e h x _ y
    · exact sec0 _ (fun t ht => h t (shift' e t ε hε ht)) _ _ _
  have even2 : ∀ n : ℕ, (-1 : P) ^ (2 * n) = 1 := fun n => (even_two_mul n).neg_one_pow
  have hsum1 := sum_antidiagonal_split f finj canc ε s
    (fun p => ∑ U : Finset (Fin w.length), (-1 : P) ^ (2 * ((u U).map deg).sum) * sg U * q p U)
    (fun e => ∑ U : Finset (Fin w.length), sg U * T1 e U) (fun _ => 0)
    (fun e x h => Finset.sum_congr rfl fun U _ => by
      rw [hq1 (f e, x) (Finset.mem_antidiagonal.mpr h) U e rfl, even2, one_mul])
    (fun e x h => Finset.sum_eq_zero fun U _ => by
      rw [hq2 (x, f e) (Finset.mem_antidiagonal.mpr h) U e rfl, mul_zero])
    hor hne (fun e h => Finset.sum_eq_zero fun U _ => by
      rw [show T1 e U = 0 from van e h _ _ _, mul_zero]) (fun _ _ => rfl)
  let Z (e : D[X, I]) : P := if e = 0 then z * sec d a ((α :: w).map cls) b else 0
  have sg0 : sg ∅ = 1 := by
    change ((bulkKoszulSign _ (List.get _) : ℤ) : P) = 1
    have : bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
        ((∅ : Finset (Fin w.length)).sort (· ≤ ·) ++ (∅ᶜ : Finset (Fin w.length)).sort (· ≤ ·)).get =
          1 := by
      rw [Finset.sort_empty, List.nil_append]
      exact koszul_sorted _ _
    rw [this, Int.cast_one]
  have hsum2 := sum_antidiagonal_split f finj canc ε s
    (fun p => ∑ U : Finset (Fin w.length),
      (-1 : P) ^ (deg α * ((u U).map deg).sum) * sg U * q' p U) Z
    (fun e => ∑ U : Finset (Fin w.length),
      (-1 : P) ^ (deg α * ((u U).map deg).sum) * sg U * ((-1 : P) ^ nn U * T2 e U))
    (fun e x h => by
      refine (Finset.sum_eq_single ∅ (fun U _ hU => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      · rw [hq1' (f e, x) (Finset.mem_antidiagonal.mpr h) U e rfl, if_neg fun h => hU h.2, mul_zero]
      · rw [hq1' (f e, x) (Finset.mem_antidiagonal.mpr h) ∅ e rfl, sg0]
        have : ((u ∅).map deg).sum = 0 := by
          simp only [u, Finset.sort_empty, List.map_nil, List.sum_nil]
        rw [this, Nat.mul_zero, pow_zero, one_mul, one_mul]
        simp only [Z, and_true])
    (fun e x h => Finset.sum_congr rfl fun U _ => by
      rw [hq2' (x, f e) (Finset.mem_antidiagonal.mpr h) U e rfl])
    hor hne (fun e h => by
      by_cases h0 : e = 0
      · subst h0
        have := van 0 h a (α :: w) b
        rw [hκ0, sub_zero] at this
        simp only [Z, if_true]
        rw [this, mul_zero]
      · exact if_neg h0) (fun e h => Finset.sum_eq_zero fun U _ => by
      rw [show T2 e U = 0 from van e h _ _ _, mul_zero, mul_zero])
  rw [hsum1, hsum2, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const_zero, add_zero,
    mul_comm (deg α) 2, even2, one_mul] at main
  have hZ : ∑ e ∈ s, Z e = z * sec d a ((α :: w).map cls) b := by
    simp only [Z]
    rw [Finset.sum_ite_eq']
    split
    · rfl
    · rename_i h
      have := van 0 (Or.inl h) a (α :: w) b
      rw [hκ0, sub_zero] at this
      rw [this, mul_zero]
  rw [hZ] at main
  rw [eq_sub_of_add_eq main.symm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [pow_add]
  ring

end HodgeAtoms
