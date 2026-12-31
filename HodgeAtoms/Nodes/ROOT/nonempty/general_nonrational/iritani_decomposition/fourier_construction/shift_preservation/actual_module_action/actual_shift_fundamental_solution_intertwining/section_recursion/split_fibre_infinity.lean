module

import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_loop
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.isLoopTorusAction
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibrePullback
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.split_fibre_infinity_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_classes_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.split_fibre_infinity_gw_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_class_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_constant_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_word
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport_degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading_public.degree_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "P" => MvPolynomial Bool ℂ

variable (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

local notation "HE[" k ", " Y "]" => torusBorelCohomology Bool (SeidelSpace k (ComplexPoint (Y).over))

/-- The functional of the first insertion given by an invariant of the Seidel bundle in a class of the
fibre over infinity, with the last insertion pushed forward from that fibre, is dual to the
push-forward of the class of the fibre dual to the correlator with this insertion first. -/
@[blueprint "HodgeAtoms.seidelSplit_fibre_infinity"]
theorem seidelSplit_fibre_infinity (k : ℤ) (action : IsRankOneTorusAction Y)
    (E : SeidelVariety k Y) (j : Y.over ⟶ E.variety.over)
    (hj : ∀ y, Point.map j y = E.points (seidelFibreInfinity k (ComplexPoint Y.over) y))
    [IsClosedImmersion j.left] :
    letI := E.action
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    let GW (ε : effectiveNumericalCurveClasses E.variety.structureMap)
        (v : List (torusBorelCohomology Bool (ComplexPoint E.variety.over))) : P :=
      torusGromovWitten E.variety E.isLoopTorusAction v.length ε v.get
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B cor →
      ∀ {J : Type} (cls : J → H) (deg : J → ℕ), (∀ j q, q ≠ deg j → cls j q = 0) →
      ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (b : H) (nb : ℕ),
        (∀ q, q ≠ nb → b q = 0) → ∀ (w : List J), w ≠ [] →
        ∀ y : torusBorelCohomology Bool (ComplexPoint E.variety.over),
      (-1 : P) ^ (nb * (w.map deg).sum) *
        GW 0 [y, E.classes (seidelGysinInfinity k (ComplexPoint Y.over)
          (seidelTransport k (ComplexPoint Y.over) (seidelFibrePullback 0 (ComplexPoint Y.over) (B.symm (cor d 0 (b :: w.map cls)))))), 1] =
        GW (numericalInclusionPushforward j.left (Over.w j) d)
          (y :: w.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i))) ++
            [E.classes (seidelGysinInfinity k (ComplexPoint Y.over)
          (seidelTransport k (ComplexPoint Y.over) (seidelFibrePullback 0 (ComplexPoint Y.over) b)))]) := by
  letI := E.action
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  intro GWl Hl B cor hin J cls deg hdeg d b nb hb w hw y
  set bp : BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
    B.symm (cor d 0 (b :: w.map cls)) with hbpdef
  set Gbp : torusBorelCohomology Bool (ComplexPoint E.variety.over) :=
    E.classes (seidelGysinInfinity k (ComplexPoint Y.over)
      (seidelTransport k (ComplexPoint Y.over)
        (seidelFibrePullback 0 (ComplexPoint Y.over) bp))) with hGbpdef
  set Gb : torusBorelCohomology Bool (ComplexPoint E.variety.over) :=
    E.classes (seidelGysinInfinity k (ComplexPoint Y.over)
      (seidelTransport k (ComplexPoint Y.over)
        (seidelFibrePullback 0 (ComplexPoint Y.over) b))) with hGbdef
  set lifts : List (torusBorelCohomology Bool (ComplexPoint E.variety.over)) :=
    w.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i))) with hliftsdef
  set D' : ℤ := (nb : ℤ) + ((w.map deg).sum : ℤ) - novikovCurveDegree Y d -
    2 * ((w.length + 2 : ℕ) : ℤ) + 6 with hD'def
  have hone_deg : ∀ (W : Type) [TopologicalSpace W] [MulAction (Bool → ℂˣ) W],
      (1 : torusBorelCohomology Bool W) ∈ torusBorelDegree Bool W (0 : ℤ) := by
    intro W _ _
    rw [torusBorelDegree_mem_iff]
    intro n k hk
    have hk0 : k ≠ 0 := by exact_mod_cast hk
    have h1 : (1 : torusBorelCohomology Bool W).val n = 1 := rfl
    rw [h1, DirectSum.one_def, DirectSum.of_eq_of_ne _ _ _ hk0]
  have hnatdeg : ∀ {W : Type} [TopologicalSpace W] [MulAction (Bool → ℂˣ) W] (w : ℤ)
      (z : torusBorelCohomology Bool W), z ∈ torusBorelDegree Bool W w →
      ∃ n : ℕ, z ∈ torusBorelDegree Bool W ((n : ℕ) : ℤ) := by
    intro W _ _ w z hz
    by_cases hw : 0 ≤ w
    · exact ⟨w.toNat, by rwa [Int.toNat_of_nonneg hw]⟩
    · have hz0 : z = 0 := by
        apply Subtype.ext
        funext n
        apply DirectSum.ext
        intro k
        have hk : ((k : ℕ) : ℤ) ≠ w := by
          have h1 : (0 : ℤ) ≤ ((k : ℕ) : ℤ) := Int.natCast_nonneg k
          omega
        exact (torusBorelDegree_mem_iff Bool W).mp hz n k hk
      exact ⟨0, by rw [hz0]; exact zero_mem _⟩
  have hpiecek_of : ∀ (D0 : ℤ) (x : BorelCohomologyRing (ComplexPoint Y.over) ℂ),
      seidelFibrePullback 0 (ComplexPoint Y.over) x ∈
        (seidelFibreGrading 0 (ComplexPoint Y.over)).piece D0 →
      seidelFibrePullback k (ComplexPoint Y.over) x ∈
        (seidelFibreGrading k (ComplexPoint Y.over)).piece D0 := by
    intro D0 x hx
    have h : seidelTransport k (ComplexPoint Y.over)
          (seidelFibrePullback 0 (ComplexPoint Y.over) x) ∈
        ((seidelFibreGrading 0 (ComplexPoint Y.over)).piece D0).map
          (seidelTransport k (ComplexPoint Y.over)).toLinearMap :=
      Submodule.mem_map.mpr ⟨_, hx, rfl⟩
    rw [seidelTransport_degree, seidelTransport_pullback] at h
    exact h
  have hbp_supp : ∀ q : ℕ, ((q : ℕ) : ℤ) ≠ D' → bp q = 0 :=
    fun q hq => seidelBPrime_homogeneous Y action B cor hin cls deg hdeg d b nb hb w q hq
  have hbp_piecek : seidelFibrePullback k (ComplexPoint Y.over) bp ∈
      (seidelFibreGrading k (ComplexPoint Y.over)).piece D' :=
    hpiecek_of D' bp (seidelFibrePullback_piece_of_support (ComplexPoint Y.over) bp D' hbp_supp)
  have hb_piecek : seidelFibrePullback k (ComplexPoint Y.over) b ∈
      (seidelFibreGrading k (ComplexPoint Y.over)).piece ((nb : ℕ) : ℤ) :=
    hpiecek_of ((nb : ℕ) : ℤ) b (seidelFibrePullback_piece_of_support (ComplexPoint Y.over) b
      ((nb : ℕ) : ℤ) (fun q hq => hb q (by exact_mod_cast hq)))
  have hGbp_deg : Gbp ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) (D' + 2) := by
    rw [hGbpdef, seidelTransport_pullback]
    exact SeidelVariety.classes_mem_degree E
      (seidelGysinInfinity_mem_degree k (ComplexPoint Y.over) hbp_piecek)
  have hGb_deg : Gb ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) (((nb : ℕ) : ℤ) + 2) := by
    rw [hGbdef, seidelTransport_pullback]
    exact SeidelVariety.classes_mem_degree E
      (seidelGysinInfinity_mem_degree k (ComplexPoint Y.over) hb_piecek)
  have h1E_deg : (1 : torusBorelCohomology Bool (ComplexPoint E.variety.over)) ∈
      torusBorelDegree Bool (ComplexPoint E.variety.over) (0 : ℤ) :=
    hone_deg (ComplexPoint E.variety.over)
  have hlift_deg : ∀ j, E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j)) ∈
      torusBorelDegree Bool (ComplexPoint E.variety.over) (((deg j : ℕ)) : ℤ) :=
    fun j => SeidelVariety.classes_mem_degree E
      (seidelBulkLift_mem_degree k (ComplexPoint Y.over) (hdeg j))
  have hnov_even : Even (novikovCurveDegree Y d) :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.actualNovikovGrading_even
      Y.over (TopologicalSpace.dim Y.over.left) d
  have hkey : ∀ z : SeidelFibreCohomology k (ComplexPoint Y.over),
      (letI := seidelFibreModObj k Y
       letI := seidelFibreAction k (ComplexPoint Y.over)
       letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
       torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) 3 0
         [seidelFibrePullback k (ComplexPoint Y.over) bp, 1, z].get) =
      (letI := seidelFibreModObj k Y
       letI := seidelFibreAction k (ComplexPoint Y.over)
       letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
       torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
         (seidelFibrePullback k (ComplexPoint Y.over) b ::
           (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++ [z]).length d
         (seidelFibrePullback k (ComplexPoint Y.over) b ::
           (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++ [z]).get) := by
    intro z
    letI := seidelFibreModObj k Y
    letI := seidelFibreAction k (ComplexPoint Y.over)
    letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
    have hsumY : ∀ (s : Finset ℕ)
        (f : ℕ → torusBorelCohomology Bool (ComplexPoint Y.over))
        (pre post : List (torusBorelCohomology Bool (ComplexPoint Y.over)))
        (δ : effectiveNumericalCurveClasses Y.structureMap),
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
            (pre ++ (∑ i ∈ s, f i) :: post).length δ (pre ++ (∑ i ∈ s, f i) :: post).get =
          ∑ i ∈ s, torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
            (pre ++ f i :: post).length δ (pre ++ f i :: post).get := by
      intro s f pre post δ
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact torusGromovWitten_list_zero Y (seidelFibre_isLoopTorusAction_public k Y action)
          δ pre post
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hadd : torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
              (pre ++ (f a + ∑ i ∈ s, f i) :: post).length δ (pre ++ (f a + ∑ i ∈ s, f i) :: post).get =
            torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
              (pre ++ f a :: post).length δ (pre ++ f a :: post).get +
            torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
              (pre ++ (∑ i ∈ s, f i) :: post).length δ (pre ++ (∑ i ∈ s, f i) :: post).get :=
          torusGromovWitten_list_add Y (seidelFibre_isLoopTorusAction_public k Y action) δ pre post
            (f a) (∑ i ∈ s, f i)
        rw [hadd, ih]
    have hpiece_deg : ∀ (w : ℤ) (x : SeidelFibreCohomology k (ComplexPoint Y.over)),
        x ∈ (seidelFibreGrading k (ComplexPoint Y.over)).piece w →
        x ∈ torusBorelDegree Bool (ComplexPoint Y.over) w := by
      intro w x hx
      have h2 : x ∈ (torusBorelGrading Bool (ComplexPoint Y.over)).piece w := hx
      rwa [torusBorelGrading_piece] at h2
    have hper : ∀ u : BorelCohomologyRing (ComplexPoint Y.over) ℂ,
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) 3 0
            [seidelFibrePullback k (ComplexPoint Y.over) bp, 1,
              seidelFibrePullback k (ComplexPoint Y.over) u].get =
          torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
            (seidelFibrePullback k (ComplexPoint Y.over) b ::
              (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++
              [seidelFibrePullback k (ComplexPoint Y.over) u]).length d
            (seidelFibrePullback k (ComplexPoint Y.over) b ::
              (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++
              [seidelFibrePullback k (ComplexPoint Y.over) u]).get := by
      intro u
      induction u using DirectSum.induction_on with
      | zero =>
        calc torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) 3 0
              [seidelFibrePullback k (ComplexPoint Y.over) bp, 1,
                seidelFibrePullback k (ComplexPoint Y.over) 0].get = 0 := by
              rw [map_zero]
              exact torusGromovWitten_list_zero Y
                (seidelFibre_isLoopTorusAction_public k Y action) 0
                [seidelFibrePullback k (ComplexPoint Y.over) bp, 1] []
          _ = torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
              (seidelFibrePullback k (ComplexPoint Y.over) b ::
                (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++
                [seidelFibrePullback k (ComplexPoint Y.over) 0]).length d
              (seidelFibrePullback k (ComplexPoint Y.over) b ::
                (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++
                [seidelFibrePullback k (ComplexPoint Y.over) 0]).get := by
              rw [map_zero]
              exact (torusGromovWitten_list_zero Y
                (seidelFibre_isLoopTorusAction_public k Y action) d
                (seidelFibrePullback k (ComplexPoint Y.over) b ::
                  (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i)))) []).symm
      | of t ut =>
        have hdeg_u : seidelFibrePullback k (ComplexPoint Y.over) (DirectSum.of _ t ut) ∈
            torusBorelDegree Bool (ComplexPoint Y.over) (((t : ℕ)) : ℤ) :=
          hpiece_deg _ _ (hpiecek_of (((t : ℕ)) : ℤ) (DirectSum.of _ t ut)
            (seidelFibrePullback_piece_of_support (ComplexPoint Y.over) _ (((t : ℕ)) : ℤ)
              (fun q hq => DirectSum.of_eq_of_ne _ _ _ (by exact_mod_cast hq))))
        have hbp_degY : seidelFibrePullback k (ComplexPoint Y.over) bp ∈
            torusBorelDegree Bool (ComplexPoint Y.over) D' := hpiece_deg _ _ hbp_piecek
        have hswap : torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) 3 0
              [seidelFibrePullback k (ComplexPoint Y.over) bp,
                seidelFibrePullback k (ComplexPoint Y.over) (DirectSum.of _ t ut), 1].get =
            torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) 3 0
              [seidelFibrePullback k (ComplexPoint Y.over) bp, 1,
                seidelFibrePullback k (ComplexPoint Y.over) (DirectSum.of _ t ut)].get := by
          have h := torusGromovWitten_list_adjacent_swap_int Y
            (seidelFibre_isLoopTorusAction_public k Y action) 0
            [seidelFibrePullback k (ComplexPoint Y.over) bp] [] 1
            (seidelFibrePullback k (ComplexPoint Y.over) (DirectSum.of _ t ut)) 0 (((t : ℕ)) : ℤ)
            (hone_deg (ComplexPoint Y.over)) hdeg_u
            (fun z hz => by
              rw [List.mem_singleton] at hz
              subst hz
              exact hnatdeg D' _ hbp_degY)
            (fun z hz => by simp at hz)
          simpa using h
        have hL : torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) 3 0
              [seidelFibrePullback k (ComplexPoint Y.over) bp,
                seidelFibrePullback k (ComplexPoint Y.over) (DirectSum.of _ t ut), 1].get =
            Polynomial.aeval
              (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false : P)
              (B bp (DirectSum.of _ t ut)) := by
          have h := seidel_fibre_constant_value Y k action 3 0 ![bp, DirectSum.of _ t ut, 1]
            (B bp (DirectSum.of _ t ut)) (hin.1 bp (DirectSum.of _ t ut))
          have hfam : ([seidelFibrePullback k (ComplexPoint Y.over) bp,
                seidelFibrePullback k (ComplexPoint Y.over) (DirectSum.of _ t ut), 1] :
              List (torusBorelCohomology Bool (ComplexPoint Y.over))).get =
              fun i => seidelFibrePullback k (ComplexPoint Y.over) (![bp, DirectSum.of _ t ut, 1] i) := by
            funext i
            fin_cases i <;> simp
          rw [hfam]
          exact h
        have hR : torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
              (seidelFibrePullback k (ComplexPoint Y.over) b ::
                (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++
                [seidelFibrePullback k (ComplexPoint Y.over) (DirectSum.of _ t ut)]).length d
              (seidelFibrePullback k (ComplexPoint Y.over) b ::
                (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++
                [seidelFibrePullback k (ComplexPoint Y.over) (DirectSum.of _ t ut)]).get =
            Polynomial.aeval
              (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false : P)
              (cor d 0 (b :: w.map cls) (DirectSum.of _ t ut)) := by
          have hp0 : IsGeometricBorelDescendantValue Y
              (((b :: w.map cls) ++ [DirectSum.of _ t ut]).length) d
              (((b :: w.map cls) ++ [DirectSum.of _ t ut]).get) (fun _ => (0 : ℕ))
              (cor d 0 (b :: w.map cls) (DirectSum.of _ t ut)) := by
            have hp := hin.2 d 0 (b :: w.map cls) (DirectSum.of _ t ut)
            have hψ : (fun i : Fin (((b :: w.map cls) ++ [DirectSum.of _ t ut]).length) =>
                if i.val = (b :: w.map cls).length then (0 : ℕ) else 0) =
                (fun _ => (0 : ℕ)) := by
              funext i
              by_cases hi : i.val = (b :: w.map cls).length <;> simp [hi]
            exact hψ ▸ hp
          have h := seidel_fibre_constant_value Y k action
            (((b :: w.map cls) ++ [DirectSum.of _ t ut]).length) d
            (((b :: w.map cls) ++ [DirectSum.of _ t ut]).get)
            (cor d 0 (b :: w.map cls) (DirectSum.of _ t ut)) hp0
          have hlist : (seidelFibrePullback k (ComplexPoint Y.over) b ::
                (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++
                [seidelFibrePullback k (ComplexPoint Y.over) (DirectSum.of _ t ut)]) =
              (((b :: w.map cls) ++ [DirectSum.of _ t ut]).map
                (seidelFibrePullback k (ComplexPoint Y.over))) := by
            simp [List.map_append, List.map_map, Function.comp_def]
          rw [hlist]
          have hnorm : torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
                ((((b :: w.map cls) ++ [DirectSum.of _ t ut]).map
                  (seidelFibrePullback k (ComplexPoint Y.over))).length) d
                ((((b :: w.map cls) ++ [DirectSum.of _ t ut]).map
                  (seidelFibrePullback k (ComplexPoint Y.over))).get) =
              torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
                (((b :: w.map cls) ++ [DirectSum.of _ t ut]).length) d
                (fun i => ((((b :: w.map cls) ++ [DirectSum.of _ t ut]).map
                    (seidelFibrePullback k (ComplexPoint Y.over)))[i.val]'(by
                  have hlen : (((b :: w.map cls) ++ [DirectSum.of _ t ut]).map
                        (seidelFibrePullback k (ComplexPoint Y.over))).length =
                      (((b :: w.map cls) ++ [DirectSum.of _ t ut]).length) := by
                    simp [List.length_map]
                  rw [hlen]; exact i.isLt))) :=
            gwWord_normalize Y (seidelFibre_isLoopTorusAction_public k Y action) d _ _
              (by simp [List.length_map])
          rw [hnorm]
          convert h using 2
          funext i
          simp only [List.get_eq_getElem, List.getElem_map]
        have hBv : B bp (DirectSum.of _ t ut) =
            cor d 0 (b :: w.map cls) (DirectSum.of _ t ut) := by
          have h1 : B bp = cor d 0 (b :: w.map cls) := B.apply_symm_apply _
          rw [h1]
        calc torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) 3 0
              [seidelFibrePullback k (ComplexPoint Y.over) bp, 1,
                seidelFibrePullback k (ComplexPoint Y.over) (DirectSum.of _ t ut)].get =
            torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) 3 0
              [seidelFibrePullback k (ComplexPoint Y.over) bp,
                seidelFibrePullback k (ComplexPoint Y.over) (DirectSum.of _ t ut), 1].get :=
            hswap.symm
          _ = Polynomial.aeval
              (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false : P)
              (B bp (DirectSum.of _ t ut)) := hL
          _ = Polynomial.aeval
              (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false : P)
              (cor d 0 (b :: w.map cls) (DirectSum.of _ t ut)) := by rw [hBv]
          _ = torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
              (seidelFibrePullback k (ComplexPoint Y.over) b ::
                (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++
                [seidelFibrePullback k (ComplexPoint Y.over) (DirectSum.of _ t ut)]).length d
              (seidelFibrePullback k (ComplexPoint Y.over) b ::
                (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++
                [seidelFibrePullback k (ComplexPoint Y.over) (DirectSum.of _ t ut)]).get := hR.symm
      | add u1 u2 ih1 ih2 =>
        rw [map_add]
        have haddL : torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) 3 0
              [seidelFibrePullback k (ComplexPoint Y.over) bp, 1,
                seidelFibrePullback k (ComplexPoint Y.over) u1 +
                  seidelFibrePullback k (ComplexPoint Y.over) u2].get =
            torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) 3 0
              [seidelFibrePullback k (ComplexPoint Y.over) bp, 1,
                seidelFibrePullback k (ComplexPoint Y.over) u1].get +
            torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) 3 0
              [seidelFibrePullback k (ComplexPoint Y.over) bp, 1,
                seidelFibrePullback k (ComplexPoint Y.over) u2].get :=
          torusGromovWitten_list_add Y (seidelFibre_isLoopTorusAction_public k Y action) 0
            [seidelFibrePullback k (ComplexPoint Y.over) bp, 1] []
            (seidelFibrePullback k (ComplexPoint Y.over) u1)
            (seidelFibrePullback k (ComplexPoint Y.over) u2)
        have haddR : torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
              (seidelFibrePullback k (ComplexPoint Y.over) b ::
                (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++
                [seidelFibrePullback k (ComplexPoint Y.over) u1 +
                  seidelFibrePullback k (ComplexPoint Y.over) u2]).length d
              (seidelFibrePullback k (ComplexPoint Y.over) b ::
                (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++
                [seidelFibrePullback k (ComplexPoint Y.over) u1 +
                  seidelFibrePullback k (ComplexPoint Y.over) u2]).get =
            torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
              (seidelFibrePullback k (ComplexPoint Y.over) b ::
                (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++
                [seidelFibrePullback k (ComplexPoint Y.over) u1]).length d
              (seidelFibrePullback k (ComplexPoint Y.over) b ::
                (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++
                [seidelFibrePullback k (ComplexPoint Y.over) u1]).get +
            torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
              (seidelFibrePullback k (ComplexPoint Y.over) b ::
                (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++
                [seidelFibrePullback k (ComplexPoint Y.over) u2]).length d
              (seidelFibrePullback k (ComplexPoint Y.over) b ::
                (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++
                [seidelFibrePullback k (ComplexPoint Y.over) u2]).get :=
          torusGromovWitten_list_add Y (seidelFibre_isLoopTorusAction_public k Y action) d
            (seidelFibrePullback k (ComplexPoint Y.over) b ::
              (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i)))) []
            (seidelFibrePullback k (ComplexPoint Y.over) u1)
            (seidelFibrePullback k (ComplexPoint Y.over) u2)
        rw [haddL, haddR, ih1, ih2]
    have hlam : ∀ i : ℕ,
        ((torusBorelParameterHom Bool (ComplexPoint Y.over) ((MvPolynomial.X false) ^ i)).val) =
          (seidelFibreLoopParameter k (ComplexPoint Y.over)) ^ i := by
      intro i
      induction i with
      | zero =>
        simp only [pow_zero, map_one]
        rfl
      | succ i ih =>
        have hX : ((torusBorelParameterHom Bool (ComplexPoint Y.over)
            (MvPolynomial.X false)).val) =
            seidelFibreLoopParameter k (ComplexPoint Y.over) := by
          rw [seidelFibreLoopParameter_def]
          exact congrArg Subtype.val
            (@torusBorelParameterHom_X Bool (ComplexPoint Y.over) _ _
              (seidelFibreAction k (ComplexPoint Y.over))
              (seidelFibreAction_continuousSMul k (ComplexPoint Y.over)) false)
        rw [pow_succ (MvPolynomial.X false) i, map_mul,
          pow_succ (seidelFibreLoopParameter k (ComplexPoint Y.over)) i, ← ih, ← hX]
        rfl
    obtain ⟨sfin, bf, hz⟩ := seidelFibre_decomp (ComplexPoint Y.over) k z
    show torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
          ([seidelFibrePullback k (ComplexPoint Y.over) bp, 1] ++ z :: []).length 0
          ([seidelFibrePullback k (ComplexPoint Y.over) bp, 1] ++ z :: []).get =
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
          ((seidelFibrePullback k (ComplexPoint Y.over) b ::
            (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i)))) ++ z :: []).length d
          ((seidelFibrePullback k (ComplexPoint Y.over) b ::
            (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i)))) ++ z :: []).get
    rw [hz, hsumY sfin (fun i => (seidelFibreLoopParameter k (ComplexPoint Y.over)) ^ i *
        seidelFibrePullback k (ComplexPoint Y.over) (bf i))
      [seidelFibrePullback k (ComplexPoint Y.over) bp, 1] [] 0,
      hsumY sfin (fun i => (seidelFibreLoopParameter k (ComplexPoint Y.over)) ^ i *
        seidelFibrePullback k (ComplexPoint Y.over) (bf i))
      (seidelFibrePullback k (ComplexPoint Y.over) b ::
        (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i)))) [] d]
    apply Finset.sum_congr rfl
    intro i _
    have eL : torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
          ([seidelFibrePullback k (ComplexPoint Y.over) bp, 1] ++
            ((seidelFibreLoopParameter k (ComplexPoint Y.over)) ^ i *
              seidelFibrePullback k (ComplexPoint Y.over) (bf i)) :: []).length 0
          ([seidelFibrePullback k (ComplexPoint Y.over) bp, 1] ++
            ((seidelFibreLoopParameter k (ComplexPoint Y.over)) ^ i *
              seidelFibrePullback k (ComplexPoint Y.over) (bf i)) :: []).get =
        (MvPolynomial.X false) ^ i *
          torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
            ([seidelFibrePullback k (ComplexPoint Y.over) bp, 1] ++
              seidelFibrePullback k (ComplexPoint Y.over) (bf i) :: []).length 0
            ([seidelFibrePullback k (ComplexPoint Y.over) bp, 1] ++
              seidelFibrePullback k (ComplexPoint Y.over) (bf i) :: []).get := by
      have h := torusGromovWitten_list_smul Y (seidelFibre_isLoopTorusAction_public k Y action) 0
        [seidelFibrePullback k (ComplexPoint Y.over) bp, 1] []
        (seidelFibrePullback k (ComplexPoint Y.over) (bf i)) ((MvPolynomial.X false) ^ i)
      rw [hlam i] at h
      exact h
    have eR : torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
          ((seidelFibrePullback k (ComplexPoint Y.over) b ::
            (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i)))) ++
            ((seidelFibreLoopParameter k (ComplexPoint Y.over)) ^ i *
              seidelFibrePullback k (ComplexPoint Y.over) (bf i)) :: []).length d
          ((seidelFibrePullback k (ComplexPoint Y.over) b ::
            (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i)))) ++
            ((seidelFibreLoopParameter k (ComplexPoint Y.over)) ^ i *
              seidelFibrePullback k (ComplexPoint Y.over) (bf i)) :: []).get =
        (MvPolynomial.X false) ^ i *
          torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
            ((seidelFibrePullback k (ComplexPoint Y.over) b ::
              (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i)))) ++
              seidelFibrePullback k (ComplexPoint Y.over) (bf i) :: []).length d
            ((seidelFibrePullback k (ComplexPoint Y.over) b ::
              (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i)))) ++
              seidelFibrePullback k (ComplexPoint Y.over) (bf i) :: []).get := by
      have h := torusGromovWitten_list_smul Y (seidelFibre_isLoopTorusAction_public k Y action) d
        (seidelFibrePullback k (ComplexPoint Y.over) b ::
          (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i)))) []
        (seidelFibrePullback k (ComplexPoint Y.over) (bf i)) ((MvPolynomial.X false) ^ i)
      rw [hlam i] at h
      exact h
    calc torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
          ([seidelFibrePullback k (ComplexPoint Y.over) bp, 1] ++
            ((seidelFibreLoopParameter k (ComplexPoint Y.over)) ^ i *
              seidelFibrePullback k (ComplexPoint Y.over) (bf i)) :: []).length 0
          ([seidelFibrePullback k (ComplexPoint Y.over) bp, 1] ++
            ((seidelFibreLoopParameter k (ComplexPoint Y.over)) ^ i *
              seidelFibrePullback k (ComplexPoint Y.over) (bf i)) :: []).get =
        (MvPolynomial.X false) ^ i *
          torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
            ([seidelFibrePullback k (ComplexPoint Y.over) bp, 1] ++
              seidelFibrePullback k (ComplexPoint Y.over) (bf i) :: []).length 0
            ([seidelFibrePullback k (ComplexPoint Y.over) bp, 1] ++
              seidelFibrePullback k (ComplexPoint Y.over) (bf i) :: []).get := eL
      _ = (MvPolynomial.X false) ^ i *
          torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
            ((seidelFibrePullback k (ComplexPoint Y.over) b ::
              (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i)))) ++
              seidelFibrePullback k (ComplexPoint Y.over) (bf i) :: []).length d
            ((seidelFibrePullback k (ComplexPoint Y.over) b ::
              (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i)))) ++
              seidelFibrePullback k (ComplexPoint Y.over) (bf i) :: []).get :=
        congrArg (fun t => (MvPolynomial.X false) ^ i * t) (hper (bf i))
      _ = torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
          ((seidelFibrePullback k (ComplexPoint Y.over) b ::
            (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i)))) ++
            ((seidelFibreLoopParameter k (ComplexPoint Y.over)) ^ i *
              seidelFibrePullback k (ComplexPoint Y.over) (bf i)) :: []).length d
          ((seidelFibrePullback k (ComplexPoint Y.over) b ::
            (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i)))) ++
            ((seidelFibreLoopParameter k (ComplexPoint Y.over)) ^ i *
              seidelFibrePullback k (ComplexPoint Y.over) (bf i)) :: []).get := eR.symm
  have hfibre : ∀ (a : SeidelFibreCohomology k (ComplexPoint Y.over))
      (l : List (torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))))
      (δY : effectiveNumericalCurveClasses Y.structureMap),
      torusGromovWitten E.variety E.isLoopTorusAction
          ((E.classes (seidelGysinInfinity k (ComplexPoint Y.over) a)) :: l.map E.classes).length
          (numericalInclusionPushforward j.left (Over.w j) δY)
          ((E.classes (seidelGysinInfinity k (ComplexPoint Y.over) a)) :: l.map E.classes).get =
        (letI := seidelFibreModObj k Y
         letI := seidelFibreAction k (ComplexPoint Y.over)
         letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
         torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
           (a :: l.map (seidelRestrictInfinity k (ComplexPoint Y.over))).length δY
           (a :: l.map (seidelRestrictInfinity k (ComplexPoint Y.over))).get) := by
    intro a l δY
    letI := seidelFibreModObj k Y
    letI := seidelFibreAction k (ComplexPoint Y.over)
    letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
    have h := seidel_fibre_class_infinity Y k action E j hj l.length δY a l.get
    show torusGromovWitten E.variety E.isLoopTorusAction
          ((E.classes (seidelGysinInfinity k (ComplexPoint Y.over) a)) :: l.map E.classes).length
          (numericalInclusionPushforward j.left (Over.w j) δY)
          ((E.classes (seidelGysinInfinity k (ComplexPoint Y.over) a)) :: l.map E.classes).get =
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
          (a :: l.map (seidelRestrictInfinity k (ComplexPoint Y.over))).length δY
          (a :: l.map (seidelRestrictInfinity k (ComplexPoint Y.over))).get
    have hnormE : torusGromovWitten E.variety E.isLoopTorusAction
          ((E.classes (seidelGysinInfinity k (ComplexPoint Y.over) a)) :: l.map E.classes).length
          (numericalInclusionPushforward j.left (Over.w j) δY)
          ((E.classes (seidelGysinInfinity k (ComplexPoint Y.over) a)) :: l.map E.classes).get =
        torusGromovWitten E.variety E.isLoopTorusAction (l.length + 1)
          (numericalInclusionPushforward j.left (Over.w j) δY)
          (fun i => ((E.classes (seidelGysinInfinity k (ComplexPoint Y.over) a)) ::
            l.map E.classes)[i.val]'(by
            simp only [List.length_cons, List.length_map]
            exact i.isLt)) :=
      gwWord_normalize E.variety E.isLoopTorusAction _ _ _ (by simp)
    have hnormY : torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
          (a :: l.map (seidelRestrictInfinity k (ComplexPoint Y.over))).length δY
          (a :: l.map (seidelRestrictInfinity k (ComplexPoint Y.over))).get =
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) (l.length + 1) δY
          (fun i => (a :: l.map (seidelRestrictInfinity k (ComplexPoint Y.over)))[i.val]'(by
            simp only [List.length_cons, List.length_map]
            exact i.isLt)) :=
      gwWord_normalize Y (seidelFibre_isLoopTorusAction_public k Y action) δY _ _ (by simp)
    rw [hnormE, hnormY]
    convert h using 2
    · funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro i
        simp
    · funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro i
        simp
  have hhom : ∀ (s : ℤ) (yy : torusBorelCohomology Bool (ComplexPoint E.variety.over)),
      yy ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) s →
      (-1 : P) ^ (nb * (w.map deg).sum) *
        torusGromovWitten E.variety E.isLoopTorusAction 3 0 [yy, Gbp, 1].get =
      torusGromovWitten E.variety E.isLoopTorusAction (yy :: lifts ++ [Gb]).length
        (numericalInclusionPushforward j.left (Over.w j) d) (yy :: lifts ++ [Gb]).get := by
    intro s yy hyy
    letI := seidelFibreModObj k Y
    letI := seidelFibreAction k (ComplexPoint Y.over)
    letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
    have hswap' : ∀ (pre post : List (torusBorelCohomology Bool (ComplexPoint E.variety.over)))
        (x yv : torusBorelCohomology Bool (ComplexPoint E.variety.over)) (a b : ℤ)
        (δ : effectiveNumericalCurveClasses E.variety.structureMap),
        x ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) a →
        yv ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) b →
        (∀ z ∈ pre, ∃ n : ℕ, z ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) ((n : ℕ) : ℤ)) →
        (∀ z ∈ post, ∃ n : ℕ, z ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) ((n : ℕ) : ℤ)) →
        torusGromovWitten E.variety E.isLoopTorusAction (pre ++ x :: yv :: post).length δ
            (pre ++ x :: yv :: post).get =
          (-1 : P) ^ (a.natAbs * b.natAbs) *
            torusGromovWitten E.variety E.isLoopTorusAction (pre ++ yv :: x :: post).length δ
              (pre ++ yv :: x :: post).get := by
      intro pre post x yv a b δ hx hyv hpre hpost
      have h := torusGromovWitten_list_adjacent_swap_int E.variety E.isLoopTorusAction δ pre post
        x yv a b hx hyv hpre hpost
      have h2 := congrArg (fun t => (-1 : P) ^ (a.natAbs * b.natAbs) * t) h
      rw [← mul_assoc, ← pow_two, ← pow_mul,
        Even.neg_one_pow (show Even (a.natAbs * b.natAbs * 2) from
          ⟨a.natAbs * b.natAbs, by ring⟩), one_mul] at h2
      exact h2.symm
    let wordGW (δ : effectiveNumericalCurveClasses E.variety.structureMap)
        (v : List (torusBorelCohomology Bool (ComplexPoint E.variety.over))) :=
      torusGromovWitten E.variety E.isLoopTorusAction v.length δ v.get
    have hmove : ∀ (pre : List (torusBorelCohomology Bool (ComplexPoint E.variety.over)))
        (l : List J) (δ : effectiveNumericalCurveClasses E.variety.structureMap),
        (∀ z ∈ pre, ∃ n : ℕ, z ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) ((n : ℕ) : ℤ)) →
        wordGW δ (pre ++ (yy :: ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [Gb]))) =
          (-1 : P) ^ (s.natAbs * ((l.map deg).sum + (((nb : ℕ) : ℤ) + 2).natAbs) +
            (((nb : ℕ) : ℤ) + 2).natAbs * (l.map deg).sum) *
            wordGW δ (pre ++ (Gb :: ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [yy]))) := by
      intro pre l δ
      induction l generalizing pre with
      | nil =>
        intro hpre
        have h := hswap' pre [] yy Gb s (((nb : ℕ) : ℤ) + 2) δ hyy hGb_deg hpre
          (fun z hz => by simp at hz)
        simp only [List.map_nil, List.sum_nil, Nat.zero_add, Nat.mul_zero, Nat.add_zero,
          List.nil_append]
        exact h
      | cons j l ih =>
        intro hpre
        have hpre' : ∀ z ∈ pre ++ [E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))],
            ∃ n : ℕ, z ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) ((n : ℕ) : ℤ) := by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hpre z hz
          · rw [List.mem_singleton] at hz
            subst hz
            exact ⟨deg j, hlift_deg j⟩
        have hpost1 : ∀ z ∈ (l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [Gb],
            ∃ n : ℕ, z ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) ((n : ℕ) : ℤ) := by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · obtain ⟨j', _, rfl⟩ := List.mem_map.mp hz
            exact ⟨deg j', hlift_deg j'⟩
          · rw [List.mem_singleton] at hz
            subst hz
            exact hnatdeg _ _ hGb_deg
        have hpost3 : ∀ z ∈ (l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [yy],
            ∃ n : ℕ, z ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) ((n : ℕ) : ℤ) := by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · obtain ⟨j', _, rfl⟩ := List.mem_map.mp hz
            exact ⟨deg j', hlift_deg j'⟩
          · rw [List.mem_singleton] at hz
            subst hz
            exact hnatdeg _ _ hyy
        have step1 := hswap' pre ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [Gb])
          yy (E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) s (((deg j : ℕ)) : ℤ) δ
          hyy (hlift_deg j) hpre hpost1
        have step3 := hswap' pre ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [yy])
          (E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) Gb (((deg j : ℕ)) : ℤ)
          (((nb : ℕ) : ℤ) + 2) δ (hlift_deg j) hGb_deg hpre hpost3
        have step2 := ih (pre ++ [E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))]) hpre'
        have step2' : torusGromovWitten E.variety E.isLoopTorusAction
              (pre ++ ((E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) :: yy ::
                ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [Gb]))).length δ
              (pre ++ ((E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) :: yy ::
                ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [Gb]))).get =
            (-1 : P) ^ (s.natAbs * ((l.map deg).sum + (((nb : ℕ) : ℤ) + 2).natAbs) +
              (((nb : ℕ) : ℤ) + 2).natAbs * (l.map deg).sum) *
              torusGromovWitten E.variety E.isLoopTorusAction
                (pre ++ ((E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) :: Gb ::
                  ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [yy]))).length δ
                (pre ++ ((E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) :: Gb ::
                  ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [yy]))).get := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using step2
        simp only [List.map_cons, List.sum_cons, List.cons_append]
        show torusGromovWitten E.variety E.isLoopTorusAction
              (pre ++ (yy :: (E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) ::
                ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [Gb]))).length δ
              (pre ++ (yy :: (E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) ::
                ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [Gb]))).get =
            (-1 : P) ^ (s.natAbs * ((deg j + (l.map deg).sum) + (((nb : ℕ) : ℤ) + 2).natAbs) +
              (((nb : ℕ) : ℤ) + 2).natAbs * (deg j + (l.map deg).sum)) *
              torusGromovWitten E.variety E.isLoopTorusAction
                (pre ++ (Gb :: (E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) ::
                  ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [yy]))).length δ
                (pre ++ (Gb :: (E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) ::
                  ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [yy]))).get
        calc torusGromovWitten E.variety E.isLoopTorusAction
              (pre ++ (yy :: (E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) ::
                ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [Gb]))).length δ
              (pre ++ (yy :: (E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) ::
                ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [Gb]))).get =
            (-1 : P) ^ (s.natAbs * (((deg j : ℕ)) : ℤ).natAbs) *
              torusGromovWitten E.variety E.isLoopTorusAction
                (pre ++ ((E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) :: yy ::
                  ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [Gb]))).length δ
                (pre ++ ((E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) :: yy ::
                  ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [Gb]))).get := step1
          _ = (-1 : P) ^ (s.natAbs * (((deg j : ℕ)) : ℤ).natAbs) *
              ((-1 : P) ^ (s.natAbs * ((l.map deg).sum + (((nb : ℕ) : ℤ) + 2).natAbs) +
                (((nb : ℕ) : ℤ) + 2).natAbs * (l.map deg).sum) *
                torusGromovWitten E.variety E.isLoopTorusAction
                  (pre ++ ((E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) :: Gb ::
                    ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [yy]))).length δ
                  (pre ++ ((E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) :: Gb ::
                    ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [yy]))).get) :=
            congrArg (fun t => (-1 : P) ^ (s.natAbs * (((deg j : ℕ)) : ℤ).natAbs) * t) step2'
          _ = (-1 : P) ^ (s.natAbs * (((deg j : ℕ)) : ℤ).natAbs +
              (s.natAbs * ((l.map deg).sum + (((nb : ℕ) : ℤ) + 2).natAbs) +
                (((nb : ℕ) : ℤ) + 2).natAbs * (l.map deg).sum) +
              (((deg j : ℕ)) : ℤ).natAbs * (((nb : ℕ) : ℤ) + 2).natAbs) *
              torusGromovWitten E.variety E.isLoopTorusAction
                (pre ++ (Gb :: (E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) ::
                  ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [yy]))).length δ
                (pre ++ (Gb :: (E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) ::
                  ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [yy]))).get := by
            rw [step3, ← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
          _ = (-1 : P) ^ (s.natAbs * ((deg j + (l.map deg).sum) + (((nb : ℕ) : ℤ) + 2).natAbs) +
              (((nb : ℕ) : ℤ) + 2).natAbs * (deg j + (l.map deg).sum)) *
              torusGromovWitten E.variety E.isLoopTorusAction
                (pre ++ (Gb :: (E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) ::
                  ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [yy]))).length δ
                (pre ++ (Gb :: (E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls j))) ::
                  ((l.map (fun i => E.classes (seidelBulkLift k (ComplexPoint Y.over) (cls i)))) ++ [yy]))).get := by
            congr 2
            simp only [Int.natAbs_natCast]
            ring
    obtain ⟨yt, hyt⟩ := (show Function.Surjective E.classes from seidelClasses_surjective Y E) yy
    set z := seidelRestrictInfinity k (ComplexPoint Y.over) yt with hzdef
    have hGbp_eq : Gbp = E.classes (seidelGysinInfinity k (ComplexPoint Y.over)
        (seidelFibrePullback k (ComplexPoint Y.over) bp)) := by
      rw [hGbpdef, seidelTransport_pullback]
    have hGb_eq : Gb = E.classes (seidelGysinInfinity k (ComplexPoint Y.over)
        (seidelFibrePullback k (ComplexPoint Y.over) b)) := by
      rw [hGbdef, seidelTransport_pullback]
    have hLmove : torusGromovWitten E.variety E.isLoopTorusAction 3 0 [yy, Gbp, 1].get =
        (-1 : P) ^ (s.natAbs * (D' + 2).natAbs) *
          torusGromovWitten E.variety E.isLoopTorusAction 3 0 [Gbp, 1, yy].get := by
      have h1 := hswap' [] [1] yy Gbp s (D' + 2) 0 hyy hGbp_deg
        (fun z hz => by simp at hz)
        (fun z hz => by
          rw [List.mem_singleton] at hz
          subst hz
          exact ⟨0, h1E_deg⟩)
      have h2 := hswap' [Gbp] [] yy 1 s 0 0 hyy h1E_deg
        (fun z hz => by
          rw [List.mem_singleton] at hz
          subst hz
          exact hnatdeg (D' + 2) _ hGbp_deg)
        (fun z hz => by simp at hz)
      simp only [Int.natAbs_zero, mul_zero, pow_zero, one_mul] at h2
      calc torusGromovWitten E.variety E.isLoopTorusAction 3 0 [yy, Gbp, 1].get =
            (-1 : P) ^ (s.natAbs * (D' + 2).natAbs) *
              torusGromovWitten E.variety E.isLoopTorusAction 3 0 [Gbp, yy, 1].get := h1
        _ = (-1 : P) ^ (s.natAbs * (D' + 2).natAbs) *
              torusGromovWitten E.variety E.isLoopTorusAction 3 0 [Gbp, 1, yy].get :=
          congrArg (fun t => (-1 : P) ^ (s.natAbs * (D' + 2).natAbs) * t) h2
    have hRmove : torusGromovWitten E.variety E.isLoopTorusAction (yy :: lifts ++ [Gb]).length
          (numericalInclusionPushforward j.left (Over.w j) d) (yy :: lifts ++ [Gb]).get =
        (-1 : P) ^ (s.natAbs * ((w.map deg).sum + (((nb : ℕ) : ℤ) + 2).natAbs) +
          (((nb : ℕ) : ℤ) + 2).natAbs * (w.map deg).sum) *
          torusGromovWitten E.variety E.isLoopTorusAction (Gb :: lifts ++ [yy]).length
            (numericalInclusionPushforward j.left (Over.w j) d) (Gb :: lifts ++ [yy]).get :=
      hmove [] w _ (fun z hz => by simp at hz)
    have hLfib : torusGromovWitten E.variety E.isLoopTorusAction 3 0 [Gbp, 1, yy].get =
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) 3 0
          [seidelFibrePullback k (ComplexPoint Y.over) bp, 1, z].get := by
      have h : torusGromovWitten E.variety E.isLoopTorusAction
            ((E.classes (seidelGysinInfinity k (ComplexPoint Y.over)
              (seidelFibrePullback k (ComplexPoint Y.over) bp))) :: [1, yt].map E.classes).length
            (numericalInclusionPushforward j.left (Over.w j) 0)
            ((E.classes (seidelGysinInfinity k (ComplexPoint Y.over)
              (seidelFibrePullback k (ComplexPoint Y.over) bp))) :: [1, yt].map E.classes).get =
          torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
            (seidelFibrePullback k (ComplexPoint Y.over) bp ::
              [1, yt].map (seidelRestrictInfinity k (ComplexPoint Y.over))).length 0
            (seidelFibrePullback k (ComplexPoint Y.over) bp ::
              [1, yt].map (seidelRestrictInfinity k (ComplexPoint Y.over))).get :=
        hfibre (seidelFibrePullback k (ComplexPoint Y.over) bp) [1, yt] 0
      have he : [1, yt].map E.classes = [1, yy] := by simp only [List.map_cons, List.map_nil, map_one, hyt]
      have hr : [1, yt].map (seidelRestrictInfinity k (ComplexPoint Y.over)) = [1, z] := by
        simp only [List.map_cons, List.map_nil, map_one, hzdef]
      rw [map_zero, he, hr] at h
      rw [hGbp_eq]
      exact h
    have hRfib : torusGromovWitten E.variety E.isLoopTorusAction (Gb :: lifts ++ [yy]).length
          (numericalInclusionPushforward j.left (Over.w j) d) (Gb :: lifts ++ [yy]).get =
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
          (seidelFibrePullback k (ComplexPoint Y.over) b ::
            (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++ [z]).length d
          (seidelFibrePullback k (ComplexPoint Y.over) b ::
            (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++ [z]).get := by
      have h : torusGromovWitten E.variety E.isLoopTorusAction
            ((E.classes (seidelGysinInfinity k (ComplexPoint Y.over)
              (seidelFibrePullback k (ComplexPoint Y.over) b))) ::
              (((w.map (fun i => seidelBulkLift k (ComplexPoint Y.over) (cls i))) ++ [yt]).map
                E.classes)).length
            (numericalInclusionPushforward j.left (Over.w j) d)
            ((E.classes (seidelGysinInfinity k (ComplexPoint Y.over)
              (seidelFibrePullback k (ComplexPoint Y.over) b))) ::
              (((w.map (fun i => seidelBulkLift k (ComplexPoint Y.over) (cls i))) ++ [yt]).map
                E.classes)).get =
          torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
            (seidelFibrePullback k (ComplexPoint Y.over) b ::
              (((w.map (fun i => seidelBulkLift k (ComplexPoint Y.over) (cls i))) ++ [yt]).map
                (seidelRestrictInfinity k (ComplexPoint Y.over)))).length d
            (seidelFibrePullback k (ComplexPoint Y.over) b ::
              (((w.map (fun i => seidelBulkLift k (ComplexPoint Y.over) (cls i))) ++ [yt]).map
                (seidelRestrictInfinity k (ComplexPoint Y.over)))).get :=
        hfibre (seidelFibrePullback k (ComplexPoint Y.over) b)
          ((w.map (fun i => seidelBulkLift k (ComplexPoint Y.over) (cls i))) ++ [yt]) d
      have hrest : ∀ τ : BorelCohomologyRing (ComplexPoint Y.over) ℂ,
          seidelRestrictInfinity k (ComplexPoint Y.over)
              (seidelBulkLift k (ComplexPoint Y.over) τ) =
            seidelFibrePullback k (ComplexPoint Y.over) τ := by
        intro τ
        rw [seidelBulkLift_restrictInfinity, seidelTransport_pullback]
      have he : ((w.map (fun i => seidelBulkLift k (ComplexPoint Y.over) (cls i))) ++ [yt]).map
          E.classes = lifts ++ [yy] := by
        simp only [hliftsdef, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil, hyt]
      have hr : ((w.map (fun i => seidelBulkLift k (ComplexPoint Y.over) (cls i))) ++ [yt]).map
          (seidelRestrictInfinity k (ComplexPoint Y.over)) =
          (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++ [z] := by
        simp only [List.map_append, List.map_map, Function.comp_def, hrest, List.map_cons, List.map_nil, hzdef]
      rw [he, hr] at h
      rw [hGb_eq]
      exact h
    have hsign : (-1 : P) ^ (nb * (w.map deg).sum + s.natAbs * (D' + 2).natAbs) =
        (-1 : P) ^ (s.natAbs * ((w.map deg).sum + (((nb : ℕ) : ℤ) + 2).natAbs) +
          (((nb : ℕ) : ℤ) + 2).natAbs * (w.map deg).sum) := by
      obtain ⟨m, hm⟩ := hnov_even
      have hD2 : D' + 2 = ((nb : ℤ) + ((w.map deg).sum : ℤ)) +
          2 * (-m - ((w.length + 2 : ℕ) : ℤ) + 4) := by
        rw [hD'def, hm]
        ring
      have hp1 : (D' + 2).natAbs % 2 = (nb + (w.map deg).sum) % 2 := by omega
      have hp2 : (((nb : ℕ) : ℤ) + 2).natAbs % 2 = nb % 2 := by omega
      have hpar : (nb * (w.map deg).sum + s.natAbs * (D' + 2).natAbs) % 2 =
          (s.natAbs * ((w.map deg).sum + (((nb : ℕ) : ℤ) + 2).natAbs) +
            (((nb : ℕ) : ℤ) + 2).natAbs * (w.map deg).sum) % 2 := by
        have h1 := Nat.mul_mod nb (w.map deg).sum 2
        have h2 := Nat.mul_mod s.natAbs (D' + 2).natAbs 2
        have h3 := Nat.mul_mod s.natAbs ((w.map deg).sum + (((nb : ℕ) : ℤ) + 2).natAbs) 2
        have h4 := Nat.mul_mod (((nb : ℕ) : ℤ) + 2).natAbs (w.map deg).sum 2
        rw [hp1] at h2
        rw [hp2] at h4
        have h5 : ((w.map deg).sum + (((nb : ℕ) : ℤ) + 2).natAbs) % 2 =
            (nb + (w.map deg).sum) % 2 := by omega
        rw [h5] at h3
        omega
      rcases Nat.even_or_odd (nb * (w.map deg).sum + s.natAbs * (D' + 2).natAbs) with he | ho
      · have he2 : Even (s.natAbs * ((w.map deg).sum + (((nb : ℕ) : ℤ) + 2).natAbs) +
            (((nb : ℕ) : ℤ) + 2).natAbs * (w.map deg).sum) :=
          Nat.even_iff.mpr (hpar.symm.trans (Nat.even_iff.mp he))
        rw [he.neg_one_pow, he2.neg_one_pow]
      · have ho2 : Odd (s.natAbs * ((w.map deg).sum + (((nb : ℕ) : ℤ) + 2).natAbs) +
            (((nb : ℕ) : ℤ) + 2).natAbs * (w.map deg).sum) :=
          Nat.odd_iff.mpr (hpar.symm.trans (Nat.odd_iff.mp ho))
        rw [ho.neg_one_pow, ho2.neg_one_pow]
    calc (-1 : P) ^ (nb * (w.map deg).sum) *
          torusGromovWitten E.variety E.isLoopTorusAction 3 0 [yy, Gbp, 1].get =
        (-1 : P) ^ (nb * (w.map deg).sum) *
          ((-1 : P) ^ (s.natAbs * (D' + 2).natAbs) *
            torusGromovWitten E.variety E.isLoopTorusAction 3 0 [Gbp, 1, yy].get) := by rw [hLmove]
      _ = (-1 : P) ^ (nb * (w.map deg).sum + s.natAbs * (D' + 2).natAbs) *
          torusGromovWitten E.variety E.isLoopTorusAction 3 0 [Gbp, 1, yy].get := by rw [← mul_assoc, ← pow_add]
      _ = (-1 : P) ^ (nb * (w.map deg).sum + s.natAbs * (D' + 2).natAbs) *
          torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) 3 0
            [seidelFibrePullback k (ComplexPoint Y.over) bp, 1, z].get := by rw [hLfib]
      _ = (-1 : P) ^ (nb * (w.map deg).sum + s.natAbs * (D' + 2).natAbs) *
          torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
            (seidelFibrePullback k (ComplexPoint Y.over) b ::
              (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++ [z]).length d
            (seidelFibrePullback k (ComplexPoint Y.over) b ::
              (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++ [z]).get := by
            rw [show torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) 3 0
              [seidelFibrePullback k (ComplexPoint Y.over) bp, 1, z].get =
            torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action)
              (seidelFibrePullback k (ComplexPoint Y.over) b ::
                (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++ [z]).length d
              (seidelFibrePullback k (ComplexPoint Y.over) b ::
                (w.map (fun i => seidelFibrePullback k (ComplexPoint Y.over) (cls i))) ++ [z]).get from
              hkey z]
      _ = (-1 : P) ^ (nb * (w.map deg).sum + s.natAbs * (D' + 2).natAbs) *
          torusGromovWitten E.variety E.isLoopTorusAction (Gb :: lifts ++ [yy]).length
            (numericalInclusionPushforward j.left (Over.w j) d) (Gb :: lifts ++ [yy]).get := by rw [hRfib]
      _ = (-1 : P) ^ (s.natAbs * ((w.map deg).sum + (((nb : ℕ) : ℤ) + 2).natAbs) +
            (((nb : ℕ) : ℤ) + 2).natAbs * (w.map deg).sum) *
          torusGromovWitten E.variety E.isLoopTorusAction (Gb :: lifts ++ [yy]).length
            (numericalInclusionPushforward j.left (Over.w j) d) (Gb :: lifts ++ [yy]).get := by rw [hsign]
      _ = torusGromovWitten E.variety E.isLoopTorusAction (yy :: lifts ++ [Gb]).length
            (numericalInclusionPushforward j.left (Over.w j) d) (yy :: lifts ++ [Gb]).get :=
        hRmove.symm
  have hsumE : ∀ (s : Finset ℤ)
      (f : ℤ → torusBorelCohomology Bool (ComplexPoint E.variety.over))
      (pre post : List (torusBorelCohomology Bool (ComplexPoint E.variety.over)))
      (δ : effectiveNumericalCurveClasses E.variety.structureMap),
      torusGromovWitten E.variety E.isLoopTorusAction (pre ++ (∑ i ∈ s, f i) :: post).length δ
          (pre ++ (∑ i ∈ s, f i) :: post).get =
        ∑ i ∈ s, torusGromovWitten E.variety E.isLoopTorusAction (pre ++ f i :: post).length δ
          (pre ++ f i :: post).get := by
    intro s f pre post δ
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact torusGromovWitten_list_zero E.variety E.isLoopTorusAction δ pre post
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd : torusGromovWitten E.variety E.isLoopTorusAction
            (pre ++ (f a + ∑ i ∈ s, f i) :: post).length δ (pre ++ (f a + ∑ i ∈ s, f i) :: post).get =
          torusGromovWitten E.variety E.isLoopTorusAction (pre ++ f a :: post).length δ
            (pre ++ f a :: post).get +
          torusGromovWitten E.variety E.isLoopTorusAction
            (pre ++ (∑ i ∈ s, f i) :: post).length δ (pre ++ (∑ i ∈ s, f i) :: post).get :=
        torusGromovWitten_list_add E.variety E.isLoopTorusAction δ pre post (f a)
          (∑ i ∈ s, f i)
      rw [hadd, ih]
  obtain ⟨f, hf⟩ := torusBorelDegree_coe_surjective Bool (ComplexPoint E.variety.over)
    (torusBorelDegree Bool (ComplexPoint E.variety.over))
    (fun w x => torusBorelDegree_mem_iff Bool (ComplexPoint E.variety.over)) y
  have hy : y = ∑ w ∈ f.support,
      ((f w : torusBorelCohomology Bool (ComplexPoint E.variety.over))) := by
    rw [← hf, DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
    rfl
  show (-1 : P) ^ (nb * (w.map deg).sum) *
      torusGromovWitten E.variety E.isLoopTorusAction ([] ++ [y, Gbp, 1]).length 0
        ([] ++ [y, Gbp, 1]).get =
    torusGromovWitten E.variety E.isLoopTorusAction ([] ++ (y :: (lifts ++ [Gb]))).length
      (numericalInclusionPushforward j.left (Over.w j) d) ([] ++ (y :: (lifts ++ [Gb]))).get
  rw [hy, hsumE f.support
      (fun w => ((f w : torusBorelCohomology Bool (ComplexPoint E.variety.over))))
      [] [Gbp, 1] 0,
    hsumE f.support
      (fun w => ((f w : torusBorelCohomology Bool (ComplexPoint E.variety.over))))
      [] (lifts ++ [Gb]) (numericalInclusionPushforward j.left (Over.w j) d), Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ =>
    hhom w ((f w : torusBorelCohomology Bool (ComplexPoint E.variety.over))) (f w).2

end HodgeAtoms
