module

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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_class_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_word
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.insertion_symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_string_models
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.degree_zero_unit
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.correlator_slot
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.congr_insertions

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

/-- An invariant of the Seidel bundle in a class of the fibre over zero with two insertions pushed
forward from that fibre, one of them the class of the fibre, is zero except in class zero without
further letters, where it is the parameter times the pairing. -/
@[blueprint "HodgeAtoms.seidelSplit_fibre_unit"]
theorem seidelSplit_fibre_unit (k : ℤ) (action : IsRankOneTorusAction Y)
    (E : SeidelVariety k Y) (j : Y.over ⟶ E.variety.over)
    (hj : ∀ y, Point.map j y = E.points (seidelFibreZero k (ComplexPoint Y.over) y))
    [IsClosedImmersion j.left] :
    letI := E.action
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    let GW (ε : effectiveNumericalCurveClasses E.variety.structureMap)
        (v : List (torusBorelCohomology Bool (ComplexPoint E.variety.over))) : P :=
      torusGromovWitten E.variety E.isLoopTorusAction v.length ε v.get
    ∀ (d : effectiveNumericalCurveClasses Y.structureMap)
      (a : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (w : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
      (y : torusBorelCohomology Bool (ComplexPoint E.variety.over)),
      GW (numericalInclusionPushforward j.left (Over.w j) d)
          (E.classes (seidelGysinZero k (ComplexPoint Y.over) (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
            E.classes (seidelGysinZero k (ComplexPoint Y.over) 1) ::
            w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x)) ++ [y]) =
        if d = 0 ∧ w = [] then
          MvPolynomial.X false * GW 0 [E.classes (seidelGysinZero k (ComplexPoint Y.over) (seidelFibrePullback 0 (ComplexPoint Y.over) a)), y, 1]
        else 0 := by
  intro _ d a w y
  letI := E.action
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  -- The last insertion is the class map of a Seidel-space class.
  obtain ⟨y', hy'⟩ : ∃ y' : torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over)),
      E.classes y' = y := by
    have hpoints : ∀ (t : Bool → ℂˣ) (x : SeidelSpace k (ComplexPoint Y.over)),
        E.points (t • x) = t • E.points x := by
      intro t x
      show E.points (t • x) = E.points (t • E.points.symm (E.points x))
      rw [E.points.symm_apply_apply]
    have hsymm : ∀ (t : Bool → ℂˣ) (z : ComplexPoint E.variety.over),
        E.points.symm (t • z) = t • E.points.symm z := by
      intro t z
      show E.points.symm (E.points (t • E.points.symm z)) = t • E.points.symm z
      rw [E.points.symm_apply_apply]
    letI := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
    refine ⟨torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id
      ⟨E.points, E.points.continuous⟩ hpoints y, ?_⟩
    rw [SeidelVariety.classes_apply]
    have hcomp := torusBorelPullback_comp (MonoidHom.id (Bool → ℂˣ)) continuous_id
      (MonoidHom.id (Bool → ℂˣ)) continuous_id
      ⟨E.points.symm, E.points.symm.continuous⟩ hsymm ⟨E.points, E.points.continuous⟩ hpoints
      (fun t z => by simp [hsymm, hpoints])
    have hmaps : (⟨E.points, E.points.continuous⟩ :
          C(SeidelSpace k (ComplexPoint Y.over), ComplexPoint E.variety.over)).comp
          ⟨E.points.symm, E.points.symm.continuous⟩ =
        ContinuousMap.id (ComplexPoint E.variety.over) :=
      ContinuousMap.ext fun z => E.points.apply_symm_apply z
    simp only [hmaps, MonoidHom.comp_id, MonoidHom.id_comp] at hcomp
    rw [torusBorelPullback_id] at hcomp
    exact (congrFun (congrArg DFunLike.coe hcomp) y).symm
  letI := seidelFibreModObj 0 Y
  letI := seidelFibreAction 0 (ComplexPoint Y.over)
  letI := seidelFibreAction_continuousSMul 0 (ComplexPoint Y.over)
  have hlast : ∀ {α : Type} (l : List α) (z : α) (i : ℕ) (h : i = l.length)
      (hi : i < (l ++ [z]).length), (l ++ [z])[i]'hi = z := by
    intro α l z i h hi
    subst h
    simpa using (List.getElem_append_right' (l₂ := [z]) (i := 0) l (by simp)).symm
  -- The loop-restricted fibre instances satisfy the realization action hypothesis.
  have hact : ∀ (a b : ℤ),
      (letI : ModObj (T₁).X Y.over :=
          Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom Y.over
       letI := loopCocharacterAction a b (ComplexPoint Y.over)
       letI := loopCocharacterAction_continuousSMul a b (ComplexPoint Y.over)
       letI : MulAction (𝟙_ (Over S) ⟶ (T₁).X) (ComplexPoint Y.over) :=
         CategoryTheory.Hom.mulAction (𝟙_ (Over S))
       ∀ (g : 𝟙_ (Over S) ⟶ (T₁).X) (x : ComplexPoint Y.over),
         (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
           (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) := by
    have hLoop := seidelFibre_isLoopTorusAction_public 0 Y action
    intro a b
    letI : ModObj (T₁).X Y.over :=
      Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom Y.over
    letI := loopCocharacterAction a b (ComplexPoint Y.over)
    letI := loopCocharacterAction_continuousSMul a b (ComplexPoint Y.over)
    letI : MulAction (𝟙_ (Over S) ⟶ (T₁).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction (𝟙_ (Over S) ⟶ (T₂).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    intro g x
    have hscalar : g • x = (g ≫ (loopTorusCocharacter a b).hom.hom) • x := by
      change CategoryTheory.CategoryStruct.comp
          (CategoryTheory.CartesianMonoidalCategory.lift g x)
          (CategoryTheory.CategoryStruct.comp
            ((loopTorusCocharacter a b).hom.hom ▷ Y.over)
            (ModObj.smul (M := (T₂).X) (X := Y.over))) =
        CategoryTheory.CategoryStruct.comp
          (CategoryTheory.CartesianMonoidalCategory.lift
            (g ≫ (loopTorusCocharacter a b).hom.hom) x)
          (ModObj.smul (M := (T₂).X) (X := Y.over))
      rw [← Category.assoc, CategoryTheory.CartesianMonoidalCategory.lift_whiskerRight]
    have hpt : TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift Bool)
        (ClosedPointAction.baseIso.hom ≫ (g ≫ (loopTorusCocharacter a b).hom.hom)) ⟨true⟩ =
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) ^ a := by
      have hloop : (loopTorusCocharacter a b).hom.hom =
          (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
              (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))).hom.hom ≫
            (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} Bool)
              (AddMonoidHom.toMultiplicative (a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
                b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool)))).hom.hom := by
        rw [loopTorusCocharacter_eq]
        rfl
      rw [hloop]
      simp only [← Category.assoc]
      rw [TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap,
        TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap]
      simp [TauCeti.SplitTorus.cocharEquiv_apply]
    have hchar : seidelFibreCharacter 0 (fun i =>
          TauCeti.SplitTorus.schemePointsMulEquiv
            (ClosedPointAction.baseIso.hom ≫ (g ≫ (loopTorusCocharacter a b).hom.hom)) ⟨i⟩) =
        (TauCeti.SplitTorus.schemePointsMulEquiv (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) ^ a := by
      rw [seidelFibreCharacter_apply, hpt]
      simp
    simp only [loopCocharacterAction, seidelFibreAction, MulAction.compHom_smul_def]
    rw [show seidelFibreCharacter 0 (loopCocharacter a b
          (TauCeti.SplitTorus.schemePointsMulEquiv
            (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩)) =
        (TauCeti.SplitTorus.schemePointsMulEquiv
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) ^ a from
      DFunLike.congr_fun (seidelFibreCharacter_zero_comp_loopCocharacter a b) _]
    rw [← hchar, hscalar]
    change (fun i => TauCeti.SplitTorus.schemePointsMulEquiv
        (ClosedPointAction.baseIso.hom ≫ (g ≫ (loopTorusCocharacter a b).hom.hom)) ⟨i⟩) • x =
      (g ≫ (loopTorusCocharacter a b).hom.hom) • x
    exact hLoop (g ≫ (loopTorusCocharacter a b).hom.hom) x
  -- Rewriting a list invariant with a pointwise description of its insertions.
  have hnormList : ∀ {V : SmoothProjectiveComplexVariety} [ModObj (T₂).X V.over]
      [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
      [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)] (act : IsLoopTorusAction V)
      (ε : effectiveNumericalCurveClasses V.structureMap)
      (l : List (torusBorelCohomology Bool (ComplexPoint V.over))) (m : ℕ)
      (hm : l.length = m)
      (v : Fin m → torusBorelCohomology Bool (ComplexPoint V.over)),
      (∀ i, v i = l[i.val]'(by rw [hm]; exact i.isLt)) →
      torusGromovWitten V act l.length ε l.get = torusGromovWitten V act m ε v := by
    intro V _ _ _ act ε l m hm v hv
    subst hm
    exact congrArg (torusGromovWitten V act l.length ε) (funext fun i => by
      rw [List.get_eq_getElem]
      exact (hv i).symm)
  have hdeg_single : ∀ (q : ℕ) (x : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q),
      seidelFibrePullback 0 (ComplexPoint Y.over) (DFinsupp.single q x) ∈
        torusBorelDegree Bool (ComplexPoint Y.over) (q : ℤ) := by
    intro q x
    show borelToTorusPullback (seidelFibreCharacter 0) (seidelFibreCharacter_continuous 0)
      (ContinuousMap.id (ComplexPoint Y.over)) (fun _ _ => rfl) (DFinsupp.single q x) ∈ _
    refine borelToTorusPullback_mem_degree_support _ _ _ _ ?_
    intro m hm
    simp [DFinsupp.single_apply, show q ≠ m from fun h => hm h.symm]
  have hone_deg : (1 : SeidelFibreCohomology 0 (ComplexPoint Y.over)) ∈
      torusBorelDegree Bool (ComplexPoint Y.over) (0 : ℤ) := by
    rw [torusBorelDegree_mem_iff]
    intro n m hm
    change (1 : OrdinaryCohomologyRing
      (torusBorelApproximation Bool (ComplexPoint Y.over) n) ℂ) m = 0
    rw [DirectSum.one_def]
    exact DirectSum.of_eq_of_ne 0 m _ (fun h => hm (by rw [h]; simp))
  -- Vanishing with the unit first.
  have hcore : ∀ (δ : effectiveNumericalCurveClasses Y.structureMap)
      (u : SeidelFibreCohomology 0 (ComplexPoint Y.over))
      (rest : List (SeidelFibreCohomology 0 (ComplexPoint Y.over)))
      (ry : SeidelFibreCohomology 0 (ComplexPoint Y.over)),
      ¬ (δ = 0 ∧ rest = []) →
      torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
        (1 :: u :: rest ++ [ry]).length δ (1 :: u :: rest ++ [ry]).get = 0 := by
    intro δ u rest ry hne
    refine torusGromovWitten_eq_of_value Y _ _ δ _ 0 ?_
    rw [isTorusGromovWittenValue_iff]
    intro a b
    letI : ModObj (T₁).X Y.over :=
      Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom Y.over
    letI := loopCocharacterAction a b (ComplexPoint Y.over)
    letI := loopCocharacterAction_continuousSMul a b (ComplexPoint Y.over)
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    obtain ⟨⟨N, basis, degree, -, hdeg⟩, ⟨B, cor, hg⟩⟩ :=
      geometricBorelFundamentalSolutionRealization Y (hact a b)
    have hstring := (geometricBorelString_of_models Y N basis degree hdeg B cor hg).2
    have hcor : cor δ 0 (1 :: torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u ::
          rest.map (torusBorelOneParameterRestriction a b (ComplexPoint Y.over)))
        (torusBorelOneParameterRestriction a b (ComplexPoint Y.over) ry) = 0 := by
      have h := hstring δ (torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u)
        (rest.map (torusBorelOneParameterRestriction a b (ComplexPoint Y.over)))
      rw [if_neg (fun h1 => hne ⟨h1.1, List.map_eq_nil_iff.mp h1.2⟩)] at h
      exact LinearMap.congr_fun h _
    have hgeo := hg.2 δ 0 (1 :: torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u ::
        rest.map (torusBorelOneParameterRestriction a b (ComplexPoint Y.over)))
      (torusBorelOneParameterRestriction a b (ComplexPoint Y.over) ry)
    dsimp only at hgeo
    rw [hcor] at hgeo
    have hif : (fun i : Fin ((1 :: torusBorelOneParameterRestriction a b
            (ComplexPoint Y.over) u ::
            rest.map (torusBorelOneParameterRestriction a b
              (ComplexPoint Y.over))) ++
          [torusBorelOneParameterRestriction a b (ComplexPoint Y.over) ry]).length =>
        if i.val =
          (1 :: torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u ::
            rest.map (torusBorelOneParameterRestriction a b (ComplexPoint Y.over))).length
          then (0 : ℕ) else 0) = fun _ => 0 := by
      funext i
      split_ifs <;> rfl
    rw [hif] at hgeo
    have hlen : ((1 :: torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u ::
          rest.map (torusBorelOneParameterRestriction a b (ComplexPoint Y.over))) ++
        [torusBorelOneParameterRestriction a b (ComplexPoint Y.over) ry]).length =
      (1 :: u :: rest ++ [ry]).length := by simp
    have hgeo' := IsGeometricBorelDescendantValue.cast_fin Y hlen δ _ _ 0 hgeo
    rw [map_zero]
    have hgeq : (fun i => torusBorelOneParameterRestriction a b (ComplexPoint Y.over)
          ((1 :: u :: rest ++ [ry]).get i)) =
        fun i => ((1 :: torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u ::
            rest.map (torusBorelOneParameterRestriction a b (ComplexPoint Y.over))) ++
          [torusBorelOneParameterRestriction a b (ComplexPoint Y.over) ry]).get
          (Fin.cast hlen.symm i) := by
      funext i
      show torusBorelOneParameterRestriction a b (ComplexPoint Y.over)
          ((1 :: u :: rest ++ [ry]).get i) =
        ((1 :: torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u ::
            rest.map (torusBorelOneParameterRestriction a b (ComplexPoint Y.over))) ++
          [torusBorelOneParameterRestriction a b (ComplexPoint Y.over) ry])[i.val]'_
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨t, rfl⟩
        · simp
        · by_cases ht : t.val < rest.length
          · have ht' : t.val < (rest.map
                (torusBorelOneParameterRestriction a b (ComplexPoint Y.over))).length := by
              simpa using ht
            show torusBorelOneParameterRestriction a b (ComplexPoint Y.over)
                ((rest ++ [ry])[t.val]'(by
                  have hlt := t.isLt
                  simp only [List.length_append, List.length_singleton] at hlt ⊢
                  omega)) =
              ((rest.map (torusBorelOneParameterRestriction a b (ComplexPoint Y.over))) ++
                [torusBorelOneParameterRestriction a b (ComplexPoint Y.over) ry])[t.val]'(by
                  have hlt := t.isLt
                  simp only [List.length_append, List.length_map, List.length_singleton]
                    at hlt ⊢
                  omega)
            rw [List.getElem_append_left ht, List.getElem_append_left ht', List.getElem_map]
          · have hteq : t.val = rest.length := by
              have hlt : t.val < rest.length + 1 := by simpa using t.isLt
              omega
            have e1 : (rest ++ [ry])[t.val]'(by
                  have hlt := t.isLt
                  simp only [List.length_append, List.length_singleton] at hlt ⊢
                  omega) = ry :=
              hlast _ _ _ (by simp [hteq]) _
            have e2 : ((rest.map (torusBorelOneParameterRestriction a b
                    (ComplexPoint Y.over))) ++
                  [torusBorelOneParameterRestriction a b (ComplexPoint Y.over) ry])[t.val]'(by
                  have hlt := t.isLt
                  simp only [List.length_append, List.length_map, List.length_singleton]
                    at hlt ⊢
                  omega) =
                torusBorelOneParameterRestriction a b (ComplexPoint Y.over) ry :=
              hlast _ _ _ (by simp [hteq]) _
            show torusBorelOneParameterRestriction a b (ComplexPoint Y.over)
                ((rest ++ [ry])[t.val]'(by
                  have hlt := t.isLt
                  simp only [List.length_append, List.length_singleton] at hlt ⊢
                  omega)) =
              ((rest.map (torusBorelOneParameterRestriction a b (ComplexPoint Y.over))) ++
                [torusBorelOneParameterRestriction a b (ComplexPoint Y.over) ry])[t.val]'(by
                  have hlt := t.isLt
                  simp only [List.length_append, List.length_map, List.length_singleton]
                    at hlt ⊢
                  omega)
            rw [e1, e2]
    rw [hgeq]
    exact hgeo'
  -- Homogeneous pullback of a unit-degree class.
  have hsingle : ∀ (q : ℕ) (x : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q)
      (δ : effectiveNumericalCurveClasses Y.structureMap)
      (rest : List (SeidelFibreCohomology 0 (ComplexPoint Y.over)))
      (ry : SeidelFibreCohomology 0 (ComplexPoint Y.over)),
      ¬ (δ = 0 ∧ rest = []) →
      torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
        (seidelFibrePullback 0 (ComplexPoint Y.over) (DFinsupp.single q x) :: 1 ::
          rest ++ [ry]).length δ
        (seidelFibrePullback 0 (ComplexPoint Y.over) (DFinsupp.single q x) :: 1 ::
          rest ++ [ry]).get = 0 := by
    intro q x δ rest ry hne
    have hdeg := hdeg_single q x
    have h1deg := hone_deg
    refine Eq.trans (torusGromovWitten_list_swap Y _ δ [] _ _ _ q 0 hdeg h1deg) ?_
    simp only [mul_zero, pow_zero, one_mul]
    exact hcore δ _ _ _ hne
  -- Vanishing for a pullback insertion, by homogeneous decomposition.
  have hvan : ∀ (a' : BorelCohomologyRing (ComplexPoint Y.over) ℂ),
      ¬ (d = 0 ∧ w = []) →
      torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
        (seidelFibrePullback 0 (ComplexPoint Y.over) a' :: 1 ::
          w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
          [seidelRestrictZero k (ComplexPoint Y.over) y']).length d
        (seidelFibrePullback 0 (ComplexPoint Y.over) a' :: 1 ::
          w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
          [seidelRestrictZero k (ComplexPoint Y.over) y']).get = 0 := by
    intro a' hne
    have hadd : ∀ x₁ x₂ : SeidelFibreCohomology 0 (ComplexPoint Y.over),
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
          ((x₁ + x₂) :: 1 ::
            w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
            [seidelRestrictZero k (ComplexPoint Y.over) y']).length d
          ((x₁ + x₂) :: 1 ::
            w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
            [seidelRestrictZero k (ComplexPoint Y.over) y']).get =
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
          (x₁ :: 1 ::
            w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
            [seidelRestrictZero k (ComplexPoint Y.over) y']).length d
          (x₁ :: 1 ::
            w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
            [seidelRestrictZero k (ComplexPoint Y.over) y']).get +
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
          (x₂ :: 1 ::
            w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
            [seidelRestrictZero k (ComplexPoint Y.over) y']).length d
          (x₂ :: 1 ::
            w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
            [seidelRestrictZero k (ComplexPoint Y.over) y']).get := by
      intro x₁ x₂
      have hupd : ∀ z : SeidelFibreCohomology 0 (ComplexPoint Y.over),
          Function.update ((x₁ :: 1 ::
              w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
              [seidelRestrictZero k (ComplexPoint Y.over) y']).get) ⟨0, by simp⟩ z =
          (z :: 1 ::
            w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
            [seidelRestrictZero k (ComplexPoint Y.over) y']).get := by
        intro z
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · rw [Function.update_of_ne
            (show j.succ ≠ (⟨0, by simp⟩ : Fin _) from Fin.succ_ne_zero j)]
          rfl
      rw [← hupd x₁, ← hupd x₂, ← hupd (x₁ + x₂)]
      exact torusGromovWitten_add Y _ _ _ _ ⟨0, by simp⟩ x₁ x₂
    induction a' using DFinsupp.induction with
    | h0 =>
      rw [map_zero]
      exact torusGromovWitten_list_zero Y _ d [] _
    | ha i x f _ _ ih =>
      rw [map_add, hadd, hsingle i x d _ _ (fun h1 => hne ⟨h1.1,
        List.map_eq_nil_iff.mp h1.2⟩), ih, add_zero]
  -- Moving the unit from the middle to the end in class zero, for a pullback insertion.
  have hswap : ∀ (a' : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      (v : SeidelFibreCohomology 0 (ComplexPoint Y.over)),
      (letI := seidelFibreModObj 0 Y
       letI := seidelFibreAction 0 (ComplexPoint Y.over)
       letI := seidelFibreAction_continuousSMul 0 (ComplexPoint Y.over)
       torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) 3 0
         ![seidelFibrePullback 0 (ComplexPoint Y.over) a', 1, v]) =
      (letI := seidelFibreModObj 0 Y
       letI := seidelFibreAction 0 (ComplexPoint Y.over)
       letI := seidelFibreAction_continuousSMul 0 (ComplexPoint Y.over)
       torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) 3 0
         ![seidelFibrePullback 0 (ComplexPoint Y.over) a', v, 1]) := by
    intro a' v
    have hpairR : ∀ u : SeidelFibreCohomology 0 (ComplexPoint Y.over),
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) 3 0 ![u, v, 1] =
          seidelFibrePairing 0 Y action u v := fun u =>
      torusGromovWitten_eq_of_value Y _ 3 0 ![u, v, 1] _
        (seidelFibrePairing_isTorusGromovWittenValue 0 Y action u v)
    have hsingle : ∀ (u : SeidelFibreCohomology 0 (ComplexPoint Y.over)) (q : ℕ),
        u ∈ torusBorelDegree Bool (ComplexPoint Y.over) (q : ℤ) →
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) 3 0
            ![u, 1, v] =
          torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) 3 0
            ![u, v, 1] := by
      intro u q hu
      rw [hpairR]
      rw [← hnormList (seidelFibre_isLoopTorusAction_public 0 Y action)
        _ [u, 1, v] 3 (by simp) ![u, 1, v] (fun i => by fin_cases i <;> rfl)]
      refine Eq.trans (torusGromovWitten_list_swap Y _ 0 [] _ _ _ q 0 hu hone_deg) ?_
      simp only [mul_zero, pow_zero, one_mul, List.nil_append]
      rw [hnormList (seidelFibre_isLoopTorusAction_public 0 Y action)
        _ [1, u, v] 3 (by simp) ![1, u, v] (fun i => by fin_cases i <;> rfl)]
      refine torusGromovWitten_eq_of_value Y _ 3 0 _ _ ?_
      rw [isTorusGromovWittenValue_iff]
      intro a b
      have hspec_all := seidelFibrePairing_isTorusGromovWittenValue 0 Y action u v
      let instModAmb : ModObj (T₁).X Y.over := inferInstance
      let instLoopAmb : MulAction ℂˣ (ComplexPoint Y.over) := inferInstance
      let instContAmb : ContinuousSMul ℂˣ (ComplexPoint Y.over) := inferInstance
      letI instMod : ModObj (T₁).X Y.over :=
        Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom Y.over
      letI instLoop : MulAction ℂˣ (ComplexPoint Y.over) :=
        loopCocharacterAction a b (ComplexPoint Y.over)
      letI instCont : ContinuousSMul ℂˣ (ComplexPoint Y.over) :=
        loopCocharacterAction_continuousSMul a b (ComplexPoint Y.over)
      letI instModule : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      obtain ⟨⟨N, basis, degree, -, hdeg⟩, ⟨B, cor, hg⟩⟩ :=
        @geometricBorelFundamentalSolutionRealization Y instMod instLoop instCont (hact a b)
      have hpair0 := hg.2 0 0 [torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u,
          torusBorelOneParameterRestriction a b (ComplexPoint Y.over) v]
        (1 : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
      dsimp only at hpair0
      have hif : (fun i : Fin ([torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u,
            torusBorelOneParameterRestriction a b (ComplexPoint Y.over) v] ++
          [1]).length =>
          if i.val = [torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u,
            torusBorelOneParameterRestriction a b (ComplexPoint Y.over) v].length
          then (0 : ℕ) else 0) = fun _ => 0 := by
        funext i
        split_ifs <;> rfl
      rw [hif] at hpair0
      have hpair : IsGeometricBorelDescendantValue Y 3 0
          ![torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u,
            torusBorelOneParameterRestriction a b (ComplexPoint Y.over) v, 1] (fun _ => 0)
          (cor 0 0 [torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u,
            torusBorelOneParameterRestriction a b (ComplexPoint Y.over) v] 1) := by
        refine @IsGeometricBorelDescendantValue.congr_insertions Y instMod instLoop instCont
          3 0 _ _ _ _ ?_ hpair0
        intro s A mark
        congr 1
        funext i
        fin_cases i <;> rfl
      have hspec := (isTorusGromovWittenValue_iff Y 3 0 ![u, v, 1]
          (@seidelFibrePairing 0 Y instModAmb instLoopAmb instContAmb action u v)).mp hspec_all a b
      have hfun1 : (fun i => torusBorelOneParameterRestriction a b (ComplexPoint Y.over)
            (![u, v, 1] i)) =
          ![torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u,
            torusBorelOneParameterRestriction a b (ComplexPoint Y.over) v, 1] := by
        funext i
        fin_cases i <;> simp
      rw [hfun1] at hspec
      have heq := @geometricBorelDescendantValue_unique Y instMod instLoop instCont
        borelLambda_aeval_punit_injective 3 0
        ![torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u,
          torusBorelOneParameterRestriction a b (ComplexPoint Y.over) v, 1] (fun _ => 0)
        _ _ hpair hspec
      have hrot := IsGeometricBorelDescendantValue.unit_rotate Y
        (torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u)
        (torusBorelOneParameterRestriction a b (ComplexPoint Y.over) v) (fun _ => 0)
        (cor 0 0 [torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u,
          torusBorelOneParameterRestriction a b (ComplexPoint Y.over) v] 1) hpair
      rw [heq] at hrot
      have hfun2 : (fun i => torusBorelOneParameterRestriction a b (ComplexPoint Y.over)
            (![1, u, v] i)) =
          ![1, torusBorelOneParameterRestriction a b (ComplexPoint Y.over) u,
            torusBorelOneParameterRestriction a b (ComplexPoint Y.over) v] := by
        funext i
        fin_cases i <;> simp
      rw [hfun2]
      exact hrot
    have haddS : ∀ x₁ x₂ : SeidelFibreCohomology 0 (ComplexPoint Y.over),
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) 3 0
            ![x₁ + x₂, 1, v] =
          torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) 3 0
              ![x₁, 1, v] +
            torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) 3 0
              ![x₂, 1, v] := by
      intro x₁ x₂
      have hupd : Function.update ![x₁, 1, v] (0 : Fin 3) (x₁ + x₂) = ![x₁ + x₂, 1, v] := by
        funext i
        fin_cases i <;> simp
      have hupd1 : Function.update ![x₁, 1, v] (0 : Fin 3) x₁ = ![x₁, 1, v] := by
        funext i
        fin_cases i <;> simp
      have hupd2 : Function.update ![x₁, 1, v] (0 : Fin 3) x₂ = ![x₂, 1, v] := by
        funext i
        fin_cases i <;> simp
      rw [← hupd1, ← hupd2, ← hupd]
      exact torusGromovWitten_add Y _ _ _ _ 0 x₁ x₂
    have haddRS : ∀ x₁ x₂ : SeidelFibreCohomology 0 (ComplexPoint Y.over),
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) 3 0
            ![x₁ + x₂, v, 1] =
          torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) 3 0
              ![x₁, v, 1] +
            torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) 3 0
              ![x₂, v, 1] := by
      intro x₁ x₂
      rw [hpairR, hpairR, hpairR]
      simp [map_add]
    induction a' using DFinsupp.induction with
    | h0 =>
      rw [map_zero]
      have hz : torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) 3 0
            ![0, 1, v] = 0 := by
        rw [← hnormList (seidelFibre_isLoopTorusAction_public 0 Y action) _ [0, 1, v] 3
          (by simp) ![0, 1, v] (fun i => by fin_cases i <;> rfl)]
        exact torusGromovWitten_list_zero Y _ _ [] _
      rw [hz, hpairR]
      simp
    | ha i x f _ _ ih =>
      rw [map_add, haddS, haddRS, hsingle _ i (hdeg_single i x), ih]
  -- The class map applied to the remaining insertions.
  have hmapE : (seidelGysinZero k (ComplexPoint Y.over) 1 ::
        w.map (seidelBulkLift k (ComplexPoint Y.over)) ++ [y']).map E.classes =
      E.classes (seidelGysinZero k (ComplexPoint Y.over) 1) ::
        w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x)) ++ [y] := by
    simp [hy']
  -- Restriction of the remaining insertions to the fibre over zero.
  have hmapR : (seidelGysinZero k (ComplexPoint Y.over) 1 ::
        w.map (seidelBulkLift k (ComplexPoint Y.over)) ++ [y']).map
        (seidelRestrictZero k (ComplexPoint Y.over)) =
      (seidelFibreLoopParameter 0 (ComplexPoint Y.over) * 1) ::
        w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
        [seidelRestrictZero k (ComplexPoint Y.over) y'] := by
    have hcomp2 : (⇑(seidelRestrictZero k (ComplexPoint Y.over)) ∘
          ⇑(seidelBulkLift k (ComplexPoint Y.over))) =
        fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x :=
      funext fun x => seidelBulkLift_restrictZero k (ComplexPoint Y.over) x
    simp only [List.map_append, List.map_cons, List.map_map, List.map_nil,
      List.map_singleton, seidelGysinZero_restrictZero, hcomp2]
  letI := seidelFibreModObj 0 Y
  letI := seidelFibreAction 0 (ComplexPoint Y.over)
  letI := seidelFibreAction_continuousSMul 0 (ComplexPoint Y.over)
  -- The loop parameter is the parameter homomorphism at `false`.
  have hparam : (torusBorelParameterHom Bool (ComplexPoint Y.over)
      (MvPolynomial.X false)).val =
      seidelFibreLoopParameter 0 (ComplexPoint Y.over) := by
    rw [torusBorelParameterHom_X, seidelFibreLoopParameter_def]
  -- Fibre reduction in list form.
  have hmain : torusGromovWitten E.variety E.isLoopTorusAction
        (E.classes (seidelGysinZero k (ComplexPoint Y.over)
            (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
          E.classes (seidelGysinZero k (ComplexPoint Y.over) 1) ::
          w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x)) ++ [y]).length
        (numericalInclusionPushforward j.left (Over.w j) d)
        (E.classes (seidelGysinZero k (ComplexPoint Y.over)
            (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
          E.classes (seidelGysinZero k (ComplexPoint Y.over) 1) ::
          w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x)) ++ [y]).get =
      torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
        (seidelFibrePullback 0 (ComplexPoint Y.over) a ::
          (seidelFibreLoopParameter 0 (ComplexPoint Y.over) * 1) ::
          w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
          [seidelRestrictZero k (ComplexPoint Y.over) y']).length d
        (seidelFibrePullback 0 (ComplexPoint Y.over) a ::
          (seidelFibreLoopParameter 0 (ComplexPoint Y.over) * 1) ::
          w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
          [seidelRestrictZero k (ComplexPoint Y.over) y']).get := by
    have hfib := seidel_fibre_class_zero Y k action E j hj
      ((seidelGysinZero k (ComplexPoint Y.over) 1 ::
        w.map (seidelBulkLift k (ComplexPoint Y.over)) ++ [y']).length)
      d (seidelFibrePullback 0 (ComplexPoint Y.over) a)
      (seidelGysinZero k (ComplexPoint Y.over) 1 ::
        w.map (seidelBulkLift k (ComplexPoint Y.over)) ++ [y']).get
    have hmE : (E.classes (seidelGysinZero k (ComplexPoint Y.over)
            (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
          E.classes (seidelGysinZero k (ComplexPoint Y.over) 1) ::
          w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x)) ++ [y]).length =
        (seidelGysinZero k (ComplexPoint Y.over) 1 ::
          w.map (seidelBulkLift k (ComplexPoint Y.over)) ++ [y']).length + 1 := by simp
    have hmY : (seidelFibrePullback 0 (ComplexPoint Y.over) a ::
            (seidelFibreLoopParameter 0 (ComplexPoint Y.over) * 1) ::
            w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
            [seidelRestrictZero k (ComplexPoint Y.over) y']).length =
          (seidelGysinZero k (ComplexPoint Y.over) 1 ::
            w.map (seidelBulkLift k (ComplexPoint Y.over)) ++ [y']).length + 1 := by simp
    have hlast : ∀ {α : Type} (l : List α) (z : α) (i : ℕ) (h : i = l.length)
        (hi : i < (l ++ [z]).length), (l ++ [z])[i]'hi = z := by
      intro α l z i h hi
      subst h
      simpa using (List.getElem_append_right' (l₂ := [z]) (i := 0) l (by simp)).symm
    have hptE : ∀ i : Fin ((seidelGysinZero k (ComplexPoint Y.over) 1 ::
          w.map (seidelBulkLift k (ComplexPoint Y.over)) ++ [y']).length + 1),
        Fin.cons (α := fun _ => torusBorelCohomology Bool (ComplexPoint E.variety.over))
          (E.classes (seidelGysinZero k (ComplexPoint Y.over)
            (seidelFibrePullback 0 (ComplexPoint Y.over) a)))
          (fun j => E.classes ((seidelGysinZero k (ComplexPoint Y.over) 1 ::
            w.map (seidelBulkLift k (ComplexPoint Y.over)) ++ [y']).get j)) i =
        (E.classes (seidelGysinZero k (ComplexPoint Y.over)
            (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
          E.classes (seidelGysinZero k (ComplexPoint Y.over) 1) ::
          w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x)) ++ [y])[i.val]'(by
          rw [hmE]; exact i.isLt) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · have hfullE : (E.classes (seidelGysinZero k (ComplexPoint Y.over)
              (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
            E.classes (seidelGysinZero k (ComplexPoint Y.over) 1) ::
            w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x)) ++ [y]) =
          ((seidelGysinZero k (ComplexPoint Y.over)
              (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
            (seidelGysinZero k (ComplexPoint Y.over) 1 ::
              w.map (seidelBulkLift k (ComplexPoint Y.over)) ++ [y'])).map E.classes := by
          simp [hmapE, hy']
        have h1 := congrArg (fun l : List (torusBorelCohomology Bool
            (ComplexPoint E.variety.over)) => l[(j.succ).val]?) hfullE
        rw [List.getElem?_eq_getElem (show (j.succ).val <
              (E.classes (seidelGysinZero k (ComplexPoint Y.over)
                  (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
                E.classes (seidelGysinZero k (ComplexPoint Y.over) 1) ::
                w.map (fun x => E.classes (seidelBulkLift k (ComplexPoint Y.over) x)) ++ [y]).length by
              simp only [Fin.val_succ, hmE]
              omega),
            List.getElem?_eq_getElem (show (j.succ).val <
              (((seidelGysinZero k (ComplexPoint Y.over)
                  (seidelFibrePullback 0 (ComplexPoint Y.over) a)) ::
                (seidelGysinZero k (ComplexPoint Y.over) 1 ::
                  w.map (seidelBulkLift k (ComplexPoint Y.over)) ++ [y'])).map
                  E.classes).length by
              rw [← hfullE]
              simp only [Fin.val_succ, hmE]
              omega)] at h1
        have h2 := Option.some.inj h1
        rw [h2]
        simp only [Fin.cons_succ, Fin.val_succ, List.getElem_map, List.getElem_cons_succ,
          List.get_eq_getElem]
    have hptY : ∀ i : Fin ((seidelGysinZero k (ComplexPoint Y.over) 1 ::
          w.map (seidelBulkLift k (ComplexPoint Y.over)) ++ [y']).length + 1),
        Fin.cons (α := fun _ => SeidelFibreCohomology 0 (ComplexPoint Y.over))
          (seidelFibrePullback 0 (ComplexPoint Y.over) a)
          (fun j => seidelRestrictZero k (ComplexPoint Y.over)
            ((seidelGysinZero k (ComplexPoint Y.over) 1 ::
              w.map (seidelBulkLift k (ComplexPoint Y.over)) ++ [y']).get j)) i =
        (seidelFibrePullback 0 (ComplexPoint Y.over) a ::
            (seidelFibreLoopParameter 0 (ComplexPoint Y.over) * 1) ::
            w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
            [seidelRestrictZero k (ComplexPoint Y.over) y'])[i.val]'(by
          rw [hmY]; exact i.isLt) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · have hfullY : (seidelFibrePullback 0 (ComplexPoint Y.over) a ::
              (seidelFibreLoopParameter 0 (ComplexPoint Y.over) * 1) ::
              w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
              [seidelRestrictZero k (ComplexPoint Y.over) y']) =
            seidelFibrePullback 0 (ComplexPoint Y.over) a ::
              ((seidelGysinZero k (ComplexPoint Y.over) 1 ::
                w.map (seidelBulkLift k (ComplexPoint Y.over)) ++ [y']).map
                (seidelRestrictZero k (ComplexPoint Y.over))) := by
          simp [hmapR, seidelGysinZero_restrictZero, seidelBulkLift_restrictZero]
        have h1 := congrArg (fun l : List (SeidelFibreCohomology 0
            (ComplexPoint Y.over)) => l[(j.succ).val]?) hfullY
        rw [List.getElem?_eq_getElem (show (j.succ).val <
              (seidelFibrePullback 0 (ComplexPoint Y.over) a ::
                (seidelFibreLoopParameter 0 (ComplexPoint Y.over) * 1) ::
                w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
                [seidelRestrictZero k (ComplexPoint Y.over) y']).length by
              simp only [Fin.val_succ, hmY]
              omega),
            List.getElem?_eq_getElem (show (j.succ).val <
              (seidelFibrePullback 0 (ComplexPoint Y.over) a ::
                ((seidelGysinZero k (ComplexPoint Y.over) 1 ::
                  w.map (seidelBulkLift k (ComplexPoint Y.over)) ++ [y']).map
                  (seidelRestrictZero k (ComplexPoint Y.over)))).length by
              rw [← hfullY]
              simp only [Fin.val_succ, hmY]
              omega)] at h1
        have h2 := Option.some.inj h1
        rw [h2]
        simp only [Fin.cons_succ, Fin.val_succ, List.getElem_map, List.getElem_cons_succ,
          List.get_eq_getElem]
    rw [hnormList E.isLoopTorusAction _ _ _ hmE _ hptE]
    exact hfib.trans (hnormList (seidelFibre_isLoopTorusAction_public 0 Y action) _ _ _
      hmY _ hptY).symm
  -- Pulling the fibre parameter out of the second insertion.
  have hsmul : torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action)
        (seidelFibrePullback 0 (ComplexPoint Y.over) a ::
          (seidelFibreLoopParameter 0 (ComplexPoint Y.over) * 1) ::
          w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
          [seidelRestrictZero k (ComplexPoint Y.over) y']).length d
        (seidelFibrePullback 0 (ComplexPoint Y.over) a ::
          (seidelFibreLoopParameter 0 (ComplexPoint Y.over) * 1) ::
          w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
          [seidelRestrictZero k (ComplexPoint Y.over) y']).get =
      MvPolynomial.X false * torusGromovWitten Y
        (seidelFibre_isLoopTorusAction_public 0 Y action)
        (seidelFibrePullback 0 (ComplexPoint Y.over) a :: (1 :
            SeidelFibreCohomology 0 (ComplexPoint Y.over)) ::
          w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
          [seidelRestrictZero k (ComplexPoint Y.over) y']).length d
        (seidelFibrePullback 0 (ComplexPoint Y.over) a :: (1 :
            SeidelFibreCohomology 0 (ComplexPoint Y.over)) ::
          w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
          [seidelRestrictZero k (ComplexPoint Y.over) y']).get := by
    rw [← hparam]
    exact torusGromovWitten_list_smul Y (seidelFibre_isLoopTorusAction_public 0 Y action) d
      [seidelFibrePullback 0 (ComplexPoint Y.over) a]
      (w.map (fun x => seidelFibrePullback 0 (ComplexPoint Y.over) x) ++
        [seidelRestrictZero k (ComplexPoint Y.over) y']) 1 (MvPolynomial.X false)
  by_cases h : d = 0 ∧ w = []
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩]
    refine (hmain.trans hsmul).trans ?_
    refine congrArg (MvPolynomial.X false * ·) ?_
    have hfib0 := seidel_fibre_class_zero Y k action E j hj 2 0
      (seidelFibrePullback 0 (ComplexPoint Y.over) a) ![y', 1]
    have e1 : (![E.classes (seidelGysinZero k (ComplexPoint Y.over)
          (seidelFibrePullback 0 (ComplexPoint Y.over) a)), y, 1] :
        Fin 3 → torusBorelCohomology Bool (ComplexPoint E.variety.over)) =
      Fin.cons (E.classes (seidelGysinZero k (ComplexPoint Y.over)
          (seidelFibrePullback 0 (ComplexPoint Y.over) a)))
        (fun i => E.classes (![y', 1] i)) := by
      have hhead : (![E.classes (seidelGysinZero k (ComplexPoint Y.over)
            (seidelFibrePullback 0 (ComplexPoint Y.over) a)), y, 1] :
          Fin 3 → torusBorelCohomology Bool (ComplexPoint E.variety.over)) =
        Fin.cons (E.classes (seidelGysinZero k (ComplexPoint Y.over)
            (seidelFibrePullback 0 (ComplexPoint Y.over) a))) ![y, 1] := rfl
      rw [hhead]
      congr 1
      funext i
      fin_cases i <;> simp [hy']
    have e2 : (![seidelFibrePullback 0 (ComplexPoint Y.over) a,
          seidelRestrictZero k (ComplexPoint Y.over) y', 1] :
        Fin 3 → SeidelFibreCohomology 0 (ComplexPoint Y.over)) =
      Fin.cons (seidelFibrePullback 0 (ComplexPoint Y.over) a)
        (fun i => seidelRestrictZero k (ComplexPoint Y.over) (![y', 1] i)) := by
      have hhead : (![seidelFibrePullback 0 (ComplexPoint Y.over) a,
            seidelRestrictZero k (ComplexPoint Y.over) y', 1] :
          Fin 3 → SeidelFibreCohomology 0 (ComplexPoint Y.over)) =
        Fin.cons (seidelFibrePullback 0 (ComplexPoint Y.over) a)
          ![seidelRestrictZero k (ComplexPoint Y.over) y', 1] := rfl
      rw [hhead]
      congr 1
      funext i
      fin_cases i <;> simp
    have h0E : torusGromovWitten E.variety E.isLoopTorusAction 3 0
          ![E.classes (seidelGysinZero k (ComplexPoint Y.over)
              (seidelFibrePullback 0 (ComplexPoint Y.over) a)), y, 1] =
        torusGromovWitten Y (seidelFibre_isLoopTorusAction_public 0 Y action) 3 0
          ![seidelFibrePullback 0 (ComplexPoint Y.over) a,
            seidelRestrictZero k (ComplexPoint Y.over) y', 1] := by
      rw [e1, e2]
      simp only [map_zero] at hfib0
      exact hfib0
    change _ = torusGromovWitten E.variety E.isLoopTorusAction
      ([E.classes (seidelGysinZero k (ComplexPoint Y.over)
          (seidelFibrePullback 0 (ComplexPoint Y.over) a)), y, 1].length) 0
      ([E.classes (seidelGysinZero k (ComplexPoint Y.over)
          (seidelFibrePullback 0 (ComplexPoint Y.over) a)), y, 1].get)
    rw [hnormList E.isLoopTorusAction _ _ _ (by simp)
      ![E.classes (seidelGysinZero k (ComplexPoint Y.over)
          (seidelFibrePullback 0 (ComplexPoint Y.over) a)), y, 1] (by
        intro i
        fin_cases i <;> rfl)]
    refine Eq.trans ?_ h0E.symm
    refine (hnormList (seidelFibre_isLoopTorusAction_public 0 Y action) _ _ _ (by simp)
      ![seidelFibrePullback 0 (ComplexPoint Y.over) a, 1,
        seidelRestrictZero k (ComplexPoint Y.over) y'] ?_).trans ?_
    · intro i
      fin_cases i <;> rfl
    · exact hswap _ _
  · rw [if_neg h]
    refine (hmain.trans hsmul).trans ?_
    rw [hvan a h]
    simp

end HodgeAtoms
