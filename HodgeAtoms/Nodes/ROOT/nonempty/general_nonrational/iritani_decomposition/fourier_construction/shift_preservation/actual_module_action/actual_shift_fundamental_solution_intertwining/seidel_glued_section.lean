module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_comparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelDisjointFibreMaps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_split_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_point_clutch
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_section_sum.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_marked_spine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_vertical_image
public noncomputable section
open AlgebraicTopology.Singular


open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj BigOperators TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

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
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "A" => HomogeneousParameterLocalization ℂ

attribute [local instance] Classical.propDecidable

set_option linter.style.haveILetI false
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

variable (degree : Index → ℕ)
  (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
    (masterTarget_continuousSMul g) ℂ inferInstance)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

local notation "loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ


local notation "Pt" => Spec (CommRingCat.of ℂ)


local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "H₂[" Y "]" => IntegralSingularHomology 2 (ComplexPoint (Y).over)
local notation "evAt[" Y ", " f ", " j "]" =>
  (f).toStableMap.obj.of.obj.ev (j) ≫ Limits.pullback.fst (Y).structureMap (𝟙 Pt)


/-- For either unit weight, let two effective end degrees and the fixed-section offset sum to d in master coordinates. If the nonzero ends are realized by genus-zero stable maps marked at a common point of the indicated fixed component, the section class of coordinate d minus the cocharacter of weight minus k is represented in the Seidel variety of weight k. -/
@[blueprint "HodgeAtoms.seidelGluedSection"]
theorem seidelGluedSection
    (k : ℤ) (hk : k = -1 ∨ k = 1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let coord (e : D[X, I]) : MasterCurveCoordinate N₁[X.over] :=
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g e).val
    let label : Fin 3 → MasterFixedComponent := ![.X, .Z, .Xt]
    letI : LocallyOfFiniteType (Over.mk (𝟙 Pt)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    let through (d : D[X, I]) (x : Pt ⟶ (W[X, I]).scheme) :=
      d = 0 ∨ ∃ (n : ℕ) (c : AlgebraicTopology.Singular.IntegralSingularHomology 2 F[X, I])
        (f : Stack.GenusZeroStableMap (W[X, I]).over n c (Over.mk (𝟙 Pt))) (i : Fin n),
        QuotientAddGroup.mk (markedMapPointImageCycle (W[X, I]).structureMap
          f.toStableMap.obj) = d.val ∧
        f.toStableMap.obj.of.obj.ev i ≫ Limits.pullback.fst (W[X, I]).structureMap (𝟙 Pt) = x
    let coordinates := masterCurveCoordinates X.over I r hr hcodim g
    let β : EquivariantNumericalCurveGroup (W[X, I]).over :=
      masterCocharacterClass X I r hr hcodim g (-k)
    let ordinary (d : MasterCurveCoordinate N₁[X.over]) : EquivariantNumericalCurveGroup (W[X, I]).over :=
      coordinates.symm d
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    ∀ (j : Fin 3) (d₀ d₁ : D[X, I]) (d : MasterCurveCoordinate N₁[X.over]),
      coord d₀ + coord d₁ =
        d - (MasterCurveCoordinate.mk 0 0 0 (-k) + masterSectionClass (label j) k) →
      (∃ x : Over.mk (𝟙 Pt) ⟶ (seidelMasterComponent g (label j)).1,
        through d₀ (x ≫ (seidelMasterComponent g (label j)).2).left ∧
        through d₁ (x ≫ (seidelMasterComponent g (label j)).2).left) →
      ∃ ε, E.IsSectionClass ε (-β + ordinary d) := by
  classical
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let Y := W[X, I]
  let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
  letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  refine fun j d₀ d₁ d hsplit hmeet => ?_
  let F : MasterFixedComponent := ![.X, .Z, .Xt] j
  have hn : F ≠ .whole := by fin_cases j <;> decide
  obtain ⟨x, hx, hy⟩ := hmeet
  let w : ComplexPoint Y.over := x ≫ (seidelMasterComponent g F).2
  obtain ⟨s, f, e₀, e₁, hs⟩ := seidelMarkedSpine X I r hr hcodim g k hk F hn x
  obtain ⟨u,v,hu,hv,iu,iv,_⟩ := seidelDisjointFibreMaps E
  have attach (q : D[X, I]) (t : Y.over ⟶ E.variety.over) (it : Function.Injective (Point.map t))
      (h : q = 0 ∨ ∃ (m : ℕ) (c : H₂[Y])
        (a : Stack.GenusZeroStableMap Y.over m c pt₀) (i : Fin m),
        QuotientAddGroup.mk (markedMapPointImageCycle Y.structureMap a.toStableMap.obj) = q.val ∧
        evAt[Y,a,i] = w.left)
      (b : H₂[E.variety]) (n : ℕ) (p : Stack.GenusZeroStableMap E.variety.over n b pt₀)
      (i : Fin n) (hi : evAt[E.variety,p,i] = (Point.map t w).left) :
      ∃ c : H₂[Y], ((q = 0 ∧ c = 0) ∨ c ∈ representedStableMapHomologyClasses Y.over q) ∧
      ∃ (l : ℕ) (p' : Stack.GenusZeroStableMap E.variety.over l
        (b + IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap t)) c) pt₀),
        ∀ j : Fin n, j ≠ i → ∃ a : Fin l, evAt[E.variety,p',a] = evAt[E.variety,p,j] := by
    rcases h with h | ⟨m,c,a,r,hc,he⟩
    · refine ⟨0, Or.inl ⟨h,rfl⟩, ?_⟩
      rw [map_zero, add_zero]
      exact ⟨n,p,fun j _ => ⟨j,rfl⟩⟩
    · refine ⟨c, Or.inr (representedStableMapHomologyClassesAtArity_subset Y.over m q
        ((mem_representedStableMapHomologyClassesAtArity Y.over m q c).mpr ⟨a,hc⟩)), ?_⟩
      apply seidelPointClutch E.variety Y t it b c n m p a i r
      rw [he]
      exact hi
  obtain ⟨a,ha,n,p,keep⟩ := attach d₀ u iu hx s 2 f 0 (by rw [hu]; exact e₀)
  obtain ⟨i,hi⟩ := keep 1 (by decide)
  obtain ⟨b,hb,l,p',_⟩ := attach d₁ v iv hy _ n p i (by rw [hv]; exact hi.trans e₁)
  have va := seidelVerticalImage X I r hr hcodim g k hk d₀ u (Or.inl hu) a ha
  have vb := seidelVerticalImage X I r hr hcodim g k hk d₁ v (Or.inr hv) b hb
  have he := seidelSplit_sectionClass X I r hr hcodim g k F d d₀ d₁ hsplit
  dsimp only
  refine (congrArg (fun z : EquivariantNumericalCurveGroup (W[X, I]).over => ∃ ε, E.IsSectionClass ε z) he).mp ?_
  exact seidelSectionOfSum E s _ _ _ _ _ hs va vb l p'


end HodgeAtoms
