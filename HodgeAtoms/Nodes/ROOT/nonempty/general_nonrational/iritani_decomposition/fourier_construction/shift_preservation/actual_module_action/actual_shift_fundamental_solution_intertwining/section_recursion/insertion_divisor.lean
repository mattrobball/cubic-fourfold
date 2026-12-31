module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantDegreeTwoCharacter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_divisor_models
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.correlator_slot
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms.adjacent.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.symmetry_nonzero
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.class_zero_symmetry
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.mixed_swap
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.api
import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.stage_swap.api
import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.action_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.insertion_stage_perm.api
public import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "P" => MvPolynomial Bool ℂ

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T₁).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- A degree-two class exchanges with a neighbouring insertion in the geometric
Borel correlator covectors, with sign one since its degree is even. -/
theorem geometricBorelCorrelator_adjacent_swap_two
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (C : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B C →
      ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (pre post : List H) (z : H) (b : H),
        C d 0 (pre ++ z :: DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint Y.over) q : Type)) 2 ξ :: post) b =
          C d 0 (pre ++ DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint Y.over) q : Type)) 2 ξ :: z :: post) b := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro B C hg d pre post z b
  have hξ0 : ∀ q, q ≠ 2 → (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) q : Type)) 2 ξ : H) q = 0 :=
    fun q hq => DirectSum.of_eq_of_ne _ _ _ hq
  have hzero : ∀ (u v : List H), C d 0 (u ++ (0 : H) :: v) = 0 := by
    intro u v
    have hadd := correlator_slot_add_at Y C hg.2 borelLambda_aeval_punit_injective d 0 u v 0 0
    simp only [add_zero] at hadd
    exact add_left_cancel (a := C d 0 (u ++ (0 : H) :: v)) (by simpa using hadd.symm)
  have hsymm : ∀ (s : ℕ) (w : H), PureDegree s w →
      C d 0 (pre ++ w :: DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint Y.over) q : Type)) 2 ξ :: post) b =
        C d 0 (pre ++ DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint Y.over) q : Type)) 2 ξ :: w :: post) b := by
    intro s w hw
    have hodd : ¬ (Odd s ∧ Odd 2) := fun h => (by decide : ¬ Odd 2) h.2
    have hsign : ∀ (e : Module.Dual (Polynomial ℂ) H), ((-1 : Polynomial ℂ) ^
        (if Odd s ∧ Odd 2 then 1 else 0)) • e = e := by
      intro e
      rw [if_neg hodd]
      simp
    by_cases hd : d = 0
    · subst hd
      have hw0 : ∀ q, q ≠ s → w q = 0 := fun q hq => by
        rw [hw.eq_component]
        exact DirectSum.of_eq_of_ne _ _ _ hq
      have h := geometricBorelCorrelator_symmetry_class_zero Y
        borelLambda_aeval_punit_injective B C hg 0 pre w _ post s 2 hw0 hξ0
      rw [hsign] at h
      exact LinearMap.congr_fun h b
    · have hw0 : ∀ q, q ≠ s → w q = 0 := fun q hq => by
        rw [hw.eq_component]
        exact DirectSum.of_eq_of_ne _ _ _ hq
      have h := geometricBorelCorrelator_symmetry_nonzero Y B C hg d hd 0 pre w _ post s 2 hw0 hξ0
      rw [hsign] at h
      exact LinearMap.congr_fun h b
  induction z using DirectSum.induction_on with
  | zero =>
    have e1 := hzero pre (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) q : Type)) 2 ξ :: post)
    have e2 := hzero (pre ++ [DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) q : Type)) 2 ξ]) post
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e2
    rw [e1, e2]
  | of s zs =>
    exact hsymm s _ (pureDegree_of_eq_of rfl)
  | add z1 z2 ih1 ih2 =>
    have e1 := correlator_slot_add_at Y C hg.2 borelLambda_aeval_punit_injective d 0 pre
      (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type))
        2 ξ :: post) z1 z2
    have e2 := correlator_slot_add_at Y C hg.2 borelLambda_aeval_punit_injective d 0
      (pre ++ [DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type))
        2 ξ]) post z1 z2
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e2
    rw [e1, e2, LinearMap.add_apply, LinearMap.add_apply, ih1, ih2]

/-- A degree-two insertion moves left across a list in the geometric Borel
correlator covectors without changing its values. -/
theorem geometricBorelCorrelator_move_two_left
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (C : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B C →
      ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (l pre post : List H) (b : H),
        C d 0 (pre ++ l ++ DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint Y.over) q : Type)) 2 ξ :: post) b =
          C d 0 (pre ++ DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint Y.over) q : Type)) 2 ξ :: (l ++ post)) b := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro B C hg d l
  induction l with
  | nil =>
    intro pre post b
    simp
  | cons z l ih =>
    intro pre post b
    have step := ih (pre ++ [z]) post b
    simp only [List.append_assoc, List.cons_append, List.nil_append] at step
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [step]
    exact geometricBorelCorrelator_adjacent_swap_two Y ξ B C hg d pre (l ++ post) z b

/-- A degree-two class in the last insertion slot of a geometric Borel correlator
exchanges with the preceding insertion, with sign one since its degree is even. -/
theorem geometricBorelCorrelator_last_swap_two
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (C : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B C →
      ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (l : List H) (b : H),
        C d 0 (l ++ [b]) (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint Y.over) q : Type)) 2 ξ) =
          C d 0 (l ++ [DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint Y.over) q : Type)) 2 ξ]) b := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro B C hg d l
  have hzero : ∀ (u v : List H), C d 0 (u ++ (0 : H) :: v) = 0 := by
    intro u v
    have hadd := correlator_slot_add_at Y C hg.2 borelLambda_aeval_punit_injective d 0 u v 0 0
    simp only [add_zero] at hadd
    exact add_left_cancel (a := C d 0 (u ++ (0 : H) :: v)) (by simpa using hadd.symm)
  refine borelList_induction_pure (Z := ComplexPoint Y.over)
    (fun u => ∀ b : H, C d 0 (u ++ [b]) (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint Y.over) q : Type)) 2 ξ) =
      C d 0 (u ++ [DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint Y.over) q : Type)) 2 ξ]) b) ?_ ?_ l
  · intro u hu b
    induction b using DirectSum.induction_on with
    | zero =>
      rw [hzero u []]
      simp
    | of s bs =>
      let L1 := u ++ [DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint Y.over) q : Type)) s bs, DirectSum.of (fun q => (borelCohomology
        (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type)) 2 ξ]
      let L2 := u ++ [DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint Y.over) q : Type)) 2 ξ, DirectSum.of (fun q => (borelCohomology
        (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type)) s bs]
      have e : L2.length = L1.length := by simp [L1, L2]
      have hψ0 : ∀ (xs : List H) (b : H), (fun i : Fin (xs ++ [b]).length =>
          if i.val = xs.length then (0 : ℕ) else 0) =
          (fun _ => (0 : ℕ)) := fun xs b => funext fun i => by split_ifs <;> rfl
      have hp : IsGeometricBorelDescendantValue Y L1.length d L1.get (fun _ => 0)
          (C d 0 (u ++ [DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint Y.over) q : Type)) s bs]) (DirectSum.of (fun q => (borelCohomology
            (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type)) 2 ξ)) := by
        have h := hg.2 d 0 (u ++ [DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint Y.over) q : Type)) s bs]) (DirectSum.of (fun q => (borelCohomology
          (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type)) 2 ξ)
        dsimp only at h
        rw [hψ0] at h
        have eL : (u ++ [DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint Y.over) q : Type)) s bs]) ++ [DirectSum.of (fun q =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type)) 2 ξ] = L1 := by
          simp [L1, List.append_assoc]
        rwa [eL] at h
      have hq0 : IsGeometricBorelDescendantValue Y L2.length d L2.get (fun _ => 0)
          (C d 0 (u ++ [DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint Y.over) q : Type)) 2 ξ]) (DirectSum.of (fun q => (borelCohomology
            (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type)) s bs)) := by
        have h := hg.2 d 0 (u ++ [DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint Y.over) q : Type)) 2 ξ]) (DirectSum.of (fun q => (borelCohomology
          (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type)) s bs)
        dsimp only at h
        rw [hψ0] at h
        have eL : (u ++ [DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint Y.over) q : Type)) 2 ξ]) ++ [DirectSum.of (fun q =>
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type)) s bs] = L2 := by
          simp [L2, List.append_assoc]
        rwa [eL] at h
      let i : Fin L1.length := ⟨u.length, by simp [L1]⟩
      let j : Fin L1.length := ⟨u.length + 1, by simp [L1]⟩
      let σ := Equiv.swap i j
      have hq : IsGeometricBorelDescendantValue Y L1.length d (fun t => L1.get (σ t)) (fun _ => 0)
          (C d 0 (u ++ [DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint Y.over) q : Type)) 2 ξ]) (DirectSum.of (fun q => (borelCohomology
            (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type)) s bs)) := by
        have hcast := IsGeometricBorelDescendantValue.cast_fin Y e d L2.get (fun _ => 0) _
          hq0
        have he : (fun t => L2.get (Fin.cast e.symm t)) = fun t => L1.get (σ t) := by
          funext t
          by_cases ht : t.val < u.length
          · have hσt : σ t = t := Equiv.swap_apply_of_ne_of_ne
              (fun h => by
                have hv : t.val = u.length := by rw [h]
                omega)
              (fun h => by
                have hv : t.val = u.length + 1 := by rw [h]
                omega)
            rw [hσt]
            simp only [Fin.val_cast, List.get_eq_getElem, L1, L2,
              List.getElem_append_left ht, List.getElem_append_left ht]
          · by_cases ht2 : t = i
            · subst ht2
              simp [σ, i, j, L1, L2, List.get_eq_getElem]
            · by_cases ht3 : t = j
              · subst ht3
                simp [σ, i, j, L1, L2, List.get_eq_getElem]
              · exfalso
                have hlt := t.isLt
                simp only [L1, List.length_append, List.length_cons, List.length_nil] at hlt
                have hii : i.val = u.length := rfl
                have hjj : j.val = u.length + 1 := rfl
                have h1 : t.val ≠ u.length := fun h => ht2 (Fin.ext h)
                have h2 : t.val ≠ u.length + 1 := fun h => ht3 (Fin.ext h)
                omega
        rwa [he] at hcast
      have hh : ∀ t : Fin L1.length, ∃ r, PureDegree r (L1.get t) ∧
          (t = i → r = s) ∧ (t = j → r = 2) := by
        intro t
        by_cases ht : t = i
        · subst ht
          refine ⟨s, ?_, fun _ => rfl, fun h => ?_⟩
          · have hgi : L1.get i = DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
                (ComplexPoint Y.over) q : Type)) s bs := by
              simp only [L1, i, List.get_eq_getElem, List.getElem_append_right (Nat.le_refl u.length), Nat.sub_self, List.getElem_cons_zero]
            rw [hgi]
            exact pureDegree_of_eq_of rfl
          · simp [i, j] at h
        · by_cases ht2 : t = j
          · subst ht2
            refine ⟨2, ?_, fun h => ?_, fun _ => rfl⟩
            · have hgj : L1.get j = DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
                  (ComplexPoint Y.over) q : Type)) 2 ξ := by
                simp only [L1, j, List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right u.length 1), Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
              rw [hgj]
              exact pureDegree_of_eq_of rfl
            · have : i ≠ j := by simp [i, j]
              exact absurd h.symm this
          · have hmem : L1.get t ∈ u := by
              have htlt : t.val < u.length := by
                have hlt := t.isLt
                simp only [L1, List.length_append, List.length_cons, List.length_nil] at hlt
                have h1 : t.val ≠ u.length := fun h => ht (Fin.ext h)
                have h2 : t.val ≠ u.length + 1 := fun h => ht2 (Fin.ext h)
                omega
              have hget : L1.get t = u.get ⟨t.val, htlt⟩ := by
                simp only [L1, List.get_eq_getElem, List.getElem_append_left htlt]
              rw [hget]
              exact List.get_mem u _
            obtain ⟨r, hr⟩ := hu _ hmem
            exact ⟨r, hr, fun e => (ht e).elim, fun e => (ht2 e).elim⟩
      choose r hr using hh
      have hr' : L1.get = fun t => DirectSum.of
          (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q))
          (r t) (L1.get t (r t)) := funext fun t => (hr t).1.eq_component
      rw [hr'] at hp hq
      have hs := geometricBorelDescendantValue_perm_unique Y borelLambda_aeval_punit_injective
        L1.length d σ r (fun t => L1.get t (r t)) (fun _ => 0) (fun _ => rfl) _ _
        (stage_perm_adjacent Y L1.length d i j rfl) hp hq
      have hsign : Polynomial.C ((bulkKoszulSign (fun t => (r t : ℤ)) σ : ℤ) : ℂ) = 1 := by
        rw [bulkKoszulSign_swap_adjacent _ i j rfl, (hr j).2.2 rfl,
          if_neg (fun h => by obtain ⟨k, hk⟩ := h.2; omega)]
        simp
      rw [hsign, one_mul] at hs
      exact hs.symm
    | add b1 b2 ih1 ih2 =>
      have e1 := correlator_slot_add_at Y C hg.2 borelLambda_aeval_punit_injective d 0 u
        [] b1 b2
      rw [e1, LinearMap.add_apply, ih1, ih2, map_add]
  · intro u v x y hx hy b
    have e1 := correlator_slot_add_at Y C hg.2 borelLambda_aeval_punit_injective d 0 u
      (v ++ [b]) x y
    have e2 := correlator_slot_add_at Y C hg.2 borelLambda_aeval_punit_injective d 0 u
      (v ++ [DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type))
        2 ξ]) x y
    simp only [List.append_assoc, List.cons_append] at e1 e2 hx hy ⊢
    rw [e1, e2, LinearMap.add_apply, LinearMap.add_apply, hx b, hy b]

/-- The divisor equation for primary equivariant invariants: a class of degree two can be removed,
and gives its degree on the curve class. -/
@[blueprint "HodgeAtoms.isGeometricBorelDescendantValue_divisor"]
theorem isGeometricBorelDescendantValue_divisor
    (actionY : IsRankOneTorusAction Y)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2) (l r : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (hn : d ≠ 0 ∨ 3 ≤ (l ++ r).length) (hne : (l ++ r) ≠ []) (p : Polynomial ℂ)
    (hp : IsGeometricBorelDescendantValue Y (l ++ r).length d (l ++ r).get (fun _ => 0) p) :
    let h : BorelCohomologyRing (ComplexPoint Y.over) ℂ := DirectSum.of
      (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type)) 2 ξ
    IsGeometricBorelDescendantValue Y (l ++ h :: r).length d (l ++ h :: r).get (fun _ => 0)
      (Polynomial.C (equivariantDegreeTwoCharacter Y ξ d) * p) := by
  show IsGeometricBorelDescendantValue Y (l ++ DirectSum.of (fun q => (borelCohomology
      (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type)) 2 ξ :: r).length d
    (l ++ DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type))
      2 ξ :: r).get (fun _ => 0) (Polynomial.C (equivariantDegreeTwoCharacter Y ξ d) * p)
  obtain ⟨⟨N, basis, degree, _hunit, hdeg⟩, ⟨B, C, hg⟩⟩ :=
    geometricBorelFundamentalSolutionRealization Y actionY
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  have hval : ∀ (xs : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ)) (b : BorelCohomologyRing (ComplexPoint Y.over) ℂ), IsGeometricBorelDescendantValue Y
      (xs ++ [b]).length d (xs ++ [b]).get (fun _ => 0) (C d 0 xs b) := by
    intro xs b
    have h := hg.2 d 0 xs b
    have hψ0 : (fun i : Fin (xs ++ [b]).length => if i.val = xs.length then (0 : ℕ) else 0) =
        (fun _ => (0 : ℕ)) :=
      funext fun i => by split_ifs <;> rfl
    dsimp only at h
    rwa [hψ0] at h
  have huniq : ∀ {n : ℕ} {v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ} {p q : Polynomial ℂ},
      IsGeometricBorelDescendantValue Y n d v (fun _ => 0) p →
      IsGeometricBorelDescendantValue Y n d v (fun _ => 0) q → p = q :=
    fun hp hq => geometricBorelDescendantValue_unique Y borelLambda_aeval_punit_injective
      _ d _ _ _ _ hp hq
  have hdiv : ∀ (u v : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ)) (b : BorelCohomologyRing (ComplexPoint Y.over) ℂ), d ≠ 0 ∨ 3 ≤ (u ++ v).length →
      C d 0 (u ++ DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint Y.over) q : Type)) 2 ξ :: v) b =
        Polynomial.C (equivariantDegreeTwoCharacter Y ξ d) * C d 0 (u ++ v) b := by
    intro u v b hn'
    exact geometricBorelDivisor_general Y N basis degree hdeg B C hg d ξ u v hn' b
  have hdivhead : ∀ (u v : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ)) (b : BorelCohomologyRing (ComplexPoint Y.over) ℂ), d ≠ 0 ∨ 2 ≤ (u ++ v).length →
      C d 0 (u ++ DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint Y.over) q : Type)) 2 ξ :: v) b =
        Polynomial.C (equivariantDegreeTwoCharacter Y ξ d) * C d 0 (u ++ v) b := by
    intro u v b hn'
    have hmove := geometricBorelCorrelator_move_two_left Y ξ B C hg d u [] v b
    simp only [List.nil_append] at hmove
    have hstable := geometricBorelDivisor_stable Y N basis degree hdeg B C hg d ξ (u ++ v) hn'
    rw [hmove]
    have := LinearMap.congr_fun hstable b
    rwa [LinearMap.smul_apply, smul_eq_mul] at this
  have hdecomp : ∀ (w : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ)), w ≠ [] →
      ∃ w' b, w = w' ++ [b] := by
    intro w
    induction w with
    | nil => intro h; exact (h rfl).elim
    | cons z w ih =>
      intro _
      cases w with
      | nil => exact ⟨[], z, rfl⟩
      | cons z2 w =>
        obtain ⟨w', b, hb⟩ := ih (by simp)
        exact ⟨z :: w', b, by simp [hb]⟩
  by_cases hr : r = []
  · subst hr
    have hp' : IsGeometricBorelDescendantValue Y l.length d l.get (fun _ => 0) p := by
      have hcast := IsGeometricBorelDescendantValue.cast_fin Y
        (show (l ++ []).length = l.length by simp) d _ _ _ hp
      convert hcast using 2
      rename_i i
      simp [List.get_eq_getElem, List.getElem_append_left i.isLt]
    obtain ⟨l', b, hl⟩ : ∃ l' b, l = l' ++ [b] := by
      have : l ≠ [] := by
        intro h0
        exact hne (by simp [h0])
      obtain ⟨l', b, hb⟩ := hdecomp l this
      exact ⟨l', b, hb⟩
    have hprep : C d 0 l' b = p := by
      have h1 := hval l' b
      have eM : l' ++ [b] = l := hl.symm
      rw [eM] at h1
      exact huniq h1 hp'
    have hmain : C d 0 (l' ++ [b]) (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint Y.over) q : Type)) 2 ξ) =
        Polynomial.C (equivariantDegreeTwoCharacter Y ξ d) * p := by
      rw [geometricBorelCorrelator_last_swap_two Y ξ B C hg d l' b, ← hprep]
      by_cases hn' : d ≠ 0 ∨ 3 ≤ (l' ++ []).length
      · have h := hdiv l' [] b hn'
        simpa using h
      · have hn2 : 2 ≤ (l' ++ []).length := by
          simp only [List.append_nil] at hn' ⊢
          push_neg at hn'
          have h3 := hn.resolve_left (fun hd => hd hn'.1)
          simp only [List.append_nil, hl, List.length_append, List.length_cons,
            List.length_nil] at h3
          omega
        have h := hdivhead l' [] b (Or.inr hn2)
        simpa using h
    have hrep := hval (l' ++ [b]) (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) q : Type)) 2 ξ)
    have eL : (l' ++ [b]) ++ [DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint Y.over) q : Type)) 2 ξ] =
        l ++ DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type))
          2 ξ :: [] := by simp [hl, List.append_assoc]
    rw [eL] at hrep
    rwa [hmain] at hrep
  · obtain ⟨r', b, hr'⟩ : ∃ r' b, r = r' ++ [b] := hdecomp r hr
    subst hr'
    have hprep : C d 0 (l ++ r') b = p := by
      have h1 := hval (l ++ r') b
      have eM : (l ++ r') ++ [b] = l ++ (r' ++ [b]) := by simp [List.append_assoc]
      rw [eM] at h1
      exact huniq h1 hp
    have hmain : C d 0 (l ++ DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint Y.over) q : Type)) 2 ξ :: r') b =
        Polynomial.C (equivariantDegreeTwoCharacter Y ξ d) * p := by
      rw [← hprep]
      by_cases hn' : d ≠ 0 ∨ 3 ≤ (l ++ r').length
      · exact hdiv l r' b hn'
      · have hn2 : 2 ≤ (l ++ r').length := by
          push_neg at hn'
          have h3 := hn.resolve_left (fun hd => hd hn'.1)
          simp only [List.length_append, List.length_cons, List.length_nil] at h3 ⊢ hn'
          omega
        exact hdivhead l r' b (Or.inr hn2)
    have hrep := hval (l ++ DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) q : Type)) 2 ξ :: r') b
    have eL : (l ++ DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint Y.over) q : Type)) 2 ξ :: r') ++ [b] =
        l ++ DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q : Type))
          2 ξ :: (r' ++ [b]) := by simp [List.append_assoc]
    rw [eL] at hrep
    rwa [hmain] at hrep

variable (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
  [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
  (action : IsLoopTorusAction V)

local notation "H₂[" V "]" => torusBorelCohomology Bool (ComplexPoint (V).over)
local notation "GW[" V ", " a "]" => fun (δ : effectiveNumericalCurveClasses (V).structureMap)
  (v : List H₂[V]) => torusGromovWitten V a v.length δ v.get

/-- The divisor equation for the invariants of the rank-two torus: a class of degree two can be
removed, and gives its ordinary degree on the curve class. -/
@[blueprint "HodgeAtoms.torusGromovWitten_list_divisor"]
theorem torusGromovWitten_list_divisor (δ : effectiveNumericalCurveClasses V.structureMap)
    (h : H₂[V]) (hh : h ∈ torusBorelDegree Bool (ComplexPoint V.over) 2) (c : ℂ)
    (hc : ∀ a b : ℤ,
      letI := loopCocharacterAction a b (ComplexPoint V.over)
      letI := loopCocharacterAction_continuousSMul a b (ComplexPoint V.over)
      equivariantDegreeTwoCharacter V
        (torusBorelOneParameterRestriction a b (ComplexPoint V.over) h 2) δ = c)
    (l r : List H₂[V]) (hn : δ ≠ 0 ∨ 3 ≤ (l ++ r).length) (hne : (l ++ r) ≠ []) :
    GW[V, action] δ (l ++ h :: r) = MvPolynomial.C c * GW[V, action] δ (l ++ r) := by
  apply torusGromovWitten_eq_of_value V action
  rw [isTorusGromovWittenValue_iff]
  intro a b
  letI : ModObj (T₁).X V.over :=
    Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom V.over
  letI := loopCocharacterAction a b (ComplexPoint V.over)
  letI := loopCocharacterAction_continuousSMul a b (ComplexPoint V.over)
  have hGW : IsTorusGromovWittenValue V (l ++ r).length δ (l ++ r).get
      (torusGromovWitten V action (l ++ r).length δ (l ++ r).get) :=
    isTorusGromovWittenValue_torusGromovWitten V action _ δ _
  have hp0 := (isTorusGromovWittenValue_iff V (l ++ r).length δ (l ++ r).get _).mp hGW a b
  have hrestrh : torusBorelOneParameterRestriction a b (ComplexPoint V.over) h =
      DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint V.over) q : Type)) 2
        ((torusBorelOneParameterRestriction a b (ComplexPoint V.over) h) 2) := by
    have hmem := torusBorelOneParameterRestriction_mem_degree a b (ComplexPoint V.over) 2 h hh
    apply DirectSum.ext
    intro q
    by_cases hq : q = 2
    · subst hq
      simp
    · rw [DirectSum.of_eq_of_ne _ _ _ hq]
      by_contra hne0
      exact hq (hmem q hne0)
  have hp1 : IsGeometricBorelDescendantValue V
      ((l.map (torusBorelOneParameterRestriction a b (ComplexPoint V.over)) ++
        r.map (torusBorelOneParameterRestriction a b (ComplexPoint V.over))).length) δ
      ((l.map (torusBorelOneParameterRestriction a b (ComplexPoint V.over)) ++
        r.map (torusBorelOneParameterRestriction a b (ComplexPoint V.over))).get)
      (fun _ => 0)
      (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
        else Polynomial.C (b : ℂ) * Polynomial.X)
        (torusGromovWitten V action (l ++ r).length δ (l ++ r).get)) := by
    have hlen : (l.map (torusBorelOneParameterRestriction a b (ComplexPoint V.over)) ++
        r.map (torusBorelOneParameterRestriction a b (ComplexPoint V.over))).length =
        (l ++ r).length := by simp
    have hcast := IsGeometricBorelDescendantValue.cast_fin V hlen.symm δ _ (fun _ => 0) _ hp0
    have he : (fun i => (fun j => torusBorelOneParameterRestriction a b (ComplexPoint V.over)
        ((l ++ r).get j)) (Fin.cast hlen i)) =
        (l.map (torusBorelOneParameterRestriction a b (ComplexPoint V.over)) ++
          r.map (torusBorelOneParameterRestriction a b (ComplexPoint V.over))).get := by
      funext i
      simp only [Fin.val_cast, List.get_eq_getElem, ← List.map_append, List.getElem_map]
    rwa [he] at hcast
  have hdesc := isGeometricBorelDescendantValue_divisor V
    (isLoopTorusAction_restrict V action a b) δ
    ((torusBorelOneParameterRestriction a b (ComplexPoint V.over) h) 2)
    (l.map (torusBorelOneParameterRestriction a b (ComplexPoint V.over)))
    (r.map (torusBorelOneParameterRestriction a b (ComplexPoint V.over)))
    (by simpa using hn) (by simpa using hne)
    (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
      else Polynomial.C (b : ℂ) * Polynomial.X)
      (torusGromovWitten V action (l ++ r).length δ (l ++ r).get)) hp1
  rw [hc a b] at hdesc
  have hlen2 : (l.map (torusBorelOneParameterRestriction a b (ComplexPoint V.over)) ++
      DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint V.over) q : Type)) 2
        ((torusBorelOneParameterRestriction a b (ComplexPoint V.over) h) 2) ::
      r.map (torusBorelOneParameterRestriction a b (ComplexPoint V.over))).length =
      (l ++ h :: r).length := by simp
  have hcast := IsGeometricBorelDescendantValue.cast_fin V hlen2 δ _ (fun _ => 0) _ hdesc
  have he : (fun i => (l.map (torusBorelOneParameterRestriction a b (ComplexPoint V.over)) ++
      DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint V.over) q : Type)) 2
        ((torusBorelOneParameterRestriction a b (ComplexPoint V.over) h) 2) ::
      r.map (torusBorelOneParameterRestriction a b (ComplexPoint V.over))).get
      (Fin.cast hlen2.symm i)) =
      (fun i => torusBorelOneParameterRestriction a b (ComplexPoint V.over) ((l ++ h :: r).get i)) := by
    funext i
    by_cases h1 : i.val < l.length
    · simp only [Fin.val_cast, List.get_eq_getElem,
        List.getElem_append_left h1,
        List.getElem_append_left (show i.val < (l.map (torusBorelOneParameterRestriction a b
          (ComplexPoint V.over))).length by simpa using h1), List.getElem_map]
    · by_cases h2 : i.val = l.length
      · simp only [Fin.val_cast, List.get_eq_getElem, h2,
          List.getElem_append_right (show (l.map (torusBorelOneParameterRestriction a b
            (ComplexPoint V.over))).length ≤ l.length by simp),
          List.getElem_append_right (Nat.le_refl l.length),
          List.length_map, Nat.sub_self, List.getElem_cons_zero]
        rw [hrestrh]
        simp
      · have h3 : l.length + 1 ≤ i.val := by omega
        have hne0 : i.val - l.length ≠ 0 := by omega
        simp only [Fin.val_cast, List.get_eq_getElem,
          List.getElem_append_right (show (l.map (torusBorelOneParameterRestriction a b
            (ComplexPoint V.over))).length ≤ i.val by simp only [List.length_map]; omega),
          List.getElem_append_right (show l.length ≤ i.val by omega),
          List.length_map, List.getElem_map, List.getElem_cons, dite_eq_right hne0]
  rw [he] at hcast
  have hpoly : (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
      else Polynomial.C (b : ℂ) * Polynomial.X)
      (MvPolynomial.C c * torusGromovWitten V action (l ++ r).length δ (l ++ r).get)) =
      Polynomial.C c * (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) *
        Polynomial.X else Polynomial.C (b : ℂ) * Polynomial.X)
        (torusGromovWitten V action (l ++ r).length δ (l ++ r).get)) := by
    simp [map_mul]
  rwa [hpoly]

end HodgeAtoms

