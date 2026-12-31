module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.predicate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_wdvv_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_wdvv_compatible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_character.stage.api
import HodgeAtoms.Nodes.def.iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.def.iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_stability_public.padNonzero.api
import HodgeAtoms.Nodes.def.iritani.master_equivariant_numerical_group.api
public import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api
public import HodgeAtoms.Nodes.def.iritani.torus_borel_cohomology.grading
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.unit_stage
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_fibre_integration.pairing_component.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_glue
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree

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
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)


/-- A one-parameter restriction gives the same class on the ordinary fibre in every degree. -/
theorem torusWDVV_restrict (d : ℕ) (a b : ℤ) (X : Type) [TopologicalSpace X]
    [MulAction (Bool → ℂˣ) X] [ContinuousSMul (Bool → ℂˣ) X]
    (z : torusBorelCohomology Bool X) (u : TorusVectors Bool d)
    (l : TopCat.of X ⟶ torusBorelApproximation Bool X d)
    (hl : ∀ y : X, l y = TauCeti.BalancedProduct.mk (Bool → ℂˣ) u y) :
    letI := loopCocharacterAction a b X
    letI := loopCocharacterAction_continuousSMul a b X
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelFibreInclusion X d) d).hom (torusBorelOneParameterRestriction a b X z d) =
    (ordinaryCohomologyPullback ℂ l.hom (z.val d)) d := by
  letI := loopCocharacterAction a b X
  letI := loopCocharacterAction_continuousSMul a b X
  letI := unitTorusAction X
  letI : ContinuousSMul (Unit → ℂˣ) X :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  let v : TorusVectors Unit d := fun _ =>
    ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (d + 1) → ℂ); simp⟩
  let j : TopCat.of X ⟶ torusBorelApproximation Unit X d :=
    TopCat.ofHom ⟨fun y => TauCeti.BalancedProduct.mk (Unit → ℂˣ) v y, continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩
  have hj : j ≫ unitTorusBorelMap X d = borelFibreInclusion X d := by
    ext y
    rw [borelFibreInclusion_apply]
    exact unitTorusBorelMap_mk X d v y
  have e := torusBorelPullback_fibre
    ((loopCocharacter a b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
    ((loopCocharacter_continuous a b).comp (continuous_apply ())) (ContinuousMap.id X)
    (fun _ _ => rfl) z v u j l (fun _ => rfl) hl
  have h := unitTorusBorelComparison_stage X d (torusBorelOneParameterRestriction a b X z)
  rw [torusBorelOneParameterRestriction_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply] at h
  rw [h, ← ordinaryCohomologyPullback_comp_stage, hj] at e
  rw [← e, ordinaryCohomologyPullback_apply, borelStageRestriction_self_component,
    torusBorelOneParameterRestriction_apply]
  rfl


/-- Every ordinary class of degree d lifts to a pure rank-two class restricting
to it on the fibre of every one-parameter subgroup. -/
theorem torusWDVV_lift (V : SmoothProjectiveComplexVariety)
    [ModObj (T₂).X V.over] [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) (d : ℕ)
    (y : (TopCat.of (ComplexPoint V.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d) :
    let X := ComplexPoint V.over
    ∃ z : torusBorelCohomology Bool X, z ∈ torusBorelDegree Bool X (d : ℤ) ∧
      ∀ a b : ℤ, letI := loopCocharacterAction a b X
                 letI := loopCocharacterAction_continuousSMul a b X
                 borelStageRes X d d (torusBorelOneParameterRestriction a b X z d) = y := by
  intro X
  let v (n : ℕ) : TorusVectors Bool n := fun _ =>
    ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (n + 1) → ℂ); simp⟩
  let j (n : ℕ) : TopCat.of X ⟶ torusBorelApproximation Bool X n :=
    TopCat.ofHom ⟨fun x => TauCeti.BalancedProduct.mk (Bool → ℂˣ) (v n) x,
      continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩
  have hj {n m : ℕ} (h : n ≤ m) : j n ≫ torusBorelInclusion Bool X h = j m := by
    ext x
    refine (torusBorelInclusion_mk h (v n) x).trans ?_
    change TauCeti.BalancedProduct.mk (Bool → ℂˣ) _ x = TauCeti.BalancedProduct.mk (Bool → ℂˣ) (v m) x
    congr 1
    funext i
    apply Subtype.ext
    funext r
    rw [padNonzero_apply]
    by_cases hr : r = 0
    · subst r; simp [v]
    · have hne : r.val ≠ 0 := fun e => hr (Fin.ext e)
      split_ifs with h
      · have h' : (⟨r.val,h⟩ : Fin (n+1)) ≠ 0 := fun e => hne (congrArg Fin.val e)
        simp [v, Pi.single_eq_of_ne, h', hr]
      · simp [v, Pi.single_eq_of_ne, hr]
  obtain ⟨x,hx,hy⟩ := compatibleCohomologyLift (torusBorelApproximation Bool X) (TopCat.of X)
    (fun h => torusBorelInclusion Bool X h) j (fun h g => torusBorelInclusion_comp h g)
    hj d y (fun n => torusBorelApproximation_fibre_surjective V action n d y)
  let z : ∀ n, OrdinaryCohomologyRing (torusBorelApproximation Bool X n) ℂ :=
    fun n => DirectSum.of _ d (x n)
  have off (n k : ℕ) (h : k ≠ d) : z n k = 0 := DirectSum.of_eq_of_ne _ _ _ h
  have on (n : ℕ) : z n d = x n := DirectSum.of_eq_same _ _
  have hz : z ∈ torusBorelCohomology Bool X := by
    refine (mem_torusBorelCohomology_iff z).mpr ⟨?_,d,fun n k hk => off n k (by omega)⟩
    intro n m h
    apply DFinsupp.ext
    intro k
    rw [ordinaryCohomologyPullback_apply]
    by_cases he : k = d
    · subst k; rw [on, on]; exact hx h
    · rw [off m k he, map_zero, off n k he]
  refine ⟨⟨z,hz⟩,(torusBorelDegree_mem_iff _ _).mpr (fun n k hk => off n k (by omega)),?_⟩
  intro a b
  erw [borelStageRes_apply, torusWDVV_restrict d a b X _ (v d) (j d) (fun _ => rfl),
    ordinaryCohomologyPullback_apply]
  rw [show (⟨z,hz⟩ : torusBorelCohomology Bool X).val d d = x d from on d]
  exact hy d

end HodgeAtoms
