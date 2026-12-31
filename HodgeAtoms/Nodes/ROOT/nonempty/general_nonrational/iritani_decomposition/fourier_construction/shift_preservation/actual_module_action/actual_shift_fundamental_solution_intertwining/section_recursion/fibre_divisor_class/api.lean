module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.insertion_divisor
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_character.stage.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.unit_stage
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.borel_independent.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.borel_independent
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_fibre_integration.pairing_component.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.section.api
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_character.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_character.vector.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_divisor_stage.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
set_option quotPrecheck false
local notation "U" => PUnit.{1}
local notation "V[" n "]" => (Units.nonZeroSubMul ℂ (Fin ((n) + 1) → ℂ) : Type)
local notation "mk[" ι "]" => TauCeti.BalancedProduct.mk (ι → ℂˣ)
attribute [local instance high] SubMulAction.mulAction seidelBulkVectorSMul

theorem seidelFibreStageCompare {n : ℕ} (hn : 1 ≤ n)
    (ψ : C(SeidelVector,V[n])) (hψ : ∀ (s : ℂˣ) (v : SeidelVector), ψ (s • v) = s • ψ v) :
    letI : MulAction ℂˣ U := PUnit.mulAction
    letI : ContinuousSMul ℂˣ U := ⟨continuous_const⟩
    letI := unitTorusAction U
    letI : ContinuousSMul (Unit → ℂˣ) U := ⟨continuous_const⟩
    ∃ g : torusBorelApproximation Unit U 1 ⟶ torusBorelApproximation Unit U n,
      (∀ v : SeidelVector, g (mk[Unit] (show TorusVectors Unit 1 from fun _ => v) PUnit.unit) =
        mk[Unit] (show TorusVectors Unit n from fun _ => ψ v) PUnit.unit) ∧
      ∀ z : torusBorelCohomology Unit U, ordinaryCohomologyPullback ℂ g.hom (z.val n) =
        (torusBorelPullback (MonoidHom.id (Unit → ℂˣ)) continuous_id (ContinuousMap.id U)
          (fun _ _ => rfl) z).val 1 := by
  letI : MulAction ℂˣ U := PUnit.mulAction
  letI : ContinuousSMul ℂˣ U := ⟨continuous_const⟩
  letI := unitTorusAction U
  letI : ContinuousSMul (Unit → ℂˣ) U := ⟨continuous_const⟩
  let e : C(TorusVectors Unit 1, TorusVectors Unit n) :=
    ⟨fun x i => ψ (x i), continuous_pi fun i => ψ.continuous.comp (continuous_apply i)⟩
  have he : ∀ (t : Unit → ℂˣ) v, e (t • v) = (MonoidHom.id (Unit → ℂˣ)) t • e v :=
    fun t v => funext fun i => hψ (t i) (v i)
  refine ⟨torusBorelDescend (MonoidHom.id (Unit → ℂˣ)) e he (ContinuousMap.id U) (fun _ _ => rfl),
    fun v => ?_, fun z => (torusBorelPullback_val_of_larger _ continuous_id _ _ hn e he z).symm⟩
  erw [torusBorelDescend_mk]
  <;> rfl

theorem seidelFibreDivisorClass {k : ℤ}
    {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)
    (φ : C(SeidelVector, V[2]))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector), φ (s • v) = s • φ v)
    (a b : ℤ) :
    letI : MulAction ℂˣ U := PUnit.mulAction
    letI : ContinuousSMul ℂˣ U := ⟨continuous_const⟩
    ∀ (p : TopCat.of (ComplexPoint E.variety.over) ⟶ borelApproximation U 2)
    (hp : ∀ v y, p (E.points (seidelMk k v y)) = TauCeti.BalancedProduct.mk ℂˣ (φ v) PUnit.unit),
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    letI := loopCocharacterAction a b (ComplexPoint E.variety.over)
    letI := loopCocharacterAction_continuousSMul a b (ComplexPoint E.variety.over)
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelFibreInclusion (ComplexPoint E.variety.over) 2) 2).hom
      (torusBorelOneParameterRestriction a b (ComplexPoint E.variety.over)
        (E.classes (seidelGysinZero k (ComplexPoint Y.over) 1)) 2) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        p 2).hom (borelLambda U ℂ 2) := by
  letI : MulAction ℂˣ U := PUnit.mulAction
  letI : ContinuousSMul ℂˣ U := ⟨continuous_const⟩
  intro p hp
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  letI := loopCocharacterAction a b (ComplexPoint E.variety.over)
  letI := loopCocharacterAction_continuousSMul a b (ComplexPoint E.variety.over)
  let X := ComplexPoint E.variety.over
  let F := ComplexPoint Y.over
  let z := seidelGysinZero k F 1
  let u : TorusVectors Bool 0 := fun _ =>
    ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (0 + 1) → ℂ); simp⟩
  let v : TorusVectors Bool 2 := fun i => padNonzero (show 0 ≤ 2 by decide) (u i)
  let j : TopCat.of X ⟶ torusBorelApproximation Bool X 2 :=
    TopCat.ofHom ⟨fun y => TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y, continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩
  let l : TopCat.of X ⟶ torusBorelApproximation Bool (SeidelSpace k F) 0 :=
    TopCat.ofHom ⟨fun y => TauCeti.BalancedProduct.mk (Bool → ℂˣ) u (E.points.symm y),
      continuous_quotient_mk'.comp (continuous_const.prodMk E.points.symm.continuous)⟩
  let i := torusBorelInclusion Bool (SeidelSpace k F) (show 0 ≤ 2 by decide)
  letI := seidelSpaceAction_continuousSMul k F
  have e := torusBorelPullback_fibre (MonoidHom.id (Bool → ℂˣ)) continuous_id
    (show C(X,SeidelSpace k F) from ⟨E.points.symm, E.points.symm.continuous⟩)
    (fun t y => E.points.symm_apply_apply (t • E.points.symm y)) z v v j (l ≫ i)
    (fun _ => rfl) (fun y => torusBorelInclusion_mk _ u (E.points.symm y))
  rw [ordinaryCohomologyPullback_comp_stage, torusBorelCohomology_pullback_inclusion] at e
  refine (seidelOneParameter_fibre a b X (E.classes z) v j (fun _ => rfl)).trans ?_
  rw [E.classes_apply, e]
  letI : MulAction ℂˣ U := PUnit.mulAction
  letI : ContinuousSMul ℂˣ U := ⟨continuous_const⟩
  letI := unitTorusAction U
  letI : ContinuousSMul (Unit → ℂˣ) U := ⟨continuous_const⟩
  obtain ⟨ψ,hψ,g,hg,eg⟩ := seidelGysinZero_stage k F u
  obtain ⟨g₁,h₁,e₁⟩ := seidelFibreStageCompare le_rfl ψ hψ
  obtain ⟨g₂,h₂,e₂⟩ := seidelFibreStageCompare (by decide : 1 ≤ 2) φ hφ
  let q : SeidelSpace k F → torusBorelApproximation Unit U 1 :=
    Quotient.lift (fun z : SeidelVector × F =>
      mk[Unit] (show TorusVectors Unit 1 from fun _ => z.1) PUnit.unit) (by
        rintro ⟨x,a⟩ ⟨y,b⟩ ⟨s,hs⟩
        obtain rfl : s • y = x := congrArg Prod.fst hs
        exact Quotient.sound ⟨fun _ : Unit => s, rfl⟩)
  have cq : Continuous q := by
    have hq : Topology.IsQuotientMap (fun z : SeidelVector × F => seidelMk k z.1 z.2) :=
      isQuotientMap_quotient_mk'
    apply hq.continuous_iff.mpr
    change Continuous (fun z : SeidelVector × F =>
      mk[Unit] (show TorusVectors Unit 1 from fun _ => z.1) PUnit.unit)
    exact continuous_quotient_mk'.comp ((continuous_pi fun _ : Unit => continuous_fst).prodMk continuous_const)
  let r : TopCat.of X ⟶ torusBorelApproximation Unit U 1 :=
    TopCat.ofHom ⟨fun y => q (E.points.symm y), cq.comp E.points.symm.continuous⟩
  have hrg : l ≫ g = r ≫ g₁ := by
    ext y
    obtain ⟨w,rfl⟩ := E.points.surjective y
    obtain ⟨v,x,rfl⟩ := seidelSpace_exists_mk k F w
    change g (mk[Bool] u (E.points.symm (E.points (seidelMk k v x)))) =
      g₁ (q (E.points.symm (E.points (seidelMk k v x))))
    rw [E.points.symm_apply_apply,hg]
    exact (h₁ v).symm
  have hrp : (r ≫ g₂) ≫ unitTorusBorelMap U 2 = p := by
    ext y
    obtain ⟨w,rfl⟩ := E.points.surjective y
    obtain ⟨v,x,rfl⟩ := seidelSpace_exists_mk k F w
    change (unitTorusBorelMap U 2).hom (g₂ (q (E.points.symm (E.points (seidelMk k v x))))) = _
    rw [E.points.symm_apply_apply, hp]
    change (unitTorusBorelMap U 2).hom (g₂ (mk[Unit] (show TorusVectors Unit 1 from fun _ => v) PUnit.unit)) = _
    rw [h₂,unitTorusBorelMap_mk]
  unfold z
  let d := (unitTorusBorelComparison_existsUnique U).choose (borelLambda U ℂ)
  rw [eg, ← ordinaryCohomologyPullback_comp_stage, hrg, ordinaryCohomologyPullback_comp_stage,
    (e₁ d).trans (e₂ d).symm, ← ordinaryCohomologyPullback_comp_stage]
  unfold d
  rw [unitTorusBorelComparison_stage, ← ordinaryCohomologyPullback_comp_stage, hrp,
    Stack.ordinaryCohomologyPullback_apply, borelStageRestriction_self_component]

end HodgeAtoms
