module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.prod_rational_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.pi_rational_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv.api

@[expose] public section

open scoped TensorProduct

universe u v

namespace HodgeAtoms

/-- Under scalar extension of the direct-sum decomposition, the real Hodge circle acts on
each Tate-twisted summand by the original circle action. -/
@[blueprint "circle_action_prod_pi_twists"]
theorem circleActionProdPiTwists
    {A : Type u} [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
    {B : Type v} [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
    (DA : RationalHodgeStructure A) (DB : RationalHodgeStructure B)
    {m : ℕ} (twist : Fin m → ℤ) (z : Circle) :
    let e := (TensorProduct.prodRight ℚ ℝ ℝ A (Fin m → B)).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl ℝ (ℝ ⊗[ℚ] A))
        (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin m => B)))
    CircleAction.circle_action
        (prodRationalHodgeStructure DA
          (piRationalHodgeStructure fun i => TwistInvariance.tateTwist DB (twist i))) z =
      e.trans (((CircleAction.circle_action DA z).prodCongr
        (LinearEquiv.piCongrRight fun _ => CircleAction.circle_action DB z)).trans e.symm) := by
  intro e
  let DT : Fin m → RationalHodgeStructure B := fun i => TwistInvariance.tateTwist DB (twist i)
  let DPI : RationalHodgeStructure (Fin m → B) := piRationalHodgeStructure DT
  let D : RationalHodgeStructure (A × (Fin m → B)) := prodRationalHodgeStructure DA DPI
  let eC : (ℂ ⊗[ℚ] (A × (Fin m → B))) ≃ₗ[ℂ] (ℂ ⊗[ℚ] A) × (Fin m → ℂ ⊗[ℚ] B) :=
    (TensorProduct.prodRight ℚ ℂ ℂ A (Fin m → B)).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl ℂ (ℂ ⊗[ℚ] A))
        (TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin m => B)))
  have hcompat : ∀ x : ℝ ⊗[ℚ] (A × (Fin m → B)),
      eC (CircleAction.rationalRealFormEquiv (A × (Fin m → B)) x : ℂ ⊗[ℚ] (A × (Fin m → B))) =
        ((CircleAction.rationalRealFormEquiv A (e x).1 : ℂ ⊗[ℚ] A),
          fun i => (CircleAction.rationalRealFormEquiv B ((e x).2 i) : ℂ ⊗[ℚ] B)) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r ab =>
      rcases ab with ⟨a, f⟩
      simp only [e, eC, CircleAction.rationalRealFormEquiv_tmul, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
        TensorProduct.prodRight_tmul, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    | add x y hx hy =>
      rw [map_add, Submodule.coe_add, map_add, hx, hy, map_add]
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp only [Prod.fst_add, map_add, Submodule.coe_add]
      · simp only [Prod.snd_add, Pi.add_apply, map_add, Submodule.coe_add]
  have hweight : ∀ w : ℂ ⊗[ℚ] (A × (Fin m → B)),
      eC (D.complexWeightAction z w) =
        (DA.complexWeightAction z (eC w).1,
          fun i => DB.complexWeightAction z ((eC w).2 i)) := by
    intro w
    have hw : w ∈ ⨆ pq, D.piece pq := by
      rw [D.isInternal.submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction D.piece
      (motive := fun w =>
        eC (D.complexWeightAction z w) =
          (DA.complexWeightAction z (eC w).1,
            fun i => DB.complexWeightAction z ((eC w).2 i)))
      hw (fun pq w hw => ?_)
        (by simp only [map_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]; rfl)
        (fun u v hu hv => ?_)
    · have hA : (eC w).1 ∈ DA.piece pq := hw.1
      have hB : ∀ i : Fin m, (eC w).2 i ∈ DB.piece (pq.1 + twist i, pq.2 + twist i) := fun i =>
        hw.2 i (Set.mem_univ i)
      rw [CircleAction.Bigrading.complexWeightAction_apply_of_mem D z hw, map_smul,
        CircleAction.Bigrading.complexWeightAction_apply_of_mem DA z hA]
      refine Prod.ext rfl ?_
      funext i
      dsimp only
      rw [CircleAction.Bigrading.complexWeightAction_apply_of_mem DB z (hB i)]
      have hexp : pq.1 + twist i - (pq.2 + twist i) = pq.1 - pq.2 := by omega
      rw [hexp]
      rfl
    · rw [map_add, map_add, hu, hv, map_add]
      refine Prod.ext (by simp) (funext fun i => by simp)
  refine LinearEquiv.ext fun x => ?_
  apply (CircleAction.rationalRealFormEquiv (A × (Fin m → B))).injective
  apply Subtype.ext
  apply eC.injective
  change eC (CircleAction.rationalRealFormEquiv (A × (Fin m → B))
      (CircleAction.circle_action D z x) : ℂ ⊗[ℚ] (A × (Fin m → B))) =
    eC (CircleAction.rationalRealFormEquiv (A × (Fin m → B))
      (e.symm ((CircleAction.circle_action DA z (e x).1),
        fun i => CircleAction.circle_action DB z ((e x).2 i))) : ℂ ⊗[ℚ] (A × (Fin m → B)))
  rw [CircleAction.circle_action_apply, hweight, hcompat, hcompat, e.apply_symm_apply]
  refine Prod.ext (CircleAction.circle_action_apply DA z (e x).1).symm ?_
  funext i
  exact (CircleAction.circle_action_apply DB z ((e x).2 i)).symm

end HodgeAtoms
