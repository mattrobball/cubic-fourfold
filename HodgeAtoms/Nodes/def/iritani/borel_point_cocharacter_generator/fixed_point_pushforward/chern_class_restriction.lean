module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import Mathlib.Topology.VectorBundle.Constructions

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.borel_associated_pullback_euler

import TauCeti.Topology.FiberBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.isomorphic_lines_first_chern_eq

public noncomputable section

open CategoryTheory AlgebraicTopology Bundle
open scoped Bundle

namespace HodgeAtoms

/-- Restricting the weight-one equivariant first Chern class of `Y` along the Borel map of a
`ℂˣ`-fixed point gives the weight-one equivariant first Chern class of the point. -/
@[blueprint "HodgeAtoms.fixedPoint_equivariantFirstChernClass_restriction"]
theorem fixedPoint_equivariantFirstChernClass_restriction :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    ∀ (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      (p : Y) (hp : ∀ u : ℂˣ, u • p = p)
      (hρ_one : ∀ (y : Y) (v : ℂ),
        (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
          TotalSpace ℂ (fun _ : Y => ℂ)) = ⟨y, v⟩)
      (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : ℂ),
        (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
          TotalSpace ℂ (fun _ : Y => ℂ)) =
          ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
            ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
      (hρ_cont : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : Y => ℂ) =>
        (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
          TotalSpace ℂ (fun _ : Y => ℂ))))
      (hρ_one₀ : ∀ (y : PUnit.{1}) (v : ℂ),
        (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
          TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) = ⟨y, v⟩)
      (hρ_mul₀ : ∀ (s t : ℂˣ) (y : PUnit.{1}) (v : ℂ),
        (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
          TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) =
          ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
            ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
      (hρ_cont₀ : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
        (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
          TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)))),
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} p)
            (fun u _ => (hp u).symm) 2).op).hom
          (equivariantFirstChernClass Y (fun _ => ℂ)
            (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one hρ_mul hρ_cont) =
        equivariantFirstChernClass PUnit.{1} (fun _ => ℂ)
          (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one₀ hρ_mul₀ hρ_cont₀ := by
  intro Y _ _ _ p hp hρ_one hρ_mul hρ_cont hρ_one₀ hρ_mul₀ hρ_cont₀
  let f : C(PUnit.{1}, Y) := ContinuousMap.const PUnit.{1} p
  have hf : ∀ (t : ℂˣ) (y : PUnit.{1}), f (t • y) = t • f y :=
    fun t _ => (hp t).symm
  have hcontP : Continuous (fun q : ℂˣ × TotalSpace ℂ ((⇑f) *ᵖ (fun _ : Y => ℂ)) =>
      (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
        TotalSpace ℂ ((⇑f) *ᵖ (fun _ : Y => ℂ)))) := by
    apply Bundle.Pullback.continuous_iff.mpr
    constructor
    · exact continuous_const
    · have hc := hρ_cont.comp (continuous_fst.prodMk
          ((Pullback.continuous_lift ℂ (fun _ : Y => ℂ) f).comp continuous_snd))
      refine hc.congr ?_
      intro q
      apply TotalSpace.ext
      · exact hp q.1
      · rfl

  have hn := borelAssociatedPullbackEuler f hf (fun _ : Y => ℂ)
    (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    hρ_one hρ_mul hρ_cont
    (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (fun _ _ _ => HEq.rfl) hρ_one₀ hρ_mul₀ hcontP
  refine hn.trans ?_
  let ρm : ∀ (u : ℂˣ) (_ : PUnit.{1}), ℂ →L[ℂ] ℂ :=
    fun u _ => ((u⁻¹ : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hm1 : ∀ (y : PUnit.{1}) (v : ℂ),
      (⟨(1 : ℂˣ) • y, ρm 1 y v⟩ : TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) = ⟨y, v⟩ := by
    intro y v
    apply TotalSpace.ext
    · exact Subsingleton.elim _ _
    · simp [ρm]
  have hmm : ∀ (s t : ℂˣ) (y : PUnit.{1}) (v : ℂ),
      (⟨(s * t) • y, ρm (s * t) y v⟩ : TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) =
        ⟨s • t • y, ρm s (t • y) (ρm t y v)⟩ := by
    intro s t y v
    apply TotalSpace.ext
    · exact Subsingleton.elim _ _
    · simp [ρm, mul_smul, mul_comm]
  have hmc : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
      (⟨q.1 • q.2.1, ρm q.1 q.2.1 q.2.2⟩ : TotalSpace ℂ (fun _ : PUnit.{1} => ℂ))) := by
    have hcoord : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
        ((q.1⁻¹ : ℂˣ) : ℂ) * q.2.2) := by
      exact (Units.continuous_coe_inv.comp continuous_fst).mul
        ((continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} ℂ).continuous).comp continuous_snd)
    exact (Bundle.Trivial.homeomorphProd PUnit.{1} ℂ).symm.continuous.comp
      (continuous_const.prodMk hcoord)
  letI (y : PUnit.{1}) : AddCommGroup (((⇑f) *ᵖ (fun _ : Y => ℂ)) y) := inferInstanceAs (AddCommGroup ℂ)
  letI (y : PUnit.{1}) : Module ℂ (((⇑f) *ᵖ (fun _ : Y => ℂ)) y) := inferInstanceAs (Module ℂ ℂ)
  letI (y : PUnit.{1}) : TopologicalSpace (((⇑f) *ᵖ (fun _ : Y => ℂ)) y) := inferInstanceAs (TopologicalSpace ℂ)
  apply @equivariantFirstChernClass_eq_of_equivariantIso PUnit.{1} _ _ _
    (fun _ : PUnit.{1} => ℂ) ((⇑f) *ᵖ (fun _ : Y => ℂ)) (fun _ : PUnit.{1} => ℂ)
    _ _ _ _ _ _
    _ _ _ (Pullback.TotalSpace.topologicalSpace ℂ (fun _ : Y => ℂ) f)
    (FiberBundle.pullback (F := ℂ) (E := fun _ : Y => ℂ) f)
    (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := fun _ : Y => ℂ) f)
    _ _ _ _ _ _
    (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one₀ hρ_mul₀ hρ_cont₀
    (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one₀ hρ_mul₀ hcontP
    ρm hm1 hmm hmc (fun _ => ContinuousLinearMap.mul ℂ ℂ) ?_ ?_ ?_
    (fun _ => ContinuousLinearEquiv.refl ℂ ℂ) ?_ ?_
  · have hv : Continuous (fun q : {p : TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) ×
          TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) // p.1.1 = p.2.1} => q.1.1.2) := by
      exact (continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} ℂ).continuous).comp
        (continuous_fst.comp continuous_subtypeVal)
    have hw : Continuous (fun q : {p : TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) ×
          TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) // p.1.1 = p.2.1} => q.1.2.2) := by
      exact (continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} ℂ).continuous).comp
        (continuous_snd.comp continuous_subtypeVal)
    refine (hv.mul hw).congr ?_
    intro q
    simp
  · intro t y v w
    simp [ρm, mul_left_comm, mul_comm]
  · intro y v w hv hw
    exact mul_ne_zero hv hw
  · have hv : Continuous (fun q : TotalSpace ℂ ((⇑f) *ᵖ (fun _ : Y => ℂ)) => (q.2 : ℂ)) := by
      exact (continuous_snd.comp (Bundle.Trivial.homeomorphProd Y ℂ).continuous).comp
        (Pullback.continuous_lift ℂ (fun _ : Y => ℂ) f)
    exact (Bundle.Trivial.homeomorphProd PUnit.{1} ℂ).symm.continuous.comp
      ((Pullback.continuous_proj ℂ (fun _ : Y => ℂ) f).prodMk hv)
  · intro t y v
    rfl

end HodgeAtoms
