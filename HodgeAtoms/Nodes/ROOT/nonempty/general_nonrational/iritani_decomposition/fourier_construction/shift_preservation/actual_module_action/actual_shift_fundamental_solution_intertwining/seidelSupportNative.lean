module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelSupportPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.euler_spec
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.def.iritani.master_borel_restriction
import SymplecticGeometry.AlgebraicTopology.Cohomology.Empty

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

local notation "A" => HomogeneousParameterLocalization ℂ

/-- Transfer support of a Laurent expansion on fixed points through a comparison
homeomorphism to an arbitrary rational representative of its restriction. -/
theorem seidelSupportNative
    {F Z Y : Type} [TopologicalSpace F] [CompactSpace F] [TopologicalSpace Z]
    [TopologicalSpace Y] [T2Space Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (hF : ∀ (t : ℂˣ) (x : F), t • x = x)
    (e : F ≃ₜ Z) (g : C(F,Y)) (hg : ∀ (t : ℂˣ) (x : F), g (t • x) = t • g x)
    (x : A ⊗[ℚ] OrdinaryCohomologyRing Z ℚ) (v : LocalizedBorelLoopCohomology Y ℂ)
    (hx : complexifyFixedBorelCoefficients F hF
      ((ordinaryCohomologyPullback ℚ e.toContinuousMap).toLinearMap.baseChange A x) =
        localizedBorelPullback (R := ℂ) g hg v)
    (P : Y → Prop)
    (hP : (∀ y, P y) ∨
      ∃ (K : Set Y) (a : ℤ → BorelCohomologyRing Y ℂ), IsCompact K ∧
        (∀ y ∈ K, P y) ∧ BorelLoopExpansionAtInfinity Y ℂ v a ∧
        ∀ (U : Type) [TopologicalSpace U] [MulAction ℂˣ U] [ContinuousSMul ℂˣ U]
          (f : C(U,Y)) (hf : ∀ (t : ℂˣ) (u : U), f (t • u) = t • f u),
          (∀ (t : ℂˣ) (u : U), t • f u = f u) → (∀ u, f u ∉ K) →
          ∀ j, borelCohomologyRingPullback (R := ℂ) f hf (a j) = 0) :
    ∃ K : Set Z, IsCompact K ∧ (∀ z ∈ K, P (g (e.symm z))) ∧
      ∀ U : Set Z, IsOpen U → Disjoint (closure U) K →
        (ordinaryCohomologyPullback ℚ (ContinuousMap.subtypeVal U)).toLinearMap.baseChange A x = 0 := by
  letI : CompactSpace Z := e.compactSpace
  rcases hP with hP | ⟨K, a, hK, hthrough, hv, hz⟩
  · refine ⟨Set.univ, isCompact_univ, fun z _ => hP _, ?_⟩
    intro U _ h
    letI : IsEmpty U := ⟨fun u => Set.disjoint_left.mp h (subset_closure u.property) (Set.mem_univ _)⟩
    have hz (y : OrdinaryCohomologyRing U ℚ) : y = 0 := by
      ext q
      exact Subsingleton.elim _ _
    clear hx
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | tmul r y =>
      rw [LinearMap.baseChange_tmul, hz ((ordinaryCohomologyPullback ℚ (ContinuousMap.subtypeVal U)).toLinearMap y), TensorProduct.tmul_zero]
  let L := (g.comp e.symm.toContinuousMap) ⁻¹' K
  have hL : IsCompact L := (hK.isClosed.preimage (g.comp e.symm.toContinuousMap).continuous).isCompact
  refine ⟨L, hL, fun z h => hthrough _ h, ?_⟩
  intro U _ hd
  letI : MulAction ℂˣ U := Action.instMulAction (Action.trivial (V := Type) ℂˣ U)
  letI := trivialTorusAction_continuousSMul U
  let f := e.symm.toContinuousMap.comp (ContinuousMap.subtypeVal U)
  have hf : ∀ (t : ℂˣ) (u : U), f (t • u) = t • f u := fun t u => (hF t (f u)).symm
  have hgf : ∀ (t : ℂˣ) (u : U), (g.comp f) (t • u) = t • (g.comp f) u :=
    fun t u => (congrArg g (hf t u)).trans (hg t (f u))
  have hc : (ordinaryCohomologyPullback ℚ (ContinuousMap.subtypeVal U)).toLinearMap =
      (ordinaryCohomologyPullback ℚ f).toLinearMap.comp
        (ordinaryCohomologyPullback ℚ e.toContinuousMap).toLinearMap := by
    have he : e.toContinuousMap.comp f = ContinuousMap.subtypeVal U :=
      ContinuousMap.ext (fun u => e.apply_symm_apply u.val)
    apply LinearMap.ext
    intro y
    have hh := ordinaryCohomologyPullback_comp_ℚ f e.toContinuousMap y
    rw [he] at hh
    exact hh
  rw [hc, LinearMap.baseChange_comp, LinearMap.comp_apply]
  apply seidelSupportPullback (fun _ _ => rfl) hF f hf g hg _ v a hv hx
  intro j
  rw [← borelCohomologyRingPullback_comp g hg f hf hgf]
  exact hz U _ hgf (fun t u => (hgf t u).symm)
    (fun u => Set.disjoint_left.mp hd (subset_closure u.property)) j

end HodgeAtoms
