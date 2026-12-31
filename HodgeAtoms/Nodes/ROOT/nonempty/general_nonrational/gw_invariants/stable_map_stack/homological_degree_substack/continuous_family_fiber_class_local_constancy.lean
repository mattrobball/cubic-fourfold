module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Connected.PathConnected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.api
@[expose] public section
open CategoryTheory AlgebraicGeometry
open scoped Topology
namespace HodgeAtoms
local notation "B" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)
/-- The integral homology class of a jointly continuous projective-line family is constant
on some open neighborhood contained in a path-connected neighborhood of the parameter point. -/
@[blueprint "continuous_family_fiber_class_local_constancy"]
theorem continuous_family_fiber_class_local_constancy
    (Y : Over B)
    {X : Type*} [TopologicalSpace X]
    (U : Set X) (hU : IsOpen U)
    (K : ℕ)
    (Ψ : (x : U) → Fin K → ContinuousMap (ComplexPoint P) (ComplexPoint Y))
    (hΨ : ∀ i, Continuous (fun q : U × ComplexPoint P => ⇑(Ψ q.1 i) q.2))
    (x₀ : X)
    (V : Set X) (hV : V ∈ 𝓝 x₀ ∧ IsPathConnected V)
    (hVU : V ⊆ U) :
    ∃ W : Set X, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      ∀ (x : U), x.val ∈ W →
        stableMapHomologyClass Y (Fin K) (Ψ x) =
          stableMapHomologyClass Y (Fin K)
            (Ψ ⟨x₀, hVU (mem_of_mem_nhds hV.1)⟩) := by
  obtain ⟨W, hWV, hWopen, hxW⟩ := mem_nhds_iff.mp hV.1
  refine ⟨W, hWopen, hxW, fun y hy => hVU (hWV hy), ?_⟩
  intro x hx
  let x₀' : U := ⟨x₀, hVU (mem_of_mem_nhds hV.1)⟩
  obtain ⟨γ, hγV⟩ := hV.2.joinedIn x₀ (mem_of_mem_nhds hV.1) x.val (hWV hx)
  have hH : ∀ i : Fin K, (Ψ x₀' i).Homotopy (Ψ x i) := by
    intro i
    let ρ : ContinuousMap unitInterval U :=
      ⟨fun t => ⟨γ t, hVU (hγV t)⟩, γ.continuous.subtype_mk _⟩
    refine { toContinuousMap := ?_, map_zero_left := ?_, map_one_left := ?_ }
    · refine ⟨(fun q => Ψ (ρ q.1) i q.2), ?_⟩
      exact (hΨ i).comp
        (Continuous.prodMk (ρ.continuous.comp continuous_fst) continuous_snd)
    · intro z
      change Ψ (ρ 0) i z = Ψ x₀' i z
      have hzero : ρ 0 = x₀' := by
        apply Subtype.ext
        exact γ.source
      rw [hzero]
    · intro z
      change Ψ (ρ 1) i z = Ψ x i z
      have hone : ρ 1 = x := by
        apply Subtype.ext
        exact γ.target
      rw [hone]
  simpa only [x₀'] using (stableMapHomologyClass_eq_of_homotopic Y (Fin K)
    (fun i => Ψ x₀' i) (fun i => Ψ x i) (fun i => ⟨hH i⟩)).symm
end HodgeAtoms
