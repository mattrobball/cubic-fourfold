module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.thom_class
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Topology.VectorBundle.EulerClass
import TauCeti.CategoryTheory.Linear.Int
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import HodgeAtoms.Nodes.«def».thom_class.tau_ceti_bridge
import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_map
import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_public.orientedLocalGenerator.api

@[expose] public section

open Bundle CategoryTheory TauCeti Module AlgebraicTopology.Singular
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- The Tau Ceti Euler class is invariant under a continuous fibrewise complex-linear
isomorphism over the identity carrying one complex-compatible orientation to the other:
oriented Thom classes correspond under transport along the isomorphism. -/
@[blueprint "HodgeAtoms.eulerInvariantContinuousEquiv"]
theorem eulerInvariantContinuousEquiv
    {B : Type} [TopologicalSpace B]
    (E E' : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)]
    [∀ b, FiniteDimensional ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℂ (E' b)]
    [∀ b, TopologicalSpace (E' b)] [TopologicalSpace (TotalSpace ℂ E')]
    [∀ b, FiniteDimensional ℝ (E' b)] [FiberBundle ℂ E'] [VectorBundle ℂ ℂ E']
    [VectorBundle ℝ ℂ E']
    (θ : ∀ b, E b ≃ₗ[ℂ] E' b)
    (hθ : Continuous (fun z : TotalSpace ℂ E =>
      (⟨z.1, θ z.1 z.2⟩ : TotalSpace ℂ E')))
    (o : OrientedRealVectorBundle B ℂ E (Fin (finrank ℝ ℂ)))
    (o' : OrientedRealVectorBundle B ℂ E' (Fin (finrank ℝ ℂ)))
    (horient : ∀ b, Orientation.map (Fin (finrank ℝ ℂ))
      ((θ b).restrictScalars ℝ : E b ≃ₗ[ℝ] E' b)
      (o.toVectorBundleOrientation b) = o'.toVectorBundleOrientation b)
    (u : (thomPair ℂ E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ)) (hu : HodgeAtoms.IsOrientedThomClass o u)
    (u' : (thomPair ℂ E').singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ)) (hu' : HodgeAtoms.IsOrientedThomClass o' u') :
    (TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      ℂ E' (finrank ℝ ℂ)).hom u' =
    (TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      ℂ E (finrank ℝ ℂ)).hom u := by
  set φR : ∀ x, E x ≃L[ℝ] E' x := fun x =>
    let eE := (trivializationAt ℂ E x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)
    let eK := (trivializationAt ℂ E' x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)
    ((eE.trans
      (LinearEquiv.trans (LinearEquiv.trans eE.toLinearEquiv.symm ((θ x).restrictScalars ℝ))
        eK.toLinearEquiv).toContinuousLinearEquiv).trans eK.symm) with hφRdef
  have hφRapply : ∀ (x : B) (v : E x), φR x v = θ x v := by
    intro x v
    simp only [hφRdef, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.coe_symm_toLinearEquiv,
      LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_apply,
      LinearEquiv.restrictScalars_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hφR : ∀ x, (φR x).toLinearEquiv = (θ x).restrictScalars ℝ := by
    intro x
    ext v
    exact hφRapply x v
  have hcont : Continuous fun v : TotalSpace ℂ E =>
      TotalSpace.mk' ℂ v.proj (φR v.proj v.snd) := by
    have hfun : (fun v : TotalSpace ℂ E =>
          TotalSpace.mk' ℂ v.proj (φR v.proj v.snd)) =
        (fun z : TotalSpace ℂ E => (⟨z.1, θ z.1 z.2⟩ : TotalSpace ℂ E')) := by
      funext v
      rw [hφRapply]
    rw [hfun]
    exact hθ
  have horientR : ∀ b, Orientation.map (Fin (finrank ℝ ℂ)) (φR b).toLinearEquiv
      (o.toVectorBundleOrientation b) = o'.toVectorBundleOrientation b := by
    intro b
    rw [hφR]
    exact horient b
  have huu : u = TopPair.singularCohomologyMap
      (thomPairMapOfFiberwise (g := (⟨id, continuous_id⟩ : C(B, B))) (φ := φR) hcont)
      (finrank ℝ ℂ) u' := by
    let _ : ∀ b, T2Space (E b) := fun b => FiberBundle.t2Space ℂ E b
    let _ : ∀ b, T2Space (E' b) := fun b => FiberBundle.t2Space ℂ E' b
    have hchart : ∀ {V : Type} {_ : AddCommGroup V} {_ : Module ℝ V} {_ : TopologicalSpace V}
        {_ : T1Space V} (d : ℕ) (ov : Orientation ℝ V (Fin d))
        (L₁ L₂ : V ≃L[ℝ] EuclideanSpace ℝ (Fin d)),
        orientedLocalGenerator V d ov L₁ = orientedLocalGenerator V d ov L₂ := by
      intro V _ _ _ _ d ov L₁ L₂
      cases d with
      | zero =>
        congr 1
        apply ContinuousLinearEquiv.ext
        funext v
        exact Subsingleton.elim _ _
      | succ m => exact orientedLocalGenerator_chart_independent ov L₁ L₂
    have hfib := ((isOrientedThomClass_iff_fiberwise o' u').1 hu').2
    have hfib' := ((isOrientedThomClass_iff_fiberwise o u).1 hu).2
    refine singularCohomology_thomPair_ext (fun b' => ?_)
    have h1 := hfib' b'
    have h2 := hfib b'
    dsimp only at h1 h2
    rw [h1, ← TopPair.singularCohomologyMap_comp_apply,
      fiberThomPairMap_comp_thomPairMapOfFiberwise, TopPair.singularCohomologyMap_comp_apply]
    simp only [ContinuousMap.coe_mk, id_eq]
    rw [h2]
    refine (hchart _ _ _ ((φR b').trans (((trivializationAt ℂ E' b').continuousLinearEquivAt ℝ
      b' (FiberBundle.mem_baseSet_trivializationAt' b')).trans
      (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin).symm)))).trans ?_
    rw [orientedLocalGenerator_map, Orientation.map_reindex, horientR]
  rw [huu]
  have hid : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
      (M := ModuleCat.of ℤ ℤ)
      (TopCat.ofHom (⟨id, continuous_id⟩ : C(B, B))) (finrank ℝ ℂ) = 𝟙 _ := by
    have hof : TopCat.ofHom (⟨id, continuous_id⟩ : C(B, B)) = 𝟙 (TopCat.of B) := rfl
    rw [hof, TopCat.singularCohomologyMap_id]
  have h := (ConcreteCategory.congr_hom
    (TauCeti.eulerClass_thomPairMapOfFiberwise
      (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
      (g := (⟨id, continuous_id⟩ : C(B, B))) (φ := φR) hcont (finrank ℝ ℂ)) u').symm
  rw [hid] at h
  simp only [CategoryTheory.Category.comp_id] at h
  exact h

end HodgeAtoms
