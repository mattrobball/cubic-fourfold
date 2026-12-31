module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Smoothing
public import TauCeti.Geometry.Manifold.SmoothSingular.Chains
public import Mathlib.AlgebraicTopology.SingularSet
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.local_stokes
public import TauCeti.AlgebraicTopology.Singular.Basic
import Mathlib.Tactic.Ring

public section

open CategoryTheory TopologicalSpace Opposite Limits
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- Subtract the scaled integral descent and the coboundary of the vertex
correction from the primitive integrals. The resulting edge cochain glues. -/
theorem cechDeRham_smoothExact
    {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SigmaCompactSpace Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y]
    {κ : Type} (U : κ → Opens Y) (hU : IsOpenCover U)
    (Ω : (closedForms (Fin n → ℂ) Y).1 (1 + 1))
    (c : (AlgebraicTopology.Singular.SingularCochainComplex ℤ (TopCat.of Y)).cycles 2)
    (r : ℂ)
    (ψ : κ → TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) Y ℂ 1)
    (hψ : ∀ j, ∀ y ∈ U j,
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) ∞
        (fun x ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) x (ψ j x)) y)
    (f : κ → κ → Y → ℂ)
    (hf : ∀ j k, ∀ y ∈ U j ⊓ U k, ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ (f j k) y)
    (B : κ → κ → Y → ℤ)
    (A : κ → C(Convexity.StdSimplex ℝ (Fin 2), Y) → ℤ)
    (hA : ∀ j k (σ : C(Convexity.StdSimplex ℝ (Fin 2), Y)),
        (∃ i, Set.range σ ⊆ (U i : Set Y)) →
        (∀ v, σ v ∈ U j) → (∀ v, σ v ∈ U k) →
        A k σ - A j σ =
          B j k (σ (Convexity.StdSimplex.single (1 : Fin 2))) -
            B j k (σ (Convexity.StdSimplex.single (0 : Fin 2))))
    (hc : ∀ j (σ : C(Convexity.StdSimplex ℝ (Fin 3), Y)), (∀ v, σ v ∈ U j) →
        TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ)
            (TopCat.toSSet.obj (TopCat.of Y)) 2
          (((bettiHcCochainIso ℤ (TopCat.of Y)).inv.f 2)
            (((AlgebraicTopology.Singular.SingularCochainComplex ℤ
              (TopCat.of Y)).iCycles 2 c)))
          (((TopCat.of Y).toSSetObjEquiv _).symm σ) =
          A j (σ.simplexFace 0) - A j (σ.simplexFace 1) +
            A j (σ.simplexFace 2))
    (hΩ : ∀ j, ∀ y ∈ U j, TauCeti.mextDeriv (ψ j) y = Ω.1.1 y)
    (hmid : ∀ j k, ∀ y ∈ U j ⊓ U k,
      ψ k y - ψ j y +
        TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℂ) (f j k)) y = 0)
    (hH : ∀ i j k, ∀ y ∈ U i, y ∈ U j → y ∈ U k →
      (-f j k y - r * (B j k y : ℂ)) - (-f i k y - r * (B i k y : ℂ)) +
        (-f i j y - r * (B i j y : ℂ)) = 0) :
    let X := TopCat.of Y
    let I := 𝓘(ℝ, Fin n → ℂ)
    let S := TauCeti.smallSmoothSingularSubcomplex I (fun i => (U i : Set Y))
    let j := SSet.Subcomplex.homOfLE
      (TauCeti.smallSmoothSingularSubcomplex_le_smoothSingularSubcomplex I
        (fun i => (U i : Set Y)))
    ∃ p : (S : SSet).obj (op (SimplexCategory.mk 1)) → ℂ,
      ∀ σ : (S : SSet).obj (op (SimplexCategory.mk 2)),
        TauCeti.SmoothSimplex.integral (j.app _ σ) Ω.1.1 -
          r * ((TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ)
            (TopCat.toSSet.obj X) 2 ((bettiHcCochainIso ℤ X).inv.f 2
              ((AlgebraicTopology.Singular.SingularCochainComplex ℤ X).iCycles 2 c))
                σ.val : ℤ) : ℂ) =
          p ((S : SSet).δ 0 σ) - p ((S : SSet).δ 1 σ) + p ((S : SSet).δ 2 σ) := by
  classical
  intro X I S j
  let H := fun i k y => -f i k y - r * (B i k y : ℂ)
  have hcover (y : Y) : ∃ i, y ∈ U i := by
    have hy : y ∈ iSup U := by
      rw [show iSup U = ⊤ from hU]
      exact Opens.mem_top y
    exact Opens.mem_iSup.mp hy
  choose idx hidx using hcover
  let u := fun i y => H (idx y) i y
  have hu (i k : κ) (y : Y) (hi : y ∈ U i) (hk : y ∈ U k) :
      u k y - u i y = -f i k y - r * (B i k y : ℂ) := by
    have h : H i k y - u k y + u i y = 0 := hH (idx y) i k y (hidx y) hi hk
    change u k y - u i y = H i k y
    calc
      _ = H i k y - (H i k y - u k y + u i y) := by ring
      _ = _ := by rw [h, sub_zero]
  let Edge := (S : SSet).obj (op (SimplexCategory.mk 1))
  let edge := fun e : Edge => X.toSSetObjEquiv _ e.val
  let start := fun e : Edge => edge e (Convexity.StdSimplex.single 0)
  let stop := fun e : Edge => edge e (Convexity.StdSimplex.single 1)
  let val := fun (i : κ) (e : Edge) =>
    TauCeti.SmoothSimplex.integral (j.app _ e) (ψ i) - r * (A i (edge e) : ℂ) -
      (u i (stop e) - u i (start e))
  have small (m : ℕ) (σ : (S : SSet).obj (op (SimplexCategory.mk m))) :
      ∃ i, Set.range (X.toSSetObjEquiv _ σ.val) ⊆ (U i : Set Y) :=
    (TopCat.mem_smallSingularSubcomplex_iff X (fun i => (U i : Set Y)) σ.val).mp
      (TauCeti.smallSmoothSingularSubcomplex_le_smallSingularSubcomplex I
        (fun i => (U i : Set Y)) _ σ.property)
  have hedge (e : Edge) : ∃ i, ∀ x, edge e x ∈ U i := by
    obtain ⟨i, hi⟩ := small 1 e
    exact ⟨i, fun x => hi ⟨x, rfl⟩⟩
  choose pick hpick using hedge
  let p := fun e : Edge => val (pick e) e
  have hp (i : κ) (e : Edge) (hi : ∀ x, edge e x ∈ U i) : p e = val i e := by
    let k := pick e
    let τ : TauCeti.SmoothSimplex I Y 1 := j.app _ e
    have hk : ∀ x, edge e x ∈ U k := hpick e
    have hi' : ∀ x, τ.toContinuousMap x ∈ U i := by
      intro x
      rw [TauCeti.SmoothSimplex.toContinuousMap_apply]
      exact hi _
    have hk' : ∀ x, τ.toContinuousMap x ∈ U k := by
      intro x
      rw [TauCeti.SmoothSimplex.toContinuousMap_apply]
      exact hk _
    have hst : τ.integral (ψ k) - τ.integral (ψ i) =
        -(f i k (stop e) - f i k (start e)) :=
      cechDeRham_edgeStokes τ (ψ i) (ψ k) (f i k)
        (fun x => hψ i _ (hi' x)) (fun x => hψ k _ (hk' x))
        (fun x => hf i k _ ⟨hi' x, hk' x⟩) (fun x => hmid i k _ ⟨hi' x, hk' x⟩)
    have ha : (A k (edge e) : ℂ) - (A i (edge e) : ℂ) =
        (B i k (stop e) : ℂ) - (B i k (start e) : ℂ) := by
      rw [← Int.cast_sub, ← Int.cast_sub]
      exact congrArg (Int.cast : ℤ → ℂ) (hA i k (edge e) (small 1 e) hi hk)
    have ht := hu i k (stop e) (hi _) (hk _)
    have hs := hu i k (start e) (hi _) (hk _)
    change τ.integral (ψ k) - r * (A k (edge e) : ℂ) - (u k (stop e) - u k (start e)) =
      τ.integral (ψ i) - r * (A i (edge e) : ℂ) - (u i (stop e) - u i (start e))
    rw [sub_eq_iff_eq_add.mp hst, sub_eq_iff_eq_add.mp ha,
      sub_eq_iff_eq_add.mp ht, sub_eq_iff_eq_add.mp hs]
    ring
  refine ⟨p, fun σ => ?_⟩
  obtain ⟨i, hi⟩ := small 2 σ
  let τ : TauCeti.SmoothSimplex I Y 2 := j.app _ σ
  let t := X.toSSetObjEquiv _ σ.val
  let d := fun m : Fin 3 => (S : SSet).δ m σ
  have ht (m : Fin 3) : edge (d m) = t.simplexFace m := by
    ext x
    rw [ContinuousMap.simplexFace_apply]
    exact TopCat.toSSetObjEquiv_δ_apply σ.val m x
  have hp' (m : Fin 3) : p (d m) = val i (d m) := by
    apply hp
    intro x
    rw [ht, ContinuousMap.simplexFace_apply]
    exact hi ⟨_, rfl⟩
  have hi' : ∀ x, τ.toContinuousMap x ∈ U i := by
    intro x
    rw [TauCeti.SmoothSimplex.toContinuousMap_apply]
    exact hi ⟨_, rfl⟩
  have hst := cechDeRham_triangleStokes τ (ψ i) Ω.1.1
    (fun x => hψ i _ (hi' x)) (fun x => hΩ i _ (hi' x))
  have hct := hc i t (fun x => hi ⟨x, rfl⟩)
  dsimp only [t] at hct
  rw [Equiv.symm_apply_apply] at hct
  let v := fun a : Fin 3 => t (Convexity.StdSimplex.single a)
  have hpt (m : Fin 3) (a : Fin 2) :
      edge (d m) (Convexity.StdSimplex.single a) = v (m.succAbove a) := by
    rw [ht, ContinuousMap.simplexFace_apply, Convexity.StdSimplex.map_single]
  have hval (m : Fin 3) : p (d m) =
      TauCeti.SmoothSimplex.integral ((TauCeti.smoothSingularSubcomplex I Y : SSet).δ m τ) (ψ i) -
        r * (A i (t.simplexFace m) : ℂ) -
        (u i (v (m.succAbove 1)) - u i (v (m.succAbove 0))) := by
    rw [hp']
    dsimp only [val, stop, start]
    rw [hpt, hpt, ht]
    rfl
  rw [hct, Int.cast_add, Int.cast_sub]
  dsimp only at hst
  rw [hst, hval 0, hval 1, hval 2]
  simp only [show (0 : Fin 3).succAbove 0 = 1 by decide,
    show (0 : Fin 3).succAbove 1 = 2 by decide,
    show (1 : Fin 3).succAbove 0 = 0 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide,
    show (2 : Fin 3).succAbove 0 = 0 by decide, show (2 : Fin 3).succAbove 1 = 1 by decide]
  ring

end HodgeAtoms
