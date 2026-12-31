module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.VectorBundle.Hom
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Topology.Compactness.Paracompact

@[expose] public section

open Bundle Set
open scoped Bundle Manifold

universe u v

noncomputable section

/- The dependent cotangent fiber below is the continuous complex-linear dual of Mathlib's
   tangent space.  Its pretrivializations come from the actual ContinuousLinearMap prebundle;
   `G` is the induced exterior-power transition on the model fiber, and `H` is that transition
   transported to the dependent fiber `B y` by `κ` and its inverse `κinv`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.cotangent_exterior_transition_laws"]
theorem HodgeAtoms.cotangentExteriorTransitionLaws
    (n p : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hn : Module.finrank ℂ E = n)
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ Y] :
    let I : ModelWithCorners ℂ E E := modelWithCornersSelf ℂ E
    letI _tangentModule : ∀ y : Y,
        Module ℂ (TangentSpace (modelWithCornersSelf ℝ E) y) := by
      intro y
      exact inferInstanceAs (Module ℂ E)
    let _T := tangentBundleCore I Y
    let C : Y → Type _ := fun _ => ℂ
    let P := Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℂ) E
      (TangentSpace I : Y → Type _) ℂ C
    let F := E →L[ℂ] ℂ
    let W := ⋀[ℂ]^p F
    let B : Y → Type _ := fun y => ⋀[ℂ]^p (TangentSpace I y →L[ℂ] ℂ)
    let ι := { e : Pretrivialization F
      (π F (fun y : Y => TangentSpace I y →L[ℂ] ℂ)) // e ∈ P.pretrivializationAtlas }
    let G : ι → ι → Y → W →ₗ[ℂ] W := fun i j y =>
      exteriorPower.map p (P.coordChange i.2 j.2 y).toLinearMap
    let κ : (i : ι) → (y : Y) → (hy : y ∈ i.1.baseSet) → B y →ₗ[ℂ] W :=
      fun i y hy =>
        letI : i.1.IsLinear ℂ := P.pretrivialization_linear' i.1 i.2
        exteriorPower.map p (i.1.linearEquivAt ℂ y hy).toLinearMap
    let κinv : (i : ι) → (y : Y) → (hy : y ∈ i.1.baseSet) → W →ₗ[ℂ] B y :=
      fun i y hy =>
        letI : i.1.IsLinear ℂ := P.pretrivialization_linear' i.1 i.2
        exteriorPower.map p (i.1.linearEquivAt ℂ y hy).symm.toLinearMap
    let H : (i j : ι) → (y : Y) → (hy : y ∈ i.1.baseSet ∩ j.1.baseSet) →
        B y →ₗ[ℂ] B y :=
      fun i j y hy => κinv j y hy.2 ∘ₗ G i j y ∘ₗ κ i y hy.1
    (∀ i y hy,
      ∃ κinv' : W →ₗ[ℂ] B y,
        κinv' ∘ₗ κ i y hy = LinearMap.id ∧ κ i y hy ∘ₗ κinv' = LinearMap.id) ∧
    (∀ i j y (_hy : y ∈ i.1.baseSet ∩ j.1.baseSet),
      G j i y ∘ₗ G i j y = LinearMap.id ∧
      G i j y ∘ₗ G j i y = LinearMap.id) ∧
    (∀ i y (_hy : y ∈ i.1.baseSet), G i i y = LinearMap.id) ∧
    (∀ i j k y (_hy : y ∈ i.1.baseSet ∩ j.1.baseSet ∩ k.1.baseSet),
      G j k y ∘ₗ G i j y = G i k y) ∧
    (∀ i j y (hi : y ∈ i.1.baseSet) (hj : y ∈ j.1.baseSet),
      H j i y ⟨hj, hi⟩ ∘ₗ H i j y ⟨hi, hj⟩ = LinearMap.id ∧
      H i j y ⟨hi, hj⟩ ∘ₗ H j i y ⟨hj, hi⟩ = LinearMap.id) ∧
    (∀ i y (hy : y ∈ i.1.baseSet), H i i y ⟨hy, hy⟩ = LinearMap.id) ∧
    (∀ i j k y (hi : y ∈ i.1.baseSet) (hj : y ∈ j.1.baseSet)
      (hk : y ∈ k.1.baseSet),
      H j k y ⟨hj, hk⟩ ∘ₗ H i j y ⟨hi, hj⟩ = H i k y ⟨hi, hk⟩) := by
  classical
  intro I _ C P F W B ι G κ κinv H
  have hcoord_id (i : ι) (y : Y) (hy : y ∈ i.1.baseSet) :
      P.coordChange i.2 i.2 y = ContinuousLinearMap.id ℂ F := by
    apply ContinuousLinearMap.ext
    intro v
    rw [P.coordChange_apply i.2 i.2 (show y ∈ i.1.baseSet ∩ i.1.baseSet from ⟨hy, hy⟩) v]
    change (i.1 ⟨y, i.1.symm y v⟩).2 = v
    exact congrArg Prod.snd (i.1.apply_mk_symm hy v)
  have hcoord_comp (i j k : ι) (y : Y)
      (hy : y ∈ i.1.baseSet ∩ j.1.baseSet ∩ k.1.baseSet) :
      (P.coordChange j.2 k.2 y).toLinearMap ∘ₗ
        (P.coordChange i.2 j.2 y).toLinearMap =
          (P.coordChange i.2 k.2 y).toLinearMap := by
    rcases hy with ⟨⟨hi, hj⟩, hk⟩
    apply LinearMap.ext
    intro v
    change P.coordChange j.2 k.2 y (P.coordChange i.2 j.2 y v) =
      P.coordChange i.2 k.2 y v
    rw [P.coordChange_apply j.2 k.2 ⟨hj, hk⟩,
      P.coordChange_apply i.2 j.2 ⟨hi, hj⟩,
      P.coordChange_apply i.2 k.2 ⟨hi, hk⟩,
      j.1.symm_apply_apply_mk hj]
  have hκinv₁ (i : ι) (y : Y) (hy : y ∈ i.1.baseSet) :
      κinv i y hy ∘ₗ κ i y hy = LinearMap.id := by
    let hlinear : i.1.IsLinear ℂ := P.pretrivialization_linear' i.1 i.2
    let e := i.1.linearEquivAt ℂ y hy
    have he₁ : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by
      ext x
      simp [e]
    dsimp [κ, κinv]
    rw [← exteriorPower.map_comp, he₁, exteriorPower.map_id]
  have hκinv₂ (i : ι) (y : Y) (hy : y ∈ i.1.baseSet) :
      κ i y hy ∘ₗ κinv i y hy = LinearMap.id := by
    let hlinear : i.1.IsLinear ℂ := P.pretrivialization_linear' i.1 i.2
    let e := i.1.linearEquivAt ℂ y hy
    have he₂ : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id := by
      ext x
      simp [e]
    dsimp [κ, κinv]
    rw [← exteriorPower.map_comp, he₂, exteriorPower.map_id]
  have hGinv (i j : ι) (y : Y) (hi : y ∈ i.1.baseSet) (hj : y ∈ j.1.baseSet) :
      G j i y ∘ₗ G i j y = LinearMap.id ∧
      G i j y ∘ₗ G j i y = LinearMap.id := by
    have hleft : G j i y ∘ₗ G i j y = LinearMap.id := by
      dsimp [G]
      rw [← exteriorPower.map_comp,
        hcoord_comp i j i y (by exact ⟨⟨hi, hj⟩, hi⟩), hcoord_id i y hi]
      simp
    have hright : G i j y ∘ₗ G j i y = LinearMap.id := by
      dsimp [G]
      rw [← exteriorPower.map_comp,
        hcoord_comp j i j y (by exact ⟨⟨hj, hi⟩, hj⟩), hcoord_id j y hj]
      simp
    exact ⟨hleft, hright⟩
  have hGid (i : ι) (y : Y) (hy : y ∈ i.1.baseSet) :
      G i i y = LinearMap.id := by
    dsimp [G]
    rw [hcoord_id i y hy]
    simp
  have hGcomp (i j k : ι) (y : Y) (hi : y ∈ i.1.baseSet) (hj : y ∈ j.1.baseSet)
      (hk : y ∈ k.1.baseSet) :
      G j k y ∘ₗ G i j y = G i k y := by
    dsimp [G]
    rw [← exteriorPower.map_comp, hcoord_comp i j k y ⟨⟨hi, hj⟩, hk⟩]
  have hκ₁_apply (i : ι) (y : Y) (hy : y ∈ i.1.baseSet) (x : B y) :
      κinv i y hy (κ i y hy x) = x := by
    have h := LinearMap.congr_fun (hκinv₁ i y hy) x
    simpa using h
  have hκ₂_apply (i : ι) (y : Y) (hy : y ∈ i.1.baseSet) (w : W) :
      κ i y hy (κinv i y hy w) = w := by
    have h := LinearMap.congr_fun (hκinv₂ i y hy) w
    simpa using h
  have hGinv_apply (i j : ι) (y : Y) (hi : y ∈ i.1.baseSet)
      (hj : y ∈ j.1.baseSet) (w : W) :
      G j i y (G i j y w) = w := by
    have h := LinearMap.congr_fun (hGinv i j y hi hj).1 w
    simpa using h
  have hGinv_apply' (i j : ι) (y : Y) (hi : y ∈ i.1.baseSet)
      (hj : y ∈ j.1.baseSet) (w : W) :
      G i j y (G j i y w) = w := by
    have h := LinearMap.congr_fun (hGinv i j y hi hj).2 w
    simpa using h
  have hGid_apply (i : ι) (y : Y) (hy : y ∈ i.1.baseSet) (w : W) :
      G i i y w = w := by
    have h := LinearMap.congr_fun (hGid i y hy) w
    simpa using h
  have hGcomp_apply (i j k : ι) (y : Y) (hi : y ∈ i.1.baseSet)
      (hj : y ∈ j.1.baseSet) (hk : y ∈ k.1.baseSet) (w : W) :
      G j k y (G i j y w) = G i k y w := by
    have h := LinearMap.congr_fun (hGcomp i j k y hi hj hk) w
    simpa using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i y hy
    let hlinear : i.1.IsLinear ℂ := P.pretrivialization_linear' i.1 i.2
    let e := i.1.linearEquivAt ℂ y hy
    have he₁ : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by
      ext x
      simp [e]
    have he₂ : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id := by
      ext x
      simp [e]
    refine ⟨exteriorPower.map p e.symm.toLinearMap, ?_, ?_⟩
    · dsimp [κ]
      rw [← exteriorPower.map_comp, he₁, exteriorPower.map_id]
    · dsimp [κ]
      rw [← exteriorPower.map_comp, he₂, exteriorPower.map_id]
  · intro i j y hy
    rcases hy with ⟨hi, hj⟩
    have hleft : G j i y ∘ₗ G i j y = LinearMap.id := by
      dsimp [G]
      rw [← exteriorPower.map_comp,
        hcoord_comp i j i y (by exact ⟨⟨hi, hj⟩, hi⟩), hcoord_id i y hi]
      simp
    have hright : G i j y ∘ₗ G j i y = LinearMap.id := by
      dsimp [G]
      rw [← exteriorPower.map_comp,
        hcoord_comp j i j y (by exact ⟨⟨hj, hi⟩, hj⟩), hcoord_id j y hj]
      simp
    exact ⟨hleft, hright⟩
  · intro i y hy
    dsimp [G]
    rw [hcoord_id i y hy]
    simp
  · intro i j k y hy
    dsimp [G]
    rw [← exteriorPower.map_comp, hcoord_comp i j k y hy]
  · intro i j y hi hj
    constructor
    · ext x
      dsimp [H]
      rw [hκ₂_apply j y hj, hGinv_apply i j y hi hj, hκ₁_apply i y hi]
      rfl
    · ext x
      dsimp [H]
      rw [hκ₂_apply i y hi, hGinv_apply' i j y hi hj, hκ₁_apply j y hj]
      rfl
  · intro i y hy
    ext x
    dsimp [H]
    rw [hGid_apply i y hy, hκ₁_apply i y hy]
    rfl
  · intro i j k y hi hj hk
    ext x
    dsimp [H]
    rw [hκ₂_apply j y hj, hGcomp_apply i j k y hi hj hk]

end
