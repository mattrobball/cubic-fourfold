module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.forms
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

universe u v

/-- A presheaf of modules over a ring `R` on a topological space `Y` whose sections over each open
`W` are determined by their values at the points of `W`, whose restriction maps read those values
at the same points, and in which any function on `W` that agrees on each member of an open cover
of `W` with a section there is the value function of a section over `W`, is a sheaf. -/
theorem HodgeAtoms.isSheaf_of_pointwise_values
    {Y : Type u} [TopologicalSpace Y] {R : Type v} [Ring R] {V : Type*}
    (F : (Opens Y)ᵒᵖ ⥤ ModuleCat.{u, v} R)
    (val : ∀ W : Opens Y, F.obj (Opposite.op W) → ↥W → V)
    (hinj : ∀ W, Function.Injective (val W))
    (hmap : ∀ (W W' : Opens Y) (h : W' ≤ W) (ξ : F.obj (Opposite.op W)) (y : ↥W'),
      val W' ((F.map (homOfLE h).op).hom ξ) y = val W ξ ⟨y.1, h y.2⟩)
    (hglue : ∀ (ι : Type u) (W : Opens Y) (U : ι → Opens Y)
      (sf : ∀ i, F.obj (Opposite.op (U i))) (s0 : ↥W → V),
      (∀ x : ↥W, ∃ i, x.1 ∈ U i) → (∀ i, U i ≤ W) →
      (∀ (i : ι) (y : ↥W) (hy : y.1 ∈ U i), s0 y = val (U i) (sf i) ⟨y.1, hy⟩) →
      ∃ s : F.obj (Opposite.op W), val W s = s0) :
    Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of Y)) F := by
  classical
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := TopCat.of Y) F).2 ?_
  intro ι U sf hc
  have hcov : ∀ y : ↥(iSup U), ∃ i, y.1 ∈ U i := fun y => Opens.mem_iSup.mp y.2
  let idx : ↥(iSup U) → ι := fun y => (hcov y).choose
  have hidx : ∀ y, y.1 ∈ U (idx y) := fun y => (hcov y).choose_spec
  let s0 : ↥(iSup U) → V := fun y => val (U (idx y)) (sf (idx y)) ⟨y.1, hidx y⟩
  have hagree : ∀ (i : ι) (y : ↥(iSup U)) (hi : y.1 ∈ U i),
      s0 y = val (U i) (sf i) ⟨y.1, hi⟩ := by
    intro i y hi
    have h1 := congrArg (fun t => val (U (idx y) ⊓ U i) t ⟨y.1, ⟨hidx y, hi⟩⟩) (hc (idx y) i)
    exact (hmap (U (idx y)) _ inf_le_left (sf _) ⟨y.1, ⟨hidx y, hi⟩⟩).symm.trans
      (h1.trans (hmap (U i) _ inf_le_right (sf i) ⟨y.1, ⟨hidx y, hi⟩⟩))
  obtain ⟨s, hs⟩ := hglue ι (iSup U) U sf s0 hcov (fun i => le_iSup U i) hagree
  refine ⟨s, ?_, ?_⟩
  · intro i
    apply hinj
    funext y
    exact (hmap _ _ (le_iSup U i) s y).trans
      ((congrFun hs _).trans (hagree i ⟨y.1, le_iSup U i y.2⟩ y.2))
  · intro t ht
    apply hinj
    rw [hs]
    funext y
    have h := congrArg (fun z => val (U (idx y)) z ⟨y.1, hidx y⟩) (ht (idx y))
    exact (hmap _ _ (le_iSup U (idx y)) t ⟨y.1, hidx y⟩).symm.trans h

/-- The value at a point `y` of `W'` of the restriction to `W' ≤ W` of a smooth `(p,r)`-form `ξ` on
`W` is the value of `ξ` at `y`. -/
theorem HodgeAtoms.dolbeaultFormsPresheaf_map_value
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (p r : ℕ) (W W' : Opens Y) (h : W' ≤ W)
    (ξ : (HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p r).obj (Opposite.op W)) (y : ↥W') :
    ((((HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p r).map (homOfLE h).op).hom ξ).1.1 y :
        E [⋀^Fin (p + r)]→L[ℝ] ℂ) =
      (ξ.1.1 ⟨y.1, h y.2⟩ : E [⋀^Fin (p + r)]→L[ℝ] ℂ) := by
  let ξ' : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W).typeForms (F := ℂ) p r := ξ
  have hmap : ((HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p r).map (homOfLE h).op).hom ξ =
      TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
        (contMDiff_inclusion (I := 𝓘(ℝ, E)) h)
        (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) h) p r ξ' := rfl
  rw [hmap, TauCeti.SmoothAlmostComplexStructure.coe_mpullbackType,
    TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_inclusion_apply]

/-- A function on an open `W` of `Y` that agrees, on each member of an open cover of `W`, with a
smooth `(p,r)`-form there is the value function of a smooth `(p,r)`-form on `W`. -/
theorem HodgeAtoms.dolbeaultFormsPresheaf_exists_glue
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (p r : ℕ) (ι : Type u) (W : Opens Y) (U : ι → Opens Y)
    (sf : ∀ i, (HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p r).obj (Opposite.op (U i)))
    (s0 : ↥W → E [⋀^Fin (p + r)]→L[ℝ] ℂ)
    (hcov : ∀ x : ↥W, ∃ i, x.1 ∈ U i) (hle : ∀ i, U i ≤ W)
    (hagree : ∀ (i : ι) (y : ↥W) (hy : y.1 ∈ U i),
      s0 y = ((sf i).1.1 ⟨y.1, hy⟩ : E [⋀^Fin (p + r)]→L[ℝ] ℂ)) :
    ∃ s : (HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p r).obj (Opposite.op W),
      (fun y => (s.1.1 y : E [⋀^Fin (p + r)]→L[ℝ] ℂ)) = s0 := by
  let s1 : ∀ y : ↥W, TangentSpace 𝓘(ℝ, E) y [⋀^Fin (p + r)]→L[ℝ] ℂ := s0
  have hsmooth : TauCeti.IsSmoothForm 𝓘(ℝ, E) ∞
      (s1 : TauCeti.RoughForm 𝓘(ℝ, E) ↥W ℂ (p + r)) := by
    refine TauCeti.IsSmoothForm.of_mpullback_inclusion (U := U) hle hcov ?_
    intro i
    have he : TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Opens.inclusion (hle i))
        (s1 : TauCeti.RoughForm 𝓘(ℝ, E) ↥W ℂ (p + r)) = (sf i).1.1 := by
      funext x
      rw [TauCeti.mpullback_inclusion_apply]
      exact hagree i _ x.2
    rw [he]
    exact (sf i).1.isSmoothForm
  let η : TauCeti.SmoothForm 𝓘(ℝ, E) ↥W ℂ (p + r) := ⟨s1, hsmooth.mem_smoothBundleForms⟩
  have hη : ∀ y : ↥W, η.1 y = s1 y := fun _ => rfl
  have htype : η ∈ (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥W).typeForms (F := ℂ) p r := by
    rw [TauCeti.SmoothAlmostComplexStructure.mem_typeForms, TauCeti.SmoothForm.isOfType_iff_forall]
    refine ⟨rfl, fun y => ?_⟩
    obtain ⟨i, hi⟩ := hcov y
    have hsfi := (TauCeti.SmoothForm.isOfType_iff_forall.mp
      ((TauCeti.SmoothAlmostComplexStructure.mem_typeForms _ p r _).mp (sf i).2)).2 ⟨y.1, hi⟩
    rw [TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at hsfi ⊢
    change (s0 y).IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) p r
    rw [hagree i y hi]
    exact hsfi
  exact ⟨⟨η, htype⟩, funext hη⟩


end
