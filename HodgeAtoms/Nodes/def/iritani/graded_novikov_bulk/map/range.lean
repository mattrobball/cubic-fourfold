module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
import Mathlib.LinearAlgebra.Basis.VectorSpace

public noncomputable section

namespace HodgeAtoms

variable {K : Type} [Field K] {H H' : Type} [AddCommGroup H] [Module K H] [AddCommGroup H']
  [Module K H'] (GH : TauCeti.InternalGrading K H ℤ) (GH' : TauCeti.InternalGrading K H' ℤ)

/-- Over a field, a degree-preserving linear map `f` between graded vector spaces has a
degree-preserving linear map `s` in the other direction with `f ∘ s ∘ f = f`. -/
theorem exists_graded_pseudoinverse (f : H →ₗ[K] H')
    (hf : ∀ w, GH.piece w ≤ (GH'.piece w).comap f) :
    ∃ s : H' →ₗ[K] H, (∀ w, GH'.piece w ≤ (GH.piece w).comap s) ∧ ∀ x, f (s (f x)) = f x := by
  classical
  have key : ∀ w, ∃ t : GH'.piece w →ₗ[K] GH.piece w,
      ∀ x : GH.piece w, f (t ⟨f x, hf w x.2⟩) = f x := by
    intro w
    let fw : GH.piece w →ₗ[K] GH'.piece w := f.restrict (hf w)
    obtain ⟨t, ht⟩ := fw.rangeRestrict.exists_rightInverse_of_surjective fw.range_rangeRestrict
    obtain ⟨u, hu⟩ := LinearMap.exists_extend t
    refine ⟨u, fun x => ?_⟩
    have h1 : u (fw x) = t (fw.rangeRestrict x) := LinearMap.congr_fun hu (fw.rangeRestrict x)
    have h2 : fw.rangeRestrict (t (fw.rangeRestrict x)) = fw.rangeRestrict x :=
      LinearMap.congr_fun ht (fw.rangeRestrict x)
    have h3 : fw (t (fw.rangeRestrict x)) = fw x := congrArg Subtype.val h2
    have h4 : fw (u (fw x)) = fw x := (congrArg fw h1).trans h3
    exact congrArg Subtype.val h4
  choose t ht using key
  let e : DirectSum ℤ (fun w => GH'.piece w) ≃ₗ[K] H' :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap GH'.piece) GH'.isInternal
  let s : H' →ₗ[K] H :=
    (DirectSum.toModule K ℤ H (fun w => (GH.piece w).subtype ∘ₗ t w)) ∘ₗ e.symm.toLinearMap
  have hs : ∀ (w : ℤ) (y : GH'.piece w), s y = t w y := by
    intro w y
    have he : e.symm (y : H') = DirectSum.lof K ℤ (fun w => GH'.piece w) w y := by
      rw [LinearEquiv.symm_apply_eq]
      exact (DirectSum.coeLinearMap_lof GH'.piece w y).symm
    change DirectSum.toModule K ℤ H (fun w => (GH.piece w).subtype ∘ₗ t w) (e.symm (y : H')) = _
    rw [he, DirectSum.toModule_lof]
    rfl
  refine ⟨s, fun w y hy => ?_, fun x => ?_⟩
  · change s y ∈ GH.piece w
    rw [hs w ⟨y, hy⟩]
    exact (t w ⟨y, hy⟩).2
  · obtain ⟨z, rfl⟩ : ∃ z, DirectSum.coeLinearMap GH.piece z = x := GH.isInternal.2 x
    induction z using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | of w y =>
      rw [DirectSum.coeLinearMap_of]
      exact (congrArg f (hs w ⟨f y, hf w y.2⟩)).trans (ht w y)

/-- Over a field, an element of the graded Novikov and bulk completion lies in the range of the
coefficientwise extension of `f` as soon as each of its coefficients lies in the range of `f`. -/
theorem gradedNovikovBulkMap_mem_range (M : Type) [AddCommMonoid M] (degM : M →+ ℤ)
    (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ) (f : H →ₗ[K] H')
    (hf : ∀ w, GH.piece w ≤ (GH'.piece w).comap f)
    (x : gradedNovikovBulkCompletion K H' GH' M degM wt d)
    (hx : ∀ q mb, ∃ u, gradedNovikovBulkCoeff K H' GH' M degM wt d q mb x = f u) :
    x ∈ Set.range (gradedNovikovBulkMap GH GH' M degM wt d f hf) := by
  obtain ⟨s, hsdeg, hs⟩ := exists_graded_pseudoinverse GH GH' f hf
  refine ⟨gradedNovikovBulkMap GH' GH M degM wt d s hsdeg x, ?_⟩
  refine gradedNovikovBulkCoeff_ext K H' GH' M degM wt d fun q mb => ?_
  obtain ⟨u, hu⟩ := hx q mb
  rw [gradedNovikovBulkMap_coeff, gradedNovikovBulkMap_coeff, hu, hs]

end HodgeAtoms
