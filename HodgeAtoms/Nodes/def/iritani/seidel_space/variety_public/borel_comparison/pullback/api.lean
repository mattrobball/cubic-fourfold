module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.toBorel
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.borel_comparison.homeomorph
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.borel_comparison.stability
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.borel_comparison.comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers
import Mathlib.Algebra.Category.ModuleCat.EpiMono

public noncomputable section

open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
local notation "V[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)
local notation "C₂" => ModuleCat.of ℂ ℂ
local notation "pb" => TopCat.singularCohomologyMap (R := C₂) (k := ℂ) (M := C₂)

/-- For a generator, every degree-two class lifts through all classifying maps
at once, compatibly with the fibre over zero. -/
theorem SeidelVariety.exists_borel_two_lift {k : ℤ} (hk : k = 1 ∨ k = -1)
    {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (ξ : (TopCat.of (ComplexPoint E.variety.over)).singularCohomology C₂ ℂ C₂ 2) :
    ∃ η : (borelApproximation (ComplexPoint Y.over) 2).singularCohomology C₂ ℂ C₂ 2,
      (∀ (φ : C(SeidelVector, V[2])) (hφ : ∀ (s : ℂˣ) (v : SeidelVector),
          (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val),
        (pb (E.toBorel φ hφ) 2).hom η = ξ) ∧
      ∀ j : TopCat.of (ComplexPoint Y.over) ⟶ TopCat.of (ComplexPoint E.variety.over),
        (∀ y, j y = E.points (seidelFibreZero k (ComplexPoint Y.over) y)) →
        (pb (borelFibreInclusion (ComplexPoint Y.over) 2) 2).hom η = (pb j 2).hom ξ := by
  let F := ComplexPoint Y.over
  obtain ⟨e, g, he, hs, hg⟩ := seidelSpace_homeomorph_borelOne k hk F
  let a : borelApproximation F 1 ≅ TopCat.of (ComplexPoint E.variety.over) :=
    TopCat.isoOfHomeo (g.symm.trans E.points)
  let i := finiteModelInclusion F 1 2 (by decide)
  have : IsIso (pb i 2) := finiteModelInclusion_succ_isIso_of_le_twice C₂ F 1 2 (by decide)
  obtain ⟨η, hη⟩ := (ModuleCat.epi_iff_surjective (pb i 2)).mp inferInstance ((pb a.hom 2).hom ξ)
  change (pb i 2).hom η = (pb a.hom 2).hom ξ at hη
  refine ⟨η, ?_, ?_⟩
  · intro φ hφ
    let ψ := φ.comp e.symm.toContinuousMap
    have hψ (s : ℂˣ) (v : V[1]) : ψ (s • v) = s • ψ v := by
      have hpow : (s ^ k : ℂˣ) ^ k = s := by rcases hk with rfl | rfl <;> simp
      have h : e.symm (s • v) = (s ^ k : ℂˣ) • e.symm v := by
        apply e.injective
        rw [e.apply_symm_apply, hs, hpow, e.apply_symm_apply]
      change φ (e.symm (s • v)) = s • φ (e.symm v)
      rw [h]
      have hh : φ ((s ^ k : ℂˣ) • e.symm v) = ((s ^ k : ℂˣ) ^ k) • φ (e.symm v) :=
        Subtype.ext (hφ _ _)
      rwa [hpow] at hh
    have hf (v : V[1]) (y : F) : (a.hom ≫ E.toBorel φ hφ)
        (TauCeti.BalancedProduct.mk ℂˣ v y) = TauCeti.BalancedProduct.mk ℂˣ (ψ v) y := by
      have h : g.symm (TauCeti.BalancedProduct.mk ℂˣ v y) = seidelMk k (e.symm v) y := by
        apply g.symm_apply_eq.mpr
        rw [hg, e.apply_symm_apply]
      change E.toBorel φ hφ (E.points (g.symm (TauCeti.BalancedProduct.mk ℂˣ v y))) = _
      rw [h]
      have happ (u : C(SeidelSpace k F, borelApproximation F 2)) (x : SeidelSpace k F) :
          TopCat.ofHom (u.comp ⟨E.points.symm, E.points.symm.continuous⟩) (E.points x) = u x :=
        congrArg u (E.points.symm_apply_apply x)
      unfold SeidelVariety.toBorel
      erw [happ]
      rfl
    have eq : pb (a.hom ≫ E.toBorel φ hφ) 2 = pb i 2 :=
      borelOne_equivariant_pullback_two F ψ hψ _ hf
    rw [TopCat.singularCohomologyMap_comp] at eq
    rw [← eq] at hη
    have h := congrArg (fun x => (pb a.inv 2).hom x) hη
    change ((pb a.hom 2 ≫ pb a.inv 2).hom ((pb (E.toBorel φ hφ) 2).hom η)) =
      (pb a.hom 2 ≫ pb a.inv 2).hom ξ at h
    rw [← TopCat.singularCohomologyMap_comp, a.inv_hom_id, TopCat.singularCohomologyMap_id] at h
    exact h
  · intro j hj
    have h : borelFibreInclusion F 1 ≫ a.hom = j := by
      apply TopCat.ext
      intro y
      rw [TopCat.comp_app, hj, borelFibreInclusion_apply, seidelFibreZero_apply]
      change E.points (g.symm _) = E.points _
      apply congrArg E.points
      apply g.symm_apply_eq.mpr
      rw [hg, he]
      refine congrArg (fun v : V[1] => TauCeti.BalancedProduct.mk ℂˣ v y) ?_
      apply Subtype.ext
      funext l
      fin_cases l <;> simp [seidelZeroVector_val_zero, seidelZeroVector_val_one]
    rw [← borelFibreInclusion_comp_finiteModelInclusion F 1 2 (by decide), ← h,
      TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp]
    exact congrArg (fun x => (pb (borelFibreInclusion F 1) 2).hom x) hη

end HodgeAtoms
