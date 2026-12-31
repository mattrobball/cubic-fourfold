module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import HodgeAtoms.Nodes.«def».holomorphic_structure_sheaf_hironaka_iso

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

@[blueprint "exponential_zero_form_sheaf_iso"]
theorem exponentialZeroFormSheafIso
    (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] :
    let T := TopCat.of (ComplexPoint Y)
    let J := Opens.grothendieckTopology T
    let H := holomorphicStructureSheafHironakaIso (ComplexPoint Y)
    let F := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
    let O := (sheafCompose J
      (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)).obj F
    ∃ e : O ≅ holomorphicDeRhamSheaf Y d 0,
      ∀ (U : Opens (ComplexPoint Y)) (f : F.obj.obj (op U)),
        e.hom.hom.app (op U) (Additive.ofMul f) =
          (toSheafify J (holomorphicDeRhamPresheaf Y d 0)).app (op U)
            ((chartEvaluationKernel Y d (op U) 0).mkQ
              (Algebra.DeRham.ofFunction ℂ
                (OpenHolomorphicFunctions Y d (op U))
                (H.hom.hom.app (op U) f))) := by
  classical
  intro T J H F O
  let P := holomorphicDeRhamPresheaf Y d 0
  let q (U : (Opens T)ᵒᵖ) : OpenHolomorphicFunctions Y d U →ₗ[ℂ] HolomorphicForm Y d U 0 :=
    (chartEvaluationKernel Y d U 0).mkQ.comp
      (Algebra.DeRham.ofFunction ℂ (OpenHolomorphicFunctions Y d U))
  have hsurj (U : (Opens T)ᵒᵖ) : Function.Surjective (q U) := by
    let A := OpenHolomorphicFunctions Y d U
    let g := Algebra.DeRham.ofFunction ℂ A
    have hr (x : Algebra.DeRham.Form ℂ A 0) : x ∈ LinearMap.range g := by
      induction x using Algebra.DeRham.mk_induction ℂ A with
      | mk a v =>
        refine ⟨a, ?_⟩
        rw [Subsingleton.elim v (Fin.elim0 : Fin 0 → A)]
        exact Algebra.DeRham.ofFunction_apply ℂ A a
      | zero => exact Submodule.zero_mem _
      | add _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r _ hx => exact Submodule.smul_mem _ r hx
    intro t
    obtain ⟨x, rfl⟩ := (chartEvaluationKernel Y d U 0).mkQ_surjective t
    obtain ⟨a, ha⟩ := hr x
    exact ⟨a, congrArg (chartEvaluationKernel Y d U 0).mkQ ha⟩
  have hinj (U : (Opens T)ᵒᵖ) : Function.Injective (q U) := by
    intro f g hfg
    apply sub_eq_zero.mp
    have hz : q U (f - g) = 0 := by rw [map_sub, hfg, sub_self]
    dsimp only [q, LinearMap.comp_apply] at hz
    rw [Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, mem_chartEvaluationKernel_iff] at hz
    apply ContMDiffMap.ext
    intro x
    let z : ComplexPoint Y := x.val
    let e := extChartAt 𝓘(ℂ, Fin d → ℂ) z
    have hs : z ∈ e.source := mem_extChartAt_source z
    have hy : e z ∈ chartSectionDomain Y d U z := by
      refine ⟨e.map_source hs, ?_⟩
      change e.symm (e z) ∈ U.unop
      rw [e.left_inv hs]
      exact x.property
    have hval := hz z (e z) hy
    rw [Algebra.DeRham.ofFunction_apply, chartEvaluation_mk _ _ _ _ _ _ _ hy] at hval
    have hzero : chartSection Y d U z (f - g) (e z) = 0 := by
      simpa [chartGeneratorEvaluation, ContinuousAlternatingMap.wedgeCovectors_zero] using
        congrArg (fun a : (Fin d → ℂ) [⋀^Fin 0]→L[ℂ] ℂ => a Fin.elim0) hval
    rw [chartSection_apply_of_mem _ _ _ _ _ hy] at hzero
    have hx : (⟨e.symm (e z), hy.2⟩ : U.unop) = x := Subtype.ext (e.left_inv hs)
    exact (congrArg (fun y : U.unop => (f - g).1 y) hx.symm).trans hzero
  let G := sheafCompose J (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
  let R := G.obj (Manifold.structureSheaf ℂ (Fin d → ℂ) (ComplexPoint Y))
  let e : R.obj ≅ P := NatIso.ofComponents (fun U =>
    (LinearEquiv.ofBijective (q U) ⟨hinj U, hsurj U⟩).toAddEquiv.toAddCommGrpIso) (by
      intro U V i
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro f
      change q V (holomorphicRestrictionAlgHom Y d i f) =
        holomorphicFormRestriction Y d i 0 (q U f)
      exact congrArg (chartEvaluationKernel Y d V 0).mkQ
        (Algebra.DeRham.map_ofFunction ℂ (holomorphicRestrictionAlgHom Y d i) f).symm)
  let e' : O.obj ≅ P := (sheafToPresheaf J AddCommGrpCat).mapIso (G.mapIso H) ≪≫ e
  have hP := TopCat.Presheaf.isSheaf_of_iso e' O.property
  let η : P ≅ sheafify J P := @asIso _ _ _ _ (toSheafify J P) (isIso_toSheafify J hP)
  refine ⟨ObjectProperty.isoMk _ (e' ≪≫ η), ?_⟩
  intro U f
  rfl

end HodgeAtoms
