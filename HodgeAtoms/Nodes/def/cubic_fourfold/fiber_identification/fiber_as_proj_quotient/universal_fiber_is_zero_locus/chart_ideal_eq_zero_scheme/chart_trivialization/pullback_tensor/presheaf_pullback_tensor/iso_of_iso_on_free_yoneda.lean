module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Topology.Category.TopCat.Opens

universe u v w

open CategoryTheory Limits

@[expose] public section

variable {T : Type u} [TopologicalSpace T]
variable (R : (TopologicalSpace.Opens T)ᵒᵖ ⥤ RingCat.{u})
variable {D : Type w} [Category.{v, w} D]

variable {F G : PresheafOfModules.{u} R ⥤ D}

/-- A natural transformation between colimit-preserving functors on presheaves of modules over
the opens of a topological space is invertible if it is invertible on each free Yoneda generator. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.iso_of_iso_on_free_yoneda"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.iso_of_iso_on_free_yoneda»
    [PreservesColimitsOfSize.{u, u} F] [PreservesColimitsOfSize.{u, u} G]
    (α : F ⟶ G)
    (hα : ∀ U : TopologicalSpace.Opens T,
      IsIso (α.app ((PresheafOfModules.free R).obj (yoneda.obj U)))) :
    IsIso α := by
  have hPreservesF : PreservesColimitsOfSize.{0, 0} F := preservesColimitsOfSize_shrink F
  have hPreservesG : PreservesColimitsOfSize.{0, 0} G := preservesColimitsOfSize_shrink G
  have hcoproduct (N : PresheafOfModules.{u} R) :
      IsIso (α.app N.freeYonedaCoproduct) := by
    let K : Discrete N.Elements ⥤ PresheafOfModules.{u} R :=
      Discrete.functor (fun m => m.freeYoneda)
    have hK : IsIso (Functor.whiskerLeft K α) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro j
      exact hα j.as.1.unop
    change IsIso (α.app (colimit K))
    exact @isIso_app_coconePt_of_preservesColimit _ _ _ _ _ _ K F G α hK
      (colimit.cocone K) (colimit.isColimit K) inferInstance inferInstance
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  let f := M.toFreeYonedaCoproduct
  let K : WalkingParallelPair ⥤ PresheafOfModules.{u} R := parallelPair f 0
  let c : Cofork f 0 := M.freeYonedaCoproductsCokernelCofork
  have hc : IsColimit c := M.isColimitFreeYonedaCoproductsCokernelCofork
  have hK : IsIso (Functor.whiskerLeft K α) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro j
    cases j with
    | zero =>
        simpa only [Functor.whiskerLeft_app, K, parallelPair_obj_zero] using
          (hcoproduct (kernel M.fromFreeYonedaCoproduct))
    | one =>
        simpa only [Functor.whiskerLeft_app, K, parallelPair_obj_one] using
          (hcoproduct M)
  have hShapeF : PreservesColimitsOfShape WalkingParallelPair F :=
    hPreservesF.preservesColimitsOfShape (J := WalkingParallelPair)
  have hShapeG : PreservesColimitsOfShape WalkingParallelPair G :=
    hPreservesG.preservesColimitsOfShape (J := WalkingParallelPair)
  have hPreservesKf : PreservesColimit K F :=
    @PreservesColimitsOfShape.preservesColimit _ _ _ _ _ _ F hShapeF K
  have hPreservesKg : PreservesColimit K G :=
    @PreservesColimitsOfShape.preservesColimit _ _ _ _ _ _ G hShapeG K
  change IsIso (α.app c.pt)
  exact @isIso_app_coconePt_of_preservesColimit _ _ _ _ _ _ K F G α hK c hc
    hPreservesKf hPreservesKg

end
