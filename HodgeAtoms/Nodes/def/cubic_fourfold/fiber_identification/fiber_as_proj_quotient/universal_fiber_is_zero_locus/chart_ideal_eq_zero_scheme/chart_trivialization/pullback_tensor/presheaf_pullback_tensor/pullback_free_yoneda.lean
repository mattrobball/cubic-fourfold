module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.AlgebraicGeometry.Modules.Presheaf

public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

/-- For a morphism of schemes `g : Y ⟶ X` and an open `U` of `X`, the pullback of presheaves of
modules along `g` sends the free presheaf of `O_X`-modules on the Yoneda presheaf of `U` to the
free presheaf of `O_Y`-modules on the Yoneda presheaf of `g⁻¹U`, by an isomorphism sending the
image under the unit of `[U ≤ U]` to `[g⁻¹U ≤ g⁻¹U]`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.pullback_free_yoneda"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.pullback_free_yoneda»
    {X Y : Scheme.{u}} (g : Y ⟶ X) (U : X.Opens) :
    ∃ e : (@PresheafOfModules.pullback.{u} _ _ _ _ (Opens.map g.base) Y.ringCatSheaf.obj
        X.ringCatSheaf.obj g.toRingCatSheafHom.hom
        (PresheafOfModules.instIsRightAdjointPushforward _)).obj
        ((PresheafOfModules.free X.ringCatSheaf.obj).obj (yoneda.obj U)) ≅
        (PresheafOfModules.free Y.ringCatSheaf.obj).obj
          (yoneda.obj ((Opens.map g.base).obj U)),
      e.hom.app (op ((Opens.map g.base).obj U))
        (((@PresheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _ (Opens.map g.base)
          Y.ringCatSheaf.obj X.ringCatSheaf.obj g.toRingCatSheafHom.hom
          (PresheafOfModules.instIsRightAdjointPushforward _)).unit.app
          ((PresheafOfModules.free X.ringCatSheaf.obj).obj (yoneda.obj U))).app (op U)
          (ModuleCat.freeMk (𝟙 U))) =
        ModuleCat.freeMk (𝟙 _) := by
  let adj := @PresheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _ (Opens.map g.base)
    Y.ringCatSheaf.obj X.ringCatSheaf.obj g.toRingCatSheafHom.hom
    (PresheafOfModules.instIsRightAdjointPushforward _)
  let P := (PresheafOfModules.free X.ringCatSheaf.obj).obj (yoneda.obj U)
  let e := (adj.corepresentableBy P).uniqueUpToIso
    (PresheafOfModules.pushforwardCompCoyonedaFreeYonedaCorepresentableBy
      (F := Opens.map g.base) (R := Y.ringCatSheaf.obj) (S := X.ringCatSheaf.obj)
      g.toRingCatSheafHom.hom U)
  refine ⟨e, ?_⟩
  have hinv : e.inv.app (op ((Opens.map g.base).obj U)) (ModuleCat.freeMk (𝟙 _)) =
      (adj.unit.app P).app (op U) (ModuleCat.freeMk (𝟙 U)) := by
    exact PresheafOfModules.freeYonedaEquiv_symm_app _ ((Opens.map g.base).obj U)
      ((adj.unit.app P).app (op U) (ModuleCat.freeMk (𝟙 U)))
  rw [← hinv]
  exact congrArg (fun f => f (ModuleCat.freeMk (𝟙 _)))
    (congrArg (fun f => ModuleCat.Hom.hom (PresheafOfModules.Hom.app f _)) e.inv_hom_id)
