module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import TauCeti.CategoryTheory.ConcreteCategory.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj_public.modulePullbackDirectImageComparisonObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_bilinear

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The direct-image object comparison acts as the identity on each section. -/
@[blueprint "module_pullback_direct_image_comparison_obj_app"]
theorem modulePullbackDirectImageComparisonObjApp
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (X : SheafOfModules.{w} (ringCatSheaf S))
    (U : Cᵒᵖ)
    (m : ((moduleDirectImage φ).obj X).val.obj U) :
    ((eqToHom (modulePullbackDirectImageComparisonObj φ X).symm).val.app U) m = m := by
  let h := (modulePullbackDirectImageComparisonObj φ X).symm
  have eqToHom_val_app {M N : SheafOfModules.{w} (ringCatSheaf R)} (h : M = N) :
      ((eqToHom h).val.app U) = eqToHom (congrArg (fun P => P.val.obj U) h) :=
    CategoryTheory.eqToHom_map (SheafOfModules.evaluation (ringCatSheaf R) U) h
  have hval := eqToHom_val_app h
  rw [hval]
  exact eq_of_heq (TauCeti.eqToHom_apply_heq _ _)

/-- The forward direct-image object comparison also acts identically on sections. -/
@[blueprint "module_pullback_direct_image_comparison_obj_app_forward"]
theorem modulePullbackDirectImageComparisonObjAppForward
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (X : SheafOfModules.{w} (ringCatSheaf S))
    (U : Cᵒᵖ)
    (m : ((SheafOfModules.pushforward (modulePullbackRingMap φ) ⋙
        moduleDirectImage
          { geometric := φ.geometric,
            structureMap := 𝟙 ((ringedInverseImage φ.geometric).obj R) }).obj X).val.obj U) :
    ((eqToHom (modulePullbackDirectImageComparisonObj φ X)).val.app U) m = m := by
  let h := modulePullbackDirectImageComparisonObj φ X
  have eqToHom_val_app {M N : SheafOfModules.{w} (ringCatSheaf R)} (h : M = N) :
      ((eqToHom h).val.app U) = eqToHom (congrArg (fun P => P.val.obj U) h) :=
    CategoryTheory.eqToHom_map (SheafOfModules.evaluation (ringCatSheaf R) U) h
  have hval := eqToHom_val_app h
  rw [hval]
  exact eq_of_heq (TauCeti.eqToHom_apply_heq _ _)

/-- Restriction-of-scalars compatibility of the pushforward tensor comparison with the
universal bilinear sheaf maps, on the source site: the universal bilinear sheaf map for the
ring sheaf `B` and the pushed-forward modules, followed by the underlying sheaf map of
`Functor.LaxMonoidal.μ` for the pushforward along `modulePullbackRingMap φ`, equals the
universal bilinear sheaf map for `S`. No geometric direct image or direct-image object
comparison is applied here; those are applied afterwards in the parent. -/
@[blueprint "module_direct_image_lax_comparison_mu_pushforward_tensor"]
theorem moduleDirectImageLaxComparisonMuPushforwardTensor
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (X Y : SheafOfModules.{w} (ringCatSheaf S)) :
    moduleTensorBilinearSheafMap ((ringedInverseImage φ.geometric).obj R)
        ((SheafOfModules.pushforward (modulePullbackRingMap φ)).obj X)
        ((SheafOfModules.pushforward (modulePullbackRingMap φ)).obj Y) ≫
      (SheafOfModules.toSheaf
          (ringCatSheaf ((ringedInverseImage φ.geometric).obj R)) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).map
          (Functor.LaxMonoidal.μ
            (SheafOfModules.pushforward (modulePullbackRingMap φ)) X Y) =
    moduleTensorBilinearSheafMap S X Y := by
  let B := (ringedInverseImage φ.geometric).obj R
  let P := SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)
  let UX := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj X
  let UY := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj Y
  have hsheaf :
      moduleTensorBilinearSheafMap B (P.obj X) (P.obj Y) ≫
        (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).map (Functor.LaxMonoidal.μ P X Y) =
      moduleTensorBilinearSheafMap S X Y := by
    ext W x
    let a : X.val.obj W :=
      ((CartesianMonoidalCategory.fst UX UY).hom.app W) x
    let b : Y.val.obj W :=
      ((CartesianMonoidalCategory.snd UX UY).hom.app W) x
    have hL :
        ((P.obj X).tensorUnderlyingIso (P.obj Y)).inv.val.app W
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit.app
            ((P.obj X).val ⊗ (P.obj Y).val)).app W (a ⊗ₜ[B.obj.obj W] b)) =
        (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf B))
          (P.obj X) (P.obj Y)).app W (a ⊗ₜ[B.obj.obj W] b) := by
      rw [TauCeti.SheafOfModules.forget_μ]
      simp only [TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]
      rfl
    have hR :
        (X.tensorUnderlyingIso Y).inv.val.app W
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app
            (X.val ⊗ Y.val)).app W (a ⊗ₜ[S.obj.obj W] b)) =
        (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf S)) X Y).app W
          (a ⊗ₜ[S.obj.obj W] b) := by
      rw [TauCeti.SheafOfModules.forget_μ]
      simp only [TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]
      rfl
    exact (congrArg ((Functor.LaxMonoidal.μ P X Y).val.app W) hL).trans
      ((SheafOfModules.pushforward_μ_app_tmul (modulePullbackRingMap φ) X Y W a b).trans hR.symm)
  exact hsheaf

/- The tensor step above is the restriction-of-scalars compatibility on the source site;
here it is pushed forward by the geometric direct image and combined with the
scalar-restriction and input-section comparisons. -/
@[blueprint "module_direct_image_lax_comparison_mu_pushforward"]
theorem moduleDirectImageLaxComparisonMuPushforward
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (X Y : SheafOfModules.{w} (ringCatSheaf S)) (U : Cᵒᵖ)
    (m : ((moduleDirectImage φ).obj X).val.obj U)
    (n : ((moduleDirectImage φ).obj Y).val.obj U) :
    (ModuleCat.Hom.hom
        (((PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
              ((moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 ((ringedInverseImage φ.geometric).obj R) }).map
                    (Functor.LaxMonoidal.μ (SheafOfModules.pushforward (modulePullbackRingMap φ)) X Y) ≫
                  eqToHom (modulePullbackDirectImageComparisonObj φ (X ⊗ Y)) ).val).app
          U))
      (moduleDirectImageLaxMonoidalMuBilinearFun { geometric := φ.geometric, structureMap := 𝟙 ((ringedInverseImage φ.geometric).obj R) } ((SheafOfModules.pushforward (modulePullbackRingMap φ)).obj X) ((SheafOfModules.pushforward (modulePullbackRingMap φ)).obj Y) U (((eqToHom (modulePullbackDirectImageComparisonObj φ X).symm).val.app U) m) (((eqToHom (modulePullbackDirectImageComparisonObj φ Y).symm).val.app U) n)) =
        moduleDirectImageLaxMonoidalMuBilinearFun φ X Y U m n := by
  have hX := modulePullbackDirectImageComparisonObjApp φ X U m
  have hY := modulePullbackDirectImageComparisonObjApp φ Y U n
  have hRes {M N : SheafOfModules.{w} (ringCatSheaf R)}
      (f : M ⟶ N) (x : M.val.obj U) :
      ModuleCat.Hom.hom
          (((PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map f.val).app U) x =
        ModuleCat.Hom.hom (f.val.app U) x := by
    simp only [PresheafOfModules.restrictScalars_map_app]
    change ((ModuleCat.restrictScalars _).map (f.val.app U)) x = (f.val.app U) x
    exact ModuleCat.restrictScalars.map_apply _ _ _
  rw [hRes]
  rw [hX, hY]
  have hcomp_app : ∀ {M N Q : SheafOfModules.{w} (ringCatSheaf R)}
      (f : M ⟶ N) (g : N ⟶ Q) (x : M.val.obj U),
      ModuleCat.Hom.hom ((f ≫ g).val.app U) x =
        ModuleCat.Hom.hom (g.val.app U) (ModuleCat.Hom.hom (f.val.app U) x) :=
    fun _ _ _ => rfl
  rw [hcomp_app, modulePullbackDirectImageComparisonObjAppForward]
  let B := (ringedInverseImage φ.geometric).obj R
  let P := SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)
  let _ : PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
    φ.geometric.adj.rightAdjoint_preservesLimits
  let _ : PreservesFiniteProducts φ.geometric.R := inferInstance
  let _ : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
  let UX := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj X
  let UY := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj Y
  have hsheaf := moduleDirectImageLaxComparisonMuPushforwardTensor (φ := φ) (X := X) (Y := Y)
  have hR_comp :
      φ.geometric.R.map (moduleTensorBilinearSheafMap B (P.obj X) (P.obj Y)) ≫
        φ.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).map (Functor.LaxMonoidal.μ P X Y)) =
      φ.geometric.R.map (moduleTensorBilinearSheafMap S X Y) :=
    (φ.geometric.R.map_comp _ _).symm.trans (congrArg φ.geometric.R.map hsheaf)
  have hR_map := congrArg (fun t =>
    ((Functor.LaxMonoidal.μ φ.geometric.R UX UY ≫ t).hom.app U) (m, n)) hR_comp
  exact hR_map

end CategoryTheory.Sheaf
