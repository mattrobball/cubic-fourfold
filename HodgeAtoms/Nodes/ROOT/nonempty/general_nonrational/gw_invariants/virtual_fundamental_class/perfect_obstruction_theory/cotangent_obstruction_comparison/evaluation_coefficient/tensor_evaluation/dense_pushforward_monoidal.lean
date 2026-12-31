module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

/-!
# Strong monoidality of pushforward along a dense subsite

When `F : C ⥤ D` exhibits `(C, J)` as a dense subsite of `(D, K)` and
`φ : ringCatSheaf S ⟶ F_* (ringCatSheaf R)` is an isomorphism of sheaves of rings, the lax
monoidal structure on `SheafOfModules.pushforward φ` has invertible unit and tensor comparisons.
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf presheafPushforward)

universe u

/-- When the structure-ring comparison `φ` is an isomorphism, the lax monoidal unit map of
`SheafOfModules.pushforward φ` is an isomorphism. -/
theorem isIso_pushforward_ε_of_isIso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F : C ⥤ D} [F.IsContinuous J K]
    {S : Sheaf J CommRingCat.{u}} {R : Sheaf K CommRingCat.{u}}
    (φ : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj (ringCatSheaf R))
    [IsIso φ] :
    IsIso (Functor.LaxMonoidal.ε (SheafOfModules.pushforward φ)) := by
  rw [SheafOfModules.pushforward_ε]
  have hApp : ∀ U : Cᵒᵖ, IsIso ((SheafOfModules.unitToPushforwardObjUnit φ).val.app U) := by
    intro U
    exact (ConcreteCategory.isIso_iff_bijective _).2
      (ConcreteCategory.bijective_of_isIso (φ.hom.app U))
  let e := PresheafOfModules.isoMk
    (fun U => asIso ((SheafOfModules.unitToPushforwardObjUnit φ).val.app U))
    (fun {U V} f => (SheafOfModules.unitToPushforwardObjUnit φ).val.naturality f)
  have he : e.hom = (SheafOfModules.forget (ringCatSheaf S)).map
      (SheafOfModules.unitToPushforwardObjUnit φ) := by
    ext U : 1
    rfl
  have : IsIso ((SheafOfModules.forget (ringCatSheaf S)).map
      (SheafOfModules.unitToPushforwardObjUnit φ)) := by
    rw [← he]
    exact e.isIso_hom
  exact isIso_of_reflects_iso (SheafOfModules.unitToPushforwardObjUnit φ)
    (SheafOfModules.forget (ringCatSheaf S))

/-- When `F : C ⥤ D` exhibits `(C, J)` as a dense subsite of `(D, K)` and `φ` is an isomorphism of
sheaves of rings, the lax monoidal tensorator of `SheafOfModules.pushforward φ` is an isomorphism. -/
theorem isIso_pushforward_μ_of_isDenseSubsite
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F : C ⥤ D} [F.IsDenseSubsite J K]
    [Functor.IsEquivalence (F.sheafPushforwardContinuous AddCommGrpCat.{u} J K)]
    {S : Sheaf J CommRingCat.{u}} {R : Sheaf K CommRingCat.{u}}
    (φ : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj (ringCatSheaf R))
    [IsIso φ] (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    IsIso (Functor.LaxMonoidal.μ (SheafOfModules.pushforward φ) M N) := by
  have hμPre : IsIso (Functor.LaxMonoidal.μ (presheafPushforward φ) M.val N.val) := by
    have hApp : ∀ U : Cᵒᵖ,
        IsIso ((Functor.LaxMonoidal.μ (presheafPushforward φ) M.val N.val).app U) := by
      intro U
      let fU : S.obj.obj U →+* R.obj.obj (F.op.obj U) :=
        ((TauCeti.SheafOfModules.commRingCatHom φ).app U).hom
      let MU : ModuleCat.{u} (R.obj.obj (F.op.obj U)) := M.val.obj (F.op.obj U)
      let NU : ModuleCat.{u} (R.obj.obj (F.op.obj U)) := N.val.obj (F.op.obj U)
      have hsurj : Function.Surjective fU :=
        (ConcreteCategory.bijective_of_isIso (φ.hom.app U)).surjective
      have : (ModuleCat.restrictScalars.{u} fU).Full :=
        RingHom.full_restrictScalars fU hsurj
      have hEqApp : (Functor.LaxMonoidal.μ (presheafPushforward φ) M.val N.val).app U =
          Functor.LaxMonoidal.μ (ModuleCat.restrictScalars.{u} fU) MU NU := by
        apply ModuleCat.MonoidalCategory.tensor_ext
        intro m n
        exact (SheafOfModules.presheafPushforward_μ_app_tmul φ M.val N.val U m n).trans
          (ModuleCat.restrictScalars_μ_tmul fU MU NU m n).symm
      rw [hEqApp]
      exact ModuleCat.isIso_laxMonoidal_μ_restrictScalars (f := fU) MU NU
    let e := PresheafOfModules.isoMk
      (fun U => asIso ((Functor.LaxMonoidal.μ (presheafPushforward φ) M.val N.val).app U))
      (fun {U V} f => (Functor.LaxMonoidal.μ (presheafPushforward φ) M.val N.val).naturality f)
    have he : e.hom = Functor.LaxMonoidal.μ (presheafPushforward φ) M.val N.val := by
      ext U : 1
      rfl
    rw [← he]
    exact e.isIso_hom
  let g := Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) M N
  have hSheafR :
      IsIso ((PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).map g) := by
    have htri := (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).left_triangle_components
      (M.val ⊗ N.val)
    have hcounit : IsIso ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).counit.app
        ((PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).obj (M.val ⊗ N.val))) := by
      rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app]
      exact (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) _).isIso_hom
    have hunit : IsIso ((PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).map
        ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app (M.val ⊗ N.val))) := by
      have : IsIso ((PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).map
          ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app (M.val ⊗ N.val)) ≫
          (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).counit.app _) := by
        rw [htri]
        infer_instance
      exact IsIso.of_isIso_comp_right _
        ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).counit.app
          ((PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).obj (M.val ⊗ N.val)))
    have hComp : IsIso ((PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).map
        ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app (M.val ⊗ N.val) ≫
          (SheafOfModules.forget (ringCatSheaf R)).map (M.tensorUnderlyingIso N).inv)) := by
      rw [Functor.map_comp]
      infer_instance
    change IsIso ((PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).map
      (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) M N))
    rw [TauCeti.SheafOfModules.forget_μ]
    exact hComp
  have hWK : K.W ((PresheafOfModules.toPresheaf.{u} (ringCatSheaf R).obj).map g) := by
    have hEq := PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms.{u}
      (𝟙 (ringCatSheaf R).obj)
    have hMem : ((MorphismProperty.isomorphisms _).inverseImage
        (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj))) g := hSheafR
    rw [← hEq] at hMem
    exact hMem
  have hIsoK : IsIso ((presheafToSheaf K AddCommGrpCat.{u}).map
      ((PresheafOfModules.toPresheaf.{u} (ringCatSheaf R).obj).map g)) := by
    rw [K.W_eq_inverseImage_isomorphisms] at hWK
    exact hWK
  let compat := Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K F AddCommGrpCat.{u}
  have hIsoJ : IsIso ((presheafToSheaf J AddCommGrpCat.{u}).map
      ((PresheafOfModules.toPresheaf.{u} (ringCatSheaf S).obj).map
        ((presheafPushforward φ).map g))) := by
    let P₁ := (PresheafOfModules.toPresheaf.{u} (ringCatSheaf R).obj).obj
      ((SheafOfModules.forget (ringCatSheaf R)).obj M ⊗
        (SheafOfModules.forget (ringCatSheaf R)).obj N)
    let P₂ := (PresheafOfModules.toPresheaf.{u} (ringCatSheaf R).obj).obj
      ((SheafOfModules.forget (ringCatSheaf R)).obj (M ⊗ N))
    let t : P₁ ⟶ P₂ := (PresheafOfModules.toPresheaf.{u} (ringCatSheaf R).obj).map g
    have hNat := compat.hom.naturality t
    have h1 : IsIso (compat.hom.app P₁) := (compat.app P₁).isIso_hom
    have h2 : IsIso (compat.hom.app P₂) := (compat.app P₂).isIso_hom
    have h3 : IsIso ((presheafToSheaf K AddCommGrpCat.{u} ⋙
        (Functor.IsDenseSubsite.sheafEquiv J K F AddCommGrpCat.{u}).inverse).map t) :=
      Functor.map_isIso (Functor.IsDenseSubsite.sheafEquiv J K F AddCommGrpCat.{u}).inverse _
    have hCompIso : IsIso (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ AddCommGrpCat.{u}).obj F.op ⋙
        presheafToSheaf J AddCommGrpCat.{u}).map t ≫ compat.hom.app P₂) := by
      rw [hNat]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h3
    have hWL : IsIso (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ AddCommGrpCat.{u}).obj F.op ⋙
        presheafToSheaf J AddCommGrpCat.{u}).map t) :=
      @IsIso.of_isIso_comp_right _ _ _ _ _ _ (compat.hom.app P₂) h2 hCompIso
    exact hWL
  have hWJ : J.W ((PresheafOfModules.toPresheaf.{u} (ringCatSheaf S).obj).map
      ((presheafPushforward φ).map g)) := by
    rw [J.W_eq_inverseImage_isomorphisms]
    exact hIsoJ
  have hSheafS : IsIso ((PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf S).obj)).map
      ((presheafPushforward φ).map g)) := by
    have hEq := PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms.{u}
      (𝟙 (ringCatSheaf S).obj)
    have hMem : (J.W.inverseImage (PresheafOfModules.toPresheaf.{u} (ringCatSheaf S).obj))
        ((presheafPushforward φ).map g) := hWJ
    rw [hEq] at hMem
    exact hMem
  have hSheafμ : IsIso ((PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf S).obj)).map
      (Functor.LaxMonoidal.μ (presheafPushforward φ) M.val N.val)) :=
    Functor.map_isIso _ _
  have hMiddle : IsIso ((PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf S).obj)).map
      (Functor.LaxMonoidal.μ (presheafPushforward φ) M.val N.val ≫
        (presheafPushforward φ).map g)) := by
    have hcomp : (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf S).obj)).map
        (Functor.LaxMonoidal.μ (presheafPushforward φ) M.val N.val ≫
          (presheafPushforward φ).map g) =
        (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf S).obj)).map
          (Functor.LaxMonoidal.μ (presheafPushforward φ) M.val N.val) ≫
        (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf S).obj)).map
          ((presheafPushforward φ).map g) :=
      Functor.map_comp _ _ _
    rw [hcomp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hSheafμ hSheafS
  rw [SheafOfModules.pushforward_μ]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _
    (((SheafOfModules.pushforward φ).obj M).tensorUnderlyingIso
      ((SheafOfModules.pushforward φ).obj N)).isIso_hom
    (@IsIso.comp_isIso _ _ _ _ _ _ _ hMiddle
      (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf S)
        ((SheafOfModules.pushforward φ).obj (M ⊗ N))).isIso_hom)

end HodgeAtoms.Stack
