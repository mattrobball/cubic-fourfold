module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_counit_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_counit_app.api

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ, the counit components modulePullbackDirectImageCounitApp R S φ are natural with respect to morphisms of sheaves of S-modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_counit_naturality"]
theorem modulePullbackDirectImageCounitNaturality
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    {M N : SheafOfModules.{w} (ringCatSheaf S)} (f : M ⟶ N) :
    (modulePullback R S φ).map ((moduleDirectImage φ).map f) ≫
      modulePullbackDirectImageCounitApp R S φ N =
      modulePullbackDirectImageCounitApp R S φ M ≫ f := by
  let Rgt := SheafOfModules.pushforward.{w} (modulePullbackRingMap φ) ⋙
    moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }
  have hPushForget :
      ∀ {R₁ R₂ : Sheaf K RingCat.{w}}
        (α : R₁ ⟶ ((Functor.id D).sheafPushforwardContinuous RingCat.{w} K K).obj R₂),
        SheafOfModules.pushforward.{w} α ⋙
          (SheafOfModules.toSheaf R₁ ⋙ sheafCompose K (forget AddCommGrpCat.{w})) =
        SheafOfModules.toSheaf R₂ ⋙ sheafCompose K (forget AddCommGrpCat.{w}) := by
    intro R₁ R₂ α
    have sheaf_ext {A B : Sheaf K (Type w)} (h : A.obj = B.obj) : A = B := by
      cases A; cases B; cases h; rfl
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro X
      apply sheaf_ext
      refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => rfl)
    · intro X Y g
      apply Sheaf.hom_ext
      ext U x
      simp
      rfl
  have hComp :
      (moduleDirectImage φ).map f ≫
          eqToHom (modulePullbackDirectImageComparisonObj φ N).symm =
        eqToHom (modulePullbackDirectImageComparisonObj φ M).symm ≫ Rgt.map f := by
    let G := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})
    let U_S := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})
    let U_fR := SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage φ.geometric).obj R)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})
    have hU : SheafOfModules.pushforward.{w} (modulePullbackRingMap φ) ⋙ U_fR = U_S :=
      hPushForget (modulePullbackRingMap φ)
    have h1 : moduleDirectImage φ ⋙ G = U_S ⋙ φ.geometric.R := by
      unfold moduleDirectImage
      exact Functor.Faithful.div_comp _ _ _ _ _ _
    have h2 : moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ } ⋙ G =
        U_fR ⋙ φ.geometric.R := by
      unfold moduleDirectImage
      exact Functor.Faithful.div_comp _ _ _ _ _ _
    have hRG : moduleDirectImage φ ⋙ G = Rgt ⋙ G := by
      calc
        moduleDirectImage φ ⋙ G = U_S ⋙ φ.geometric.R := h1
        _ = (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ) ⋙ U_fR) ⋙
            φ.geometric.R := by rw [hU]
        _ = SheafOfModules.pushforward.{w} (modulePullbackRingMap φ) ⋙
            (U_fR ⋙ φ.geometric.R) := rfl
        _ = SheafOfModules.pushforward.{w} (modulePullbackRingMap φ) ⋙
            (moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ } ⋙ G) := by
          rw [h2]
        _ = Rgt ⋙ G := rfl
    apply Functor.map_injective (F := G)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    have hfg := Functor.congr_hom hRG f
    dsimp only [Functor.comp_map] at hfg
    rw [hfg, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  simp only [modulePullbackDirectImageCounitApp_def]
  let _ : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) (modulePullbackRingMap φ).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) (modulePullbackRingMap φ).hom)
  let _ : (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) (modulePullbackRingMap φ)).isRightAdjoint
  let L := moduleInverseImage φ.geometric R ⋙
    SheafOfModules.pullback.{w} (modulePullbackRingMap φ)
  let adj := (moduleInverseImageDirectImageAdjunction φ).comp
    (SheafOfModules.pullbackPushforwardAdjunction.{w} (modulePullbackRingMap φ))
  have hL : modulePullback R S φ = L := by
    have hα :
        (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
          (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S) =
        modulePullbackRingMap φ := rfl
    have hPull :
        ∀ (α₁ α₂ : ringCatSheaf ((ringedInverseImage φ.geometric).obj R) ⟶
            ((Functor.id D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf S))
          (h₁ : (SheafOfModules.pushforward.{w} (F := 𝟭 D) α₁).IsRightAdjoint)
          (h₂ : (SheafOfModules.pushforward.{w} (F := 𝟭 D) α₂).IsRightAdjoint),
          α₁ = α₂ →
          @SheafOfModules.pullback.{w} _ _ _ _ K K (𝟭 D) _ _ _ α₁ h₁ =
            @SheafOfModules.pullback.{w} _ _ _ _ K K (𝟭 D) _ _ _ α₂ h₂ := by
      rintro α _ h₁ h₂ rfl
      congr
    unfold modulePullback
    exact congrArg (moduleInverseImage φ.geometric R ⋙ ·) (hPull _ _ _ _ hα)
  have hRes :
      L.map ((moduleDirectImage φ).map f) ≫
        (L.map (eqToHom (modulePullbackDirectImageComparisonObj φ N).symm) ≫ adj.counit.app N) =
      (L.map (eqToHom (modulePullbackDirectImageComparisonObj φ M).symm) ≫ adj.counit.app M) ≫ f := by
    rw [← Category.assoc, ← Functor.map_comp, hComp, Functor.map_comp, Category.assoc]
    have h := adj.counit.naturality f
    simp only [Functor.comp_map, Functor.id_map] at h
    change L.map (eqToHom (modulePullbackDirectImageComparisonObj φ M).symm) ≫
        (L.map (Rgt.map f) ≫ adj.counit.app N) =
      (L.map (eqToHom (modulePullbackDirectImageComparisonObj φ M).symm) ≫ adj.counit.app M) ≫ f
    rw [show L.map (Rgt.map f) ≫ adj.counit.app N = adj.counit.app M ≫ f from h,
      ← Category.assoc]
  have hRewrite :
      ∀ (F : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
        (hF : F = L),
        F.map ((moduleDirectImage φ).map f) ≫
          (F.map (eqToHom (modulePullbackDirectImageComparisonObj φ N).symm) ≫
            eqToHom (congrFun (congrArg Functor.obj hF) (Rgt.obj N)) ≫ adj.counit.app N) =
        (F.map (eqToHom (modulePullbackDirectImageComparisonObj φ M).symm) ≫
          eqToHom (congrFun (congrArg Functor.obj hF) (Rgt.obj M)) ≫ adj.counit.app M) ≫ f := by
    intro F hF
    subst hF
    simp only [eqToHom_refl, Category.id_comp]
    exact hRes
  have hFinal := hRewrite (modulePullback R S φ) hL
  have hIdObj (X : SheafOfModules.{w} (ringCatSheaf S)) :
      eqToHom (congrFun (congrArg Functor.obj hL) (Rgt.obj X)) ≫ adj.counit.app X =
        adj.counit.app X :=
    (congrArg (· ≫ adj.counit.app X)
      (eqToHom_refl (L.obj (Rgt.obj X)) _)).trans (Category.id_comp _)
  rw [hIdObj N, hIdObj M] at hFinal
  exact hFinal

end CategoryTheory.Sheaf
