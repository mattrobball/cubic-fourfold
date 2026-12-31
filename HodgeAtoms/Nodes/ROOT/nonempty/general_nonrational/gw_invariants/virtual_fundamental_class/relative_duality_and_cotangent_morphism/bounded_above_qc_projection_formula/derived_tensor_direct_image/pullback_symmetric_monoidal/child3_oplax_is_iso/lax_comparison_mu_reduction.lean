module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj_public.modulePullbackDirectImageComparisonObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_presheaf_app.api

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

private theorem forget_mu_comp_map_moduleDirectImageLaxMonoidalMu
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S' : Sheaf K CommRingCat.{w}}
    (ψ : RingedToposMorphism R S')
    (A B : SheafOfModules.{w} (ringCatSheaf S')) (U : Cᵒᵖ) :
    ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R))
        ((moduleDirectImage ψ).obj A) ((moduleDirectImage ψ).obj B) ≫
      (SheafOfModules.forget (ringCatSheaf R)).map
        (moduleDirectImageLaxMonoidalMu ψ A B)).app U) =
      ModuleCat.ofHom (TensorProduct.lift (moduleDirectImageLaxMonoidalMuBilinear ψ A B U)) := by
  have hshR : TauCeti.SheafOfModules.sheafificationForgetAdjunction R =
      PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj) := by
    apply Adjunction.ext
    ext M : 2
    exact TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app R M
  rw [TauCeti.SheafOfModules.forget_μ_comp_map, hshR]
  have h1 : (((moduleDirectImage ψ).obj A).tensorUnderlyingIso ((moduleDirectImage ψ).obj B)).inv ≫
      moduleDirectImageLaxMonoidalMu ψ A B =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).homEquiv
        (((moduleDirectImage ψ).obj A).val ⊗ ((moduleDirectImage ψ).obj B).val)
        ((moduleDirectImage ψ).obj (A ⊗ B))).symm
        { app V := moduleDirectImageLaxMonoidalMuPresheafApp ψ A B V
          naturality {_ _} g := moduleDirectImageLaxMonoidalMuPresheafNaturality ψ A B g } := by
    dsimp only [moduleDirectImageLaxMonoidalMu]
    exact Iso.inv_hom_id_assoc _ _
  rw [h1]
  exact congrArg (fun t => t.app U)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).homEquiv
      (((moduleDirectImage ψ).obj A).val ⊗ ((moduleDirectImage ψ).obj B).val)
      ((moduleDirectImage ψ).obj (A ⊗ B))).apply_symm_apply _)

private theorem comp_mu_eq
    {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
    [MonoidalCategory C₁] [MonoidalCategory C₂] [MonoidalCategory C₃]
    {P : C₁ ⥤ C₂} [P.LaxMonoidal] {G : C₂ ⥤ C₃} [G.LaxMonoidal]
    {X Y : C₁} {A B D : C₃}
    {hX : (P ⋙ G).obj X = A} {hY : (P ⋙ G).obj Y = B} {hXY : (P ⋙ G).obj (X ⊗ Y) = D}
    {f : A ⊗ B ⟶ D}
    (hf : f = (eqToHom (show A = G.obj (P.obj X) from hX.symm) ⊗ₘ
        eqToHom (show B = G.obj (P.obj Y) from hY.symm)) ≫
      Functor.LaxMonoidal.μ G (P.obj X) (P.obj Y) ≫
      G.map (Functor.LaxMonoidal.μ P X Y) ≫
      eqToHom (show G.obj (P.obj (X ⊗ Y)) = D from hXY)) :
    f = (eqToHom hX.symm ⊗ₘ eqToHom hY.symm) ≫
      Functor.LaxMonoidal.μ (P ⋙ G) X Y ≫ eqToHom hXY := by
  rw [Functor.LaxMonoidal.comp_μ, Category.assoc]
  exact hf

private theorem moduleCat_comp3_apply
    {A : RingCat.{w}} {M₁ M₂ M₃ M₄ : ModuleCat.{w} A}
    (f₁ : M₁ ⟶ M₂) (f₂ : M₂ ⟶ M₃) (f₃ : M₃ ⟶ M₄) (x : M₁) :
    ModuleCat.Hom.hom f₃ (ModuleCat.Hom.hom f₂ (ModuleCat.Hom.hom f₁ x)) =
    ModuleCat.Hom.hom (f₁ ≫ f₂ ≫ f₃) x := rfl

private theorem moduleDirectImageLaxComparisonMuReduction_aux
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S S' : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) (ψ : RingedToposMorphism R S')
    (P : SheafOfModules.{w} (ringCatSheaf S) ⥤ SheafOfModules.{w} (ringCatSheaf S'))
    [P.LaxMonoidal]
    (hObj : ∀ X : SheafOfModules.{w} (ringCatSheaf S),
      (P ⋙ moduleDirectImage ψ).obj X = (moduleDirectImage φ).obj X)
    (hpushforward : ∀ (X Y : SheafOfModules.{w} (ringCatSheaf S)) (U : Cᵒᵖ)
      (m : ((moduleDirectImage φ).obj X).val.obj U)
      (n : ((moduleDirectImage φ).obj Y).val.obj U),
      moduleDirectImageLaxMonoidalMuBilinearFun φ X Y U m n =
        (ModuleCat.Hom.hom (((PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
            ((moduleDirectImage ψ).map
              (Functor.LaxMonoidal.μ P X Y) ≫
              eqToHom (hObj (X ⊗ Y))).val).app U)
        (ModuleCat.Hom.hom (moduleDirectImageLaxMonoidalMuPresheafApp ψ (P.obj X) (P.obj Y) U)
          (ModuleCat.Hom.hom (((eqToHom (hObj X).symm).val ⊗ₘ
              (eqToHom (hObj Y).symm).val).app U)
            (m ⊗ₜ[↑(R.obj.obj U)] n))))) :
    letI := moduleDirectImageLaxMonoidal R S φ
    letI : (moduleDirectImage ψ).LaxMonoidal := moduleDirectImageLaxMonoidal R S' ψ
    ∀ X Y : SheafOfModules.{w} (ringCatSheaf S),
      Functor.LaxMonoidal.μ (moduleDirectImage φ) X Y =
        (eqToHom (hObj X).symm ⊗ₘ eqToHom (hObj Y).symm) ≫
      Functor.LaxMonoidal.μ (P ⋙ moduleDirectImage ψ) X Y ≫
        eqToHom (hObj (X ⊗ Y)) := by
  intro X Y
  let _ : (moduleDirectImage ψ).LaxMonoidal := moduleDirectImageLaxMonoidal R S' ψ
  apply comp_mu_eq (hX := hObj X) (hY := hObj Y) (hXY := hObj (X ⊗ Y))
  apply TauCeti.SheafOfModules.tensor_hom_ext
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  have hL :
      (ModuleCat.Hom.hom
        ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R))
            ((moduleDirectImage φ).obj X) ((moduleDirectImage φ).obj Y) ≫
          (SheafOfModules.forget (ringCatSheaf R)).map
            (moduleDirectImageLaxMonoidalMu φ X Y)).app U))
        (m ⊗ₜ[↑(R.obj.obj U)] n) =
      moduleDirectImageLaxMonoidalMuBilinearFun φ X Y U m n := by
    rw [forget_mu_comp_map_moduleDirectImageLaxMonoidalMu φ X Y U]
    let m' : ((moduleDirectImage φ).obj X).val.obj U := m
    let n' : ((moduleDirectImage φ).obj Y).val.obj U := n
    exact TensorProduct.lift.tmul (f' := moduleDirectImageLaxMonoidalMuBilinear φ X Y U) m' n'
  refine hL.trans ?_
  rw [Functor.map_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural,
    Category.assoc, Functor.map_comp, ← Category.assoc (Functor.LaxMonoidal.μ _ _ _)]
  rw [PresheafOfModules.comp_app, PresheafOfModules.comp_app]
  have hM :
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R))
          ((moduleDirectImage ψ).obj (P.obj X)) ((moduleDirectImage ψ).obj (P.obj Y)) ≫
        (SheafOfModules.forget (ringCatSheaf R)).map
          (Functor.LaxMonoidal.μ (moduleDirectImage ψ) (P.obj X) (P.obj Y))).app U) =
      moduleDirectImageLaxMonoidalMuPresheafApp ψ (P.obj X) (P.obj Y) U := by
    rw [moduleDirectImageLaxMonoidalMuPresheafApp_def]
    exact forget_mu_comp_map_moduleDirectImageLaxMonoidalMu ψ (P.obj X) (P.obj Y) U
  rw [hM]
  have hRes : ∀ {M N : SheafOfModules.{w} (ringCatSheaf R)} (f : M ⟶ N) (x : M.val.obj U),
      ModuleCat.Hom.hom
        (((PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map f.val).app U) x =
      ModuleCat.Hom.hom (f.val.app U) x := fun f x => by
    simp only [PresheafOfModules.restrictScalars_map_app]
    exact ModuleCat.restrictScalars.map_apply _ _ _
  refine ((hpushforward X Y U m n).trans (hRes _ _)).trans ?_
  have htmul1 :
      (ModuleCat.Hom.hom
        (((eqToHom (hObj X).symm).val ⊗ₘ (eqToHom (hObj Y).symm).val).app U))
        (m ⊗ₜ[↑(R.obj.obj U)] n) =
      (ModuleCat.Hom.hom ((eqToHom (hObj X).symm).val.app U) m) ⊗ₜ[↑(R.obj.obj U)]
        (ModuleCat.Hom.hom ((eqToHom (hObj Y).symm).val.app U) n) := rfl
  have htmul2 :
      (ModuleCat.Hom.hom
        (((SheafOfModules.forget (ringCatSheaf R)).map
            (eqToHom (show (moduleDirectImage φ).obj X = (moduleDirectImage ψ).obj (P.obj X) from
              (hObj X).symm)) ⊗ₘ
          (SheafOfModules.forget (ringCatSheaf R)).map
            (eqToHom (show (moduleDirectImage φ).obj Y = (moduleDirectImage ψ).obj (P.obj Y) from
              (hObj Y).symm))).app U))
        (m ⊗ₜ[↑(R.obj.obj U)] n) =
      (ModuleCat.Hom.hom ((eqToHom (hObj X).symm).val.app U) m) ⊗ₜ[↑(R.obj.obj U)]
        (ModuleCat.Hom.hom ((eqToHom (hObj Y).symm).val.app U) n) := rfl
  rw [htmul1, ← htmul2]
  exact moduleCat_comp3_apply _ _ _ _

/-- Reduction of the lax comparison assuming the sectionwise equality from
`moduleDirectImageLaxComparisonMuPushforward`. -/
@[blueprint "module_direct_image_lax_comparison_mu_reduction"]
theorem moduleDirectImageLaxComparisonMuReduction
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    (hpushforward : ∀ (X Y : SheafOfModules.{w} (ringCatSheaf S)) (U : Cᵒᵖ)
      (m : ((moduleDirectImage φ).obj X).val.obj U)
      (n : ((moduleDirectImage φ).obj Y).val.obj U),
      moduleDirectImageLaxMonoidalMuBilinearFun φ X Y U m n =
        (ModuleCat.Hom.hom (((PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
            ((moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 ((ringedInverseImage φ.geometric).obj R) }).map
              (Functor.LaxMonoidal.μ (SheafOfModules.pushforward (modulePullbackRingMap φ)) X Y) ≫
              eqToHom (modulePullbackDirectImageComparisonObj φ (X ⊗ Y)) ).val).app U)
        (ModuleCat.Hom.hom (moduleDirectImageLaxMonoidalMuPresheafApp
          { geometric := φ.geometric, structureMap := 𝟙 ((ringedInverseImage φ.geometric).obj R) }
          ((SheafOfModules.pushforward (modulePullbackRingMap φ)).obj X)
          ((SheafOfModules.pushforward (modulePullbackRingMap φ)).obj Y) U)
          (ModuleCat.Hom.hom (((eqToHom (modulePullbackDirectImageComparisonObj φ X).symm).val ⊗ₘ
              (eqToHom (modulePullbackDirectImageComparisonObj φ Y).symm).val).app U)
            (m ⊗ₜ[↑(R.obj.obj U)] n))))) :
    letI := moduleDirectImageLaxMonoidal R S φ
    letI : (moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 ((ringedInverseImage φ.geometric).obj R) }).LaxMonoidal :=
      moduleDirectImageLaxMonoidal R ((ringedInverseImage φ.geometric).obj R)
        { geometric := φ.geometric, structureMap := 𝟙 _ }
    ∀ X Y : SheafOfModules.{w} (ringCatSheaf S),
      Functor.LaxMonoidal.μ (moduleDirectImage φ) X Y =
        (eqToHom (modulePullbackDirectImageComparisonObj φ X).symm ⊗ₘ
          eqToHom (modulePullbackDirectImageComparisonObj φ Y).symm) ≫
      Functor.LaxMonoidal.μ
          (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ) ⋙
            moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 ((ringedInverseImage φ.geometric).obj R) }) X Y ≫
        eqToHom (modulePullbackDirectImageComparisonObj φ (X ⊗ Y)) :=
  moduleDirectImageLaxComparisonMuReduction_aux R S ((ringedInverseImage φ.geometric).obj R) φ
    { geometric := φ.geometric, structureMap := 𝟙 ((ringedInverseImage φ.geometric).obj R) }
    (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ))
    (modulePullbackDirectImageComparisonObj φ) hpushforward

end CategoryTheory.Sheaf
