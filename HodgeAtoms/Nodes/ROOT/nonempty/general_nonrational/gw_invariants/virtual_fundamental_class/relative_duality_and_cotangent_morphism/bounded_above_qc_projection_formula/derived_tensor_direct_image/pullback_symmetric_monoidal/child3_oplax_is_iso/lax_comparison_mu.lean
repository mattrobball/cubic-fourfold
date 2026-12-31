module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.lax_comparison_mu_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.lax_comparison_mu_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_presheaf_app.api
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import TauCeti.CategoryTheory.ConcreteCategory.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj_public.modulePullbackDirectImageComparisonObj

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- At each object, the underlying presheaf component of an equality morphism
of sheaves of modules is the equality morphism in the category of modules over
the ring of sections, induced by the equality of the section modules. -/
private theorem sheafofmodules_eqToHom_val_app
    {R : Sheaf J CommRingCat.{w}} {M N : SheafOfModules.{w} (ringCatSheaf R)} (h : M = N) (U : Cᵒᵖ) :
    ((eqToHom h).val.app U) = eqToHom (congrArg (fun P => P.val.obj U) h) := by
  cases h
  rfl

/-- Evaluating the presheaf mu on a pure tensor gives the bilinear section map. -/
private theorem mu_lift_apply
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M N : SheafOfModules.{w} (ringCatSheaf S)) (V : Cᵒᵖ)
    (a : ((moduleDirectImage φ).obj M).val.obj V)
    (b : ((moduleDirectImage φ).obj N).val.obj V) :
    (ModuleCat.Hom.hom (moduleDirectImageLaxMonoidalMuPresheafApp φ M N V))
        (a ⊗ₜ[↑(R.obj.obj V)] b) =
      moduleDirectImageLaxMonoidalMuBilinearFun φ M N V a b := by
  rw [moduleDirectImageLaxMonoidalMuPresheafApp_def]
  exact TensorProduct.lift.tmul (f' := moduleDirectImageLaxMonoidalMuBilinear φ M N V) a b

/-- Tensor of presheaf morphisms on a pure tensor. -/
private theorem presheaf_tensor_hom_tmul
    {R : Sheaf J CommRingCat.{w}} {M N P Q : PresheafOfModules.{w} (ringCatSheaf R).obj}
    (f : M ⟶ N) (g : P ⟶ Q) (U : Cᵒᵖ)
    (m : M.obj U) (n : P.obj U) :
    ModuleCat.Hom.hom ((f ⊗ₘ g).app U) (m ⊗ₜ[↑(R.obj.obj U)] n) =
      (ModuleCat.Hom.hom (f.app U)) m ⊗ₜ[↑(R.obj.obj U)] (ModuleCat.Hom.hom (g.app U)) n := rfl

/-- Applying a composite of ModuleCat morphisms to a section distributes. -/
private theorem hom_comp_apply {R : Type w} [Ring R] {M N O : ModuleCat R}
    (f : M ⟶ N) (g : N ⟶ O) (x : M) :
    ModuleCat.Hom.hom (f ≫ g) x = ModuleCat.Hom.hom g (ModuleCat.Hom.hom f x) := rfl

/-- Sectionwise identity for the direct-image object comparison. -/
private theorem moduleDirectImageComparison_app
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (X : SheafOfModules.{w} (ringCatSheaf S)) (U : Cᵒᵖ)
    (m : ((moduleDirectImage φ).obj X).val.obj U) :
    ((eqToHom (modulePullbackDirectImageComparisonObj φ X).symm).val.app U) m = m := by
  have h1 := sheafofmodules_eqToHom_val_app (modulePullbackDirectImageComparisonObj φ X).symm U
  rw [h1]
  exact eq_of_heq (TauCeti.eqToHom_apply_heq _ _)

/-- On sections, the direct-image lax monoidal map is computed by transporting
a pure tensor through the object comparisons, applying the lifted bilinear map
for the identity-structure direct image, then applying the direct image of the
pushforward tensor comparison followed by the object comparison and restriction
of scalars along the identity. -/
private theorem bilinear_fun_comp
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
          (m ⊗ₜ[↑(R.obj.obj U)] n)))) := by
  have hIdX := moduleDirectImageComparison_app φ X U m
  have hIdY := moduleDirectImageComparison_app φ Y U n
  have hTensor := presheaf_tensor_hom_tmul ((eqToHom (modulePullbackDirectImageComparisonObj φ X).symm).val) ((eqToHom (modulePullbackDirectImageComparisonObj φ Y).symm).val) U m n
  have hLiftPsi := mu_lift_apply { geometric := φ.geometric, structureMap := 𝟙 ((ringedInverseImage φ.geometric).obj R) } ((SheafOfModules.pushforward (modulePullbackRingMap φ)).obj X) ((SheafOfModules.pushforward (modulePullbackRingMap φ)).obj Y) U (((eqToHom (modulePullbackDirectImageComparisonObj φ X).symm).val.app U) m) (((eqToHom (modulePullbackDirectImageComparisonObj φ Y).symm).val.app U) n)
  rw [hTensor, hLiftPsi]
  exact (moduleDirectImageLaxComparisonMuPushforward φ X Y U m n).symm

/-- The mu part of module_direct_image_lax_comparison. -/
@[blueprint "module_direct_image_lax_comparison_mu"]
theorem moduleDirectImageLaxComparisonMu
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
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
  moduleDirectImageLaxComparisonMuReduction R S φ (bilinear_fun_comp φ)

end CategoryTheory.Sheaf
