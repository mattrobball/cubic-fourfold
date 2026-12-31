module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.api.operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear.api.app_tmul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- The transported pure-tensor pairing induces a morphism of presheaf modules from the
sectionwise tensor of the inverse-image modules to the inverse image of the source tensor. -/
@[blueprint "module_inverse_image_tensor_presheaf_bilinear_factors"]
theorem moduleInverseImageTensorPresheafBilinearFactors
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (f : GeometricMorphism J K)
    (M N : SheafOfModules.{w} (ringCatSheaf R)) :
    let B := (ringedInverseImage f).obj R
    let L := CategoryTheory.Sheaf.moduleInverseImage f R
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})
    letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    letI : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
    let t := Functor.LaxMonoidal.μ f.L (U.obj M) (U.obj N) ≫
      f.L.map (moduleTensorBilinearSheafMap R M N)
    ∃ q : (L.obj M).val ⊗ (L.obj N).val ⟶ (L.obj (M ⊗ N)).val,
      ∀ (V : Dᵒᵖ) (m : (L.obj M).val.obj V) (n : (L.obj N).val.obj V),
        (q.app V).hom (m ⊗ₜ[B.obj.obj V] n) = (t.hom.app V).hom (m, n) := by
  classical
  let B := (ringedInverseImage f).obj R
  let L := CategoryTheory.Sheaf.moduleInverseImage f R
  let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
  let t := Functor.LaxMonoidal.μ f.L (U.obj M) (U.obj N) ≫
    f.L.map (moduleTensorBilinearSheafMap R M N)
  let q : (L.obj M).val ⊗ (L.obj N).val ⟶ (L.obj (M ⊗ N)).val := by
    let : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
    let XM := U.obj M
    let XN := U.obj N
    let XMN := U.obj (M ⊗ N)
    let SR := (sheafCompose J (forget CommRingCat.{w})).obj R
    let : AddGrpObj XM := moduleSheafAdditiveObject R M
    let : AddGrpObj XN := moduleSheafAdditiveObject R N
    let : AddGrpObj XMN := moduleSheafAdditiveObject R (M ⊗ N)
    let : AddGrpObj (f.L.obj XM) := f.L.addGrpObjObj
    let : AddGrpObj (f.L.obj XN) := f.L.addGrpObjObj
    let : AddGrpObj (f.L.obj XMN) := f.L.addGrpObjObj
    let actM : SR ⊗ XM ⟶ XM := moduleSheafScalarAction R M
    let actN : SR ⊗ XN ⟶ XN := moduleSheafScalarAction R N
    let actMN : SR ⊗ XMN ⟶ XMN := moduleSheafScalarAction R (M ⊗ N)
    let b : XM ⊗ XN ⟶ XMN := moduleTensorBilinearSheafMap R M N
    let bU (V : Cᵒᵖ) (m : M.val.obj V) (n : N.val.obj V) : (M ⊗ N).val.obj V :=
      b.hom.app V (m, n)
    have hb (V : Cᵒᵖ) (m : M.val.obj V) (n : N.val.obj V) :
        bU V m n = ((M.tensorUnderlyingIso N).inv.val.app V)
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            (M.val ⊗ N.val)).app V (m ⊗ₜ[R.obj.obj V] n)) := by
      dsimp [bU, b]
      exact moduleTensorBilinearSheafMap_app_tmul R M N V m n
    have hAddLeft : AddMonObj.add (X := XM) ▷ XN ≫ b =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _)
            (CartesianMonoidalCategory.snd _ _) ≫ b)
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _)
            (CartesianMonoidalCategory.snd _ _) ≫ b) ≫ AddMonObj.add (X := XMN) := by
      apply InducedCategory.hom_ext
      ext V x
      let m₁ : M.val.obj V := x.1.1
      let m₂ : M.val.obj V := x.1.2
      let n : N.val.obj V := x.2
      change bU V (m₁ + m₂) n = bU V m₁ n + bU V m₂ n
      rw [hb, hb, hb, TensorProduct.add_tmul]
      let η := ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringCatSheaf R).obj)).unit.app (M.val ⊗ N.val)).app V
      let θ := (M.tensorUnderlyingIso N).inv.val.app V
      change θ.hom (η.hom _) = θ.hom (η.hom _) + θ.hom (η.hom _)
      exact (congrArg θ.hom (η.hom.map_add _ _)).trans (θ.hom.map_add _ _)
    have hSmulLeft : actM ▷ XN ≫ b =
        (α_ SR XM XN).hom ≫ SR ◁ b ≫ actMN := by
      apply InducedCategory.hom_ext
      ext V x
      let s : R.obj.obj V := x.1.1
      let m : M.val.obj V := x.1.2
      let n : N.val.obj V := x.2
      change bU V (s • m) n = s • bU V m n
      rw [hb, hb, ← TensorProduct.smul_tmul']
      let η := ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringCatSheaf R).obj)).unit.app (M.val ⊗ N.val)).app V
      let θ := (M.tensorUnderlyingIso N).inv.val.app V
      change θ.hom (η.hom _) = _
      exact (congrArg θ.hom (η.hom.map_smul _ _)).trans (θ.hom.map_smul _ _)
    have hAddRight : XM ◁ AddMonObj.add (X := XN) ≫ b =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst _ _)
            (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _) ≫ b)
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst _ _)
            (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _) ≫ b) ≫
          AddMonObj.add (X := XMN) := by
      apply InducedCategory.hom_ext
      ext V x
      let m : M.val.obj V := x.1
      let n₁ : N.val.obj V := x.2.1
      let n₂ : N.val.obj V := x.2.2
      change bU V m (n₁ + n₂) = bU V m n₁ + bU V m n₂
      rw [hb, hb, hb, TensorProduct.tmul_add]
      let η := ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringCatSheaf R).obj)).unit.app (M.val ⊗ N.val)).app V
      let θ := (M.tensorUnderlyingIso N).inv.val.app V
      change θ.hom (η.hom _) = θ.hom (η.hom _) + θ.hom (η.hom _)
      exact (congrArg θ.hom (η.hom.map_add _ _)).trans (θ.hom.map_add _ _)
    have hSmulRight : XM ◁ actN ≫ b =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _)
          (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.fst _ _)
            (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _) ≫ b) ≫
          actMN := by
      apply InducedCategory.hom_ext
      ext V x
      let m : M.val.obj V := x.1
      let s : R.obj.obj V := x.2.1
      let n : N.val.obj V := x.2.2
      change bU V m (s • n) = s • bU V m n
      rw [hb, hb, TensorProduct.tmul_smul]
      let η := ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringCatSheaf R).obj)).unit.app (M.val ⊗ N.val)).app V
      let θ := (M.tensorUnderlyingIso N).inv.val.app V
      change θ.hom (η.hom _) = _
      exact (congrArg θ.hom (η.hom.map_smul _ _)).trans (θ.hom.map_smul _ _)
    have transport : ∀ {𝒞 𝒟 : Type (w + 1)} [Category.{w} 𝒞]
        [CartesianMonoidalCategory 𝒞] [BraidedCategory 𝒞] [Category.{w} 𝒟]
        [CartesianMonoidalCategory 𝒟] [BraidedCategory 𝒟] (F : 𝒞 ⥤ 𝒟) [F.Braided]
        (R' X Y Z : 𝒞) [AddGrpObj X] [AddGrpObj Y] [AddGrpObj Z]
        (aX : R' ⊗ X ⟶ X) (aY : R' ⊗ Y ⟶ Y) (aZ : R' ⊗ Z ⟶ Z)
        (m : X ⊗ Y ⟶ Z),
        (AddMonObj.add (X := X) ▷ Y ≫ m =
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _)
              (CartesianMonoidalCategory.snd _ _) ≫ m)
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _)
              (CartesianMonoidalCategory.snd _ _) ≫ m) ≫ AddMonObj.add (X := Z)) →
        (aX ▷ Y ≫ m = (α_ R' X Y).hom ≫ R' ◁ m ≫ aZ) →
        (X ◁ AddMonObj.add (X := Y) ≫ m =
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst _ _)
              (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _) ≫ m)
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst _ _)
              (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _) ≫ m) ≫
            AddMonObj.add (X := Z)) →
        (X ◁ aY ≫ m =
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _)
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst _ _)
              (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _) ≫ m) ≫
            aZ) →
        letI : AddGrpObj (F.obj X) := F.addGrpObjObj
        letI : AddGrpObj (F.obj Y) := F.addGrpObjObj
        letI : AddGrpObj (F.obj Z) := F.addGrpObjObj
        let m' := Functor.LaxMonoidal.μ F X Y ≫ F.map m
        let aX' := Functor.LaxMonoidal.μ F R' X ≫ F.map aX
        let aY' := Functor.LaxMonoidal.μ F R' Y ≫ F.map aY
        let aZ' := Functor.LaxMonoidal.μ F R' Z ≫ F.map aZ
        (AddMonObj.add (X := F.obj X) ▷ F.obj Y ≫ m' =
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _)
              (CartesianMonoidalCategory.snd _ _) ≫ m')
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _)
              (CartesianMonoidalCategory.snd _ _) ≫ m') ≫ AddMonObj.add (X := F.obj Z)) ∧
        (aX' ▷ F.obj Y ≫ m' = (α_ (F.obj R') (F.obj X) (F.obj Y)).hom ≫
          F.obj R' ◁ m' ≫ aZ') ∧
        (F.obj X ◁ AddMonObj.add (X := F.obj Y) ≫ m' =
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst _ _)
              (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _) ≫ m')
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst _ _)
              (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _) ≫ m') ≫
            AddMonObj.add (X := F.obj Z)) ∧
        (F.obj X ◁ aY' ≫ m' =
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _)
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst _ _)
              (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _) ≫ m') ≫
            aZ') := by
      intro 𝒞 𝒟 _ _ _ _ _ _ F _ R' X Y Z _ _ _ aX aY aZ m h1 h2 h3 h4
      dsimp [Functor.addGrpObjObj, Functor.addMonObjObj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← cancel_epi (Functor.OplaxMonoidal.δ F (X ⊗ X) Y ≫
          Functor.OplaxMonoidal.δ F X X ▷ F.obj Y)]
        have L : Functor.OplaxMonoidal.δ F (X ⊗ X) Y ≫
            Functor.OplaxMonoidal.δ F X X ▷ F.obj Y ≫
            (Functor.LaxMonoidal.μ F X X ≫ F.map AddMonObj.add) ▷ F.obj Y ≫
            Functor.LaxMonoidal.μ F X Y ≫ F.map m = F.map (AddMonObj.add ▷ Y ≫ m) := by
          simp only [MonoidalCategory.comp_whiskerRight_assoc,
            Functor.Monoidal.whiskerRight_δ_μ_assoc]
          simp [← Functor.map_comp]
        rw [Category.assoc, L, h1]
        have hs : (Functor.OplaxMonoidal.δ F (X ⊗ X) Y ≫
            Functor.OplaxMonoidal.δ F X X ▷ F.obj Y) ≫ CartesianMonoidalCategory.snd _ _ =
            F.map (CartesianMonoidalCategory.snd _ _) := by simp
        have hff : (Functor.OplaxMonoidal.δ F (X ⊗ X) Y ≫
            Functor.OplaxMonoidal.δ F X X ▷ F.obj Y) ≫
            CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _ =
            F.map (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _) := by
          simp [← Functor.map_comp]
        have hfs : (Functor.OplaxMonoidal.δ F (X ⊗ X) Y ≫
            Functor.OplaxMonoidal.δ F X X ▷ F.obj Y) ≫
            CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _ =
            F.map (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _) := by
          simp [← Functor.map_comp]
        simp only [← Category.assoc] at hff hfs
        simp only [← Category.assoc, CartesianMonoidalCategory.comp_lift]
        simp only [hs, hff, hfs, Functor.Monoidal.lift_μ, ← Functor.map_comp]
      · rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
          ← F.map_comp, h2, F.map_comp, F.map_comp, Functor.LaxMonoidal.associativity_assoc]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
          Functor.LaxMonoidal.μ_natural_right_assoc]
      · rw [← cancel_epi (Functor.OplaxMonoidal.δ F X (Y ⊗ Y) ≫
          F.obj X ◁ Functor.OplaxMonoidal.δ F Y Y)]
        have L : Functor.OplaxMonoidal.δ F X (Y ⊗ Y) ≫
            F.obj X ◁ Functor.OplaxMonoidal.δ F Y Y ≫
            F.obj X ◁ (Functor.LaxMonoidal.μ F Y Y ≫ F.map AddMonObj.add) ≫
            Functor.LaxMonoidal.μ F X Y ≫ F.map m = F.map (X ◁ AddMonObj.add ≫ m) := by
          simp only [MonoidalCategory.whiskerLeft_comp_assoc,
            Functor.Monoidal.whiskerLeft_δ_μ_assoc]
          simp [← Functor.map_comp]
        rw [Category.assoc, L, h3]
        have hf : (Functor.OplaxMonoidal.δ F X (Y ⊗ Y) ≫
            F.obj X ◁ Functor.OplaxMonoidal.δ F Y Y) ≫ CartesianMonoidalCategory.fst _ _ =
            F.map (CartesianMonoidalCategory.fst _ _) := by simp
        have hsf : (Functor.OplaxMonoidal.δ F X (Y ⊗ Y) ≫
            F.obj X ◁ Functor.OplaxMonoidal.δ F Y Y) ≫
            CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _ =
            F.map (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _) := by
          simp [← Functor.map_comp]
        have hss : (Functor.OplaxMonoidal.δ F X (Y ⊗ Y) ≫
            F.obj X ◁ Functor.OplaxMonoidal.δ F Y Y) ≫
            CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _ =
            F.map (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _) := by
          simp [← Functor.map_comp]
        simp only [← Category.assoc] at hsf hss
        simp only [← Category.assoc, CartesianMonoidalCategory.comp_lift]
        simp only [hf, hsf, hss, Functor.Monoidal.lift_μ, ← Functor.map_comp]
      · rw [← cancel_epi (Functor.OplaxMonoidal.δ F X (R' ⊗ Y) ≫
          F.obj X ◁ Functor.OplaxMonoidal.δ F R' Y)]
        have L : Functor.OplaxMonoidal.δ F X (R' ⊗ Y) ≫
            F.obj X ◁ Functor.OplaxMonoidal.δ F R' Y ≫
            F.obj X ◁ (Functor.LaxMonoidal.μ F R' Y ≫ F.map aY) ≫
            Functor.LaxMonoidal.μ F X Y ≫ F.map m = F.map (X ◁ aY ≫ m) := by
          simp only [MonoidalCategory.whiskerLeft_comp_assoc,
            Functor.Monoidal.whiskerLeft_δ_μ_assoc]
          simp [← Functor.map_comp]
        rw [Category.assoc, L, h4]
        have hf : (Functor.OplaxMonoidal.δ F X (R' ⊗ Y) ≫
            F.obj X ◁ Functor.OplaxMonoidal.δ F R' Y) ≫ CartesianMonoidalCategory.fst _ _ =
            F.map (CartesianMonoidalCategory.fst _ _) := by simp
        have hsf : (Functor.OplaxMonoidal.δ F X (R' ⊗ Y) ≫
            F.obj X ◁ Functor.OplaxMonoidal.δ F R' Y) ≫
            CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _ =
            F.map (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _) := by
          simp [← Functor.map_comp]
        have hss : (Functor.OplaxMonoidal.δ F X (R' ⊗ Y) ≫
            F.obj X ◁ Functor.OplaxMonoidal.δ F R' Y) ≫
            CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _ =
            F.map (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _) := by
          simp [← Functor.map_comp]
        simp only [← Category.assoc] at hsf hss
        simp only [← Category.assoc, CartesianMonoidalCategory.comp_lift]
        simp only [hf, hsf, hss, Functor.Monoidal.lift_μ, ← Functor.map_comp]
    obtain ⟨tAddLeft, tSmulLeft, tAddRight, tSmulRight⟩ :=
      transport f.L SR XM XN XMN actM actN actMN b hAddLeft hSmulLeft hAddRight hSmulRight
    let e := (RingedToposMorphism.underlyingInverseImageIdentification f).app R
    let actM' := Functor.LaxMonoidal.μ f.L SR XM ≫ f.L.map actM
    let actN' := Functor.LaxMonoidal.μ f.L SR XN ≫ f.L.map actN
    let actMN' := Functor.LaxMonoidal.μ f.L SR XMN ≫ f.L.map actMN
    have addM (V : Dᵒᵖ) :
        letI : AddCommGroup ((L.obj M).val.obj V) :=
          moduleInverseImageAddCommGroup f R M V
        ∀ (m n : (L.obj M).val.obj V),
          m + n = (AddMonObj.add (X := f.L.obj XM)).hom.app V (m, n) :=
      moduleInverseImageOperations_add_app f R M V
    have addN (V : Dᵒᵖ) :
        letI : AddCommGroup ((L.obj N).val.obj V) :=
          moduleInverseImageAddCommGroup f R N V
        ∀ (m n : (L.obj N).val.obj V),
          m + n = (AddMonObj.add (X := f.L.obj XN)).hom.app V (m, n) :=
      moduleInverseImageOperations_add_app f R N V
    have addMN (V : Dᵒᵖ) :
        letI : AddCommGroup ((f.L.obj XMN).obj.obj V) :=
          moduleInverseImageAddCommGroup f R (M ⊗ N) V
        ∀ (m n : (L.obj (M ⊗ N)).val.obj V),
          m + n = (AddMonObj.add (X := f.L.obj XMN)).hom.app V (m, n) :=
      moduleInverseImageOperations_add_app f R (M ⊗ N) V
    have smulM (V : Dᵒᵖ) :
        letI := moduleInverseImageSectionModule f R M V
        ∀ (r : B.obj.obj V) (m : (L.obj M).val.obj V),
          r • m = actM'.hom.app V (e.inv.hom.app V r, m) := by
      dsimp
      intro r m
      exact moduleInverseImageOperations_scalar_app f R M V r m
    have smulN (V : Dᵒᵖ) :
        letI := moduleInverseImageSectionModule f R N V
        ∀ (r : B.obj.obj V) (n : (L.obj N).val.obj V),
          r • n = actN'.hom.app V (e.inv.hom.app V r, n) := by
      dsimp
      intro r n
      exact moduleInverseImageOperations_scalar_app f R N V r n
    have smulMN (V : Dᵒᵖ) :
        letI := moduleInverseImageSectionModule f R (M ⊗ N) V
        ∀ (r : B.obj.obj V) (z : (L.obj (M ⊗ N)).val.obj V),
          r • z = actMN'.hom.app V (e.inv.hom.app V r, z) := by
      dsimp
      intro r z
      exact moduleInverseImageOperations_scalar_app f R (M ⊗ N) V r z
    let tU (V : Dᵒᵖ) (m : (L.obj M).val.obj V) (n : (L.obj N).val.obj V) :=
      (t.hom.app V) (m, n)
    have tAddLeftApp (V : Dᵒᵖ) :
        letI : AddCommGroup ((L.obj M).val.obj V) := moduleInverseImageAddCommGroup f R M V
        letI : AddCommGroup ((L.obj N).val.obj V) := moduleInverseImageAddCommGroup f R N V
        letI : AddCommGroup ((f.L.obj XMN).obj.obj V) :=
          moduleInverseImageAddCommGroup f R (M ⊗ N) V
        ∀ (m₁ m₂ : (L.obj M).val.obj V) (n : (L.obj N).val.obj V),
          tU V (m₁ + m₂) n = tU V m₁ n + tU V m₂ n := by
      dsimp
      intro m₁ m₂ n
      letI : AddCommGroup ((f.L.obj XM).obj.obj V) :=
        moduleInverseImageAddCommGroup f R M V
      letI : AddCommGroup ((f.L.obj XMN).obj.obj V) :=
        moduleInverseImageAddCommGroup f R (M ⊗ N) V
      have h := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom tAddLeft) V)
        ((m₁, m₂), n)
      change tU V (m₁ + m₂) n = tU V m₁ n + tU V m₂ n at h
      exact h
    have tAddRightApp (V : Dᵒᵖ) :
        letI : AddCommGroup ((L.obj N).val.obj V) := moduleInverseImageAddCommGroup f R N V
        letI : AddCommGroup ((f.L.obj XMN).obj.obj V) :=
          moduleInverseImageAddCommGroup f R (M ⊗ N) V
        ∀ (m : (L.obj M).val.obj V) (n₁ n₂ : (L.obj N).val.obj V),
          tU V m (n₁ + n₂) = tU V m n₁ + tU V m n₂ := by
      dsimp
      intro m n₁ n₂
      letI : AddCommGroup ((f.L.obj XN).obj.obj V) :=
        moduleInverseImageAddCommGroup f R N V
      letI : AddCommGroup ((f.L.obj XMN).obj.obj V) :=
        moduleInverseImageAddCommGroup f R (M ⊗ N) V
      have h := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom tAddRight) V)
        (m, (n₁, n₂))
      change tU V m (n₁ + n₂) = tU V m n₁ + tU V m n₂ at h
      exact h
    have tSmulLeftApp (V : Dᵒᵖ) :
        letI := moduleInverseImageSectionModule f R M V
        letI := moduleInverseImageSectionModule f R N V
        letI := moduleInverseImageSectionModule f R (M ⊗ N) V
        ∀ (r : B.obj.obj V) (m : (L.obj M).val.obj V) (n : (L.obj N).val.obj V),
          tU V (r • m) n = r • tU V m n := by
      dsimp
      intro r m n
      letI := moduleInverseImageSectionModule f R M V
      letI := moduleInverseImageSectionModule f R N V
      letI := moduleInverseImageSectionModule f R (M ⊗ N) V
      let r' := e.inv.hom.app V r
      have h := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom tSmulLeft) V)
        ((r', m), n)
      change tU V (actM'.hom.app V (r', m)) n =
        actMN'.hom.app V (r', tU V m n) at h
      calc
        tU V (r • m) n = tU V (actM'.hom.app V (r', m)) n := by
          rw [smulM V r m]
        _ = actMN'.hom.app V (r', tU V m n) := h
        _ = r • tU V m n := (smulMN V r (tU V m n)).symm
    have tSmulRightApp (V : Dᵒᵖ) :
        letI := moduleInverseImageSectionModule f R M V
        letI := moduleInverseImageSectionModule f R N V
        letI := moduleInverseImageSectionModule f R (M ⊗ N) V
        ∀ (r : B.obj.obj V) (m : (L.obj M).val.obj V) (n : (L.obj N).val.obj V),
          tU V m (r • n) = r • tU V m n := by
      dsimp
      intro r m n
      letI := moduleInverseImageSectionModule f R M V
      letI := moduleInverseImageSectionModule f R N V
      letI := moduleInverseImageSectionModule f R (M ⊗ N) V
      let r' := e.inv.hom.app V r
      have h := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom tSmulRight) V)
        (m, (r', n))
      change tU V m (actN'.hom.app V (r', n)) =
        actMN'.hom.app V (r', tU V m n) at h
      calc
        tU V m (r • n) = tU V m (actN'.hom.app V (r', n)) := by
          rw [smulN V r n]
        _ = actMN'.hom.app V (r', tU V m n) := h
        _ = r • tU V m n := (smulMN V r (tU V m n)).symm
    let tLinear (V : Dᵒᵖ) :
        (L.obj M).val.obj V →ₗ[B.obj.obj V]
          (L.obj N).val.obj V →ₗ[B.obj.obj V] (L.obj (M ⊗ N)).val.obj V := by
      letI := moduleInverseImageSectionModule f R M V
      letI := moduleInverseImageSectionModule f R N V
      letI := moduleInverseImageSectionModule f R (M ⊗ N) V
      refine
        { toFun := fun m =>
            { toFun := fun n => tU V m n
              map_add' := ?_
              map_smul' := ?_ }
          map_add' := ?_
          map_smul' := ?_ }
      · intro n₁ n₂
        exact tAddRightApp V m n₁ n₂
      · intro r n
        exact tSmulRightApp V r m n
      · intro m₁ m₂
        apply LinearMap.ext
        intro n
        exact tAddLeftApp V m₁ m₂ n
      · intro r m
        apply LinearMap.ext
        intro n
        exact tSmulLeftApp V r m n
    let qApp (V : Dᵒᵖ) :
        ((L.obj M).val ⊗ (L.obj N).val).obj V ⟶ (L.obj (M ⊗ N)).val.obj V := by
        letI : Module (B.obj.obj V) ((moduleInverseImageAbelianPresheaf f R M).obj V) :=
          moduleInverseImageSectionModule f R M V
        letI : Module (B.obj.obj V) ((moduleInverseImageAbelianPresheaf f R N).obj V) :=
          moduleInverseImageSectionModule f R N V
        letI : Module (B.obj.obj V)
            ((moduleInverseImageAbelianPresheaf f R (M ⊗ N)).obj V) :=
          moduleInverseImageSectionModule f R (M ⊗ N) V
        exact ModuleCat.ofHom (TensorProduct.lift (tLinear V))
    have qApp_tmul (V : Dᵒᵖ) (m : (L.obj M).val.obj V) (n : (L.obj N).val.obj V) :
        (qApp V).hom (m ⊗ₜ[B.obj.obj V] n) = (t.hom.app V).hom (m, n) := by
      letI : Module (B.obj.obj V) ((moduleInverseImageAbelianPresheaf f R M).obj V) :=
        moduleInverseImageSectionModule f R M V
      letI : Module (B.obj.obj V) ((moduleInverseImageAbelianPresheaf f R N).obj V) :=
        moduleInverseImageSectionModule f R N V
      letI : Module (B.obj.obj V)
          ((moduleInverseImageAbelianPresheaf f R (M ⊗ N)).obj V) :=
        moduleInverseImageSectionModule f R (M ⊗ N) V
      change (TensorProduct.lift (tLinear V)) (m ⊗ₜ[B.obj.obj V] n) = tU V m n
      rfl
    exact {
      app := qApp
      naturality := by
        intro V W g
        letI : Module (B.obj.obj V) ((moduleInverseImageAbelianPresheaf f R M).obj V) :=
          moduleInverseImageSectionModule f R M V
        letI : Module (B.obj.obj V) ((moduleInverseImageAbelianPresheaf f R N).obj V) :=
          moduleInverseImageSectionModule f R N V
        letI : Module (B.obj.obj V)
            ((moduleInverseImageAbelianPresheaf f R (M ⊗ N)).obj V) :=
          moduleInverseImageSectionModule f R (M ⊗ N) V
        letI : Module (B.obj.obj W) ((moduleInverseImageAbelianPresheaf f R M).obj W) :=
          moduleInverseImageSectionModule f R M W
        letI : Module (B.obj.obj W) ((moduleInverseImageAbelianPresheaf f R N).obj W) :=
          moduleInverseImageSectionModule f R N W
        letI : Module (B.obj.obj W)
            ((moduleInverseImageAbelianPresheaf f R (M ⊗ N)).obj W) :=
          moduleInverseImageSectionModule f R (M ⊗ N) W
        apply ModuleCat.MonoidalCategory.tensor_ext
        intro m n
        have hnat := ConcreteCategory.congr_hom (CC := fun X => X)
          (t.hom.naturality g) (m, n)
        change ((ModuleCat.restrictScalars (((ringCatSheaf B).obj.map g).hom)).map
          (qApp W)).hom
            ((((L.obj M).val ⊗ (L.obj N).val).map g).hom
              (m ⊗ₜ[B.obj.obj V] n)) =
          ((L.obj (M ⊗ N)).val.map g).hom
            ((qApp V).hom (m ⊗ₜ[B.obj.obj V] n))
        simp only [ModuleCat.restrictScalars, ModuleCat.RestrictScalars.map']
        change (qApp W).hom
            ((L.obj M).val.map g m ⊗ₜ[B.obj.obj W] (L.obj N).val.map g n) =
          ((L.obj (M ⊗ N)).val.map g).hom
            ((qApp V).hom (m ⊗ₜ[B.obj.obj V] n))
        have hmapM (x : (L.obj M).val.obj V) :
            (f.L.obj XM).obj.map g x = (L.obj M).val.map g x := by
          rfl
        have hmapN (x : (L.obj N).val.obj V) :
            (f.L.obj XN).obj.map g x = (L.obj N).val.map g x := by
          rfl
        rw [← hmapM m, ← hmapN n]
        have hqW := qApp_tmul W
          ((f.L.obj XM).obj.map g m) ((f.L.obj XN).obj.map g n)
        have hqV := qApp_tmul V m n
        rw [hqW, hqV]
        change (ConcreteCategory.hom (t.hom.app W))
            (((f.L.obj XM ⊗ f.L.obj XN).obj.map g) (m, n)) =
          (f.L.obj XMN).obj.map g ((ConcreteCategory.hom (t.hom.app V)) (m, n)) at hnat
        have hpair :
            ((f.L.obj XM ⊗ f.L.obj XN).obj.map g) (m, n) =
              ((f.L.obj XM).obj.map g m, (f.L.obj XN).obj.map g n) := by
          rfl
        have hmapT (x : (f.L.obj XMN).obj.obj V) :
            (f.L.obj XMN).obj.map g x = (L.obj (M ⊗ N)).val.map g x := by
          rfl
        rw [hpair, hmapT] at hnat
        exact hnat }
  refine ⟨q, ?_⟩
  intro V m n
  change (q.app V).hom (m ⊗ₜ[B.obj.obj V] n) = (t.hom.app V).hom (m, n)
  letI : Module (B.obj.obj V) ((moduleInverseImageAbelianPresheaf f R M).obj V) :=
    moduleInverseImageSectionModule f R M V
  letI : Module (B.obj.obj V) ((moduleInverseImageAbelianPresheaf f R N).obj V) :=
    moduleInverseImageSectionModule f R N V
  letI : Module (B.obj.obj V)
      ((moduleInverseImageAbelianPresheaf f R (M ⊗ N)).obj V) :=
    moduleInverseImageSectionModule f R (M ⊗ N) V
  rfl

end CategoryTheory.Sheaf
