module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_bilinear_fun

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ and sheaves of S-modules M and N, the sectionwise binary operation moduleDirectImageLaxMonoidalMuBilinearFun φ M N V is R(V)-bilinear. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_bilinear_linearity"]
theorem moduleDirectImageLaxMonoidalMuBilinearLinearity
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M N : SheafOfModules.{w} (ringCatSheaf S))
    (V : Cᵒᵖ) :
    (∀ (m₁ m₂ : ((moduleDirectImage φ).obj M).val.obj V) (n : ((moduleDirectImage φ).obj N).val.obj V),
      moduleDirectImageLaxMonoidalMuBilinearFun φ M N V (m₁ + m₂) n =
        moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m₁ n +
          moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m₂ n) ∧
    (∀ (r : R.obj.obj V) (m : ((moduleDirectImage φ).obj M).val.obj V) (n : ((moduleDirectImage φ).obj N).val.obj V),
      moduleDirectImageLaxMonoidalMuBilinearFun φ M N V (r • m) n =
        r • moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m n) ∧
    (∀ (m : ((moduleDirectImage φ).obj M).val.obj V) (n₁ n₂ : ((moduleDirectImage φ).obj N).val.obj V),
      moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m (n₁ + n₂) =
        moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m n₁ +
          moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m n₂) ∧
    (∀ (r : R.obj.obj V) (m : ((moduleDirectImage φ).obj M).val.obj V) (n : ((moduleDirectImage φ).obj N).val.obj V),
      moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m (r • n) =
        r • moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m n) := by
  let f := φ.geometric
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : CategoryTheory.Limits.PreservesLimitsOfSize.{0, 0} f.R :=
    f.adj.rightAdjoint_preservesLimits
  let : CategoryTheory.Limits.PreservesFiniteProducts f.R := inferInstance
  let : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  let under := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})
  let XM := under.obj M
  let XN := under.obj N
  let XMN := under.obj (M ⊗ N)
  let SR := (sheafCompose K (forget CommRingCat.{w})).obj S
  let : AddGrpObj XM := moduleSheafAdditiveObject S M
  let : AddGrpObj XN := moduleSheafAdditiveObject S N
  let : AddGrpObj XMN := moduleSheafAdditiveObject S (M ⊗ N)
  let : AddGrpObj (f.R.obj XM) := f.R.addGrpObjObj
  let : AddGrpObj (f.R.obj XN) := f.R.addGrpObjObj
  let : AddGrpObj (f.R.obj XMN) := f.R.addGrpObjObj
  let b : XM ⊗ XN ⟶ XMN := moduleTensorBilinearSheafMap S M N
  let actM : SR ⊗ XM ⟶ XM := moduleSheafScalarAction S M
  let actN : SR ⊗ XN ⟶ XN := moduleSheafScalarAction S N
  let actMN : SR ⊗ XMN ⟶ XMN := moduleSheafScalarAction S (M ⊗ N)
  let B : f.R.obj XM ⊗ f.R.obj XN ⟶ f.R.obj XMN :=
    Functor.LaxMonoidal.μ f.R XM XN ≫ f.R.map b
  let actM' : f.R.obj SR ⊗ f.R.obj XM ⟶ f.R.obj XM :=
    Functor.LaxMonoidal.μ f.R SR XM ≫ f.R.map actM
  let actN' : f.R.obj SR ⊗ f.R.obj XN ⟶ f.R.obj XN :=
    Functor.LaxMonoidal.μ f.R SR XN ≫ f.R.map actN
  let actMN' : f.R.obj SR ⊗ f.R.obj XMN ⟶ f.R.obj XMN :=
    Functor.LaxMonoidal.μ f.R SR XMN ≫ f.R.map actMN
  let bU (U : Dᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) : (M ⊗ N).val.obj U :=
    b.hom.app U (m, n)
  have hb (U : Dᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
      bU U m n =
        ((M.tensorUnderlyingIso N).inv.val.app U)
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app
            (M.val ⊗ N.val)).app U (m ⊗ₜ[S.obj.obj U] n)) := rfl
  have hAddLeft : AddMonObj.add (X := XM) ▷ XN ≫ b =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _)
          (CartesianMonoidalCategory.snd _ _) ≫ b)
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _)
          (CartesianMonoidalCategory.snd _ _) ≫ b) ≫
        AddMonObj.add (X := XMN) := by
    apply InducedCategory.hom_ext
    ext U x
    let m₁ : M.val.obj U := x.1.1
    let m₂ : M.val.obj U := x.1.2
    let n : N.val.obj U := x.2
    change bU U (m₁ + m₂) n = bU U m₁ n + bU U m₂ n
    rw [hb, hb, hb, TensorProduct.add_tmul, map_add, map_add]
  have hSmulLeft : actM ▷ XN ≫ b = (α_ SR XM XN).hom ≫ SR ◁ b ≫ actMN := by
    apply InducedCategory.hom_ext
    ext U x
    let s : S.obj.obj U := x.1.1
    let m : M.val.obj U := x.1.2
    let n : N.val.obj U := x.2
    change bU U (s • m) n = s • bU U m n
    rw [hb, hb, ← TensorProduct.smul_tmul', map_smul, map_smul]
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
    ext U x
    let m : M.val.obj U := x.1
    let n₁ : N.val.obj U := x.2.1
    let n₂ : N.val.obj U := x.2.2
    change bU U m (n₁ + n₂) = bU U m n₁ + bU U m n₂
    rw [hb, hb, hb, TensorProduct.tmul_add, map_add, map_add]
  have hSmulRight : XM ◁ actN ≫ b =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _)
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst _ _)
          (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _) ≫ b) ≫
        actMN := by
    apply InducedCategory.hom_ext
    ext U x
    let m : M.val.obj U := x.1
    let s : S.obj.obj U := x.2.1
    let n : N.val.obj U := x.2.2
    change bU U m (s • n) = s • bU U m n
    rw [hb, hb, TensorProduct.tmul_smul, map_smul, map_smul]
  have transport : ∀ {𝒞 𝒟 : Type (w + 1)} [Category.{w} 𝒞] [CartesianMonoidalCategory 𝒞]
      [BraidedCategory 𝒞] [Category.{w} 𝒟] [CartesianMonoidalCategory 𝒟] [BraidedCategory 𝒟]
      (F : 𝒞 ⥤ 𝒟) [F.Braided] (R' X Y Z : 𝒞) [AddGrpObj X] [AddGrpObj Y] [AddGrpObj Z]
      (aX : R' ⊗ X ⟶ X) (aY : R' ⊗ Y ⟶ Y) (aZ : R' ⊗ Z ⟶ Z) (m : X ⊗ Y ⟶ Z),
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
            (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _) ≫ m) ≫ aZ) →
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
      (aX' ▷ F.obj Y ≫ m' = (α_ (F.obj R') (F.obj X) (F.obj Y)).hom ≫ F.obj R' ◁ m' ≫ aZ') ∧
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
            (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _) ≫ m') ≫ aZ') := by
    intro 𝒞 𝒟 _ _ _ _ _ _ F _ R' X Y Z _ _ _ aX aY aZ m h1 h2 h3 h4
    dsimp [Functor.addGrpObjObj, Functor.addMonObjObj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← cancel_epi (Functor.OplaxMonoidal.δ F (X ⊗ X) Y ≫
        Functor.OplaxMonoidal.δ F X X ▷ F.obj Y)]
      have L : Functor.OplaxMonoidal.δ F (X ⊗ X) Y ≫ Functor.OplaxMonoidal.δ F X X ▷ F.obj Y ≫
          (Functor.LaxMonoidal.μ F X X ≫ F.map AddMonObj.add) ▷ F.obj Y ≫
          Functor.LaxMonoidal.μ F X Y ≫ F.map m =
            F.map (AddMonObj.add ▷ Y ≫ m) := by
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
      have L : Functor.OplaxMonoidal.δ F X (Y ⊗ Y) ≫ F.obj X ◁ Functor.OplaxMonoidal.δ F Y Y ≫
          F.obj X ◁ (Functor.LaxMonoidal.μ F Y Y ≫ F.map AddMonObj.add) ≫
          Functor.LaxMonoidal.μ F X Y ≫ F.map m =
            F.map (X ◁ AddMonObj.add ≫ m) := by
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
      have L : Functor.OplaxMonoidal.δ F X (R' ⊗ Y) ≫ F.obj X ◁ Functor.OplaxMonoidal.δ F R' Y ≫
          F.obj X ◁ (Functor.LaxMonoidal.μ F R' Y ≫ F.map aY) ≫
          Functor.LaxMonoidal.μ F X Y ≫ F.map m =
            F.map (X ◁ aY ≫ m) := by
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
    transport f.R SR XM XN XMN actM actN actMN b hAddLeft hSmulLeft hAddRight hSmulRight
  let ev {T T' : Sheaf J (Type w)} (g h : T ⟶ T') (e : g = h) (x : T.obj.obj V) :
      g.hom.app V x = h.hom.app V x :=
    ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom e) V) x
  let a := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
    (((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S)
      φ.structureMap)
  let fR := RingCat.Hom.hom (a.hom.app V)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m₁ m₂ n
    exact ev _ _ tAddLeft ((m₁, m₂), n)
  · intro r m n
    have hm : r • m = actM'.hom.app V (fR r, m) := by
      exact ModuleCat.restrictScalars.smul_def fR r m
    have hmn : r • moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m n =
        actMN'.hom.app V (fR r, B.hom.app V (m, n)) := by
      exact ModuleCat.restrictScalars.smul_def fR r
        (moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m n)
    rw [hm, hmn]
    exact ev _ _ tSmulLeft ((fR r, m), n)
  · intro m n₁ n₂
    exact ev _ _ tAddRight (m, (n₁, n₂))
  · intro r m n
    have hn : r • n = actN'.hom.app V (fR r, n) := by
      exact ModuleCat.restrictScalars.smul_def fR r n
    have hmn : r • moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m n =
        actMN'.hom.app V (fR r, B.hom.app V (m, n)) := by
      exact ModuleCat.restrictScalars.smul_def fR r
        (moduleDirectImageLaxMonoidalMuBilinearFun φ M N V m n)
    rw [hn, hmn]
    exact ev _ _ tSmulRight (m, (fR r, n))

end CategoryTheory.Sheaf
