module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.nfold_pullback_iso

public section

open CategoryTheory Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

section DirectImagePureTensor

set_option backward.isDefEq.respectTransparency false

/-- Evaluating `moduleDirectImageLaxMonoidalEpsilon φ` at `1` gives the transported unit section
of `φ.geometric.R` applied to the multiplicative unit morphism of `S`. -/
theorem moduleDirectImageLaxMonoidalEpsilon_one
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S) (V : Cᵒᵖ) :
    let : Limits.PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
      φ.geometric.adj.rightAdjoint_preservesLimits
    let : Limits.PreservesFiniteProducts φ.geometric.R := inferInstance
    let : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
    let oneS : 𝟙_ (Sheaf K (Type w)) ⟶
        (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})).obj
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) :=
      ObjectProperty.homMk
        { app := fun U => TypeCat.ofHom fun _ => (1 : (ringCatSheaf S).obj.obj U)
          naturality := fun U V f => by
            ext _
            exact (map_one ((ringCatSheaf S).obj.map f).hom).symm }
    ((Sheaf.moduleDirectImageLaxMonoidalEpsilon φ).val.app V).hom
        (1 : (ringCatSheaf R).obj.obj V) =
      ((Functor.LaxMonoidal.ε φ.geometric.R ≫ φ.geometric.R.map oneS).hom.app V) PUnit.unit := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : Limits.PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
    φ.geometric.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts φ.geometric.R := inferInstance
  let : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
  have h1 : ((Sheaf.moduleDirectImageLaxMonoidalEpsilon φ).val.app V).hom
      (1 : (ringCatSheaf R).obj.obj V) =
      ((Sheaf.moduleDirectImageRingMap φ).hom.app V).hom (1 : (ringCatSheaf R).obj.obj V) := rfl
  rw [h1, map_one]
  rfl

/-- Sectionwise action of `(M ⊗ N) ⟶ G(A ⊗ B)` via `moduleDirectImageLaxMonoidalMu` on a pure
tensor section of `TauCeti.SheafOfModules.tensorProduct`. -/
theorem moduleDirectImageLaxMonoidalMu_pureTensor
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)}
    {N₁ N₂ : SheafOfModules.{w} (ringCatSheaf S)}
    (f₁ : M₁ ⟶ (Sheaf.moduleDirectImage φ).obj N₁)
    (f₂ : M₂ ⟶ (Sheaf.moduleDirectImage φ).obj N₂)
    (V : Cᵒᵖ) (x : M₁.val.obj V) (y : M₂.val.obj V) :
    let : CommSemiring ↑((ringCatSheaf R).obj.obj V) :=
      inferInstanceAs (CommSemiring ↑(R.obj.obj V))
    let tpR : TauCeti.SheafOfModules.tensorProduct R M₁ M₂ ≅ M₁ ⊗ M₂ :=
      (TauCeti.SheafOfModules.tensorProductIso R M₁ M₂) ≪≫ (M₁.tensorUnderlyingIso M₂).symm
    ((((TauCeti.SheafOfModules.tensorProductIso R M₁ M₂).inv ≫ tpR.hom ≫ (f₁ ⊗ₘ f₂) ≫
      Sheaf.moduleDirectImageLaxMonoidalMu φ N₁ N₂).val.app V).hom
      (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
        (M₁.val ⊗ M₂.val)).app' V
        (TensorProduct.tmul ((ringCatSheaf R).obj.obj V) x y))) =
    Sheaf.moduleDirectImageLaxMonoidalMuBilinearFun φ N₁ N₂ V
      ((f₁.val.app V).hom x) ((f₂.val.app V).hom y) := by
  dsimp only
  let : CommSemiring ↑((ringCatSheaf R).obj.obj V) :=
    inferInstanceAs (CommSemiring ↑(R.obj.obj V))
  let G := Sheaf.moduleDirectImage φ
  let tpR : TauCeti.SheafOfModules.tensorProduct R M₁ M₂ ≅ M₁ ⊗ M₂ :=
    (TauCeti.SheafOfModules.tensorProductIso R M₁ M₂) ≪≫ (M₁.tensorUnderlyingIso M₂).symm
  let gPresheaf : ((G.obj N₁).val ⊗ (G.obj N₂).val) ⟶
      (SheafOfModules.forget (ringCatSheaf R) ⋙
        PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).obj (G.obj (N₁ ⊗ N₂)) :=
    { app := fun U => Sheaf.moduleDirectImageLaxMonoidalMuPresheafApp φ N₁ N₂ U
      naturality := fun {_ _} g =>
        Sheaf.moduleDirectImageLaxMonoidalMuPresheafNaturality φ N₁ N₂ g }
  have h1 : (TauCeti.SheafOfModules.tensorProductIso R M₁ M₂).inv ≫
      tpR.hom ≫ (f₁ ⊗ₘ f₂) ≫ Sheaf.moduleDirectImageLaxMonoidalMu φ N₁ N₂ =
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map (f₁.val ⊗ₘ f₂.val) ≫
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).homEquiv
          ((G.obj N₁).val ⊗ (G.obj N₂).val) (G.obj (N₁ ⊗ N₂))).symm gPresheaf := by
    have htp : (TauCeti.SheafOfModules.tensorProductIso R M₁ M₂).inv ≫ tpR.hom =
        (M₁.tensorUnderlyingIso M₂).inv := by
      simp only [tpR, Iso.trans_hom, Iso.symm_hom, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, ← Category.assoc, htp, Sheaf.moduleDirectImageLaxMonoidalMu]
    have hnat := SheafOfModules.tensorUnderlyingIso_naturality f₁ f₂
    rw [Category.assoc ((M₁.tensorUnderlyingIso M₂).inv), ← Category.assoc (f₁ ⊗ₘ f₂), hnat]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  have hSheafEq :
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          (M₁.val ⊗ M₂.val) ≫
        (SheafOfModules.forget (ringCatSheaf R) ⋙
          PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
          ((TauCeti.SheafOfModules.tensorProductIso R M₁ M₂).inv ≫
            tpR.hom ≫ (f₁ ⊗ₘ f₂) ≫ Sheaf.moduleDirectImageLaxMonoidalMu φ N₁ N₂) =
      (f₁.val ⊗ₘ f₂.val) ≫ gPresheaf := by
    rw [h1, Functor.map_comp, ← Category.assoc]
    have hunitNat := (PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringCatSheaf R).obj)).unit.naturality (f₁.val ⊗ₘ f₂.val)
    dsimp only [Functor.comp_map, Functor.id_map] at hunitNat ⊢
    rw [← hunitNat, Category.assoc]
    exact congrArg ((f₁.val ⊗ₘ f₂.val) ≫ ·)
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringCatSheaf R).obj)).homEquiv _ _).apply_symm_apply gPresheaf)
  have hU := ConcreteCategory.congr_hom
    (congrArg (fun h : (M₁.val ⊗ M₂.val) ⟶ _ => h.app' V) hSheafEq)
    (TensorProduct.tmul ((ringCatSheaf R).obj.obj V) x y)
  refine hU.trans ?_
  have htmul :
      ((f₁.val ⊗ₘ f₂.val).app' V).hom
        (TensorProduct.tmul ((ringCatSheaf R).obj.obj V) x y) =
      TensorProduct.tmul ((ringCatSheaf R).obj.obj V)
        ((f₁.val.app V).hom x) ((f₂.val.app V).hom y) := by
    rw [PresheafOfModulesOfCommRing.tensorHom_app]
    rfl
  change (gPresheaf.app V).hom
      (((f₁.val ⊗ₘ f₂.val).app' V).hom (TensorProduct.tmul ((ringCatSheaf R).obj.obj V) x y)) = _
  rw [htmul]
  exact TensorProduct.lift.tmul _ _

/-- Recursive factorization of `nFoldDiagSheaf` in degree `n + 2` through the binary tensor
bilinear sheaf map, polymorphic in any module sheaf `E`. -/
theorem nFoldDiagSheaf_succ_eq
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (S : Sheaf K CommRingCat.{w}) (E : SheafOfModules.{w} (ringCatSheaf S)) (n : ℕ) :
    let : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let underS := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
    let prevS := (TauCeti.SheafOfModules.nFoldSheafTensorPower S E (n + 1)).1
    let tpS : TauCeti.SheafOfModules.tensorProduct S E prevS ≅ E ⊗ prevS :=
      (TauCeti.SheafOfModules.tensorProductIso S E prevS) ≪≫
        (E.tensorUnderlyingIso prevS).symm
    CartesianMonoidalCategory.lift (𝟙 (underS.obj E)) (nFoldDiagSheaf S E (n + 1)) ≫
      Sheaf.moduleTensorBilinearSheafMap S E prevS ≫
      underS.map tpS.inv =
    nFoldDiagSheaf S E (n + 2) := by
  dsimp only
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let underS := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
  let prevS := (TauCeti.SheafOfModules.nFoldSheafTensorPower S E (n + 1)).1
  let tpS : TauCeti.SheafOfModules.tensorProduct S E prevS ≅ E ⊗ prevS :=
    (TauCeti.SheafOfModules.tensorProductIso S E prevS) ≪≫
      (E.tensorUnderlyingIso prevS).symm
  apply InducedCategory.hom_ext
  ext U u
  let : CommSemiring ↑((ringCatSheaf S).obj.obj U) :=
    inferInstanceAs (CommSemiring ↑(S.obj.obj U))
  have htpSinv : (E.tensorUnderlyingIso prevS).inv ≫ tpS.inv =
      (TauCeti.SheafOfModules.tensorProductIso S E prevS).inv := by
    simp only [tpS, Iso.trans_inv, Iso.symm_inv, Iso.inv_hom_id_assoc]
  have h1 :
      ((CartesianMonoidalCategory.lift (𝟙 (underS.obj E)) (nFoldDiagSheaf S E (n + 1)) ≫
        Sheaf.moduleTensorBilinearSheafMap S E prevS ≫
        underS.map tpS.inv).hom.app U) u =
      (((E.tensorUnderlyingIso prevS).inv ≫ tpS.inv).val.app U).hom
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app
          (E.val ⊗ prevS.val)).app U
          (TensorProduct.tmul ((ringCatSheaf S).obj.obj U) u
            ((nFoldDiagSheaf S E (n + 1)).hom.app U u))) := rfl
  refine h1.trans ?_
  rw [nFoldDiagSheaf_hom_app_apply S E (n + 1) U u]
  refine (ConcreteCategory.congr_hom
    (congrArg (fun h : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf S).obj)).obj
        (E.val ⊗ prevS.val) ⟶ _ => h.val.app U) htpSinv)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app
      (E.val ⊗ prevS.val)).app U
      (TensorProduct.tmul ((ringCatSheaf S).obj.obj U) u
        ((TauCeti.SheafOfModules.nFoldSheafTensorPower S E (n + 1)).2 U
          (fun _ => u))))).trans ?_
  exact (nFoldDiagSheaf_hom_app_apply S E (n + 2) U u).symm

/-- Unfolding formula for the diagonal pure tensor section of `nFoldSheafTensorPower` in
degree `n + 2`. -/
theorem nFoldSheafTensorPower_succ_pureTensor_diag
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (ringCatSheaf R)) (n : ℕ)
    (V : Cᵒᵖ) (x : M.val.obj V) :
    let : CommSemiring ↑((ringCatSheaf R).obj.obj V) :=
      inferInstanceAs (CommSemiring ↑(R.obj.obj V))
    let prevR := (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 1)).1
    (TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 2)).2 V (fun _ => x) =
    ((TauCeti.SheafOfModules.tensorProductIso R M prevR).inv.val.app V).hom
      (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
        (M.val ⊗ prevR.val)).app' V
        (TensorProduct.tmul ((ringCatSheaf R).obj.obj V) x
          ((TauCeti.SheafOfModules.nFoldSheafTensorPower R M (n + 1)).2 V (fun _ => x)))) := rfl

/-- Evaluating a direct-image compatibility square at a section `x` over `V`. -/
theorem diag_directImage_apply
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    {A B : SheafOfModules.{w} (ringCatSheaf R)}
    {A' B' : SheafOfModules.{w} (ringCatSheaf S)}
    (dR : (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj A ⟶
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj B)
    (dS : (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})).obj A' ⟶
      (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})).obj B')
    (f₁ : A ⟶ (Sheaf.moduleDirectImage φ).obj A')
    (f₂ : B ⟶ (Sheaf.moduleDirectImage φ).obj B')
    (heq : dR ≫ (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map f₂ =
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map f₁ ≫
        φ.geometric.R.map dS)
    (V : Cᵒᵖ) (x : A.val.obj V) :
    (f₂.val.app V).hom (dR.hom.app V x) =
      (φ.geometric.R.map dS).hom.app V ((f₁.val.app V).hom x) :=
  ConcreteCategory.congr_hom (CC := fun T => T)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom heq) V) x

/-- Evaluating `moduleDirectImageLaxMonoidalMuBilinearFun` followed by a direct-image morphism
in terms of `CartesianMonoidalCategory.lift` and `LaxMonoidal.μ`, polymorphic in `E₁, E₂, E₃`. -/
theorem directImage_bilinear_lift_apply
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    {E₁ E₂ E₃ : SheafOfModules.{w} (ringCatSheaf S)}
    (t : E₁ ⊗ E₂ ⟶ E₃)
    (g : φ.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})).obj E₁) ⟶
      φ.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})).obj E₂))
    (V : Cᵒᵖ) (u : ((Sheaf.moduleDirectImage φ).obj E₁).val.obj V) :
    let : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : Limits.PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
      φ.geometric.adj.rightAdjoint_preservesLimits
    let : Limits.PreservesFiniteProducts φ.geometric.R := inferInstance
    let : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
    let underS := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (CategoryTheory.forget AddCommGrpCat.{w})
    (((Sheaf.moduleDirectImage φ).map t).val.app V).hom
      (Sheaf.moduleDirectImageLaxMonoidalMuBilinearFun φ E₁ E₂ V u (g.hom.app V u)) =
    ((CartesianMonoidalCategory.lift (𝟙 (φ.geometric.R.obj (underS.obj E₁))) g ≫
      Functor.LaxMonoidal.μ φ.geometric.R (underS.obj E₁) (underS.obj E₂) ≫
      φ.geometric.R.map (Sheaf.moduleTensorBilinearSheafMap S E₁ E₂) ≫
      φ.geometric.R.map (underS.map t)).hom.app V) u := rfl

/-- Abstract unit identity: postcomposing `adj.unit.app A` with `G.map (Iso.refl (F.obj A)).inv`
returns `adj.unit.app A`. -/
theorem adj_unit_comp_refl
    {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} (adj : F ⊣ G) (A : C₁) :
    adj.unit.app A ≫ G.map (Iso.refl (F.obj A)).inv = adj.unit.app A := by
  rw [Iso.refl_inv, G.map_id]
  exact Category.comp_id _

end DirectImagePureTensor

end HodgeAtoms.Stack
