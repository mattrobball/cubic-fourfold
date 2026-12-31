module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_geometric_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

private theorem forget_mu_comp_map_moduleDirectImageLaxMonoidalMu_aux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (ψ : RingedToposMorphism R S)
    (A' B' : SheafOfModules.{w} (ringCatSheaf S)) (W : Cᵒᵖ) :
    ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R))
        ((moduleDirectImage ψ).obj A') ((moduleDirectImage ψ).obj B') ≫
      (SheafOfModules.forget (ringCatSheaf R)).map
        (moduleDirectImageLaxMonoidalMu ψ A' B')).app W) =
    ModuleCat.ofHom (TensorProduct.lift (moduleDirectImageLaxMonoidalMuBilinear ψ A' B' W)) := by
  have hshR : TauCeti.SheafOfModules.sheafificationForgetAdjunction R =
      PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj) := by
    apply Adjunction.ext
    ext P : 2
    exact TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app R P
  rw [TauCeti.SheafOfModules.forget_μ_comp_map, hshR]
  have h1 : (((moduleDirectImage ψ).obj A').tensorUnderlyingIso ((moduleDirectImage ψ).obj B')).inv ≫
      moduleDirectImageLaxMonoidalMu ψ A' B' =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).homEquiv
        (((moduleDirectImage ψ).obj A').val ⊗ ((moduleDirectImage ψ).obj B').val)
        ((moduleDirectImage ψ).obj (A' ⊗ B'))).symm
        { app V' := moduleDirectImageLaxMonoidalMuPresheafApp ψ A' B' V'
          naturality {_ _} g := moduleDirectImageLaxMonoidalMuPresheafNaturality ψ A' B' g } := by
    dsimp only [moduleDirectImageLaxMonoidalMu]
    exact Iso.inv_hom_id_assoc _ _
  rw [h1]
  exact congrArg (fun t => t.app W)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).homEquiv
      (((moduleDirectImage ψ).obj A').val ⊗ ((moduleDirectImage ψ).obj B').val)
      ((moduleDirectImage ψ).obj (A' ⊗ B'))).apply_symm_apply _)

private theorem geometric_homEquiv_δ_comp
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K)
    {X₁ X₂ : Sheaf J (Type w)} {Z₁ : Sheaf K (Type w)}
    (b' : f.L.obj X₁ ⊗ f.L.obj X₂ ⟶ Z₁) :
    letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    letI : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
    letI : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts f.R := inferInstance
    letI : f.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.R
    f.adj.homEquiv (X₁ ⊗ X₂) Z₁ (Functor.OplaxMonoidal.δ f.L X₁ X₂ ≫ b') =
    (f.adj.unit.app X₁ ⊗ₘ f.adj.unit.app X₂) ≫
      Functor.LaxMonoidal.μ f.R (f.L.obj X₁) (f.L.obj X₂) ≫
      f.R.map b' := by
  let _ : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let _ : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
  let _ : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  let _ : PreservesFiniteProducts f.R := inferInstance
  let _ : f.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.R
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ f.R.map b') ?_
  apply (cancel_mono (Functor.OplaxMonoidal.δ f.R (f.L.obj X₁) (f.L.obj X₂))).mp
  rw [Category.assoc, Category.assoc, Functor.Monoidal.μ_δ]
  erw [Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc]
    have h1 : Functor.OplaxMonoidal.δ f.R (f.L.obj X₁) (f.L.obj X₂) ≫
        fst (f.R.obj (f.L.obj X₁)) (f.R.obj (f.L.obj X₂)) =
        f.R.map (fst (f.L.obj X₁) (f.L.obj X₂)) := by
      simp
    rw [h1, ← Functor.map_comp]
    have h2 : Functor.OplaxMonoidal.δ f.L X₁ X₂ ≫ fst (f.L.obj X₁) (f.L.obj X₂) =
        f.L.map (fst X₁ X₂) := by
      simp
    rw [h2]
    have hnat := f.adj.unit.naturality (fst X₁ X₂)
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
    exact hnat.symm.trans (CartesianMonoidalCategory.tensorHom_fst _ _).symm
  · rw [Category.assoc, Category.assoc]
    have h1 : Functor.OplaxMonoidal.δ f.R (f.L.obj X₁) (f.L.obj X₂) ≫
        snd (f.R.obj (f.L.obj X₁)) (f.R.obj (f.L.obj X₂)) =
        f.R.map (snd (f.L.obj X₁) (f.L.obj X₂)) := by
      simp
    rw [h1, ← Functor.map_comp]
    have h2 : Functor.OplaxMonoidal.δ f.L X₁ X₂ ≫ snd (f.L.obj X₁) (f.L.obj X₂) =
        f.L.map (snd X₁ X₂) := by
      simp
    rw [h2]
    have hnat := f.adj.unit.naturality (snd X₁ X₂)
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
    exact hnat.symm.trans (CartesianMonoidalCategory.tensorHom_snd _ _).symm

private theorem moduleInverseImage_V_obj
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (R : Sheaf J CommRingCat.{w}) (f : GeometricMorphism J K)
    (X : SheafOfModules.{w} (ringCatSheaf R)) :
    (SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage f).obj R)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj ((moduleInverseImage f R).obj X) =
    f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj X) := rfl

private theorem pairing_after_adjunction_aux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {B : Sheaf K CommRingCat.{w}}
    (φ₀ : RingedToposMorphism R B)
    (L : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf B))
    (M N : SheafOfModules.{w} (ringCatSheaf R))
    {Y₁ Y₂ : Sheaf K (Type w)}
    (hY₁ : (SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj (L.obj M) = Y₁)
    (hY₂ : (SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj (L.obj N) = Y₂)
    (uM : (𝟭 (SheafOfModules.{w} (ringCatSheaf R))).obj M ⟶ (L ⋙ moduleDirectImage φ₀).obj M)
    (uN : (𝟭 (SheafOfModules.{w} (ringCatSheaf R))).obj N ⟶ (L ⋙ moduleDirectImage φ₀).obj N)
    (pM : (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M ⟶
      φ₀.geometric.R.obj Y₁)
    (pN : (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj N ⟶
      φ₀.geometric.R.obj Y₂)
    (b' : Y₁ ⊗ Y₂ ⟶
      (SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj (L.obj M ⊗ L.obj N))
    (hb' : hY₁ ▸ hY₂ ▸ moduleTensorBilinearSheafMap B (L.obj M) (L.obj N) = b')
    (hpM : ∀ (W : Cᵒᵖ) (m : M.val.obj W),
      (hY₁ ▸ (uM.val.app W m :
        (φ₀.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj (L.obj M))).obj.obj W)) = pM.hom.app W m)
    (hpN : ∀ (W : Cᵒᵖ) (n : N.val.obj W),
      (hY₂ ▸ (uN.val.app W n :
        (φ₀.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj (L.obj N))).obj.obj W)) = pN.hom.app W n) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let G := moduleDirectImage φ₀
    letI : PreservesLimitsOfSize.{0, 0} φ₀.geometric.R := φ₀.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts φ₀.geometric.R := inferInstance
    letI : φ₀.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ₀.geometric.R
    letI := moduleDirectImageLaxMonoidal R B φ₀
    moduleTensorBilinearSheafMap R M N ≫
      U.map ((uM ⊗ₘ uN) ≫ Functor.LaxMonoidal.μ G (L.obj M) (L.obj N)) =
    (pM ⊗ₘ pN) ≫
      Functor.LaxMonoidal.μ φ₀.geometric.R Y₁ Y₂ ≫
      φ₀.geometric.R.map b' := by
  subst hY₁
  subst hY₂
  subst hb'
  intro U G
  let V := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
  let A' := L.obj M
  let B' := L.obj N
  let uM' : M ⟶ G.obj A' := uM
  let uN' : N ⟶ G.obj B' := uN
  let _ : PreservesLimitsOfSize.{0, 0} φ₀.geometric.R := φ₀.geometric.adj.rightAdjoint_preservesLimits
  let _ : PreservesFiniteProducts φ₀.geometric.R := inferInstance
  let _ : φ₀.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ₀.geometric.R
  let _ : G.LaxMonoidal := moduleDirectImageLaxMonoidal R B φ₀
  let k : M ⊗ N ⟶ G.obj (A' ⊗ B') := (uM' ⊗ₘ uN') ≫ moduleDirectImageLaxMonoidalMu φ₀ A' B'
  ext W x
  let m : M.val.obj W := (fst (U.obj M) (U.obj N)).hom.app W x
  let n : N.val.obj W := (snd (U.obj M) (U.obj N)).hom.app W x
  have hL_eval :
      ((moduleTensorBilinearSheafMap R M N ≫ U.map k).hom.app W) x =
      (ModuleCat.Hom.hom
        ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) M N ≫
          (SheafOfModules.forget (ringCatSheaf R)).map k).app W)) (m ⊗ₜ[↑(R.obj.obj W)] n) := by
    change (k.val.app W)
      ((M.tensorUnderlyingIso N).inv.val.app W
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          (M.val ⊗ N.val)).app W (m ⊗ₜ[↑(R.obj.obj W)] n))) = _
    rw [PresheafOfModules.comp_app, TauCeti.SheafOfModules.forget_μ]
    simp only [TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]
    rfl
  refine hL_eval.trans ?_
  have hmor :
      Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) M N ≫
        (SheafOfModules.forget (ringCatSheaf R)).map k =
      ((SheafOfModules.forget (ringCatSheaf R)).map uM' ⊗ₘ
          (SheafOfModules.forget (ringCatSheaf R)).map uN') ≫
        (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) (G.obj A') (G.obj B') ≫
          (SheafOfModules.forget (ringCatSheaf R)).map
            (moduleDirectImageLaxMonoidalMu φ₀ A' B')) := by
    dsimp only [k]
    rw [Functor.map_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural, Category.assoc]
  rw [hmor, PresheafOfModules.comp_app, forget_mu_comp_map_moduleDirectImageLaxMonoidalMu_aux φ₀ A' B' W]
  have htmul_map :
      (ModuleCat.Hom.hom
        (((SheafOfModules.forget (ringCatSheaf R)).map uM' ⊗ₘ
          (SheafOfModules.forget (ringCatSheaf R)).map uN').app W))
        (m ⊗ₜ[↑(R.obj.obj W)] n) =
      (uM'.val.app W m) ⊗ₜ[↑(R.obj.obj W)] (uN'.val.app W n) := rfl
  have hcomp_app :
      ModuleCat.Hom.hom
        ((((SheafOfModules.forget (ringCatSheaf R)).map uM' ⊗ₘ
            (SheafOfModules.forget (ringCatSheaf R)).map uN').app W) ≫
          ModuleCat.ofHom (TensorProduct.lift (moduleDirectImageLaxMonoidalMuBilinear φ₀ A' B' W)))
        (m ⊗ₜ[↑(R.obj.obj W)] n) =
      ModuleCat.Hom.hom (ModuleCat.ofHom (TensorProduct.lift
          (moduleDirectImageLaxMonoidalMuBilinear φ₀ A' B' W)))
        ((uM'.val.app W m) ⊗ₜ[↑(R.obj.obj W)] (uN'.val.app W n)) :=
    congrArg (ModuleCat.Hom.hom (ModuleCat.ofHom (TensorProduct.lift
      (moduleDirectImageLaxMonoidalMuBilinear φ₀ A' B' W)))) htmul_map
  refine hcomp_app.trans ?_
  have hlift :
      ModuleCat.Hom.hom (ModuleCat.ofHom (TensorProduct.lift
        (moduleDirectImageLaxMonoidalMuBilinear φ₀ A' B' W)))
        ((uM'.val.app W m) ⊗ₜ[↑(R.obj.obj W)] (uN'.val.app W n)) =
      moduleDirectImageLaxMonoidalMuBilinearFun φ₀ A' B' W (uM'.val.app W m) (uN'.val.app W n) :=
    TensorProduct.lift.tmul (f' := moduleDirectImageLaxMonoidalMuBilinear φ₀ A' B' W) _ _
  refine hlift.trans ?_
  have hpair :
      ((uM'.val.app W m), (uN'.val.app W n)) = ((pM ⊗ₘ pN).hom.app W) x := by
    apply Prod.ext
    · have h1 := congrArg (fun t => t.hom.app W x)
        (CartesianMonoidalCategory.tensorHom_fst pM pN)
      exact (hpM W m).trans h1.symm
    · have h2 := congrArg (fun t => t.hom.app W x)
        (CartesianMonoidalCategory.tensorHom_snd pM pN)
      exact (hpN W n).trans h2.symm
  have hbilin :
      moduleDirectImageLaxMonoidalMuBilinearFun φ₀ A' B' W (uM'.val.app W m) (uN'.val.app W n) =
      ((Functor.LaxMonoidal.μ φ₀.geometric.R (V.obj A') (V.obj B') ≫
        φ₀.geometric.R.map (moduleTensorBilinearSheafMap B A' B')).hom.app W)
        ((uM'.val.app W m), (uN'.val.app W n)) := rfl
  exact hbilin.trans (congrArg
    ((Functor.LaxMonoidal.μ φ₀.geometric.R (V.obj A') (V.obj B') ≫
      φ₀.geometric.R.map (moduleTensorBilinearSheafMap B A' B')).hom.app W)
    hpair)

private theorem moduleInverseImage_V_map_L_map
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (R : Sheaf J CommRingCat.{w}) (f : GeometricMorphism J K)
    {X Y : SheafOfModules.{w} (ringCatSheaf R)} (p : X ⟶ Y) :
    (SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage f).obj R)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).map ((moduleInverseImage f R).map p) =
    f.L.map ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).map p) := rfl

private theorem moduleInverseImage_V_map_counit
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (R : Sheaf J CommRingCat.{w}) (f : GeometricMorphism J K)
    (Z : SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f).obj R))) :
    let φ₀ : RingedToposMorphism R ((ringedInverseImage f).obj R) :=
      { geometric := f, structureMap := 𝟙 _ }
    (SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage f).obj R)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).map
        ((moduleInverseImageDirectImageAdjunction φ₀).counit.app Z) =
    f.adj.counit.app ((SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage f).obj R)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj Z) := rfl

private theorem moduleInverseImage_unit_app_eq
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (R : Sheaf J CommRingCat.{w}) (f : GeometricMorphism J K)
    (X : SheafOfModules.{w} (ringCatSheaf R)) (W : Cᵒᵖ) (x : X.val.obj W) :
    let φ₀ : RingedToposMorphism R ((ringedInverseImage f).obj R) :=
      { geometric := f, structureMap := 𝟙 _ }
    (f.adj.unit.app ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj X)).hom.app W x =
    ((moduleInverseImageDirectImageAdjunction φ₀).unit.app X).val.app W x := rfl

private theorem geometric_homEquiv_LHS
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (R : Sheaf J CommRingCat.{w}) (f : GeometricMorphism J K)
    {X₁ : Sheaf J (Type w)} {Y : SheafOfModules.{w} (ringCatSheaf R)}
    {Z : SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f).obj R))}
    (p : X₁ ⟶ (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj Y)
    (q : Y ⟶ (moduleDirectImage { geometric := f, structureMap := 𝟙 ((ringedInverseImage f).obj R) }).obj Z) :
    let B := (ringedInverseImage f).obj R
    let L := moduleInverseImage f R
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let V := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    let φ₀ : RingedToposMorphism R B := { geometric := f, structureMap := 𝟙 _ }
    let a := moduleInverseImageDirectImageAdjunction φ₀
    f.adj.homEquiv X₁ (V.obj Z) (f.L.map p ≫ V.map (L.map q ≫ a.counit.app Z)) =
      p ≫ U.map q := by
  intro B L U V φ₀ a
  rw [Functor.map_comp, moduleInverseImage_V_map_L_map R f q, moduleInverseImage_V_map_counit R f Z]
  have hgen : ∀ {A₁ B₁ : Sheaf J (Type w)} {C₁ : Sheaf K (Type w)}
      (p' : A₁ ⟶ B₁) (q' : B₁ ⟶ f.R.obj C₁),
      f.adj.homEquiv A₁ C₁ (f.L.map p' ≫ f.L.map q' ≫ f.adj.counit.app C₁) = p' ≫ q' := by
    intro A₁ B₁ C₁ p' q'
    rw [← Functor.map_comp_assoc, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
    have hnat := f.adj.unit.naturality (p' ≫ q')
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
    rw [← hnat, Category.assoc, f.adj.right_triangle_components, Category.comp_id]
  exact hgen p (U.map q)

private theorem geometric_monoidal_of_adj_eq
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K)
    {X₁ X₂ : Sheaf J (Type w)} {Z : Sheaf K (Type w)}
    (lhs : f.L.obj (X₁ ⊗ X₂) ⟶ Z) (rhs : f.L.obj X₁ ⊗ f.L.obj X₂ ⟶ Z) :
    letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    letI : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
    letI : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts f.R := inferInstance
    letI : f.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.R
    f.adj.homEquiv (X₁ ⊗ X₂) Z lhs =
      (f.adj.unit.app X₁ ⊗ₘ f.adj.unit.app X₂) ≫
        Functor.LaxMonoidal.μ f.R (f.L.obj X₁) (f.L.obj X₂) ≫ f.R.map rhs →
    (Functor.LaxMonoidal.μ f.L X₁ X₂ ≫ lhs) = rhs := by
  let _ : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let _ : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
  let _ : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  let _ : PreservesFiniteProducts f.R := inferInstance
  let _ : f.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.R
  intro h
  have h' : lhs = Functor.OplaxMonoidal.δ f.L X₁ X₂ ≫ rhs :=
    (f.adj.homEquiv (X₁ ⊗ X₂) Z).injective (h.trans (geometric_homEquiv_δ_comp f rhs).symm)
  rw [h', ← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp]

set_option maxHeartbeats 800000 in
/-- After descent along the inverse image product comparison, the expanded mate composite and
the target pure-tensor pairing are equal as maps of underlying sheaves. -/
@[blueprint "module_inverse_image_tensor_pairing_after_product_descent"]
theorem moduleInverseImageTensorPairingAfterProductDescent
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
    let L := moduleInverseImage f R
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})
    let V := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})
    let φ₀ : RingedToposMorphism R B := { geometric := f, structureMap := 𝟙 _ }
    let G := moduleDirectImage φ₀
    let a := moduleInverseImageDirectImageAdjunction φ₀
    letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    letI : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
    letI := moduleDirectImageLaxMonoidal R B φ₀
    let k := (a.unit.app M ⊗ₘ a.unit.app N) ≫
      Functor.LaxMonoidal.μ G (L.obj M) (L.obj N)
    let μ := Functor.LaxMonoidal.μ f.L (U.obj M) (U.obj N)
    let b := moduleTensorBilinearSheafMap B (L.obj M) (L.obj N)
    (μ ≫ f.L.map (moduleTensorBilinearSheafMap R M N)) ≫
      V.map (L.map k ≫ a.counit.app (L.obj M ⊗ L.obj N)) = b := by
  intro B L U V φ₀ G a k μ b
  refine (Category.assoc μ _ _).trans ?_
  refine geometric_monoidal_of_adj_eq f
    (f.L.map (moduleTensorBilinearSheafMap R M N) ≫ V.map (L.map k ≫ a.counit.app (L.obj M ⊗ L.obj N)))
    b ?_
  refine (geometric_homEquiv_LHS R f (moduleTensorBilinearSheafMap R M N) k).trans ?_
  exact pairing_after_adjunction_aux φ₀ L M N
    (moduleInverseImage_V_obj R f M) (moduleInverseImage_V_obj R f N)
    (a.unit.app M) (a.unit.app N)
    (f.adj.unit.app (U.obj M)) (f.adj.unit.app (U.obj N))
    b rfl
    (fun W m => (moduleInverseImage_unit_app_eq R f M W m).symm)
    (fun W n => (moduleInverseImage_unit_app_eq R f N W n).symm)

end CategoryTheory.Sheaf
