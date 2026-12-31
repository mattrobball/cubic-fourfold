module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ, the lax monoidal tensor comparison moduleDirectImageLaxMonoidalMu φ is natural in both sheaf-of-modules arguments. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_naturality"]
theorem moduleDirectImageLaxMonoidalMuNaturality
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    {M M' N N' : SheafOfModules.{w} (ringCatSheaf S)}
    (f : M ⟶ M') (g : N ⟶ N') :
    ((moduleDirectImage φ).map f ⊗ₘ (moduleDirectImage φ).map g) ≫
      moduleDirectImageLaxMonoidalMu φ M' N' =
    moduleDirectImageLaxMonoidalMu φ M N ≫
      (moduleDirectImage φ).map (f ⊗ₘ g) := by
  -- μ = tensorUnderlyingIso.hom ≫ (sheafification adjunct of the presheaf tensor map).
  simp only [moduleDirectImageLaxMonoidalMu]
  rw [_root_.SheafOfModules.tensorUnderlyingIso_naturality_assoc
    ((moduleDirectImage φ).map f) ((moduleDirectImage φ).map g)]
  simp only [Category.assoc]
  rw [cancel_epi (((moduleDirectImage φ).obj M).tensorUnderlyingIso
    ((moduleDirectImage φ).obj N)).hom]
  -- Both sides are sheafification adjuncts of presheaf morphisms.
  rw [← (PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringCatSheaf R).obj)).homEquiv_naturality_left_symm]
  rw [← (PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringCatSheaf R).obj)).homEquiv_naturality_right_symm]
  rw [Equiv.apply_eq_iff_eq
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).homEquiv
      (((moduleDirectImage φ).obj M).val ⊗ ((moduleDirectImage φ).obj N).val)
      ((moduleDirectImage φ).obj (M' ⊗ N'))).symm]
  -- Presheaf tensor map is natural in the two module morphisms.
  apply PresheafOfModules.hom_ext
  intro V
  simp only [PresheafOfModules.comp_app]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  have hApp := PresheafOfModulesOfCommRing.tensorHom_app
    ((moduleDirectImage φ).map f).val ((moduleDirectImage φ).map g).val V
  simp only [hApp, moduleDirectImageLaxMonoidalMuPresheafApp, ModuleCat.hom_comp,
    ModuleCat.hom_ofHom, LinearMap.comp_apply, Functor.comp_map, SheafOfModules.forget_map,
    PresheafOfModules.restrictScalars_map_app]
  have hT :
      (ModuleCat.Hom.hom
          (PresheafOfModules.Hom.app' ((moduleDirectImage φ).map f).val V ⊗ₘ
            PresheafOfModules.Hom.app' ((moduleDirectImage φ).map g).val V))
        (m ⊗ₜ[↑(R.obj.obj V)] n) =
      (ModuleCat.Hom.hom (((moduleDirectImage φ).map f).val.app V)) m ⊗ₜ[↑(R.obj.obj V)]
        (ModuleCat.Hom.hom (((moduleDirectImage φ).map g).val.app V)) n := by
    rfl
  have hLiftL :
      (TensorProduct.lift (moduleDirectImageLaxMonoidalMuBilinear φ M' N' V))
          ((ModuleCat.Hom.hom
              (PresheafOfModules.Hom.app' ((moduleDirectImage φ).map f).val V ⊗ₘ
                PresheafOfModules.Hom.app' ((moduleDirectImage φ).map g).val V))
            (m ⊗ₜ[↑(R.obj.obj V)] n)) =
        (moduleDirectImageLaxMonoidalMuBilinear φ M' N' V)
          ((ModuleCat.Hom.hom (((moduleDirectImage φ).map f).val.app V)) m)
          ((ModuleCat.Hom.hom (((moduleDirectImage φ).map g).val.app V)) n) := by
    rw [hT]
    rfl
  have hLiftR :
      (TensorProduct.lift (moduleDirectImageLaxMonoidalMuBilinear φ M N V))
          (m ⊗ₜ[↑(R.obj.obj V)] n) =
        (moduleDirectImageLaxMonoidalMuBilinear φ M N V) m n := by
    rfl
  erw [hLiftL, hLiftR]
  have hFun {P Q : SheafOfModules.{w} (ringCatSheaf S)}
      (p : ((moduleDirectImage φ).obj P).val.obj V)
      (q : ((moduleDirectImage φ).obj Q).val.obj V) :
      (moduleDirectImageLaxMonoidalMuBilinear φ P Q V) p q =
        moduleDirectImageLaxMonoidalMuBilinearFun φ P Q V p q :=
    rfl
  erw [hFun, hFun]
  have hToFun {P Q : SheafOfModules.{w} (ringCatSheaf S)} (h : P ⟶ Q)
      (x : ((moduleDirectImage φ).obj P).val.obj V) :
      (ModuleCat.Hom.hom (((moduleDirectImage φ).map h).val.app V)) x =
        (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
              sheafCompose K (forget AddCommGrpCat.{w})) ⋙
            φ.geometric.R).map h).hom.app V x := by
    rfl
  have hRestrict {X Y : ModuleCat.{w} ↑((ringCatSheaf R).obj.obj V)} (ψ : X ⟶ Y) (x : X) :
      (ModuleCat.Hom.hom
          ((ModuleCat.restrictScalars
              (RingCat.Hom.hom (NatTrans.app (𝟙 ((ringCatSheaf R).obj)) V))).map ψ)) x =
        ModuleCat.Hom.hom ψ x := by
    rw [NatTrans.id_app, RingCat.hom_id]
    simp
  erw [hToFun, hToFun (h := g), hRestrict, hToFun (h := f ⊗ₘ g)]
  let under := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})
  let : PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
    φ.geometric.adj.rightAdjoint_preservesLimits
  let : PreservesFiniteProducts φ.geometric.R := inferInstance
  let : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
  have hBF {P Q : SheafOfModules.{w} (ringCatSheaf S)}
      (p : ((moduleDirectImage φ).obj P).val.obj V)
      (q : ((moduleDirectImage φ).obj Q).val.obj V) :
      moduleDirectImageLaxMonoidalMuBilinearFun φ P Q V p q =
        ((Functor.LaxMonoidal.μ φ.geometric.R (under.obj P) (under.obj Q) ≫
            φ.geometric.R.map (moduleTensorBilinearSheafMap S P Q)).hom.app V) (p, q) := by
    rfl
  erw [hBF, hBF]
  let ρ := φ.geometric.R
  let uf := under.map f
  let ug := under.map g
  let ufg := under.map (f ⊗ₘ g)
  have hSheaf :
      (ρ.map uf ⊗ₘ ρ.map ug) ≫
          Functor.LaxMonoidal.μ ρ (under.obj M') (under.obj N') ≫
            ρ.map (moduleTensorBilinearSheafMap S M' N') =
        Functor.LaxMonoidal.μ ρ (under.obj M) (under.obj N) ≫
          ρ.map (moduleTensorBilinearSheafMap S M N) ≫ ρ.map ufg := by
    rw [Functor.LaxMonoidal.μ_natural_assoc]
    rw [← ρ.map_comp, ← ρ.map_comp]
    congr 1
    refine congrArg ρ.map ?_
    apply Sheaf.hom_ext
    ext W y
    simp only [moduleTensorBilinearSheafMap, ObjectProperty.homMk_hom,
      ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      TypeCat.Fun.toFun_apply, CategoryTheory.comp_apply, TypeCat.ofHom_apply]
    have hFst := congr_fun (congr_arg
        (fun φ : under.obj M ⊗ under.obj N ⟶ under.obj M' ↦
          (ConcreteCategory.hom (φ.hom.app W) : _ → _))
        (CartesianMonoidalCategory.tensorHom_fst uf ug)) y
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      CategoryTheory.comp_apply] at hFst
    have hSnd := congr_fun (congr_arg
        (fun φ : under.obj M ⊗ under.obj N ⟶ under.obj N' ↦
          (ConcreteCategory.hom (φ.hom.app W) : _ → _))
        (CartesianMonoidalCategory.tensorHom_snd uf ug)) y
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      CategoryTheory.comp_apply] at hSnd
    rw [hFst, hSnd]
    have hUf {x : (under.obj M).obj.obj W} :
        (ConcreteCategory.hom (uf.hom.app W)) x = (ModuleCat.Hom.hom (f.val.app W)) x := by
      rfl
    have hUg {x : (under.obj N).obj.obj W} :
        (ConcreteCategory.hom (ug.hom.app W)) x = (ModuleCat.Hom.hom (g.val.app W)) x := by
      rfl
    erw [hUf, hUg]
    have hPure :
        (ModuleCat.Hom.hom (f.val.app W))
            ((ConcreteCategory.hom ((fst (under.obj M) (under.obj N)).hom.app W)) y) ⊗ₜ[↑(S.obj.obj W)]
          (ModuleCat.Hom.hom (g.val.app W))
            ((ConcreteCategory.hom ((snd (under.obj M) (under.obj N)).hom.app W)) y) =
        (ModuleCat.Hom.hom ((f.val ⊗ₘ g.val).app W))
          ((ConcreteCategory.hom ((fst (under.obj M) (under.obj N)).hom.app W)) y ⊗ₜ[↑(S.obj.obj W)]
            (ConcreteCategory.hom ((snd (under.obj M) (under.obj N)).hom.app W)) y) := by
      rfl
    erw [hPure]
    have hUnit (t : ↑((M.val ⊗ N.val).obj W)) :
        (ConcreteCategory.hom
            (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app
                (M'.val ⊗ N'.val)).app W))
          ((ModuleCat.Hom.hom ((f.val ⊗ₘ g.val).app W)) t) =
        (ModuleCat.Hom.hom
            (((PresheafOfModules.sheafification (𝟙 (ringCatSheaf S).obj)).map
                (f.val ⊗ₘ g.val)).val.app W))
          ((ConcreteCategory.hom
              (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app
                  (M.val ⊗ N.val)).app W)) t) := by
      have hEq := (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf S).obj)).unit_naturality (f.val ⊗ₘ g.val)
      have hFun := congr_fun (congr_arg
          (fun φ => (ConcreteCategory.hom (φ.app W) : _ → _)) hEq) t
      simp only [PresheafOfModules.comp_app, CategoryTheory.comp_apply, Functor.comp_map,
        SheafOfModules.forget_map, PresheafOfModules.restrictScalars_map_app] at hFun
      have hId {X Y : ModuleCat.{w} ↑((ringCatSheaf S).obj.obj W)} (ψ : X ⟶ Y) (x : X) :
          (ModuleCat.Hom.hom
              ((ModuleCat.restrictScalars
                  (RingCat.Hom.hom (NatTrans.app (𝟙 ((ringCatSheaf S).obj)) W))).map ψ)) x =
            ModuleCat.Hom.hom ψ x := by
        rw [NatTrans.id_app, RingCat.hom_id]
        simp
      erw [hId] at hFun
      exact hFun.symm
    erw [hUnit]
    have hInv :
        ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf S).obj)).map (f.val ⊗ₘ g.val)) ≫
            (M'.tensorUnderlyingIso N').inv =
          (M.tensorUnderlyingIso N).inv ≫ (f ⊗ₘ g) := by
      rw [Iso.comp_inv_eq, Category.assoc, _root_.SheafOfModules.tensorUnderlyingIso_naturality,
        Iso.inv_hom_id_assoc]
    have hUfg {x : (under.obj (M ⊗ N)).obj.obj W} :
        (ConcreteCategory.hom (ufg.hom.app W)) x = (ModuleCat.Hom.hom ((f ⊗ₘ g).val.app W)) x :=
      rfl
    erw [hUfg]
    have hInvFun := congr_fun (congr_arg
        (fun ψ : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf S).obj)).obj (M.val ⊗ N.val) ⟶
            M' ⊗ N' ↦ (ConcreteCategory.hom (ψ.val.app W) : _ → _)) hInv)
      ((ConcreteCategory.hom
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app
              (M.val ⊗ N.val)).app W))
        ((ConcreteCategory.hom ((fst (under.obj M) (under.obj N)).hom.app W)) y ⊗ₜ[↑(S.obj.obj W)]
          (ConcreteCategory.hom ((snd (under.obj M) (under.obj N)).hom.app W)) y))
    exact hInvFun
  have hSheafApp := congr_fun (congr_arg
      (fun ψ : ρ.obj (under.obj M) ⊗ ρ.obj (under.obj N) ⟶ ρ.obj (under.obj (M' ⊗ N')) ↦
        (ConcreteCategory.hom (ψ.hom.app V) : _ → _)) hSheaf) (m, n)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    CategoryTheory.comp_apply] at hSheafApp
  have hPair :
      (ConcreteCategory.hom ((ρ.map uf ⊗ₘ ρ.map ug).hom.app V)) (m, n) =
        ((ConcreteCategory.hom ((ρ.map uf).hom.app V)) m,
          (ConcreteCategory.hom ((ρ.map ug).hom.app V)) n) := by
    apply Prod.ext
    · have h1 := congr_fun (congr_arg
          (fun ψ : ρ.obj (under.obj M) ⊗ ρ.obj (under.obj N) ⟶ ρ.obj (under.obj M') ↦
            (ConcreteCategory.hom (ψ.hom.app V) : _ → _))
          (CartesianMonoidalCategory.tensorHom_fst (ρ.map uf) (ρ.map ug))) (m, n)
      simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
        CategoryTheory.comp_apply] at h1
      exact h1
    · have h2 := congr_fun (congr_arg
          (fun ψ : ρ.obj (under.obj M) ⊗ ρ.obj (under.obj N) ⟶ ρ.obj (under.obj N') ↦
            (ConcreteCategory.hom (ψ.hom.app V) : _ → _))
          (CartesianMonoidalCategory.tensorHom_snd (ρ.map uf) (ρ.map ug))) (m, n)
      simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
        CategoryTheory.comp_apply] at h2
      exact h2
  rw [hPair] at hSheafApp
  exact hSheafApp

end CategoryTheory.Sheaf
