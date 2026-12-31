module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cech_square_source_augmentation_cell_def.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bicategory Opposite SimplicialSpaceEtaleSite
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SM" => HodgeAtoms.Stack.ofPresheafHom
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option quotPrecheck false in
local notation "sectionMap(" X ", " V ", " P ", " s ")" =>
  ((sheafificationAdjunction (etaleTopology (X).toSchPseudofunctor) (Type _)).homEquiv
    (yoneda.obj V) P).symm (yonedaEquiv.symm s)

set_option backward.isDefEq.respectTransparency false in
private theorem etaleTwoCellIso_sections
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : f₁ ≅ f₂)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (l₂ : ((sectionPairFunctor f₂ hX hY).obj V).obj.obj (op V')) :
    let l₁ : ((sectionPairFunctor f₁ hX hY).obj V).obj.obj (op V') :=
      ⟨l₂.1, l₂.2 ≪≫ Bicategory.whiskerLeftIso V'.v γ.symm⟩
    let Q := (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V)
    sectionMap(Y, V', (sectionPairFunctor f₁ hX hY).obj V, l₁) ≫
        sectionPairsToEtaleInverseImage hX hY f₁ V ≫
        (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha.hom.app Q =
      sectionMap(Y, V', (sectionPairFunctor f₂ hX hY).obj V, l₂) ≫
        sectionPairsToEtaleInverseImage hX hY f₂ V := by
  intro l₁ Q
  let P₁ := sectionPairFunctor f₁ hX hY
  let P₂ := sectionPairFunctor f₂ hX hY
  let β : P₁ ⟶ P₂ :=
    { app := fun W => ObjectProperty.homMk
        { app := fun T => TypeCat.ofHom fun s =>
            ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso T.unop.v γ⟩
          naturality := fun T T' k => by
            ext ⟨φ, η⟩
            refine Sigma.ext rfl (heq_of_eq ?_)
            apply Iso.ext
            apply Pseudofunctor.StrongTrans.homCategory.ext
            intro S
            apply Cat.Hom₂.ext
            ext x
            rcases x with ⟨⟨x⟩⟩
            change (((η.hom.as.app S).toNatTrans.app
                (ULift.up (Discrete.mk (k.unop.φ.hom.app S.as x))) ≫
              (f₁.app S).toFunctor.map (k.unop.α S.as x).inv) ≫
                (γ.hom.as.app S).toNatTrans.app
                  ((T'.unop.v.app S).toFunctor.obj (ULift.up (Discrete.mk x)))) =
              (((η.hom.as.app S).toNatTrans.app
                (ULift.up (Discrete.mk (k.unop.φ.hom.app S.as x))) ≫
                (γ.hom.as.app S).toNatTrans.app
                  ((T.unop.v.app S).toFunctor.obj
                    (ULift.up (Discrete.mk (k.unop.φ.hom.app S.as x))))) ≫
              (f₂.app S).toFunctor.map (k.unop.α S.as x).inv)
            exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·)
                  ((γ.hom.as.app S).toNatTrans.naturality (k.unop.α S.as x).inv)).trans
                (Category.assoc _ _ _).symm) }
      naturality := fun _ _ _ => by
        ext T ⟨φ, η⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Iso.ext
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro S
        apply Cat.Hom₂.ext
        ext x
        exact Category.assoc _ _ _ }
  have hα_eq : (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha.hom.app Q =
      (uliftYoneda.{u + 1}.lan.map β).app Q.obj := by
    unfold etaleRingedToposTwoCellIso
    rw [(RingedToposMorphism.geometricIsoFromInverseImage_projections _).1]
    rfl
  have hβ_sec : sectionMap(Y, V', P₁.obj V, l₁) ≫ β.app V = sectionMap(Y, V', P₂.obj V, l₂) := by
    rw [← Adjunction.homEquiv_naturality_right_symm]
    congr 1
    apply yonedaEquiv.injective
    simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine Sigma.ext rfl (heq_of_eq ?_)
    have hcalc : (l₂.2 ≪≫ Bicategory.whiskerLeftIso V'.v γ.symm) ≪≫ Bicategory.whiskerLeftIso V'.v γ = l₂.2 := by
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Category.assoc,
        ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id]
      exact Category.comp_id _
    exact hcalc
  have hnat_lan : sectionPairsToEtaleInverseImage hX hY f₁ V ≫
      (uliftYoneda.{u + 1}.lan.map β).app Q.obj =
      β.app V ≫ sectionPairsToEtaleInverseImage hX hY f₂ V := by
    rw [sectionPairsToEtaleInverseImage_eq, sectionPairsToEtaleInverseImage_eq]
    have h1 := (uliftYoneda.{u + 1}.lan.map β).naturality
      ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).unit.app
        (yoneda.obj V))
    have h2 := (uliftYoneda.{u + 1}.lan.map β).naturality
      ((uliftYonedaIsoYoneda.{u + 1, u + 1}).hom.app V)
    have h3 : (uliftYoneda.{u + 1}.lanUnit.app P₁).app V ≫
        (uliftYoneda.{u + 1}.lan.map β).app (uliftYoneda.{u + 1}.obj V) =
        β.app V ≫ (uliftYoneda.{u + 1}.lanUnit.app P₂).app V :=
      (congrArg (fun τ => τ.app V) (uliftYoneda.{u + 1}.lanUnit.naturality β)).symm
    let u₁ := (uliftYoneda.{u + 1}.lanUnit.app P₁).app V
    let u₂ := (uliftYoneda.{u + 1}.lanUnit.app P₂).app V
    let m₁ := (uliftYoneda.{u + 1}.lan.obj P₁).map ((uliftYonedaIsoYoneda.{u + 1, u + 1}).hom.app V)
    let m₂ := (uliftYoneda.{u + 1}.lan.obj P₂).map ((uliftYonedaIsoYoneda.{u + 1, u + 1}).hom.app V)
    let s₁ := (uliftYoneda.{u + 1}.lan.obj P₁).map
      ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).unit.app
        (yoneda.obj V))
    let s₂ := (uliftYoneda.{u + 1}.lan.obj P₂).map
      ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).unit.app
        (yoneda.obj V))
    change (u₁ ≫ m₁ ≫ s₁) ≫ (uliftYoneda.{u + 1}.lan.map β).app Q.obj =
      β.app V ≫ u₂ ≫ m₂ ≫ s₂
    calc
      (u₁ ≫ m₁ ≫ s₁) ≫ (uliftYoneda.{u + 1}.lan.map β).app Q.obj
        = u₁ ≫ m₁ ≫ (s₁ ≫ (uliftYoneda.{u + 1}.lan.map β).app Q.obj) := by
          simp only [Category.assoc]
      _ = u₁ ≫ m₁ ≫ ((uliftYoneda.{u + 1}.lan.map β).app (yoneda.obj V) ≫ s₂) := by
          exact congrArg (u₁ ≫ m₁ ≫ ·) h1
      _ = u₁ ≫ (m₁ ≫ (uliftYoneda.{u + 1}.lan.map β).app (yoneda.obj V)) ≫ s₂ := by
          simp only [Category.assoc]
      _ = u₁ ≫ ((uliftYoneda.{u + 1}.lan.map β).app (uliftYoneda.{u + 1}.obj V) ≫ m₂) ≫ s₂ := by
          exact congrArg (fun f => u₁ ≫ f ≫ s₂) h2
      _ = (u₁ ≫ (uliftYoneda.{u + 1}.lan.map β).app (uliftYoneda.{u + 1}.obj V)) ≫ m₂ ≫ s₂ := by
          simp only [Category.assoc]
      _ = (β.app V ≫ u₂) ≫ m₂ ≫ s₂ := by rw [h3]
      _ = β.app V ≫ u₂ ≫ m₂ ≫ s₂ := by simp only [Category.assoc]
  rw [hα_eq, hnat_lan, ← Category.assoc, hβ_sec]

private theorem sigma_iso_ext {𝒞 : Type*} [Category 𝒞] {α : Type*} {F : α → 𝒞} {X : 𝒞}
    {x y : Σ a : α, X ≅ F a} (h1 : x.1 = y.1)
    (h2 : x.2.hom ≫ eqToHom (congrArg F h1) = y.2.hom) : x = y := by
  rcases x with ⟨a, e1⟩; rcases y with ⟨b, e2⟩
  dsimp only at h1 h2; subst h1
  simp only [eqToHom_refl, Category.comp_id] at h2
  exact Sigma.ext rfl (heq_of_eq (Iso.ext h2))

private theorem sigma_iso_eq_hom {𝒞 : Type*} [Category 𝒞] {α : Type*} {F : α → 𝒞} {X : 𝒞}
    {x y : Σ a : α, X ≅ F a} (h : x = y) :
    x.2.hom ≫ eqToHom (congrArg F (congrArg Sigma.fst h)) = y.2.hom := by
  subst h; simp

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
private theorem relativeCechSquareAugmentation_twoCell_hl₁_rhs
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : f₁ ≅ f₂)
    (a₂ : SmoothAtlas Y.toSchPseudofunctor)
    (W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 Y.toSchPseudofunctor) a₂.map)
      (fun n => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack
        (𝟙 Y.toSchPseudofunctor) (stackIdentity_isRepresentable Y) a₂ n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack
        (𝟙 Y.toSchPseudofunctor) (stackIdentity_isRepresentable Y) a₂ n).1.2)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (k' : relativeCechEtaleLift hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) a₂ W V')
    (l₂ : ((sectionPairFunctor f₂ hX hY).obj V).obj.obj (op V'))
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : W.obj.left.obj.obj T.as) :
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let hIdY := stackIdentity_isRepresentable Y
    let l₁ : ((sectionPairFunctor f₁ hX hY).obj V).obj.obj (op V') :=
      ⟨l₂.1, l₂.2 ≪≫ Bicategory.whiskerLeftIso V'.v γ.symm⟩
    ((⟨k'.liftedMap ≫ l₁.1,
        whiskerRightIso k'.comparison f₁ ≪≫ associator (SM k'.liftedMap.hom) V'.v f₁ ≪≫
          whiskerLeftIso (SM k'.liftedMap.hom) l₁.2.symm ≪≫
          (associator (SM k'.liftedMap.hom) (SM l₁.1.hom) V.v).symm ≪≫
          whiskerRightIso (show SM (k'.liftedMap.hom ≫ l₁.1.hom) ≅
            SM k'.liftedMap.hom ≫ SM l₁.1.hom from
            CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} k'.liftedMap.hom l₁.1.hom).symm V.v⟩ :
        Σ φ : W.obj.left ⟶ V.V, _ ≅ SM φ.hom ≫ V.v).2.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
    ((γ.hom.as.app T).toNatTrans.app
      (((relativeCechEtaleObjectAugmentation hY.isAlgebraicStack idY hIdY a₂ W).app T).toFunctor.obj ⟨⟨x⟩⟩)) ≫
    ((⟨k'.liftedMap ≫ l₂.1,
        whiskerRightIso k'.comparison f₂ ≪≫ associator (SM k'.liftedMap.hom) V'.v f₂ ≪≫
          whiskerLeftIso (SM k'.liftedMap.hom) l₂.2.symm ≪≫
          (associator (SM k'.liftedMap.hom) (SM l₂.1.hom) V.v).symm ≪≫
          whiskerRightIso (show SM (k'.liftedMap.hom ≫ l₂.1.hom) ≅
            SM k'.liftedMap.hom ≫ SM l₂.1.hom from
            CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} k'.liftedMap.hom l₂.1.hom).symm V.v⟩ :
        Σ φ : W.obj.left ⟶ V.V, _ ≅ SM φ.hom ≫ V.v).2.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ := by
  intro idY hIdY l₁
  dsimp only [l₁]
  have hnatγ_k' := (γ.hom.as.app T).toNatTrans.naturality
    ((k'.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩)
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom]
  let compIso : SM (k'.liftedMap.hom ≫ l₂.1.hom) ≅ SM k'.liftedMap.hom ≫ SM l₂.1.hom :=
    CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} k'.liftedMap.hom l₂.1.hom
  have hcomp_id : (V.v.app T).toFunctor.map
      ((compIso.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩) = 𝟙 _ := by
    have h1 : (compIso.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩ = 𝟙 _ := Subsingleton.elim _ _
    rw [h1, CategoryTheory.Functor.map_id]
  have hL_eval :
      ((((k'.comparison.hom ▷ f₁) ≫ (α_ (SM k'.liftedMap.hom) V'.v f₁).hom ≫
        (SM k'.liftedMap.hom ◁ (V'.v ◁ γ.hom ≫ l₂.2.inv)) ≫
        (α_ (SM k'.liftedMap.hom) (SM l₂.1.hom) V.v).inv ≫
        (compIso.inv ▷ V.v)).as.app T).toNatTrans.app ⟨⟨x⟩⟩) =
      (f₁.app T).toFunctor.map ((k'.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) ≫
        ((γ.hom.as.app T).toNatTrans.app _ ≫ (l₂.2.inv.as.app T).toNatTrans.app _) := by
    change (f₁.app T).toFunctor.map ((k'.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) ≫
        𝟙 _ ≫
        ((γ.hom.as.app T).toNatTrans.app _ ≫ (l₂.2.inv.as.app T).toNatTrans.app _) ≫
        𝟙 _ ≫ (V.v.app T).toFunctor.map ((compIso.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩) = _
    rw [hcomp_id]
    simp only [Category.id_comp]
    erw [Category.comp_id]
  have hR_eval :
      ((((k'.comparison.hom ▷ f₂) ≫ (α_ (SM k'.liftedMap.hom) V'.v f₂).hom ≫
        (SM k'.liftedMap.hom ◁ l₂.2.inv) ≫
        (α_ (SM k'.liftedMap.hom) (SM l₂.1.hom) V.v).inv ≫
        (compIso.inv ▷ V.v)).as.app T).toNatTrans.app ⟨⟨x⟩⟩) =
      (f₂.app T).toFunctor.map ((k'.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) ≫
        (l₂.2.inv.as.app T).toNatTrans.app _ := by
    change (f₂.app T).toFunctor.map ((k'.comparison.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) ≫
        𝟙 _ ≫
        (l₂.2.inv.as.app T).toNatTrans.app _ ≫
        𝟙 _ ≫ (V.v.app T).toFunctor.map ((compIso.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩) = _
    rw [hcomp_id]
    simp only [Category.id_comp]
    erw [Category.comp_id]
  erw [hL_eval, hR_eval]
  simp only [← Category.assoc]
  rw [hnatγ_k']

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
private theorem relativeCechSquareAugmentation_twoCell_hl₁_lhs
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : f₁ ≅ f₂)
    (a₁ : SmoothAtlas X.toSchPseudofunctor) (a₂ : SmoothAtlas Y.toSchPseudofunctor)
    (m : a₂.U ⟶ a₁.U)
    (c₁ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₁)
    (c₂ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₂)
    {p : _} {q₁ q₂ : _}
    (v₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₁ f₁
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) a₁ a₂ m c₁ p q₁)
    (v₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₂ f₂
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂ p q₂)
    (hθ_inv :
      ∀ (n : SemiSimplexCategoryᵒᵖ) (S : Scheme.{u}ᵒᵖ)
        (y : (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
          (stackIdentity_isRepresentable Y) a₂ n).1.1.obj.obj S),
        ((relativeCechSquareAugmentationIso hX.isAlgebraicStack hY.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₁ f₁
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) a₁ a₂ m c₁
            (fun n W => (relativeCechSquareHasPoints_iff.mp v₁ n W).1) n).inv.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩ =
          ((γ.hom.as.app ⟨S⟩).toNatTrans.app
            (((relativeCechSourceAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
              (stackIdentity_isRepresentable Y) a₂ n).app ⟨S⟩).toFunctor.obj ⟨⟨y⟩⟩)) ≫
          ((relativeCechSquareAugmentationIso hX.isAlgebraicStack hY.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₂ f₂
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂
            (fun n W => (relativeCechSquareHasPoints_iff.mp v₂ n W).1) n).inv.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩)
    (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 X.toSchPseudofunctor) a₁.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a₁ n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a₁ n).1.2)))
    (W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 Y.toSchPseudofunctor) a₂.map)
      (fun n => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack
        (𝟙 Y.toSchPseudofunctor) (stackIdentity_isRepresentable Y) a₂ n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack
        (𝟙 Y.toSchPseudofunctor) (stackIdentity_isRepresentable Y) a₂ n).1.2)))
    (r : W ⟶ pullbackObj p U)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (k : relativeCechEtaleLift hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) a₁ U V)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : W.obj.left.obj.obj T.as) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdY := stackIdentity_isRepresentable Y
    let cell₁ : f₁ ≫ idX ≅ idY ≫ f₁ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm
    let cell₂ : f₂ ≫ idX ≅ idY ≫ f₂ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm
    let π : (pullbackObj p U).obj.left ⟶ U.obj.left :=
      ObjectProperty.homMk (pullback.snd (p.app U.obj.right).hom U.obj.hom.hom)
    let θ₁ := relativeCechSquareAugmentationIso hX.isAlgebraicStack hY.isAlgebraicStack
      idX idY hIdX hIdY f₁ f₁ cell₁ a₁ a₂ m c₁
      (fun n W => (relativeCechSquareHasPoints_iff.mp v₁ n W).1)
    let θ₂ := relativeCechSquareAugmentationIso hX.isAlgebraicStack hY.isAlgebraicStack
      idX idY hIdX hIdY f₂ f₂ cell₂ a₁ a₂ m c₂
      (fun n W => (relativeCechSquareHasPoints_iff.mp v₂ n W).1)
    let E₁ := relativeCechObjectAugmentationIso hX.isAlgebraicStack hY.isAlgebraicStack
      idX idY hIdX hIdY f₁ a₁ a₂ p θ₁ U
    let E₂ := relativeCechObjectAugmentationIso hX.isAlgebraicStack hY.isAlgebraicStack
      idX idY hIdX hIdY f₂ a₁ a₂ p θ₂ U
    let P₁_iso := E₁ ≪≫ whiskerLeftIso (SM π.hom) k.comparison ≪≫
      (associator (SM π.hom) (SM k.liftedMap.hom) V.v).symm ≪≫
      whiskerRightIso (show SM (π.hom ≫ k.liftedMap.hom) ≅ SM π.hom ≫ SM k.liftedMap.hom from
        CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} π.hom k.liftedMap.hom).symm V.v
    let P₂_iso := E₂ ≪≫ whiskerLeftIso (SM π.hom) k.comparison ≪≫
      (associator (SM π.hom) (SM k.liftedMap.hom) V.v).symm ≪≫
      whiskerRightIso (show SM (π.hom ≫ k.liftedMap.hom) ≅ SM π.hom ≫ SM k.liftedMap.hom from
        CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} π.hom k.liftedMap.hom).symm V.v
    let tw₁ := whiskerRightIso (relativeCechEtaleAugmentationNaturality hY.isAlgebraicStack idY hIdY a₂ r) f₁ ≪≫
      associator (SM r.hom.left.hom)
        (relativeCechEtaleObjectAugmentation hY.isAlgebraicStack idY hIdY a₂ (pullbackObj p U)) f₁
    let tw₂ := whiskerRightIso (relativeCechEtaleAugmentationNaturality hY.isAlgebraicStack idY hIdY a₂ r) f₂ ≪≫
      associator (SM r.hom.left.hom)
        (relativeCechEtaleObjectAugmentation hY.isAlgebraicStack idY hIdY a₂ (pullbackObj p U)) f₂
    ((relativeCechEtaleLiftRestrict hY.isAlgebraicStack idY hIdY a₂ r tw₁
      ⟨π ≫ k.liftedMap, P₁_iso⟩).2.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
    ((γ.hom.as.app T).toNatTrans.app
      (((relativeCechEtaleObjectAugmentation hY.isAlgebraicStack idY hIdY a₂ W).app T).toFunctor.obj ⟨⟨x⟩⟩)) ≫
    ((relativeCechEtaleLiftRestrict hY.isAlgebraicStack idY hIdY a₂ r tw₂
      ⟨π ≫ k.liftedMap, P₂_iso⟩).2.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ := by
  intro idX idY hIdX hIdY cell₁ cell₂ π θ₁ θ₂ E₁ E₂ P₁_iso P₂_iso tw₁ tw₂
  let x' := r.hom.left.hom.app T.as x
  let y₀ := (pullback.fst (p.app U.obj.right).hom U.obj.hom.hom).app T.as x'
  obtain ⟨j₁, hj₁⟩ := relativeCechObjectAugmentationIso_app hX.isAlgebraicStack
    hY.isAlgebraicStack idX idY hIdX hIdY f₁ a₁ a₂ p θ₁ U T ⟨⟨x'⟩⟩
  obtain ⟨j₂, hj₂⟩ := relativeCechObjectAugmentationIso_app hX.isAlgebraicStack
    hY.isAlgebraicStack idX idY hIdX hIdY f₂ a₁ a₂ p θ₂ U T ⟨⟨x'⟩⟩
  have hj : j₁ = j₂ := Subsingleton.elim _ _
  subst hj
  have hnatγ := (γ.hom.as.app T).toNatTrans.naturality
    (((relativeCechEtaleAugmentationNaturality hY.isAlgebraicStack idY hIdY a₂ r).hom.as.app
      T).toNatTrans.app ⟨⟨x⟩⟩)
  have h1 := pasteLiftComparison_app r.hom.left (π ≫ k.liftedMap) tw₁ P₁_iso T ⟨⟨x⟩⟩
  have h2 := pasteLiftComparison_app r.hom.left (π ≫ k.liftedMap) tw₂ P₂_iso T ⟨⟨x⟩⟩
  have hp1 := pasteLiftComparison_app π k.liftedMap E₁ k.comparison T ⟨⟨x'⟩⟩
  have hp2 := pasteLiftComparison_app π k.liftedMap E₂ k.comparison T ⟨⟨x'⟩⟩
  erw [h1, h2, hp1, hp2, hj₁, hj₂, hθ_inv U.obj.right T.as y₀]
  simp only [Category.assoc]
  change ((f₁.app T).toFunctor.map
        (((relativeCechEtaleAugmentationNaturality hY.isAlgebraicStack idY hIdY a₂ r).hom.as.app
          T).toNatTrans.app ⟨⟨x⟩⟩) ≫ 𝟙 _) ≫
      (γ.hom.as.app T).toNatTrans.app _ ≫ _ =
    (γ.hom.as.app T).toNatTrans.app _ ≫
      ((f₂.app T).toFunctor.map
        (((relativeCechEtaleAugmentationNaturality hY.isAlgebraicStack idY hIdY a₂ r).hom.as.app
          T).toNatTrans.app ⟨⟨x⟩⟩) ≫ 𝟙 _) ≫ _
  simp only [Category.comp_id, ← Category.assoc]
  rw [hnatγ]
  rfl

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
private theorem relativeCechSquareAugmentation_twoCell_hl₁
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : f₁ ≅ f₂)
    (a₁ : SmoothAtlas X.toSchPseudofunctor) (a₂ : SmoothAtlas Y.toSchPseudofunctor)
    (m : a₂.U ⟶ a₁.U)
    (c₁ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₁)
    (c₂ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₂)
    {p : _} {q₁ q₂ : _}
    (v₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₁ f₁
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) a₁ a₂ m c₁ p q₁)
    (v₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₂ f₂
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂ p q₂)
    (hθ_inv :
      ∀ (n : SemiSimplexCategoryᵒᵖ) (S : Scheme.{u}ᵒᵖ)
        (y : (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
          (stackIdentity_isRepresentable Y) a₂ n).1.1.obj.obj S),
        ((relativeCechSquareAugmentationIso hX.isAlgebraicStack hY.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₁ f₁
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) a₁ a₂ m c₁
            (fun n W => (relativeCechSquareHasPoints_iff.mp v₁ n W).1) n).inv.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩ =
          ((γ.hom.as.app ⟨S⟩).toNatTrans.app
            (((relativeCechSourceAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
              (stackIdentity_isRepresentable Y) a₂ n).app ⟨S⟩).toFunctor.obj ⟨⟨y⟩⟩)) ≫
          ((relativeCechSquareAugmentationIso hX.isAlgebraicStack hY.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₂ f₂
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂
            (fun n W => (relativeCechSquareHasPoints_iff.mp v₂ n W).1) n).inv.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩)
    (U : _) (W : _) (r : W ⟶ pullbackObj p U)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (k : relativeCechEtaleLift hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) a₁ U V)
    (k' : relativeCechEtaleLift hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) a₂ W V')
    (l₂ : ((sectionPairFunctor f₂ hX hY).obj V).obj.obj (op V'))
    (hl₂ : relativeCechEtaleLiftRestrict hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
        (stackIdentity_isRepresentable Y) a₂ r
        (whiskerRightIso (relativeCechEtaleAugmentationNaturality hY.isAlgebraicStack
          (𝟙 Y.toSchPseudofunctor) (stackIdentity_isRepresentable Y) a₂ r) f₂ ≪≫
          associator (SM r.hom.left.hom)
            (relativeCechEtaleObjectAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
              (stackIdentity_isRepresentable Y) a₂ (pullbackObj p U)) f₂)
        (relativeCechSquarePullbackLift hX.isAlgebraicStack hY.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₂ f₂
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂ v₂ U V k) =
      relativeCechSquareComposeLift hX hY hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
        (stackIdentity_isRepresentable Y) f₂ a₂ W V V' k' l₂) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdY := stackIdentity_isRepresentable Y
    let cell₁ : f₁ ≫ idX ≅ idY ≫ f₁ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm
    let l₁ : ((sectionPairFunctor f₁ hX hY).obj V).obj.obj (op V') :=
      ⟨l₂.1, l₂.2 ≪≫ Bicategory.whiskerLeftIso V'.v γ.symm⟩
    relativeCechEtaleLiftRestrict hY.isAlgebraicStack idY hIdY a₂ r
      (whiskerRightIso (relativeCechEtaleAugmentationNaturality hY.isAlgebraicStack idY hIdY a₂ r) f₁ ≪≫
        associator (SM r.hom.left.hom)
          (relativeCechEtaleObjectAugmentation hY.isAlgebraicStack idY hIdY a₂ (pullbackObj p U)) f₁)
      (relativeCechSquarePullbackLift hX.isAlgebraicStack hY.isAlgebraicStack
        idX idY hIdX hIdY f₁ f₁ cell₁ a₁ a₂ m c₁ v₁ U V k) =
    relativeCechSquareComposeLift hX hY hY.isAlgebraicStack idY hIdY f₁ a₂ W V V' k' l₁ := by
  intro idX idY hIdX hIdY cell₁ l₁
  rw [relativeCechSquarePullbackLift_eq, relativeCechSquareComposeLift_def] at hl₂ ⊢
  dsimp only [relativeCechEtaleLiftRestrict] at hl₂ ⊢
  have hfst : r.hom.left ≫ (ObjectProperty.homMk
        (pullback.snd (p.app U.obj.right).hom U.obj.hom.hom) ≫ k.liftedMap) =
      k'.liftedMap ≫ l₁.1 := congrArg Sigma.fst hl₂
  apply sigma_iso_ext hfst
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  apply Cat.Hom₂.ext
  ext ⟨⟨x⟩⟩
  have hhl₂ := congrArg (fun μ => (μ.as.app T).toNatTrans.app ⟨⟨x⟩⟩) (sigma_iso_eq_hom hl₂)
  have hrel_rhs := relativeCechSquareAugmentation_twoCell_hl₁_rhs hX hY γ a₂ W V V' k' l₂ T x
  have hrel_lhs := relativeCechSquareAugmentation_twoCell_hl₁_lhs hX hY γ a₁ a₂ m c₁ c₂ v₁ v₂
    hθ_inv U W r V k T x
  change _ ≫
      ((eqToHom (congrArg (fun φ => SM φ.hom ≫ V.v) (congrArg Sigma.fst hl₂))).as.app T).toNatTrans.app ⟨⟨x⟩⟩ = _
  exact (congrArg (· ≫ _) hrel_lhs).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hhl₂).trans hrel_rhs.symm))

set_option backward.isDefEq.respectTransparency false in
private theorem relativeCechSquareAugmentation_twoCell_aux
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : f₁ ≅ f₂)
    (a₁ : SmoothAtlas X.toSchPseudofunctor) (a₂ : SmoothAtlas Y.toSchPseudofunctor)
    (m : a₂.U ⟶ a₁.U)
    (c₁ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₁)
    (c₂ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₂)
    {p : _} {q₁ q₂ : _}
    (v₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₁ f₁
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) a₁ a₂ m c₁ p q₁)
    (v₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₂ f₂
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂ p q₂)
    (hθ_inv :
      ∀ (n : SemiSimplexCategoryᵒᵖ) (S : Scheme.{u}ᵒᵖ)
        (y : (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
          (stackIdentity_isRepresentable Y) a₂ n).1.1.obj.obj S),
        ((relativeCechSquareAugmentationIso hX.isAlgebraicStack hY.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₁ f₁
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) a₁ a₂ m c₁
            (fun n W => (relativeCechSquareHasPoints_iff.mp v₁ n W).1) n).inv.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩ =
          ((γ.hom.as.app ⟨S⟩).toNatTrans.app
            (((relativeCechSourceAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
              (stackIdentity_isRepresentable Y) a₂ n).app ⟨S⟩).toFunctor.obj ⟨⟨y⟩⟩)) ≫
          ((relativeCechSquareAugmentationIso hX.isAlgebraicStack hY.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₂ f₂
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂
            (fun n W => (relativeCechSquareHasPoints_iff.mp v₂ n W).1) n).inv.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩)
    (e₁ : RingedToposMorphism.Iso
      ((relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) a₁ hX).comp (Ringed p))
      ((inducedEtaleRingedToposMorphism f₁ hX hY).comp
        (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
          (stackIdentity_isRepresentable Y) a₂ hY)))
    (e₂ : RingedToposMorphism.Iso
      ((relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) a₁ hX).comp (Ringed p))
      ((inducedEtaleRingedToposMorphism f₂ hX hY).comp
        (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
          (stackIdentity_isRepresentable Y) a₂ hY)))
    (hspec₁ : relativeCechSquareAugmentationOnRepresentables hX hY
      hX.isAlgebraicStack hY.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₁ f₁
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) a₁ a₂ m c₁ v₁ e₁)
    (hα₂ : e₂.toGeometricIso.alpha =
      e₁.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerRight (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha
          (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
            (stackIdentity_isRepresentable Y) a₂ hY).geometric.L) :
    relativeCechSquareAugmentationOnRepresentables hX hY
      hX.isAlgebraicStack hY.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₂ f₂
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂ v₂ e₂ := by
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable X
  let hIdY := stackIdentity_isRepresentable Y
  let epsX := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX a₁ hX
  let epsY := relativeCotangentAugmentation hY.isAlgebraicStack idY hIdY a₂ hY
  rw [relativeCechSquareAugmentationOnRepresentables_eq,
    relativeCechSquareAugmentationOnRepresentablesGeom_iff] at hspec₁ ⊢
  intro U W r V V' k k' l₂ hl₂
  let l₁ : ((sectionPairFunctor f₁ hX hY).obj V).obj.obj (op V') :=
    ⟨l₂.1, l₂.2 ≪≫ Bicategory.whiskerLeftIso V'.v γ.symm⟩
  let cell₁ : f₁ ≫ idX ≅ idY ≫ f₁ :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm
  let cell₂ : f₂ ≫ idX ≅ idY ≫ f₂ :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm
  have hl₁ := relativeCechSquareAugmentation_twoCell_hl₁ hX hY γ a₁ a₂ m c₁ c₂ v₁ v₂ hθ_inv
    U W r V V' k k' l₂ hl₂
  -- Apply hspec₁ to hl₁ and push through etaleRingedToposTwoCellIso hX hY γ
  let Q := (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V)
  let x := (relativeCechLiftIdentification hX.isAlgebraicStack idX hIdX a₁ hX V).inv.app (op U) k
  let y := (relativeCechLiftIdentification hY.isAlgebraicStack idY hIdY a₂ hY V').inv.app (op W) k'
  let τ := epsY.geometric.L.map ((etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha.hom.app Q)
  have h1 := hspec₁ U W r V V' k k' l₁ hl₁
  have h2 := congrArg (τ.hom.app (op W)) h1
  have hsec := etaleTwoCellIso_sections hX hY γ V V' l₂
  have hrhs_eq :
      τ.hom.app (op W)
        ((epsY.geometric.L.map (sectionMap(Y, V', (sectionPairFunctor f₁ hX hY).obj V, l₁) ≫
          sectionPairsToEtaleInverseImage hX hY f₁ V)).hom.app (op W) y) =
      (epsY.geometric.L.map (sectionMap(Y, V', (sectionPairFunctor f₂ hX hY).obj V, l₂) ≫
        sectionPairsToEtaleInverseImage hX hY f₂ V)).hom.app (op W) y := by
    have hcomp :
        epsY.geometric.L.map (sectionMap(Y, V', (sectionPairFunctor f₁ hX hY).obj V, l₁) ≫
          sectionPairsToEtaleInverseImage hX hY f₁ V) ≫ τ =
        epsY.geometric.L.map (sectionMap(Y, V', (sectionPairFunctor f₂ hX hY).obj V, l₂) ≫
          sectionPairsToEtaleInverseImage hX hY f₂ V) := by
      rw [← epsY.geometric.L.map_comp, Category.assoc, hsec]
    exact congrArg (fun f => f.hom.app (op W) y) hcomp
  have hlhs_eq :
      ((epsY.geometric.L.obj ((inducedEtaleRingedToposMorphism f₂ hX hY).geometric.L.obj Q)).obj.map r.op)
        ((((Ringed p).geometric.adj.homEquiv (epsX.geometric.L.obj Q)
          (epsY.geometric.L.obj ((inducedEtaleRingedToposMorphism f₂ hX hY).geometric.L.obj Q))
          (e₂.toGeometricIso.alpha.hom.app Q)).hom.app (op U)) x) =
      τ.hom.app (op W)
        (((epsY.geometric.L.obj ((inducedEtaleRingedToposMorphism f₁ hX hY).geometric.L.obj Q)).obj.map r.op)
          ((((Ringed p).geometric.adj.homEquiv (epsX.geometric.L.obj Q)
            (epsY.geometric.L.obj ((inducedEtaleRingedToposMorphism f₁ hX hY).geometric.L.obj Q))
            (e₁.toGeometricIso.alpha.hom.app Q)).hom.app (op U)) x)) := by
    have hu : (Ringed p).geometric.adj.homEquiv (epsX.geometric.L.obj Q)
        (epsY.geometric.L.obj ((inducedEtaleRingedToposMorphism f₂ hX hY).geometric.L.obj Q))
        (e₂.toGeometricIso.alpha.hom.app Q) =
        (Ringed p).geometric.adj.homEquiv (epsX.geometric.L.obj Q)
          (epsY.geometric.L.obj ((inducedEtaleRingedToposMorphism f₁ hX hY).geometric.L.obj Q))
          (e₁.toGeometricIso.alpha.hom.app Q) ≫
          (Ringed p).geometric.R.map τ := by
      rw [hα₂]
      exact (Ringed p).geometric.adj.homEquiv_naturality_right _ τ
    rw [hu]
    let s := (((Ringed p).geometric.adj.homEquiv (epsX.geometric.L.obj Q)
      (epsY.geometric.L.obj ((inducedEtaleRingedToposMorphism f₁ hX hY).geometric.L.obj Q))
      (e₁.toGeometricIso.alpha.hom.app Q)).hom.app (op U)) x
    exact (congrArg (fun f => f s) (τ.hom.naturality r.op)).symm
  exact hlhs_eq.trans (h2.trans hrhs_eq)

private theorem relativeCechSquareAugmentation_twoCell_theta
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : f₁ ≅ f₂)
    (a₁ : SmoothAtlas X.toSchPseudofunctor) (a₂ : SmoothAtlas Y.toSchPseudofunctor)
    (m : a₂.U ⟶ a₁.U)
    (c₁ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₁)
    (c₂ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₂)
    (hc : c₁ ≪≫ Bicategory.whiskerLeftIso a₂.map γ = c₂)
    (hcomm : Bicategory.whiskerRightIso γ (𝟙 X.toSchPseudofunctor) ≪≫
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) =
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) ≪≫
        Bicategory.whiskerLeftIso (𝟙 Y.toSchPseudofunctor) γ)
    (hp : relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y)
        f₁ f₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) a₁ a₂ m c₁ =
      relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y)
        f₂ f₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂)
    (n : SemiSimplexCategoryᵒᵖ) (S : Scheme.{u}ᵒᵖ)
    (y : (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) a₂ n).1.1.obj.obj S) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdY := stackIdentity_isRepresentable Y
    let cell₁ : f₁ ≫ idX ≅ idY ≫ f₁ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm
    let cell₂ : f₂ ≫ idX ≅ idY ≫ f₂ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm
    ((relativeCechSquareSourceAugmentationCell hX.isAlgebraicStack hY.isAlgebraicStack
        idX idY hIdX hIdY f₂ f₂ cell₂ a₁ a₂ m c₂ n).hom.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩ =
      eqToHom (congrArg (fun p : (strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idY a₂.map)
          (fun k => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY a₂ k).1.1)
          (fun k => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY a₂ k).1.2)) ⟶
        (strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX a₁.map)
          (fun k => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX a₁ k).1.1)
          (fun k => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX a₁ k).1.2)) =>
        ((SM (p.app n).hom ≫ relativeCechSourceAugmentation hX.isAlgebraicStack idX hIdX a₁ n).app
          ⟨S⟩).toFunctor.obj ⟨⟨y⟩⟩) hp.symm) ≫
      ((relativeCechSquareSourceAugmentationCell hX.isAlgebraicStack hY.isAlgebraicStack
        idX idY hIdX hIdY f₁ f₁ cell₁ a₁ a₂ m c₁ n).hom.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩ ≫
      ((γ.hom.as.app ⟨S⟩).toNatTrans.app
        (((relativeCechSourceAugmentation hY.isAlgebraicStack idY hIdY a₂ n).app ⟨S⟩).toFunctor.obj ⟨⟨y⟩⟩)) := by
  intro idX idY hIdX hIdY cell₁ cell₂
  obtain ⟨q₁, v₁⟩ := relativeCechSquareSourceMap_hasPoints hX.isAlgebraicStack hY.isAlgebraicStack
    idX idY hIdX hIdY f₁ f₁ cell₁ a₁ a₂ m c₁
  let z := ((relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY a₂ n).1.2.inv.app
    ⟨S⟩).toFunctor.obj ⟨⟨y⟩⟩
  obtain ⟨κ₁⟩ := relativeCechSquareSourceHasPointsAtForStacks_iff.mp
    (relativeCechSquareHasPoints_iff.mp v₁ n S).1 y
  let γS := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ ⟨S⟩)
  let κ₁' := κ₁ ≪≫ eqToIso
    (relativeCechSquarePoint_eq.{u + 1, u, u, u + 1} cell₁ c₁ (Fin (n.unop.len + 1)) ⟨S⟩ z)
  let θ₁_pt (i : Fin (n.unop.len + 1)) :
      (idX.app ⟨S⟩).toFunctor.obj ((f₁.app ⟨S⟩).toFunctor.obj z.fst) ≅
        (a₁.map.app ⟨S⟩).toFunctor.obj
          (((SM (yoneda.map m)).app ⟨S⟩).toFunctor.obj (z.snd i)) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell₁ ⟨S⟩)).app z.fst ≪≫
      (f₁.app ⟨S⟩).toFunctor.mapIso
        ⟨z.iso.hom i, z.iso.inv i, congrFun z.iso.hom_inv_id i,
          congrFun z.iso.inv_hom_id i⟩ ≪≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c₁ ⟨S⟩)).app (z.snd i)).symm
  let θ₂_pt (i : Fin (n.unop.len + 1)) :
      (idX.app ⟨S⟩).toFunctor.obj ((f₂.app ⟨S⟩).toFunctor.obj z.fst) ≅
        (a₁.map.app ⟨S⟩).toFunctor.obj
          (((SM (yoneda.map m)).app ⟨S⟩).toFunctor.obj (z.snd i)) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell₂ ⟨S⟩)).app z.fst ≪≫
      (f₂.app ⟨S⟩).toFunctor.mapIso
        ⟨z.iso.hom i, z.iso.inv i, congrFun z.iso.hom_inv_id i,
          congrFun z.iso.inv_hom_id i⟩ ≪≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c₂ ⟨S⟩)).app (z.snd i)).symm
  let pt₁ : ((relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) idX a₁.map).obj ⟨S⟩) :=
    ⟨(f₁.app ⟨S⟩).toFunctor.obj z.fst,
      fun i => (((SM (yoneda.map m)).app ⟨S⟩).toFunctor.obj (z.snd i)),
      ⟨fun i => (θ₁_pt i).hom, fun i => (θ₁_pt i).inv,
        funext fun i => (θ₁_pt i).hom_inv_id, funext fun i => (θ₁_pt i).inv_hom_id⟩⟩
  let pt₂ : ((relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1)) idX a₁.map).obj ⟨S⟩) :=
    ⟨(f₂.app ⟨S⟩).toFunctor.obj z.fst,
      fun i => (((SM (yoneda.map m)).app ⟨S⟩).toFunctor.obj (z.snd i)),
      ⟨fun i => (θ₂_pt i).hom, fun i => (θ₂_pt i).inv,
        funext fun i => (θ₂_pt i).hom_inv_id, funext fun i => (θ₂_pt i).inv_hom_id⟩⟩
  have hκγ_w :
      ((idX ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) X.toSchPseudofunctor).app
          ⟨S⟩).toFunctor.map (γS.app z.fst).hom ≫ pt₂.iso.hom =
        pt₁.iso.hom ≫
          ((relativeCechPowerHom (Fin (n.unop.len + 1)) a₁.map).app ⟨S⟩).toFunctor.map
            (Iso.refl _).hom := by
    funext i
    have hcommC : (idX.app ⟨S⟩).toFunctor.map (γS.hom.app z.fst) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell₂ ⟨S⟩)).hom.app z.fst) =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell₁ ⟨S⟩)).hom.app z.fst) ≫
        (γS.hom.app ((idY.app ⟨S⟩).toFunctor.obj z.fst)) := by
      have h := congrArg (fun μ => (μ.hom.as.app ⟨S⟩).toNatTrans.app z.fst) hcomm
      dsimp only [γS]
      simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      exact h
    have hnatγ := γS.hom.naturality (z.iso.hom i)
    have hc₂inv : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c₂ ⟨S⟩)).inv.app (z.snd i) =
        γS.inv.app ((a₂.map.app ⟨S⟩).toFunctor.obj (z.snd i)) ≫
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c₁ ⟨S⟩)).inv.app (z.snd i) := by
      have h := congrArg (fun μ => (μ.inv.as.app ⟨S⟩).toNatTrans.app (z.snd i)) hc.symm
      dsimp only [γS]
      simp only [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
      exact h
    have hγinv : γS.hom.app ((a₂.map.app ⟨S⟩).toFunctor.obj (z.snd i)) ≫
        γS.inv.app ((a₂.map.app ⟨S⟩).toFunctor.obj (z.snd i)) = 𝟙 _ := by
      simp
    change (idX.app ⟨S⟩).toFunctor.map (γS.hom.app z.fst) ≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell₂ ⟨S⟩)).hom.app z.fst) ≫
          (f₂.app ⟨S⟩).toFunctor.map (z.iso.hom i) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c₂ ⟨S⟩)).inv.app (z.snd i))) =
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell₁ ⟨S⟩)).hom.app z.fst) ≫
        (f₁.app ⟨S⟩).toFunctor.map (z.iso.hom i) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c₁ ⟨S⟩)).inv.app (z.snd i))) ≫
        (a₁.map.app ⟨S⟩).toFunctor.map (𝟙 _)
    erw [CategoryTheory.Functor.map_id, Category.comp_id, hc₂inv, ← Category.assoc,
      hcommC, Category.assoc, reassoc_of% hnatγ.symm, reassoc_of% hγinv]
    rfl
  let κγ : pt₁ ≅ pt₂ :=
    CategoryTheory.Limits.CategoricalPullback.mkIso (γS.app z.fst) (Iso.refl _) hκγ_w
  let hobj := congrArg (fun p : _ ⟶ _ =>
    ((relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX a₁ n).1.2.inv.app
      ⟨S⟩).toFunctor.obj ⟨⟨(p.app n).hom.app S y⟩⟩) hp.symm
  let κ₂' := eqToIso hobj ≪≫ κ₁' ≪≫ κγ
  have h1 := relativeCechSquareSourceAugmentationCell_app (comm := cell₁) (e := c₁) y κ₁'
  have h2 := relativeCechSquareSourceAugmentationCell_app (comm := cell₂) (e := c₂) y κ₂'
  rw [h2, h1]
  let Fst := ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (idX ≫ relativeCechPowerDiagonal (Fin ((unop n).len + 1)) X.toSchPseudofunctor)
    (relativeCechPowerHom (Fin ((unop n).len + 1)) a₁.map)).app ⟨S⟩).toFunctor
  have hκγ_fst : Fst.map κγ.hom = (γ.hom.as.app ⟨S⟩).toNatTrans.app z.fst := by
    change γS.hom.app z.fst = _
    simp only [γS, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have hmap_comp : Fst.map κ₂'.hom =
      Fst.map (eqToHom hobj) ≫ Fst.map κ₁'.hom ≫ Fst.map κγ.hom := by
    change Fst.map (eqToHom hobj ≫ κ₁'.hom ≫ κγ.hom) = _
    exact (Fst.map_comp _ _).trans (congrArg (Fst.map (eqToHom hobj) ≫ ·) (Fst.map_comp _ _))
  change Fst.map κ₂'.hom = _
  have hmap_eq : ∀ {C D : Type _} [Category C] [Category D] (G : C ⥤ D) {a b : C} (e : a = b),
      G.map (eqToHom e) = eqToHom (congrArg G.obj e) := by
    intro _ _ _ _ _ _ _ e
    cases e
    simp
  have heq_map : Fst.map (eqToHom hobj) =
      eqToHom (congrArg (fun p : _ ⟶ _ =>
        ((SM (p.app n).hom ≫ relativeCechSourceAugmentation hX.isAlgebraicStack idX hIdX a₁ n).app
          ⟨S⟩).toFunctor.obj ⟨⟨y⟩⟩) hp.symm) :=
    hmap_eq Fst hobj
  exact hmap_comp.trans (congrArg₂ (· ≫ ·) heq_map (congrArg (Fst.map κ₁'.hom ≫ ·) hκγ_fst))

private theorem relativeCechSquareAugmentation_twoCell_subst
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : f₁ ≅ f₂)
    (a₁ : SmoothAtlas X.toSchPseudofunctor) (a₂ : SmoothAtlas Y.toSchPseudofunctor)
    (m : a₂.U ⟶ a₁.U)
    (c₁ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₁)
    (c₂ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₂)
    {p₁ p₂ : (strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 Y.toSchPseudofunctor) a₂.map)
        (fun k => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
          (stackIdentity_isRepresentable Y) a₂ k).1.1)
        (fun k => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
          (stackIdentity_isRepresentable Y) a₂ k).1.2)) ⟶
      (strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 X.toSchPseudofunctor) a₁.map)
        (fun k => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) a₁ k).1.1)
        (fun k => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) a₁ k).1.2))}
    (hp : p₁ = p₂) {q₁ q₂ : _}
    (v₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₁ f₁
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) a₁ a₂ m c₁ p₁ q₁)
    (v₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₂ f₂
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂ p₂ q₂)
    (e₁ : RingedToposMorphism.Iso
      ((relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) a₁ hX).comp (Ringed p₁))
      ((inducedEtaleRingedToposMorphism f₁ hX hY).comp
        (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
          (stackIdentity_isRepresentable Y) a₂ hY)))
    (e₂ : RingedToposMorphism.Iso
      ((relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) a₁ hX).comp (Ringed p₂))
      ((inducedEtaleRingedToposMorphism f₂ hX hY).comp
        (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
          (stackIdentity_isRepresentable Y) a₂ hY)))
    (hθ_inv_gen :
      ∀ (n : SemiSimplexCategoryᵒᵖ) (S : Scheme.{u}ᵒᵖ)
        (y : (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
          (stackIdentity_isRepresentable Y) a₂ n).1.1.obj.obj S),
        ((relativeCechSquareAugmentationIso hX.isAlgebraicStack hY.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₁ f₁
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) a₁ a₂ m c₁
            (fun n W => (relativeCechSquareHasPoints_iff.mp v₁ n W).1) n).inv.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩ =
          ((γ.hom.as.app ⟨S⟩).toNatTrans.app
            (((relativeCechSourceAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
              (stackIdentity_isRepresentable Y) a₂ n).app ⟨S⟩).toFunctor.obj ⟨⟨y⟩⟩)) ≫
          ((relativeCechSquareAugmentationIso hX.isAlgebraicStack hY.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₂ f₂
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂
            (fun n W => (relativeCechSquareHasPoints_iff.mp v₂ n W).1) n).inv.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩ ≫
          eqToHom (congrArg (fun p : (strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 Y.toSchPseudofunctor) a₂.map)
              (fun k => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
                (stackIdentity_isRepresentable Y) a₂ k).1.1)
              (fun k => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
                (stackIdentity_isRepresentable Y) a₂ k).1.2)) ⟶
            (strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 X.toSchPseudofunctor) a₁.map)
              (fun k => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
                (stackIdentity_isRepresentable X) a₁ k).1.1)
              (fun k => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
                (stackIdentity_isRepresentable X) a₁ k).1.2)) =>
            ((SM (p.app n).hom ≫ relativeCechSourceAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
              (stackIdentity_isRepresentable X) a₁ n).app ⟨S⟩).toFunctor.obj ⟨⟨y⟩⟩) hp.symm))
    (hspec₁ : relativeCechSquareAugmentationOnRepresentables hX hY
      hX.isAlgebraicStack hY.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₁ f₁
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) a₁ a₂ m c₁ v₁ e₁)
    (hα₂ : e₂.toGeometricIso.alpha =
      eqToIso (congrArg (fun p => ((relativeCotangentAugmentation hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a₁ hX).comp
          (Ringed p)).geometric.L) hp.symm) ≪≫
        e₁.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerRight (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha
          (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
            (stackIdentity_isRepresentable Y) a₂ hY).geometric.L) :
    relativeCechSquareAugmentationOnRepresentables hX hY
      hX.isAlgebraicStack hY.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₂ f₂
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂ v₂ e₂ := by
  subst hp
  apply relativeCechSquareAugmentation_twoCell_aux hX hY γ a₁ a₂ m c₁ c₂ v₁ v₂
  · intro n S y
    have h := hθ_inv_gen n S y
    rw [eqToHom_refl] at h
    erw [Category.comp_id] at h
    exact h
  · exact hspec₁
  · simpa [eqToIso_refl] using hα₂

set_option backward.isDefEq.respectTransparency false in
private theorem relativeCechSquareSourceMap_twoCell_eq
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : f₁ ≅ f₂)
    (a₁ : SmoothAtlas X.toSchPseudofunctor) (a₂ : SmoothAtlas Y.toSchPseudofunctor)
    (m : a₂.U ⟶ a₁.U)
    (c₁ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₁)
    (c₂ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₂)
    (hc : c₁ ≪≫ Bicategory.whiskerLeftIso a₂.map γ = c₂)
    (hcomm : Bicategory.whiskerRightIso γ (𝟙 X.toSchPseudofunctor) ≪≫
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) =
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) ≪≫
        Bicategory.whiskerLeftIso (𝟙 Y.toSchPseudofunctor) γ) :
    relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y)
      f₁ f₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) a₁ a₂ m c₁ =
    relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y)
      f₂ f₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂ := by
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable X
  let hIdY := stackIdentity_isRepresentable Y
  let cell₁ : f₁ ≫ idX ≅ idY ≫ f₁ :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm
  let cell₂ : f₂ ≫ idX ≅ idY ≫ f₂ :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm
  obtain ⟨q₁, v₁⟩ := relativeCechSquareSourceMap_hasPoints hX.isAlgebraicStack hY.isAlgebraicStack
    idX idY hIdX hIdY f₁ f₁ cell₁ a₁ a₂ m c₁
  obtain ⟨q₂, v₂⟩ := relativeCechSquareSourceMap_hasPoints hX.isAlgebraicStack hY.isAlgebraicStack
    idX idY hIdX hIdY f₂ f₂ cell₂ a₁ a₂ m c₂
  refine (relativeCechSquareHasPoints_unique hX.isAlgebraicStack hY.isAlgebraicStack
    idX idY hIdX hIdY f₂ f₂ cell₂ a₁ a₂ m c₂ (q₁ := q₂) (q₂ := q₂) ?_ v₂).1
  apply relativeCechSquareHasPoints_iff.mpr
  intro n W
  refine ⟨relativeCechSquareSourceHasPointsAtForStacks_iff.mpr ?_,
    (relativeCechSquareHasPoints_iff.mp v₂ n W).2⟩
  intro x
  obtain ⟨κ₁⟩ := relativeCechSquareSourceHasPointsAtForStacks_iff.mp
    (relativeCechSquareHasPoints_iff.mp v₁ n W).1 x
  obtain ⟨κγ⟩ := relativeCechSquarePoint_whiskerLeft cell₁ cell₂ c₁ γ γ hcomm
    (Fin (n.unop.len + 1)) ⟨W⟩
    (((relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY a₂ n).1.2.inv.app
      ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)
  rw [hc] at κγ
  exact ⟨κ₁ ≪≫ κγ⟩

set_option backward.isDefEq.respectTransparency false in
private theorem relativeCechSquareAugmentation_twoCell_theta_inv
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : f₁ ≅ f₂)
    (a₁ : SmoothAtlas X.toSchPseudofunctor) (a₂ : SmoothAtlas Y.toSchPseudofunctor)
    (m : a₂.U ⟶ a₁.U)
    (c₁ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₁)
    (c₂ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₂)
    (hc : c₁ ≪≫ Bicategory.whiskerLeftIso a₂.map γ = c₂)
    (hcomm : Bicategory.whiskerRightIso γ (𝟙 X.toSchPseudofunctor) ≪≫
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) =
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) ≪≫
        Bicategory.whiskerLeftIso (𝟙 Y.toSchPseudofunctor) γ)
    (hp : relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y)
        f₁ f₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) a₁ a₂ m c₁ =
      relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y)
        f₂ f₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂)
    {q₁ q₂ : _}
    (v₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₁ f₁
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) a₁ a₂ m c₁
      (relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y)
        f₁ f₁ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm) a₁ a₂ m c₁) q₁)
    (v₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) f₂ f₂
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂
      (relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y)
        f₂ f₂ ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm) a₁ a₂ m c₂) q₂)
    (n : SemiSimplexCategoryᵒᵖ) (S : Scheme.{u}ᵒᵖ)
    (y : (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) a₂ n).1.1.obj.obj S) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdY := stackIdentity_isRepresentable Y
    let cell₁ : f₁ ≫ idX ≅ idY ≫ f₁ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm
    let cell₂ : f₂ ≫ idX ≅ idY ≫ f₂ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm
    ((relativeCechSquareAugmentationIso hX.isAlgebraicStack hY.isAlgebraicStack
        idX idY hIdX hIdY f₁ f₁ cell₁ a₁ a₂ m c₁
        (fun n W => (relativeCechSquareHasPoints_iff.mp v₁ n W).1) n).inv.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩ =
      ((γ.hom.as.app ⟨S⟩).toNatTrans.app
        (((relativeCechSourceAugmentation hY.isAlgebraicStack idY hIdY a₂ n).app ⟨S⟩).toFunctor.obj ⟨⟨y⟩⟩)) ≫
      ((relativeCechSquareAugmentationIso hX.isAlgebraicStack hY.isAlgebraicStack
        idX idY hIdX hIdY f₂ f₂ cell₂ a₁ a₂ m c₂
        (fun n W => (relativeCechSquareHasPoints_iff.mp v₂ n W).1) n).inv.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩ ≫
      eqToHom (congrArg (fun p : (strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idY a₂.map)
          (fun k => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY a₂ k).1.1)
          (fun k => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY a₂ k).1.2)) ⟶
        (strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX a₁.map)
          (fun k => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX a₁ k).1.1)
          (fun k => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX a₁ k).1.2)) =>
        ((SM (p.app n).hom ≫ relativeCechSourceAugmentation hX.isAlgebraicStack idX hIdX a₁ n).app
          ⟨S⟩).toFunctor.obj ⟨⟨y⟩⟩) hp.symm) := by
  intro idX idY hIdX hIdY cell₁ cell₂
  have h := relativeCechSquareAugmentation_twoCell_theta hX hY γ a₁ a₂ m c₁ c₂ hc hcomm hp n S y
  have hv1_eq : (fun n W => (relativeCechSquareHasPoints_iff.mp v₁ n W).1) =
      (fun j W => (relativeCechSquareHasPoints_iff.mp
        (relativeCechSquareMaps_hasPoints hX.isAlgebraicStack hY.isAlgebraicStack
          idX idY hIdX hIdY f₁ f₁ cell₁ a₁ a₂ m c₁) j W).1) :=
    funext fun _ => funext fun _ => Subsingleton.elim _ _
  have hv2_eq : (fun n W => (relativeCechSquareHasPoints_iff.mp v₂ n W).1) =
      (fun j W => (relativeCechSquareHasPoints_iff.mp
        (relativeCechSquareMaps_hasPoints hX.isAlgebraicStack hY.isAlgebraicStack
          idX idY hIdX hIdY f₂ f₂ cell₂ a₁ a₂ m c₂) j W).1) :=
    funext fun _ => funext fun _ => Subsingleton.elim _ _
  rw [hv1_eq, hv2_eq,
    ← relativeCechSquareSourceAugmentationCell_def hX.isAlgebraicStack hY.isAlgebraicStack
      idX idY hIdX hIdY f₁ f₁ cell₁ a₁ a₂ m c₁ n,
    ← relativeCechSquareSourceAugmentationCell_def hX.isAlgebraicStack hY.isAlgebraicStack
      idX idY hIdX hIdY f₂ f₂ cell₂ a₁ a₂ m c₂ n]
  let e₁ := relativeCechSquareSourceAugmentationCell hX.isAlgebraicStack hY.isAlgebraicStack
    idX idY hIdX hIdY f₁ f₁ cell₁ a₁ a₂ m c₁ n
  let e₂ := relativeCechSquareSourceAugmentationCell hX.isAlgebraicStack hY.isAlgebraicStack
    idX idY hIdX hIdY f₂ f₂ cell₂ a₁ a₂ m c₂ n
  let θ₁hom := (e₁.hom.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩
  let θ₁inv := (e₁.inv.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩
  let θ₂hom := (e₂.hom.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩
  let θ₂inv := (e₂.inv.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩
  let yAug := ((relativeCechSourceAugmentation hY.isAlgebraicStack idY hIdY a₂ n).app
    ⟨S⟩).toFunctor.obj ⟨⟨y⟩⟩
  let γy := (γ.hom.as.app ⟨S⟩).toNatTrans.app yAug
  let γyInv := (γ.inv.as.app ⟨S⟩).toNatTrans.app yAug
  have hθ₁_ih : θ₁inv ≫ θ₁hom = 𝟙 _ :=
    congrArg (fun μ => (μ.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩) e₁.inv_hom_id
  have hθ₁_hi : θ₁hom ≫ θ₁inv = 𝟙 _ :=
    congrArg (fun μ => (μ.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩) e₁.hom_inv_id
  have hθ₂_ih : θ₂inv ≫ θ₂hom = 𝟙 _ :=
    congrArg (fun μ => (μ.as.app ⟨S⟩).toNatTrans.app ⟨⟨y⟩⟩) e₂.inv_hom_id
  have hγ_hi : γy ≫ γyInv = 𝟙 _ :=
    congrArg (fun μ => (μ.as.app ⟨S⟩).toNatTrans.app yAug) γ.hom_inv_id
  have hγ_ih : γyInv ≫ γy = 𝟙 _ :=
    congrArg (fun μ => (μ.as.app ⟨S⟩).toNatTrans.app yAug) γ.inv_hom_id
  have : IsIso θ₁hom := ⟨⟨θ₁inv, hθ₁_hi, hθ₁_ih⟩⟩
  have : IsIso γy := ⟨⟨γyInv, hγ_hi, hγ_ih⟩⟩
  change θ₂hom = eqToHom _ ≫ θ₁hom ≫ γy at h
  change θ₁inv = γy ≫ θ₂inv ≫ _
  apply (cancel_mono θ₁hom).mp
  rw [hθ₁_ih]
  apply (cancel_mono γy).mp
  rw [Category.id_comp, Category.assoc, Category.assoc, Category.assoc, ← h, hθ₂_ih]
  erw [Category.comp_id]

/-- Transporting a Čech source map and `relativeCechSquareAugmentationOnRepresentables`
along an invertible 2-cell `γ : f₁ ≅ f₂` between morphisms of Deligne–Mumford stacks. -/
@[blueprint "relative_cech_square_augmentation_two_cell"]
theorem relativeCechSquareAugmentation_twoCell
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f₁ f₂ : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (γ : f₁ ≅ f₂)
    (a₁ : SmoothAtlas X.toSchPseudofunctor) (a₂ : SmoothAtlas Y.toSchPseudofunctor)
    (m : a₂.U ⟶ a₁.U)
    (c₁ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₁)
    (c₂ : SM (yoneda.map m) ≫ a₁.map ≅ a₂.map ≫ f₂)
    (hc : c₁ ≪≫ Bicategory.whiskerLeftIso a₂.map γ = c₂) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdY := stackIdentity_isRepresentable Y
    let cell₁ : f₁ ≫ idX ≅ idY ≫ f₁ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₁).symm
    let cell₂ : f₂ ≫ idX ≅ idY ≫ f₂ :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f₂).symm
    let p₁ := relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
      idX idY hIdX hIdY f₁ f₁ cell₁ a₁ a₂ m c₁
    let p₂ := relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
      idX idY hIdX hIdY f₂ f₂ cell₂ a₁ a₂ m c₂
    let epsX := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX a₁ hX
    let epsY := relativeCotangentAugmentation hY.isAlgebraicStack idY hIdY a₂ hY
    let η₁ := inducedEtaleRingedToposMorphism f₁ hX hY
    let η₂ := inducedEtaleRingedToposMorphism f₂ hX hY
    ∃ hp : p₁ = p₂,
      ∀ {q₁ q₂ : _}
        (v₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hY.isAlgebraicStack
          idX idY hIdX hIdY f₁ f₁ cell₁ a₁ a₂ m c₁ p₁ q₁)
        (v₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hY.isAlgebraicStack
          idX idY hIdX hIdY f₂ f₂ cell₂ a₁ a₂ m c₂ p₂ q₂)
        (e₁ : RingedToposMorphism.Iso (epsX.comp (Ringed p₁)) (η₁.comp epsY))
        (e₂ : RingedToposMorphism.Iso (epsX.comp (Ringed p₂)) (η₂.comp epsY)),
        relativeCechSquareAugmentationOnRepresentables hX hY
          hX.isAlgebraicStack hY.isAlgebraicStack idX idY hIdX hIdY f₁ f₁ cell₁ a₁ a₂ m c₁ v₁ e₁ →
        e₂.toGeometricIso.alpha =
          eqToIso (congrArg (fun p => (epsX.comp (Ringed p)).geometric.L) hp.symm) ≪≫
            e₁.toGeometricIso.alpha ≪≫
            Functor.isoWhiskerRight
              (etaleRingedToposTwoCellIso hX hY γ).toGeometricIso.alpha epsY.geometric.L →
        relativeCechSquareAugmentationOnRepresentables hX hY
          hX.isAlgebraicStack hY.isAlgebraicStack idX idY hIdX hIdY f₂ f₂ cell₂ a₁ a₂ m c₂ v₂ e₂ := by
  intro idX idY hIdX hIdY cell₁ cell₂ p₁ p₂ epsX epsY η₁ η₂
  have hcomm : Bicategory.whiskerRightIso γ idX ≪≫ cell₂ =
      cell₁ ≪≫ Bicategory.whiskerLeftIso idY γ := by
    apply Iso.ext
    simp only [cell₁, cell₂, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Category.assoc]
    rw [← Category.assoc _ (ρ_ f₂).hom, Bicategory.rightUnitor_naturality γ.hom, Category.assoc]
    congr 1
    exact Bicategory.leftUnitor_inv_naturality γ.hom
  have hp : p₁ = p₂ :=
    relativeCechSquareSourceMap_twoCell_eq hX hY γ a₁ a₂ m c₁ c₂ hc hcomm
  refine ⟨hp, ?_⟩
  intro q₁ q₂ v₁ v₂ e₁ e₂ hspec₁ hα₂
  exact relativeCechSquareAugmentation_twoCell_subst hX hY γ a₁ a₂ m c₁ c₂ hp v₁ v₂ e₁ e₂
    (fun n S y => relativeCechSquareAugmentation_twoCell_theta_inv hX hY γ a₁ a₂ m c₁ c₂ hc hcomm
      hp v₁ v₂ n S y)
    hspec₁ hα₂

end HodgeAtoms.Stack
