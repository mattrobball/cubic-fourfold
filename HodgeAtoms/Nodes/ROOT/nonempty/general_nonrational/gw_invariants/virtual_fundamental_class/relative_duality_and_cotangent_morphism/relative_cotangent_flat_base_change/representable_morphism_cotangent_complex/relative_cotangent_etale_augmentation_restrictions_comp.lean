module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation.api

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

local notation "Lift" => relativeCechEtaleLift hS f hf a
set_option quotPrecheck false in
local notation "restrictLift" =>
  (fun {U W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))} (r : U ⟶ W) {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (k : Lift W V) =>
    relativeCechEtaleLift.restrict hS f hf a r (V := V)
      (relativeCechEtaleAugmentationNaturality hS f hf a r) k)

open scoped Bicategory Pseudofunctor.StrongTrans in
/-- Pointwise composition law for the inverse source augmentation naturality 2-cells on the
strictified relative Čech diagram. -/
theorem relativeCechSourceAugmentationNaturality_inv_comp_app
    {i j l : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) (s : j ⟶ l)
    (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
    (x₀ : ((strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).obj i).obj.obj T.as) :
    (((relativeCechSourceAugmentationNaturality hS f hf a r).inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫
      (((relativeCechSourceAugmentationNaturality hS f hf a s).inv.as.app T).toNatTrans.app
        (((HodgeAtoms.Stack.ofPresheafHom
          ((strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1}
              (C := AlgebraicGeometry.Scheme.{u}) f a.map)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).map r).hom).app T).toFunctor.obj ⟨⟨x₀⟩⟩)) =
    (((relativeCechSourceAugmentationNaturality hS f hf a (r ≫ s)).inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫
      ((relativeCechSourceAugmentation hS f hf a l).app T).toFunctor.map
        (eqToHom (congrArg (fun m :
            (strictifyRepresentedDiagram
              (relativeCechDiagram.{u + 1, u, u, u + 1}
                (C := AlgebraicGeometry.Scheme.{u}) f a.map)
              (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
              (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).obj i ⟶
            (strictifyRepresentedDiagram
              (relativeCechDiagram.{u + 1, u, u, u + 1}
                (C := AlgebraicGeometry.Scheme.{u}) f a.map)
              (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
              (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).obj l =>
          ((HodgeAtoms.Stack.ofPresheafHom m.hom).app T).toFunctor.obj ⟨⟨x₀⟩⟩)
          ((strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1}
              (C := AlgebraicGeometry.Scheme.{u}) f a.map)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).map_comp r s))) := by
  have hDiscrete :
      ∀ {Y : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u}
        (S₀ : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        {p q : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Y).obj S₀} (a b : p ⟶ q), a = b := by
    intro Y S₀ p q a b
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    rfl
  have hSrcApp :
      ∀ {A B : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u}
        {F G : SchPseudofunctor.{u}}
        (e : Bicategory.Equivalence F (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} A))
        (d : Bicategory.Equivalence G (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} B))
        (q : F ⟶ G)
        (p₁ : F ⟶ X.toSchPseudofunctor)
        (p₂ : G ⟶ X.toSchPseudofunctor)
        (proj : q ≫ p₂ ≅ p₁)
        (S₀ : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        (y₀ : A.obj S₀.as),
        (((Bicategory.whiskerRightIso (mapNatTransHomOfStrongTransIso (e.inv ≫ q ≫ d.hom)) (d.inv ≫ p₂) ≪≫
          Bicategory.associator e.inv (q ≫ d.hom) (d.inv ≫ p₂) ≪≫
          Bicategory.whiskerLeftIso e.inv (Bicategory.associator q d.hom (d.inv ≫ p₂)) ≪≫
          Bicategory.whiskerLeftIso e.inv (Bicategory.whiskerLeftIso q
            ((Bicategory.associator d.hom d.inv p₂).symm ≪≫
              Bicategory.whiskerRightIso d.unit.symm p₂ ≪≫ Bicategory.leftUnitor p₂)) ≪≫
          Bicategory.whiskerLeftIso e.inv proj).hom.as.app S₀).toNatTrans.app ⟨⟨y₀⟩⟩) =
        ((p₂.app S₀).toFunctor.map
          ((d.unit.inv.as.app S₀).toNatTrans.app
            ((q.app S₀).toFunctor.obj ((e.inv.app S₀).toFunctor.obj ⟨⟨y₀⟩⟩)))) ≫
        ((proj.hom.as.app S₀).toNatTrans.app ((e.inv.app S₀).toFunctor.obj ⟨⟨y₀⟩⟩)) := by
    intro A B F G e d q p₁ p₂ proj S₀ y₀
    change
      (((p₂.app S₀).toFunctor.map
          ((d.inv.app S₀).toFunctor.map (𝟙 _)) ≫
        𝟙 _ ≫ 𝟙 _ ≫
        (𝟙 _ ≫
          (p₂.app S₀).toFunctor.map
            ((d.unit.inv.as.app S₀).toNatTrans.app _) ≫
          𝟙 _) ≫
        ((proj.hom.as.app S₀).toNatTrans.app _))) = _
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rfl
  let D := strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1}
      (C := AlgebraicGeometry.Scheme.{u}) f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
  let d₁ := relativeCechSourceAugmentationNaturality hS f hf a r
  let d₂ := relativeCechSourceAugmentationNaturality hS f hf a s
  let d₁₂ := relativeCechSourceAugmentationNaturality hS f hf a (r ≫ s)
  let augZ := relativeCechSourceAugmentation hS f hf a l
  let k₁ := D.map r
  let k₂ := D.map s
  let k₁₂ := D.map (r ≫ s)
  let e_i := (relativeCechAlgebraicSpaceModels hS f hf a i).1.2
  let e_j := (relativeCechAlgebraicSpaceModels hS f hf a j).1.2
  let e_l := (relativeCechAlgebraicSpaceModels hS f hf a l).1.2
  let q₁ := relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
    (fun t => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop t)
    f a.map
  let q₂ := relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
    (fun t => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map s.unop t)
    f a.map
  let q₁₂ := relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
    (fun t => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map (r ≫ s).unop t)
    f a.map
  let p_l := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (f ≫ relativeCechPowerDiagonal (Fin (l.unop.len + 1)) S.toSchPseudofunctor)
    (relativeCechPowerHom (Fin (l.unop.len + 1)) a.map)
  let k₁x := ((HodgeAtoms.Stack.ofPresheafHom k₁.hom).app T).toFunctor.obj ⟨⟨x₀⟩⟩
  let y_i := (e_i.inv.app T).toFunctor.obj ⟨⟨x₀⟩⟩
  let y_j := (q₁.app T).toFunctor.obj y_i
  let y_l₁₂ := (q₁₂.app T).toFunctor.obj y_i
  have hfun :
      (fun t => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map (r ≫ s).unop t) =
      (fun t => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop
        ((SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map s.unop t)) := by
    funext t
    rw [unop_comp, CategoryTheory.Functor.map_comp]
    rfl
  have hd₁_app :
      ((d₁.hom.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) =
      (p_l.app T).toFunctor.map
        ((q₂.app T).toFunctor.map
          ((e_j.unit.inv.as.app T).toNatTrans.app y_j)) := by
    have h := hSrcApp e_i e_j q₁ _ _
      (relativeCechLevelProjectionReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (fun t => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop t)
        f a.map) T x₀
    have hd₁ : d₁ = relativeCechSourceAugmentationNaturality hS f hf a r := rfl
    rw [hd₁, relativeCechSourceAugmentationNaturality_eq hS f hf a r]
    exact h.trans (Category.comp_id _)
  have hd₂_app :
      ((d₂.hom.as.app T).toNatTrans.app k₁x) =
      (p_l.app T).toFunctor.map
        ((e_l.unit.inv.as.app T).toNatTrans.app
          ((q₂.app T).toFunctor.obj (((e_j.hom ≫ e_j.inv).app T).toFunctor.obj y_j))) := by
    have h := hSrcApp e_j e_l q₂ _ _
      (relativeCechLevelProjectionReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (fun t => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map s.unop t)
        f a.map) T ((k₁.hom.app T.as) x₀)
    have hd₂ : d₂ = relativeCechSourceAugmentationNaturality hS f hf a s := rfl
    rw [hd₂, relativeCechSourceAugmentationNaturality_eq hS f hf a s]
    exact h.trans (Category.comp_id _)
  have hd₁₂_app :
      ((d₁₂.hom.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) =
      (p_l.app T).toFunctor.map
        ((e_l.unit.inv.as.app T).toNatTrans.app y_l₁₂) := by
    have h := hSrcApp e_i e_l q₁₂ _ _
      (relativeCechLevelProjectionReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (fun t => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map (r ≫ s).unop t)
        f a.map) T x₀
    have hd₁₂ : d₁₂ = relativeCechSourceAugmentationNaturality hS f hf a (r ≫ s) := rfl
    rw [hd₁₂, relativeCechSourceAugmentationNaturality_eq hS f hf a (r ≫ s)]
    exact h.trans (Category.comp_id _)
  let hk_eq := D.map_comp r s
  let eq_k : ((HodgeAtoms.Stack.ofPresheafHom k₁₂.hom).app T).toFunctor.obj ⟨⟨x₀⟩⟩ ⟶
      ((HodgeAtoms.Stack.ofPresheafHom k₂.hom).app T).toFunctor.obj k₁x :=
    eqToHom (congrArg (fun m : D.obj i ⟶ D.obj l =>
      ((HodgeAtoms.Stack.ofPresheafHom m.hom).app T).toFunctor.obj ⟨⟨x₀⟩⟩) hk_eq)
  have hd_comp :
      ((d₁₂.hom.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) =
      (augZ.app T).toFunctor.map eq_k ≫
      ((d₂.hom.as.app T).toNatTrans.app k₁x) ≫
      ((d₁.hom.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) := by
    rw [hd₁₂_app, hd₂_app, hd₁_app]
    have hd_comp_aux :
        ∀ (φ₁ : Fin (j.unop.len + 1) → Fin (i.unop.len + 1))
          (φ₂ : Fin (l.unop.len + 1) → Fin (j.unop.len + 1))
          (φ₁₂ : Fin (l.unop.len + 1) → Fin (i.unop.len + 1))
          (_ : φ₁₂ = fun t => φ₁ (φ₂ t))
          (ek : (e_l.hom.app T).toFunctor.obj
              (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₁₂ f a.map).app T).toFunctor.obj y_i) ⟶
            (e_l.hom.app T).toFunctor.obj
              (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₂ f a.map).app T).toFunctor.obj
                (((e_j.hom ≫ e_j.inv).app T).toFunctor.obj
                  (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₁ f a.map).app T).toFunctor.obj y_i)))),
          (p_l.app T).toFunctor.map
            ((e_l.unit.inv.as.app T).toNatTrans.app
              (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₁₂ f a.map).app T).toFunctor.obj y_i)) =
          (augZ.app T).toFunctor.map ek ≫
          (p_l.app T).toFunctor.map
            ((e_l.unit.inv.as.app T).toNatTrans.app
              (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₂ f a.map).app T).toFunctor.obj
                (((e_j.hom ≫ e_j.inv).app T).toFunctor.obj
                  (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₁ f a.map).app T).toFunctor.obj y_i)))) ≫
          (p_l.app T).toFunctor.map
            (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₂ f a.map).app T).toFunctor.map
              ((e_j.unit.inv.as.app T).toNatTrans.app
                (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₁ f a.map).app T).toFunctor.obj y_i))) := by
      rintro φ₁ φ₂ _ rfl ek
      let mm := ((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₂ f a.map).app T).toFunctor.map
        ((e_j.unit.inv.as.app T).toNatTrans.app
          (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₁ f a.map).app T).toFunctor.obj y_i))
      have hSrcStep :
          ∀ {A_l : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u}
            {F_l : SchPseudofunctor.{u}}
            (el : Bicategory.Equivalence F_l (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} A_l))
            (pl : F_l ⟶ X.toSchPseudofunctor)
            {y₁ y₂ : F_l.obj T}
            (m0 : y₁ ⟶ y₂)
            (ek0 : (el.hom.app T).toFunctor.obj y₂ ⟶ (el.hom.app T).toFunctor.obj y₁),
            (pl.app T).toFunctor.map ((el.unit.inv.as.app T).toNatTrans.app y₂) =
            (pl.app T).toFunctor.map ((el.inv.app T).toFunctor.map ek0) ≫
            (pl.app T).toFunctor.map ((el.unit.inv.as.app T).toNatTrans.app y₁) ≫
            (pl.app T).toFunctor.map m0 := by
        intro A_l F_l el pl y₁ y₂ m0 ek0
        have hnat :
            (el.inv.app T).toFunctor.map ((el.hom.app T).toFunctor.map m0) ≫
              (el.unit.inv.as.app T).toNatTrans.app y₂ =
            (el.unit.inv.as.app T).toNatTrans.app y₁ ≫ m0 :=
          (el.unit.inv.as.app T).toNatTrans.naturality m0
        have hdisc : ek0 ≫ (el.hom.app T).toFunctor.map m0 = 𝟙 _ := hDiscrete T _ _
        have hstep :
            (el.inv.app T).toFunctor.map ek0 ≫
              ((el.unit.inv.as.app T).toNatTrans.app y₁ ≫ m0) =
            (el.unit.inv.as.app T).toNatTrans.app y₂ := by
          refine (congrArg ((el.inv.app T).toFunctor.map ek0 ≫ ·) hnat.symm).trans ?_
          refine (Category.assoc _ _ _).symm.trans ?_
          refine (congrArg (· ≫ (el.unit.inv.as.app T).toNatTrans.app y₂) ?_).trans (Category.id_comp _)
          exact (((el.inv.app T).toFunctor.map_comp _ _).symm.trans
            (congrArg (el.inv.app T).toFunctor.map hdisc)).trans
            ((el.inv.app T).toFunctor.map_id _)
        exact (congrArg (pl.app T).toFunctor.map hstep).symm.trans <|
          ((pl.app T).toFunctor.map_comp _ _).trans <|
          congrArg ((pl.app T).toFunctor.map ((el.inv.app T).toFunctor.map ek0) ≫ ·)
            ((pl.app T).toFunctor.map_comp _ _)
      exact hSrcStep e_l p_l mm ek
    exact hd_comp_aux _ _ _ hfun eq_k
  have hCancel :
      ∀ {a b c d : (X.toSchPseudofunctor.obj T)}
        (f₁h : b ⟶ a) (f₁i : a ⟶ b) (f₂h : c ⟶ b) (f₂i : b ⟶ c)
        (f₁₂h : d ⟶ a) (f₁₂i : a ⟶ d) (em : d ⟶ c)
        (_ : f₁₂i ≫ f₁₂h = 𝟙 a) (_ : f₁h ≫ f₁i = 𝟙 b) (_ : f₂h ≫ f₂i = 𝟙 c)
        (_ : f₁₂h = em ≫ f₂h ≫ f₁h),
        f₁i ≫ f₂i = f₁₂i ≫ em := by
    intro a b c d f₁h f₁i f₂h f₂i f₁₂h f₁₂i em h12 h1 h2 hd
    calc
      f₁i ≫ f₂i = 𝟙 a ≫ f₁i ≫ f₂i := (Category.id_comp _).symm
      _ = (f₁₂i ≫ f₁₂h) ≫ f₁i ≫ f₂i := by rw [h12]
      _ = f₁₂i ≫ em ≫ f₂h ≫ (f₁h ≫ f₁i) ≫ f₂i := by rw [hd]; simp only [Category.assoc]
      _ = f₁₂i ≫ em ≫ (f₂h ≫ f₂i) := by rw [h1, Category.id_comp]
      _ = f₁₂i ≫ em := by rw [h2, Category.comp_id]
  exact hCancel
    ((d₁.hom.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩)
    ((d₁.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩)
    ((d₂.hom.as.app T).toNatTrans.app k₁x)
    ((d₂.inv.as.app T).toNatTrans.app k₁x)
    ((d₁₂.hom.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩)
    ((d₁₂.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩)
    ((augZ.app T).toFunctor.map eq_k)
    (congrArg (fun η => (η.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) d₁₂.inv_hom_id)
    (congrArg (fun η => (η.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) d₁.hom_inv_id)
    (congrArg (fun η => (η.as.app T).toNatTrans.app k₁x) d₂.hom_inv_id)
    hd_comp

open scoped Bicategory Pseudofunctor.StrongTrans in
/-- Pointwise composition law for the étale augmentation naturality 2-cells on the total
relative Čech site. -/
theorem relativeCechEtaleAugmentationNaturality_comp_app
    {P : MorphismProperty TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    {U W Z : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)) P}
    (r : U ⟶ W) (s : W ⟶ Z)
    (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
    (x : (ofAlgSpace U.obj.left).toSchPseudofunctor.obj T) :
    (((relativeCechEtaleAugmentationNaturality hS f hf a (r ≫ s)).hom.as.app T).toNatTrans.app x) =
    (((relativeCechEtaleAugmentationNaturality hS f hf a r).hom.as.app T).toNatTrans.app x) ≫
    (((relativeCechEtaleAugmentationNaturality hS f hf a s).hom.as.app T).toNatTrans.app
      (((HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom).app T).toFunctor.obj x)) := by
  have hDiscrete :
      ∀ {Y : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u}
        (S₀ : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        {p q : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Y).obj S₀} (a b : p ⟶ q), a = b := by
    intro Y S₀ p q a b
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    rfl
  have hAugApp :
      ∀ {U₀ W₀ A₀ B₀ : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
        (p : U₀ ⟶ A₀) (q : W₀ ⟶ B₀) (g : U₀ ⟶ W₀) (km : A₀ ⟶ B₀)
        (v : (ofAlgSpace B₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        {u_aug : (ofAlgSpace A₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
        (e : HodgeAtoms.Stack.ofPresheafHom km.hom ≫ v ≅ u_aug)
        (h : HodgeAtoms.Stack.ofPresheafHom p.hom ≫
            HodgeAtoms.Stack.ofPresheafHom km.hom ≅
          HodgeAtoms.Stack.ofPresheafHom g.hom ≫
            HodgeAtoms.Stack.ofPresheafHom q.hom)
        (S₀ : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        (x₁ : (ofAlgSpace U₀).toSchPseudofunctor.obj S₀),
        (((Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom p.hom) e.symm ≪≫
          (Bicategory.associator
            (HodgeAtoms.Stack.ofPresheafHom p.hom)
            (HodgeAtoms.Stack.ofPresheafHom km.hom) v).symm ≪≫
          Bicategory.whiskerRightIso h v ≪≫
          Bicategory.associator
            (HodgeAtoms.Stack.ofPresheafHom g.hom)
            (HodgeAtoms.Stack.ofPresheafHom q.hom) v).hom.as.app S₀).toNatTrans.app x₁) =
        ((e.inv.as.app S₀).toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom p.hom).app S₀).toFunctor.obj x₁)) ≫
        (v.app S₀).toFunctor.map ((h.hom.as.app S₀).toNatTrans.app x₁) := by
    intro U₀ W₀ A₀ B₀ p q g km v u_aug e h S₀ x₁
    change
      ((e.inv.as.app S₀).toNatTrans.app
        (((HodgeAtoms.Stack.ofPresheafHom p.hom).app S₀).toFunctor.obj x₁) ≫
        𝟙 _ ≫
        ((v.app S₀).toFunctor.map ((h.hom.as.app S₀).toNatTrans.app x₁) ≫ 𝟙 _)) = _
    exact congrArg (((e.inv.as.app S₀).toNatTrans.app _) ≫ ·)
      ((Category.id_comp _).trans (Category.comp_id _))
  rcases x with ⟨⟨x_raw⟩⟩
  let x : (ofAlgSpace U.obj.left).toSchPseudofunctor.obj T := ⟨⟨x_raw⟩⟩
  let D := strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1}
      (C := AlgebraicGeometry.Scheme.{u}) f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
  let e_r := relativeCechEtaleAugmentationNaturality hS f hf a r
  let e_s := relativeCechEtaleAugmentationNaturality hS f hf a s
  let e_rs := relativeCechEtaleAugmentationNaturality hS f hf a (r ≫ s)
  let gx := ((HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom).app T).toFunctor.obj x
  let d₁ := relativeCechSourceAugmentationNaturality hS f hf a r.hom.right
  let d₂ := relativeCechSourceAugmentationNaturality hS f hf a s.hom.right
  let d₁₂ := relativeCechSourceAugmentationNaturality hS f hf a (r.hom.right ≫ s.hom.right)
  let augW := relativeCechSourceAugmentation hS f hf a W.obj.right
  let augZ := relativeCechSourceAugmentation hS f hf a Z.obj.right
  let k₁ := D.map r.hom.right
  let k₂ := D.map s.hom.right
  let k₁₂ := D.map (r.hom.right ≫ s.hom.right)
  let x₀ : (D.obj U.obj.right).obj.obj T.as := U.obj.hom.hom.app T.as x_raw
  let k₁x := ((HodgeAtoms.Stack.ofPresheafHom k₁.hom).app T).toFunctor.obj ⟨⟨x₀⟩⟩
  let eq_k : ((HodgeAtoms.Stack.ofPresheafHom k₁₂.hom).app T).toFunctor.obj ⟨⟨x₀⟩⟩ ⟶
      ((HodgeAtoms.Stack.ofPresheafHom k₂.hom).app T).toFunctor.obj k₁x :=
    eqToHom (congrArg (fun m : D.obj U.obj.right ⟶ D.obj Z.obj.right =>
      ((HodgeAtoms.Stack.ofPresheafHom m.hom).app T).toFunctor.obj ⟨⟨x₀⟩⟩)
      (D.map_comp r.hom.right s.hom.right))
  have hd_inv :
      ((d₁.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫ ((d₂.inv.as.app T).toNatTrans.app k₁x) =
      ((d₁₂.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫ (augZ.app T).toFunctor.map eq_k :=
    relativeCechSourceAugmentationNaturality_inv_comp_app hS f hf a r.hom.right s.hom.right T x₀
  let h_r : HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom ≫
      HodgeAtoms.Stack.ofPresheafHom k₁.hom ≅
    HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom ≫
      HodgeAtoms.Stack.ofPresheafHom W.obj.hom.hom :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp U.obj.hom.hom k₁.hom).symm ≪≫
      eqToIso (congrArg (fun m => HodgeAtoms.Stack.ofPresheafHom m)
        (congrArg InducedCategory.Hom.hom r.hom.w).symm) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp r.hom.left.hom W.obj.hom.hom
  let h_s : HodgeAtoms.Stack.ofPresheafHom W.obj.hom.hom ≫
      HodgeAtoms.Stack.ofPresheafHom k₂.hom ≅
    HodgeAtoms.Stack.ofPresheafHom s.hom.left.hom ≫
      HodgeAtoms.Stack.ofPresheafHom Z.obj.hom.hom :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp W.obj.hom.hom k₂.hom).symm ≪≫
      eqToIso (congrArg (fun m => HodgeAtoms.Stack.ofPresheafHom m)
        (congrArg InducedCategory.Hom.hom s.hom.w).symm) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp s.hom.left.hom Z.obj.hom.hom
  let h_rs : HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom ≫
      HodgeAtoms.Stack.ofPresheafHom k₁₂.hom ≅
    HodgeAtoms.Stack.ofPresheafHom (r ≫ s).hom.left.hom ≫
      HodgeAtoms.Stack.ofPresheafHom Z.obj.hom.hom :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp U.obj.hom.hom k₁₂.hom).symm ≪≫
      eqToIso (congrArg (fun m => HodgeAtoms.Stack.ofPresheafHom m)
        (congrArg InducedCategory.Hom.hom (r ≫ s).hom.w).symm) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (r ≫ s).hom.left.hom Z.obj.hom.hom
  have he_r :
      ((e_r.hom.as.app T).toNatTrans.app x) =
      ((d₁.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫
      (augW.app T).toFunctor.map ((h_r.hom.as.app T).toNatTrans.app x) := by
    dsimp only [e_r]
    rw [relativeCechEtaleAugmentationNaturality_eq hS f hf a r]
    exact hAugApp U.obj.hom W.obj.hom r.hom.left k₁ augW d₁ h_r T x
  have he_s :
      ((e_s.hom.as.app T).toNatTrans.app gx) =
      ((d₂.inv.as.app T).toNatTrans.app
        (((HodgeAtoms.Stack.ofPresheafHom W.obj.hom.hom).app T).toFunctor.obj gx)) ≫
      (augZ.app T).toFunctor.map ((h_s.hom.as.app T).toNatTrans.app gx) := by
    dsimp only [e_s]
    rw [relativeCechEtaleAugmentationNaturality_eq hS f hf a s]
    exact hAugApp W.obj.hom Z.obj.hom s.hom.left k₂ augZ d₂ h_s T gx
  have he_rs :
      ((e_rs.hom.as.app T).toNatTrans.app x) =
      ((d₁₂.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫
      (augZ.app T).toFunctor.map ((h_rs.hom.as.app T).toNatTrans.app x) := by
    dsimp only [e_rs]
    rw [relativeCechEtaleAugmentationNaturality_eq hS f hf a (r ≫ s)]
    exact hAugApp U.obj.hom Z.obj.hom (r ≫ s).hom.left k₁₂ augZ d₁₂ h_rs T x
  have hnat_d2 :
      (augW.app T).toFunctor.map ((h_r.hom.as.app T).toNatTrans.app x) ≫
        ((d₂.inv.as.app T).toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom W.obj.hom.hom).app T).toFunctor.obj gx)) =
      ((d₂.inv.as.app T).toNatTrans.app k₁x) ≫
        (augZ.app T).toFunctor.map
          (((HodgeAtoms.Stack.ofPresheafHom k₂.hom).app T).toFunctor.map
            ((h_r.hom.as.app T).toNatTrans.app x)) :=
    (d₂.inv.as.app T).toNatTrans.naturality ((h_r.hom.as.app T).toNatTrans.app x)
  have hdisc_Z :
      eq_k ≫
      (((HodgeAtoms.Stack.ofPresheafHom k₂.hom).app T).toFunctor.map
        ((h_r.hom.as.app T).toNatTrans.app x)) ≫
      ((h_s.hom.as.app T).toNatTrans.app gx) =
      ((h_rs.hom.as.app T).toNatTrans.app x) :=
    hDiscrete T _ _
  have hrhs :
      (((d₁.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫ (augW.app T).toFunctor.map ((h_r.hom.as.app T).toNatTrans.app x)) ≫
      (((d₂.inv.as.app T).toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom W.obj.hom.hom).app T).toFunctor.obj gx)) ≫
        (augZ.app T).toFunctor.map ((h_s.hom.as.app T).toNatTrans.app gx)) =
      ((d₁₂.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫ (augZ.app T).toFunctor.map ((h_rs.hom.as.app T).toNatTrans.app x) := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (((d₁.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫ ·)
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (augZ.app T).toFunctor.map ((h_s.hom.as.app T).toNatTrans.app gx)) hnat_d2).trans
          (Category.assoc _ _ _)))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hd_inv).trans (Category.assoc _ _ _))).trans ?_
    refine congrArg (((d₁₂.inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫ ·) ?_
    refine (congrArg ((augZ.app T).toFunctor.map eq_k ≫ ·)
      ((augZ.app T).toFunctor.map_comp _ _).symm).trans ?_
    exact (((augZ.app T).toFunctor.map_comp _ _).symm).trans
      (congrArg (augZ.app T).toFunctor.map hdisc_Z)
  exact he_rs.trans (hrhs.symm.trans (congrArg₂ CategoryStruct.comp he_r.symm he_s.symm))

/-- Restriction respects composition. -/
@[blueprint "relative_cotangent_etale_augmentation_restrictions_comp"]
theorem relativeCechEtaleLiftRestrict_comp (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    ∀ {U W Z : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))} (r : U ⟶ W) (s : W ⟶ Z) (k : Lift Z V),
      restrictLift (r ≫ s) k = restrictLift r (restrictLift s k) := by
  open scoped Bicategory Pseudofunctor.StrongTrans in
  intro U W Z r s k
  have hDiscrete :
      ∀ {Y : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u}
        (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        {p q : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Y).obj T} (a b : p ⟶ q), a = b := by
    intro Y T p q a b
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    rfl
  have hRestrictApp :
      ∀ {A B V₀ : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
        {F : SchPseudofunctor.{u}}
        (g : A ⟶ B) (φ : B ⟶ V₀)
        {α : (ofAlgSpace A).toSchPseudofunctor ⟶ F}
        {β : (ofAlgSpace B).toSchPseudofunctor ⟶ F}
        {v : (ofAlgSpace V₀).toSchPseudofunctor ⟶ F}
        (e : α ≅ HodgeAtoms.Stack.ofPresheafHom g.hom ≫ β)
        (ψ : β ≅ HodgeAtoms.Stack.ofPresheafHom φ.hom ≫ v)
        (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        (x : (ofAlgSpace A).toSchPseudofunctor.obj T),
        (((e ≪≫
          Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom g.hom) ψ ≪≫
          (Bicategory.associator
            (HodgeAtoms.Stack.ofPresheafHom g.hom)
            (HodgeAtoms.Stack.ofPresheafHom φ.hom) v).symm ≪≫
          Bicategory.whiskerRightIso
            (show HodgeAtoms.Stack.ofPresheafHom (g.hom ≫ φ.hom) ≅
              HodgeAtoms.Stack.ofPresheafHom g.hom ≫ HodgeAtoms.Stack.ofPresheafHom φ.hom from
            CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} g.hom φ.hom).symm v).hom.as.app T).toNatTrans.app x) =
        ((e.hom.as.app T).toNatTrans.app x) ≫
        ((ψ.hom.as.app T).toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom g.hom).app T).toFunctor.obj x)) := by
    intro A B V₀ F g φ α β v e ψ T x
    have hcomp_inv :
        (((CategoryTheory.Pseudofunctor.ofPresheafMapComp g.hom φ.hom).inv.as.app T).toNatTrans.app x) =
        𝟙 (((HodgeAtoms.Stack.ofPresheafHom (g ≫ φ).hom).app T).toFunctor.obj x) :=
      hDiscrete T _ _
    have hv_inv :
        (v.app T).toFunctor.map
          (((CategoryTheory.Pseudofunctor.ofPresheafMapComp g.hom φ.hom).inv.as.app T).toNatTrans.app x) =
        𝟙 _ :=
      (congrArg (v.app T).toFunctor.map hcomp_inv).trans (CategoryTheory.Functor.map_id _ _)
    change
      ((e.hom.as.app T).toNatTrans.app x ≫
        ((ψ.hom.as.app T).toNatTrans.app
          (((HodgeAtoms.Stack.ofPresheafHom g.hom).app T).toFunctor.obj x) ≫
          𝟙 _ ≫
          (v.app T).toFunctor.map
            (((CategoryTheory.Pseudofunctor.ofPresheafMapComp g.hom φ.hom).inv.as.app T).toNatTrans.app x))) =
      _
    exact congrArg ((e.hom.as.app T).toNatTrans.app x ≫ ·)
      ((congrArg (((ψ.hom.as.app T).toNatTrans.app _) ≫ ·)
        ((Category.id_comp _).trans hv_inv)).trans (Category.comp_id _))
  refine congrArg (relativeCechEtaleLift.mk (r.hom.left ≫ (s.hom.left ≫ k.liftedMap))) ?_
  apply Iso.ext
  ext T x
  let e_r := relativeCechEtaleAugmentationNaturality hS f hf a r
  let e_s := relativeCechEtaleAugmentationNaturality hS f hf a s
  let e_rs := relativeCechEtaleAugmentationNaturality hS f hf a (r ≫ s)
  let gx := ((HodgeAtoms.Stack.ofPresheafHom r.hom.left.hom).app T).toFunctor.obj x
  have hLHS :
      (((restrictLift (r ≫ s) k).comparison.hom.as.app T).toNatTrans.app x) =
      ((e_rs.hom.as.app T).toNatTrans.app x) ≫
      ((k.comparison.hom.as.app T).toNatTrans.app
        (((HodgeAtoms.Stack.ofPresheafHom (r.hom.left ≫ s.hom.left).hom).app T).toFunctor.obj x)) :=
    hRestrictApp (r.hom.left ≫ s.hom.left) k.liftedMap e_rs k.comparison T x
  have hRHS1 :
      (((restrictLift r (restrictLift s k)).comparison.hom.as.app T).toNatTrans.app x) =
      ((e_r.hom.as.app T).toNatTrans.app x) ≫
      (((restrictLift s k).comparison.hom.as.app T).toNatTrans.app gx) :=
    hRestrictApp r.hom.left (s.hom.left ≫ k.liftedMap) e_r (restrictLift s k).comparison T x
  have hRHS2 :
      (((restrictLift s k).comparison.hom.as.app T).toNatTrans.app gx) =
      ((e_s.hom.as.app T).toNatTrans.app gx) ≫
      ((k.comparison.hom.as.app T).toNatTrans.app
        (((HodgeAtoms.Stack.ofPresheafHom s.hom.left.hom).app T).toFunctor.obj gx)) :=
    hRestrictApp s.hom.left k.liftedMap e_s k.comparison T gx
  have hAugEq := relativeCechEtaleAugmentationNaturality_comp_app hS f hf a r s T x
  exact hLHS.trans <|
    (congrArg (· ≫ (k.comparison.hom.as.app T).toNatTrans.app
      (((HodgeAtoms.Stack.ofPresheafHom s.hom.left.hom).app T).toFunctor.obj gx)) hAugEq).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg ((e_r.hom.as.app T).toNatTrans.app x ≫ ·) hRHS2.symm).trans hRHS1.symm

end HodgeAtoms.Stack
