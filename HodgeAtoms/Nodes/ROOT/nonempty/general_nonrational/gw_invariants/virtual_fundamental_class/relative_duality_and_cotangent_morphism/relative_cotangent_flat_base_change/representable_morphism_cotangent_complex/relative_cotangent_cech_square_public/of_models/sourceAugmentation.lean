module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X' S' : StackInGroupoids.{u}}
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    {U' : SchPseudofunctor.{u}} (t' : U' ⟶ S'.toSchPseudofunctor)
    (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
      Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f' t').obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj (Am n))))

set_option hygiene false in
set_option quotPrecheck false in
local notation "DM" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f' t') Am eAm
set_option hygiene false in
set_option quotPrecheck false in
local notation "DMTotalSite" => SimplicialSpaceEtaleSite DM
local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom

set_option backward.isDefEq.respectTransparency false in
/-- The source augmentation for an arbitrary represented source diagram: the
inverse of the chosen model equivalence followed by the first projection of
its relative Čech level. An `abbrev`: a transparent name for this composite,
exactly as the atlas version `relativeCechSourceAugmentation` is exposed, so
that statements about its components typecheck against the composite. -/
abbrev relativeCechSourceAugmentation_ofModels (n : SemiSimplexCategoryᵒᵖ) :
    (ofAlgSpace ((DM).obj n)).toSchPseudofunctor ⟶ X'.toSchPseudofunctor :=
  (eAm n).inv ≫
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (f' ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S'.toSchPseudofunctor)
      (relativeCechPowerHom (Fin (n.unop.len + 1)) t')

private theorem relativeCechSourceAugmentation_ofModels_eq (n : SemiSimplexCategoryᵒᵖ) :
    relativeCechSourceAugmentation_ofModels f' t' Am eAm n =
      (eAm n).inv ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (f' ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S'.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) t') :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the arbitrary-model source augmentation along a semisimplicial
arrow: reindexing followed by the augmentation at the target degree is the
augmentation at the source degree. -/
def relativeCechSourceAugmentationNaturality_ofModels
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) :
    HodgeAtoms.Stack.ofPresheafHom ((DM).map r).hom ≫
        relativeCechSourceAugmentation_ofModels f' t' Am eAm j ≅
      relativeCechSourceAugmentation_ofModels f' t' Am eAm i := by
  let e := eAm i
  let d := eAm j
  let q := relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
    (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k)
    f' t'
  let p := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (f' ≫ relativeCechPowerDiagonal (Fin (j.unop.len + 1)) S'.toSchPseudofunctor)
    (relativeCechPowerHom (Fin (j.unop.len + 1)) t')
  refine whiskerRightIso (mapNatTransHomOfStrongTransIso (e.inv ≫ q ≫ d.hom))
      (d.inv ≫ p) ≪≫ ?_
  exact associator e.inv (q ≫ d.hom) (d.inv ≫ p) ≪≫
    whiskerLeftIso e.inv (associator q d.hom (d.inv ≫ p)) ≪≫
    whiskerLeftIso e.inv
      (whiskerLeftIso q
        ((associator d.hom d.inv p).symm ≪≫
          whiskerRightIso d.unit.symm p ≪≫ leftUnitor p)) ≪≫
    whiskerLeftIso e.inv
      (relativeCechLevelProjectionReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k)
        f' t')

/-- Unfolding equation of `relativeCechSourceAugmentationNaturality_ofModels`. -/
theorem relativeCechSourceAugmentationNaturality_ofModels_eq
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) :
    relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r =
      whiskerRightIso (mapNatTransHomOfStrongTransIso ((eAm i).inv ≫
          relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
            (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k)
            f' t' ≫ (eAm j).hom))
        ((eAm j).inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (f' ≫ relativeCechPowerDiagonal (Fin (j.unop.len + 1)) S'.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (j.unop.len + 1)) t')) ≪≫
      associator (eAm i).inv
        (relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
            (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k)
            f' t' ≫ (eAm j).hom)
        ((eAm j).inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (f' ≫ relativeCechPowerDiagonal (Fin (j.unop.len + 1)) S'.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (j.unop.len + 1)) t')) ≪≫
      whiskerLeftIso (eAm i).inv
        (associator
          (relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
            (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k)
            f' t') (eAm j).hom
          ((eAm j).inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (f' ≫ relativeCechPowerDiagonal (Fin (j.unop.len + 1)) S'.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (j.unop.len + 1)) t'))) ≪≫
      whiskerLeftIso (eAm i).inv
        (whiskerLeftIso
          (relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
            (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k)
            f' t')
          ((associator (eAm j).hom (eAm j).inv
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
                (f' ≫ relativeCechPowerDiagonal (Fin (j.unop.len + 1)) S'.toSchPseudofunctor)
                (relativeCechPowerHom (Fin (j.unop.len + 1)) t'))).symm ≪≫
            whiskerRightIso (eAm j).unit.symm
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
                (f' ≫ relativeCechPowerDiagonal (Fin (j.unop.len + 1)) S'.toSchPseudofunctor)
                (relativeCechPowerHom (Fin (j.unop.len + 1)) t')) ≪≫
            leftUnitor _)) ≪≫
      whiskerLeftIso (eAm i).inv
        (relativeCechLevelProjectionReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
          (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k)
          f' t') := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise inverse arbitrary-model source-augmentation naturality: at a
point of the strictified source diagram in degree `i`, the inverse pasting
2-cell is the source projection applied to the unit comparison at the
reindexed point. -/
theorem relativeCechSourceAugmentationNaturality_ofModels_inv_app_aux
    {i j : SemiSimplexCategoryᵒᵖ} (ρ : i ⟶ j) (W : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
    (x : ((DM).obj i).obj.obj W.as) :
    (((relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm ρ).inv.as.app W).toNatTrans.app ⟨⟨x⟩⟩) =
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (f' ≫ relativeCechPowerDiagonal (Fin (j.unop.len + 1)) S'.toSchPseudofunctor)
        (relativeCechPowerHom (Fin (j.unop.len + 1)) t')).app W).toFunctor.map
        (((eAm j).unit.hom.as.app W).toNatTrans.app
          (((relativeCechReindex.{u + 1, u, u, u + 1}
            (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map ρ.unop k)
            f' t').app W).toFunctor.obj
            (((eAm i).inv.app W).toFunctor.obj ⟨⟨x⟩⟩))) := by
    have hNatInvApp :
        ∀ {A₀ B₀ : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u}
          {F₀ G₀ T₀ : SchPseudofunctor.{u}}
          (e₀ : Bicategory.Equivalence F₀ (Pseudofunctor.ofPresheaf.{u + 1} A₀))
          (d₀ : Bicategory.Equivalence G₀ (Pseudofunctor.ofPresheaf.{u + 1} B₀))
          (q₀ : F₀ ⟶ G₀)
          (p₁₀ : F₀ ⟶ T₀)
          (p₂₀ : G₀ ⟶ T₀)
          (proj₀ : q₀ ≫ p₂₀ ≅ p₁₀)
          (y₀ : A₀.obj W.as),
        (((whiskerRightIso (mapNatTransHomOfStrongTransIso (e₀.inv ≫ q₀ ≫ d₀.hom)) (d₀.inv ≫ p₂₀) ≪≫
            associator e₀.inv (q₀ ≫ d₀.hom) (d₀.inv ≫ p₂₀) ≪≫
            whiskerLeftIso e₀.inv (associator q₀ d₀.hom (d₀.inv ≫ p₂₀)) ≪≫
            whiskerLeftIso e₀.inv (whiskerLeftIso q₀
              ((associator d₀.hom d₀.inv p₂₀).symm ≪≫
                whiskerRightIso d₀.unit.symm p₂₀ ≪≫ leftUnitor p₂₀)) ≪≫
            whiskerLeftIso e₀.inv proj₀).inv.as.app W).toNatTrans.app ⟨⟨y₀⟩⟩) =
          (proj₀.inv.as.app W).toNatTrans.app ((e₀.inv.app W).toFunctor.obj ⟨⟨y₀⟩⟩) ≫
            (p₂₀.app W).toFunctor.map
              ((d₀.unit.hom.as.app W).toNatTrans.app
                ((q₀.app W).toFunctor.obj ((e₀.inv.app W).toFunctor.obj ⟨⟨y₀⟩⟩))) := by
      intro A₀ B₀ F₀ G₀ T₀ e₀ d₀ q₀ p₁₀ p₂₀ proj₀ y₀
      change ((((proj₀.inv.as.app W).toNatTrans.app ((e₀.inv.app W).toFunctor.obj ⟨⟨y₀⟩⟩) ≫
          ((𝟙 _ ≫ (p₂₀.app W).toFunctor.map ((d₀.unit.hom.as.app W).toNatTrans.app
              ((q₀.app W).toFunctor.obj ((e₀.inv.app W).toFunctor.obj ⟨⟨y₀⟩⟩)))) ≫ 𝟙 _)) ≫
        𝟙 _) ≫ 𝟙 _) ≫
        (p₂₀.app W).toFunctor.map ((d₀.inv.app W).toFunctor.map (𝟙 _)) = _
      simp only [Category.assoc, Category.id_comp, Category.comp_id,
        CategoryTheory.Functor.map_id]
      refine (congrArg (fun μ => (proj₀.inv.as.app W).toNatTrans.app
            ((e₀.inv.app W).toFunctor.obj ⟨⟨y₀⟩⟩) ≫
          (p₂₀.app W).toFunctor.map ((d₀.unit.hom.as.app W).toNatTrans.app
            ((q₀.app W).toFunctor.obj ((e₀.inv.app W).toFunctor.obj ⟨⟨y₀⟩⟩))) ≫ μ)
        (CategoryTheory.Functor.map_id _ _)).trans ?_
      simp only [Category.assoc, Category.comp_id]
    erw [relativeCechSourceAugmentationNaturality_ofModels_eq f' t' Am eAm ρ]
    exact (hNatInvApp (eAm i) (eAm j)
    (relativeCechReindex.{u + 1, u, u, u + 1}
      (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map ρ.unop k)
      f' t')
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (f' ≫ relativeCechPowerDiagonal (Fin (i.unop.len + 1)) S'.toSchPseudofunctor)
      (relativeCechPowerHom (Fin (i.unop.len + 1)) t'))
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (f' ≫ relativeCechPowerDiagonal (Fin (j.unop.len + 1)) S'.toSchPseudofunctor)
      (relativeCechPowerHom (Fin (j.unop.len + 1)) t'))
    (relativeCechLevelProjectionReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
      (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map ρ.unop k)
      f' t') x).trans (Category.id_comp _)

/-- Pointwise composition law for the inverse arbitrary-model source
augmentation naturality 2-cells on the strictified relative Čech diagram. -/
theorem relativeCechSourceAugmentationNaturality_ofModels_inv_comp_app
    {i j l : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) (s : j ⟶ l)
    (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
    (x₀ : ((DM).obj i).obj.obj T.as) :
    (((relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r).inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫
      (((relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm s).inv.as.app T).toNatTrans.app
        (((HodgeAtoms.Stack.ofPresheafHom
          ((DM).map r).hom).app T).toFunctor.obj ⟨⟨x₀⟩⟩)) =
    (((relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm (r ≫ s)).inv.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) ≫
      ((relativeCechSourceAugmentation_ofModels f' t' Am eAm l).app T).toFunctor.map
        (eqToHom (congrArg (fun m : (DM).obj i ⟶ (DM).obj l =>
          ((HodgeAtoms.Stack.ofPresheafHom m.hom).app T).toFunctor.obj ⟨⟨x₀⟩⟩)
          ((DM).map_comp r s))) := by
  have hDiscrete :
      ∀ {Y : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u}
        (S₀ : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        {p q : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Y).obj S₀} (a b : p ⟶ q), a = b := by
    intro Y S₀ p q a b
    rcases a with ⟨a⟩
    rfl
  have hSrcApp :
      ∀ {A B : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u}
        {F G : SchPseudofunctor.{u}}
        (e : Bicategory.Equivalence F (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} A))
        (d : Bicategory.Equivalence G (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} B))
        (q : F ⟶ G)
        (p₁ : F ⟶ X'.toSchPseudofunctor)
        (p₂ : G ⟶ X'.toSchPseudofunctor)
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
  let D := DM
  let d₁ := relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r
  let d₂ := relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm s
  let d₁₂ := relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm (r ≫ s)
  let augZ := relativeCechSourceAugmentation_ofModels f' t' Am eAm l
  let k₁ := D.map r
  let k₂ := D.map s
  let k₁₂ := D.map (r ≫ s)
  let e_i := eAm i
  let e_j := eAm j
  let e_l := eAm l
  let q₁ := relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
    (fun t => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop t)
    f' t'
  let q₂ := relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
    (fun t => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map s.unop t)
    f' t'
  let q₁₂ := relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
    (fun t => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map (r ≫ s).unop t)
    f' t'
  let p_l := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (f' ≫ relativeCechPowerDiagonal (Fin (l.unop.len + 1)) S'.toSchPseudofunctor)
    (relativeCechPowerHom (Fin (l.unop.len + 1)) t')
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
        f' t') T x₀
    have hd₁ : d₁ = relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm r := rfl
    rw [hd₁, relativeCechSourceAugmentationNaturality_ofModels_eq f' t' Am eAm r]
    exact h.trans (Category.comp_id _)
  have hd₂_app :
      ((d₂.hom.as.app T).toNatTrans.app k₁x) =
      (p_l.app T).toFunctor.map
        ((e_l.unit.inv.as.app T).toNatTrans.app
          ((q₂.app T).toFunctor.obj (((e_j.hom ≫ e_j.inv).app T).toFunctor.obj y_j))) := by
    have h := hSrcApp e_j e_l q₂ _ _
      (relativeCechLevelProjectionReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (fun t => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map s.unop t)
        f' t') T ((k₁.hom.app T.as) x₀)
    have hd₂ : d₂ = relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm s := rfl
    rw [hd₂, relativeCechSourceAugmentationNaturality_ofModels_eq f' t' Am eAm s]
    exact h.trans (Category.comp_id _)
  have hd₁₂_app :
      ((d₁₂.hom.as.app T).toNatTrans.app ⟨⟨x₀⟩⟩) =
      (p_l.app T).toFunctor.map
        ((e_l.unit.inv.as.app T).toNatTrans.app y_l₁₂) := by
    have h := hSrcApp e_i e_l q₁₂ _ _
      (relativeCechLevelProjectionReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (fun t => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map (r ≫ s).unop t)
        f' t') T x₀
    have hd₁₂ : d₁₂ = relativeCechSourceAugmentationNaturality_ofModels f' t' Am eAm (r ≫ s) := rfl
    rw [hd₁₂, relativeCechSourceAugmentationNaturality_ofModels_eq f' t' Am eAm (r ≫ s)]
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
              (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₁₂ f' t').app T).toFunctor.obj y_i) ⟶
            (e_l.hom.app T).toFunctor.obj
              (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₂ f' t').app T).toFunctor.obj
                (((e_j.hom ≫ e_j.inv).app T).toFunctor.obj
                  (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₁ f' t').app T).toFunctor.obj y_i)))),
          (p_l.app T).toFunctor.map
            ((e_l.unit.inv.as.app T).toNatTrans.app
              (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₁₂ f' t').app T).toFunctor.obj y_i)) =
          (augZ.app T).toFunctor.map ek ≫
          (p_l.app T).toFunctor.map
            ((e_l.unit.inv.as.app T).toNatTrans.app
              (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₂ f' t').app T).toFunctor.obj
                (((e_j.hom ≫ e_j.inv).app T).toFunctor.obj
                  (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₁ f' t').app T).toFunctor.obj y_i)))) ≫
          (p_l.app T).toFunctor.map
            (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₂ f' t').app T).toFunctor.map
              ((e_j.unit.inv.as.app T).toNatTrans.app
                (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₁ f' t').app T).toFunctor.obj y_i))) := by
      rintro φ₁ φ₂ _ rfl ek
      let mm := ((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₂ f' t').app T).toFunctor.map
        ((e_j.unit.inv.as.app T).toNatTrans.app
          (((relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) φ₁ f' t').app T).toFunctor.obj y_i))
      have hSrcStep :
          ∀ {A_l : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u}
            {F_l : SchPseudofunctor.{u}}
            (el : Bicategory.Equivalence F_l (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} A_l))
            (pl : F_l ⟶ X'.toSchPseudofunctor)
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
      ∀ {a b c d : (X'.toSchPseudofunctor.obj T)}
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


end HodgeAtoms.Stack
