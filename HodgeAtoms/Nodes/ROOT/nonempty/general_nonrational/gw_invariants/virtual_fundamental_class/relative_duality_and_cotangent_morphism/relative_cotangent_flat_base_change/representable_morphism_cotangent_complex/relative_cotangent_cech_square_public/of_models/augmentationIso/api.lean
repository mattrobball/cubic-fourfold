module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.augmentationIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.augmentationIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.sourceAugmentation

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w uI vI

attribute [local instance] CategoryTheory.uliftCategory

variable {X S X' S' : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (comm : h' ≫ f ≅ f' ≫ h)
    (a : SmoothAtlas S.toSchPseudofunctor)

local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
set_option hygiene false in
set_option quotPrecheck false in
local notation "DM" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t') Am eAm
set_option hygiene false in
set_option quotPrecheck false in
local notation "DA" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)

set_option backward.isDefEq.respectTransparency false in
/-- The component of the arbitrary-model square augmentation comparison at a
model point is the first projection applied to any comparison, in the
unprimed Čech level fibre, from the lift of the image point to the explicit
Čech square point built from the lift of the point. -/
theorem relativeCechSquareAugmentationIso_ofModels_app
    {U' : SchPseudofunctor.{u}} (t' : U' ⟶ S'.toSchPseudofunctor)
    (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
      Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' t').obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj (Am n))))
    (b : U' ⟶ (schemeStack a.U).toSchPseudofunctor)
    (e : b ≫ a.map ≅ t' ≫ h)
    {π : DM ⟶ DA}
    (v : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
      relativeCechSquareSourceHasPointsAt
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2) eAm π
        (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
          comm e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
    (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ) (y : (Am n).obj.obj W)
    (κ : (((relativeCechAlgebraicSpaceModels hS f hf a n).1.2.inv.app
          ⟨W⟩).toFunctor.obj ⟨⟨(π.app n).hom.app W y⟩⟩) ≅
      let z := (((eAm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨y⟩⟩)
      let θ (i : Fin (n.unop.len + 1)) :
          (f.app ⟨W⟩).toFunctor.obj ((h'.app ⟨W⟩).toFunctor.obj z.fst) ≅
            (a.map.app ⟨W⟩).toFunctor.obj
              ((b.app ⟨W⟩).toFunctor.obj (z.snd i)) :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨W⟩)).app z.fst ≪≫
          (h.app ⟨W⟩).toFunctor.mapIso
            ⟨z.iso.hom i, z.iso.inv i, congrFun z.iso.hom_inv_id i,
              congrFun z.iso.inv_hom_id i⟩ ≪≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)).app
            (z.snd i)).symm
      ⟨(h'.app ⟨W⟩).toFunctor.obj z.fst,
        fun i => ((b.app ⟨W⟩).toFunctor.obj (z.snd i)),
        ⟨fun i => (θ i).hom, fun i => (θ i).inv,
          funext fun i => (θ i).hom_inv_id, funext fun i => (θ i).inv_hom_id⟩⟩) :
    (((relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v n).hom.as.app
        ⟨W⟩).toNatTrans.app ⟨⟨y⟩⟩) =
      (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
        (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)).app ⟨W⟩).toFunctor.map
        κ.hom) := by
  have hcompapp : ∀ {F G : SchPseudofunctor.{u}} {f g h : F ⟶ G}
      (η : f ⟶ g) (μ : g ⟶ h) (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y₀ : F.obj S₀),
      ((η ≫ μ).as.app S₀).toNatTrans.app y₀ =
        ((η.as.app S₀).toNatTrans.app y₀) ≫
          ((μ.as.app S₀).toNatTrans.app y₀) := by
    intro F G f g h η μ S₀ y₀
    rfl
  have hWRm : ∀ {F G Y : SchPseudofunctor.{u}} {f g : F ⟶ G} (η : f ⟶ g) (φ : G ⟶ Y)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F.obj S₀),
      (((η ▷ φ).as.app S₀).toNatTrans.app y₀) =
        ((φ.app S₀).toFunctor.map ((η.as.app S₀).toNatTrans.app y₀)) := by
    intro F G Y f g η φ S₀ y₀
    rfl
  have hWLm : ∀ {F G Y : SchPseudofunctor.{u}} {f g : G ⟶ Y} (φ : F ⟶ G) (η : f ⟶ g)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F.obj S₀),
      (((φ ◁ η).as.app S₀).toNatTrans.app y₀) =
        ((η.as.app S₀).toNatTrans.app ((φ.app S₀).toFunctor.obj y₀)) := by
    intro F G Y f g φ η S₀ y₀
    rfl
  have hAssocComp : ∀ {F G H I : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ I)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F.obj S₀),
      ((((Bicategory.associator f g h).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F G H I f g h S₀ y₀
    rfl
  have hAssocInvComp : ∀ {F G H I : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ I)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F.obj S₀),
      ((((Bicategory.associator f g h).inv).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F G H I f g h S₀ y₀
    rfl
  have hLeftUnitorComp : ∀ {F G : SchPseudofunctor.{u}} (f : F ⟶ G)
      (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ) (y₀ : F.obj S₀),
      ((((Bicategory.leftUnitor f).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro F G f S₀ y₀
    rfl
  have hMapNatComp : ∀ {A₀ B₀ : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u}
      (φ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} A₀) ⟶
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} B₀))
      (S₀ : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
      (y₀ : ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} A₀).obj S₀)),
      ((((mapNatTransHomOfStrongTransIso φ).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
    intro A₀ B₀ φ S₀ y₀
    rfl
  let A := (relativeCechAlgebraicSpaceModels hS f hf a n).1.2
  let A' := eAm n
  let I := Fin (n.unop.len + 1)
  let l := relativeCechSquareLevelMap comm e I
  let P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (f ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
    (relativeCechPowerHom I a.map)
  let P' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (f' ≫ relativeCechPowerDiagonal I S'.toSchPseudofunctor)
    (relativeCechPowerHom I t')
  let z := (A'.inv.app ⟨W⟩).toFunctor.obj ⟨⟨y⟩⟩
  let yₗ := (l.1.app ⟨W⟩).toFunctor.obj z
  let lₓ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp l.2.1 ⟨W⟩)).app z
  let rₓ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp l.2.2.1 ⟨W⟩)).app z
  have hδcond : ∀ i, (f.app ⟨W⟩).toFunctor.map (lₓ.hom) ≫
        (relativeCechSquarePoint.{u + 1, u, u, u + 1} comm e I ⟨W⟩ z).iso.hom i =
      yₗ.iso.hom i ≫ (a.map.app ⟨W⟩).toFunctor.map (rₓ.hom i) := by
    intro i
    have eq := congrArg (fun μ => (μ.as.app ⟨W⟩).toNatTrans.app z i) l.2.2.2
    change (f.app ⟨W⟩).toFunctor.map ((l.2.1.hom.as.app ⟨W⟩).toNatTrans.app z) ≫
        ((relativeCechSquareCone comm e I).hom.as.app ⟨W⟩).toNatTrans.app z i =
      𝟙 _ ≫ yₗ.iso.hom i ≫ 𝟙 _ ≫
        (a.map.app ⟨W⟩).toFunctor.map ((l.2.2.1.hom.as.app ⟨W⟩).toNatTrans.app z i) at eq
    change (f.app ⟨W⟩).toFunctor.map (lₓ.hom) ≫
        (relativeCechSquarePoint.{u + 1, u, u, u + 1} comm e I ⟨W⟩ z).iso.hom i =
      yₗ.iso.hom i ≫ (a.map.app ⟨W⟩).toFunctor.map (rₓ.hom i)
    rw [← relativeCechSquareCone_hom_app comm e I ⟨W⟩ z i]
    simpa only [lₓ, rₓ, Iso.app_hom, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom, Category.id_comp] using eq
  let δ' : yₗ ≅ relativeCechSquarePoint.{u + 1, u, u, u + 1} comm e I ⟨W⟩ z :=
    CategoricalPullback.mkIso lₓ rₓ (funext fun i => hδcond i)
  have hl21 : ((P.app ⟨W⟩).toFunctor.map δ'.hom) =
      ((l.2.1.hom.as.app ⟨W⟩).toNatTrans.app z) := by
    change δ'.hom.fst = _
    simp only [δ', CategoricalPullback.mkIso_hom_fst, lₓ, Iso.app_hom,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have hpoint := eq_of_isomorphic_model_points A W _ _
      (κ ≪≫ (eqToIso (relativeCechSquarePoint_eq.{u + 1, u, u, u + 1} comm e I ⟨W⟩ z)).symm ≪≫ δ'.symm ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.unit ⟨W⟩)).app yₗ)
  have hp : (π.app n).hom = homOfStrongTrans (A'.inv ≫ l.1 ≫ A.hom) := by
    ext W₀ x₀
    let x' := (A'.inv.app ⟨W₀⟩).toFunctor.obj ⟨⟨x₀⟩⟩
    let y' := (l.1.app ⟨W₀⟩).toFunctor.obj x'
    have δ := (relativeCechSquareLevelMap_point comm e I ⟨W₀⟩ x').some
    let unit := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.unit ⟨W₀⟩)
    exact eq_of_isomorphic_model_points A W₀ _ _ ((v n W₀ x₀).some ≪≫ δ.symm ≪≫ unit.app y')
  have hcell_eq : relativeCechSquareAugmentationIso_ofModels hS f f' hf h h' comm a t' Am eAm b e π v n =
      (Bicategory.whiskerRightIso
        (eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hp) ≪≫
          mapNatTransHomOfStrongTransIso (A'.inv ≫ l.1 ≫ A.hom)) (A.inv ≫ P) ≪≫
        Bicategory.associator A'.inv (l.1 ≫ A.hom) (A.inv ≫ P) ≪≫
        Bicategory.whiskerLeftIso A'.inv
          (Bicategory.associator l.1 A.hom (A.inv ≫ P) ≪≫
            Bicategory.whiskerLeftIso l.1
              ((Bicategory.associator A.hom A.inv P).symm ≪≫
                Bicategory.whiskerRightIso A.unit.symm P ≪≫
                Bicategory.leftUnitor P) ≪≫
            l.2.1) ≪≫
        (Bicategory.associator A'.inv P' h').symm) := rfl
  have hEqToHomMap : ∀ {F G : SchPseudofunctor.{u}} (φ : F ⟶ G)
      {y₁ y₂ : F.obj ⟨W⟩} (h : y₁ = y₂),
      ((φ.app ⟨W⟩).toFunctor.map (eqToHom h)) =
        eqToHom (congrArg ((φ.app ⟨W⟩).toFunctor.obj) h) := by
    intro F G φ y₁ y₂ h
    subst h
    simp [eqToHom_refl]
  have heqcomp : (((eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hp)).hom.as.app
        ⟨W⟩).toNatTrans.app ⟨⟨y⟩⟩) =
      eqToHom (congrArg
        (fun m => ((HodgeAtoms.Stack.ofPresheafHom m).app ⟨W⟩).toFunctor.obj ⟨⟨y⟩⟩) hp) := by
    rw [show (eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hp)).hom =
        eqToHom (congrArg HodgeAtoms.Stack.ofPresheafHom hp) from rfl,
      Pseudofunctor.StrongTrans.eqToHom_as_app, CategoryTheory.Cat.eqToHom_app]
  have heqCast : (((Bicategory.whiskerRightIso
        (eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hp) ≪≫
          mapNatTransHomOfStrongTransIso (A'.inv ≫ l.1 ≫ A.hom)) (A.inv ≫ P)).hom.as.app
        ⟨W⟩).toNatTrans.app ⟨⟨y⟩⟩) =
      ((P.app ⟨W⟩).toFunctor.map
        (eqToHom (congrArg (fun t => ((A.inv.app ⟨W⟩).toFunctor.obj ⟨⟨t⟩⟩)) hpoint))) := by
    simp only [Bicategory.whiskerRightIso_hom, hWRm, Iso.trans_hom, hcompapp, hMapNatComp,
      Category.comp_id, heqcomp, hEqToHomMap]
  rw [hcell_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, hcompapp, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, hWRm, hWLm, hAssocComp, hAssocInvComp, hLeftUnitorComp,
    hMapNatComp, CategoryTheory.Functor.map_id, Category.comp_id, heqcomp,
    hEqToHomMap]
  have heqCast2 : eqToHom (congrArg ((A.inv ≫ P).app ⟨W⟩).toFunctor.obj
        (congrArg (fun m => ((HodgeAtoms.Stack.ofPresheafHom m).app ⟨W⟩).toFunctor.obj
          ⟨⟨y⟩⟩) hp)) =
      ((P.app ⟨W⟩).toFunctor.map
        (eqToHom (congrArg (fun t => ((A.inv.app ⟨W⟩).toFunctor.obj ⟨⟨t⟩⟩)) hpoint))) :=
    (hEqToHomMap (A.inv ≫ P)
      (congrArg (fun m => ((HodgeAtoms.Stack.ofPresheafHom m).app ⟨W⟩).toFunctor.obj
        ⟨⟨y⟩⟩) hp)).symm.trans
      (congrArg ((P.app ⟨W⟩).toFunctor.map) (hEqToHomMap A.inv
        (congrArg (fun m => ((HodgeAtoms.Stack.ofPresheafHom m).app ⟨W⟩).toFunctor.obj
          ⟨⟨y⟩⟩) hp)))
  rw [heqCast2, ← hl21]
  haveI : Quiver.IsThin
      (((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map).obj
        ⟨n⟩).obj ⟨W⟩) := by
    intro x₀ y₀
    constructor
    intro k₁ l₁
    let forward := (A.hom.app ⟨W⟩).toFunctor
    let inverse := (A.inv.app ⟨W⟩).toFunctor
    have eq : forward.map k₁ = forward.map l₁ := by
      let x' : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj
            ((relativeCechAlgebraicSpaceModels hS f hf a n).1.1))).obj
          (.mk (op W.unop)) := forward.obj x₀
      let y' : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj
            ((relativeCechAlgebraicSpaceModels hS f hf a n).1.1))).obj
          (.mk (op W.unop)) := forward.obj y₀
      let : Subsingleton (forward.obj x₀ ⟶ forward.obj y₀) :=
        inferInstanceAs (Subsingleton (x' ⟶ y'))
      exact Subsingleton.elim _ _
    let unit := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp A.unit ⟨W⟩)
    have hk := unit.hom.naturality k₁
    have hl := unit.hom.naturality l₁
    change k₁ ≫ (unit.app y₀).hom = (unit.app x₀).hom ≫ inverse.map (forward.map k₁) at hk
    change l₁ ≫ (unit.app y₀).hom = (unit.app x₀).hom ≫ inverse.map (forward.map l₁) at hl
    rw [← cancel_mono (unit.app y₀).hom, hk, hl, eq]
  try erw [Category.comp_id]
  try erw [Category.id_comp]
  try erw [Category.comp_id]
  try erw [Category.id_comp]
  try erw [Category.comp_id]
  try erw [Category.id_comp]
  try erw [Category.comp_id]
  try erw [Category.id_comp]
  try erw [Category.comp_id]
  try erw [Category.id_comp]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact congrArg _ (Subsingleton.elim _ _)

end HodgeAtoms.Stack
