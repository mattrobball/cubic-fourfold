module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_homotopy_diagram_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareSourceAugmentationCell.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.restrictedCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relative_cech_atlas_point_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_double_cover_augmentation

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.pointFst

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open CategoryTheory.Limits Opposite SimplicialSpaceEtaleSite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v

attribute [local instance] CategoryTheory.uliftCategory

namespace RelativeDmCotangentPresentationMap

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

set_option hygiene false in
set_option quotPrecheck false in
local notation "SelfCech" t:max =>
  relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 _) t

set_option hygiene false in
set_option quotPrecheck false in
local notation "DoubleCover" a:max =>
  (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a a ≫ a)

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModelsFor" t:max M:max =>
  (∀ n : SemiSimplexCategoryᵒᵖ, Bicategory.Equivalence
    ((SelfCech t).obj ⟨n⟩)
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (Spaces.AlgSpace.toPresheaf.obj (M n))))

set_option hygiene false in
set_option quotPrecheck false in
local notation "IdSquare" k:max =>
  ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) k).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) k).symm)

local notation "ChosenModels" hZ:max Z:max a:max n:max =>
  (relativeCechAlgebraicSpaceModels hZ (𝟙 (StackInGroupoids.toSchPseudofunctor Z))
    (stackIdentity_isRepresentable Z) a n)

set_option quotPrecheck false in
local notation "ChosenDiagram" hZ:max Z:max a:max =>
  strictifyRepresentedDiagram (SelfCech (a).map)
    (fun n => (ChosenModels hZ Z a n).1.1)
    (fun n => (ChosenModels hZ Z a n).1.2)

set_option hygiene false in
set_option quotPrecheck false in
local notation "SquarePoints" k:max c:max E:max E':max p:max =>
  (∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
    relativeCechSquareSourceHasPointsAt E E' p
      (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (IdSquare k) c (Fin (j.unop.len + 1)) ⟨V⟩ x)
      n W)

set_option hygiene false in
set_option quotPrecheck false in
local notation "FirstOver" a:max =>
  (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (DoubleCover a)).symm

set_option hygiene false in
set_option quotPrecheck false in
local notation "SecondOver" a:max =>
  ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} a a).symm.trans (FirstOver a))

set_option hygiene false in
set_option quotPrecheck false in
local notation "LiftOver" l:max a:max hb:max cb:max =>
  ((Bicategory.associator l (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a a) a).symm.trans
    ((eqToIso (congrArg (· ≫ a) hb)).trans cb))

set_option quotPrecheck false in
local notation "Proj(" p ", " U ")" =>
  (show (pullbackObj p U).obj.left ⟶ (U).obj.left from
    ObjectProperty.homMk (pullback.snd ((p).app (U).obj.right).hom (U).obj.hom.hom))

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of atlas points over the identity, ending at the point of the
composite chart, with the same first component as the given comparison. -/
private theorem liftPasteFst.{u₁, v₁, w₁, z₁}
    {C : Type u₁} [Category.{v₁} C]
    {X Z A B D : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₁, max w₁ z₁}}
    {a : A ⟶ X} {b : B ⟶ X} {d : D ⟶ Z}
    {h : Z ⟶ X} {k : B ⟶ A} {l : D ⟶ B} {m : D ⟶ A}
    (e : k ≫ a ≅ b ≫ 𝟙 X) (f : l ≫ b ≅ d ≫ h)
    (cb : m ≫ a ≅ d ≫ h) (s : m ≅ l ≫ k)
    (hr : cb ≪≫ whiskerLeftIso d (Bicategory.rightUnitor h).symm =
      ((((whiskerRightIso s a ≪≫ (α_ l k a)) ≪≫
        whiskerLeftIso l e) ≪≫ (α_ l b (𝟙 X)).symm) ≪≫ whiskerRightIso f (𝟙 X)) ≪≫
        (α_ d h (𝟙 X)))
    (I : Type) (W : LocallyDiscrete Cᵒᵖ)
    (x : (relativeCechLevel.{u₁,v₁,w₁,z₁} I (𝟙 Z) d).obj W)
    (y : (relativeCechLevel.{u₁,v₁,w₁,z₁} I (𝟙 X) b).obj W)
    (δ : y ≅ relativeCechSquarePoint.{u₁,v₁,w₁,z₁}
      (Bicategory.rightUnitor h ≪≫ (Bicategory.leftUnitor h).symm) f I W x) :
    ∃ ε : relativeCechSquarePoint.{u₁,v₁,w₁,z₁}
          (Bicategory.rightUnitor (𝟙 X) ≪≫ (Bicategory.leftUnitor (𝟙 X)).symm) e I W y ≅
        relativeCechSquarePoint.{u₁,v₁,w₁,z₁}
          (Bicategory.rightUnitor h ≪≫ (Bicategory.leftUnitor h).symm) cb I W x,
      HEq ε.inv.fst δ.inv.fst := by
  obtain ⟨ε, hε⟩ := relativeCechAtlasPoint_paste_fst e f _ s hr I W x y δ
  have hSq : relativeCechSquarePoint.{u₁,v₁,w₁,z₁}
        (Bicategory.rightUnitor (h ≫ 𝟙 X) ≪≫ (Bicategory.leftUnitor (h ≫ 𝟙 X)).symm)
        (cb ≪≫ whiskerLeftIso d (Bicategory.rightUnitor h).symm) I W x =
      relativeCechSquarePoint.{u₁,v₁,w₁,z₁}
        (Bicategory.rightUnitor h ≪≫ (Bicategory.leftUnitor h).symm) cb I W x := by
    have hcompapp : ∀ {F₀ G₀ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₁, max w₁ z₁}} {f₀ g₀ h₀ : F₀ ⟶ G₀}
        (η : f₀ ⟶ g₀) (μ : g₀ ⟶ h₀) (S₀ : LocallyDiscrete Cᵒᵖ) (y₀ : F₀.obj S₀),
        ((η ≫ μ).as.app S₀).toNatTrans.app y₀ =
          ((η.as.app S₀).toNatTrans.app y₀) ≫ ((μ.as.app S₀).toNatTrans.app y₀) := by
      intro F₀ G₀ f₀ g₀ h₀ η μ S₀ y₀
      rfl
    have hWRm : ∀ {F₀ G₀ Y₀ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₁, max w₁ z₁}} {f₀ g₀ : F₀ ⟶ G₀}
        (η : f₀ ⟶ g₀) (φ : G₀ ⟶ Y₀) (S₀ : LocallyDiscrete Cᵒᵖ) (y₀ : F₀.obj S₀),
        (((η ▷ φ).as.app S₀).toNatTrans.app y₀) =
          ((φ.app S₀).toFunctor.map ((η.as.app S₀).toNatTrans.app y₀)) := by
      intro F₀ G₀ Y₀ f₀ g₀ η φ S₀ y₀
      rfl
    have hWLm : ∀ {F₀ G₀ Y₀ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₁, max w₁ z₁}} {f₀ g₀ : G₀ ⟶ Y₀}
        (φ : F₀ ⟶ G₀) (η : f₀ ⟶ g₀) (S₀ : LocallyDiscrete Cᵒᵖ) (y₀ : F₀.obj S₀),
        (((φ ◁ η).as.app S₀).toNatTrans.app y₀) =
          ((η.as.app S₀).toNatTrans.app ((φ.app S₀).toFunctor.obj y₀)) := by
      intro F₀ G₀ Y₀ f₀ g₀ φ η S₀ y₀
      rfl
    have hRUnInv : ∀ {F₀ G₀ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₁, max w₁ z₁}} (η : F₀ ⟶ G₀)
        (S₀ : LocallyDiscrete Cᵒᵖ) (y₀ : F₀.obj S₀),
        ((((Bicategory.rightUnitor η).inv).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
      intro F₀ G₀ η S₀ y₀
      rfl
    have hRUn : ∀ {F₀ G₀ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₁, max w₁ z₁}} (η : F₀ ⟶ G₀)
        (S₀ : LocallyDiscrete Cᵒᵖ) (y₀ : F₀.obj S₀),
        ((((Bicategory.rightUnitor η).hom).as.app S₀).toNatTrans.app y₀) = 𝟙 _ := by
      intro F₀ G₀ η S₀ y₀
      rfl
    simp only [relativeCechSquarePoint_eq]
    congr 1
    apply Iso.ext
    funext i
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Cat.Hom.toNatIso_hom,
      Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.isoApp_inv, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
      Functor.mapIso_hom, hcompapp, hWLm, hRUn, Category.id_comp]
    exact congrArg _ (congrArg _ (Category.id_comp _))
  revert ε
  rw [hSq]
  intro ε hε
  exact ⟨ε, hε⟩

set_option backward.isDefEq.respectTransparency false in
/-- The value of the pullback lift along one source map at a point of a chart of
the lift is the model lift at its image, transported by the point comparison. -/
private theorem liftAgreeSide
    {X X' : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (a : SmoothAtlas X.toSchPseudofunctor) (a' : SmoothAtlas X'.toSchPseudofunctor)
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ℓ : (schemeStack a'.U).toSchPseudofunctor ⟶
      (twoFibreProductStack a.map a.map).toSchPseudofunctor)
    (k₁ k₀ : a'.U ⟶ a.U)
    (hb₁ : ℓ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map = SchemeMap k₁)
    (cb₁ : SchemeMap k₁ ≫ a.map ≅ a'.map ≫ g)
    (cb : SchemeMap k₀ ≫ a.map ≅ a'.map ≫ g)
    (kk : (twoFibreProductStack a.map a.map).toSchPseudofunctor ⟶
      (schemeStack a.U).toSchPseudofunctor)
    (ov : kk ≫ a.map ≅ DoubleCover a.map ≫ 𝟙 X.toSchPseudofunctor)
    (s : SchemeMap k₀ ≅ ℓ ≫ kk)
    (hra : cb ≪≫ Bicategory.whiskerLeftIso a'.map (Bicategory.rightUnitor g).symm =
      ((((Bicategory.whiskerRightIso s a.map ≪≫ Bicategory.associator ℓ kk a.map) ≪≫
        Bicategory.whiskerLeftIso ℓ ov) ≪≫
        (Bicategory.associator ℓ (DoubleCover a.map) (𝟙 X.toSchPseudofunctor)).symm) ≪≫
        Bicategory.whiskerRightIso (LiftOver ℓ a.map hb₁ cb₁)
          (𝟙 X.toSchPseudofunctor)) ≪≫
        Bicategory.associator a'.map g (𝟙 X.toSchPseudofunctor))
    {Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u}}
    {eAm : ModelsFor (DoubleCover a.map) Am}
    {π : (strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm) ⟶
      ChosenDiagram hX.isAlgebraicStack X a}
    {p : ChosenDiagram hX'.isAlgebraicStack X' a' ⟶
      (strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm)}
    (hπ : SquarePoints (𝟙 X.toSchPseudofunctor) ov
      (fun n => (ChosenModels hX.isAlgebraicStack X a n).1.2) eAm π)
    {q : _} (v : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g (IdSquare g)
      a a' k₀ cb
      (relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g (IdSquare g)
        a a' k₀ cb) q)
    (n : SemiSimplexCategoryᵒᵖ)
    (Ul : Spaces.AlgSpace.{u}) (Uh : Ul ⟶ (ChosenDiagram hX.isAlgebraicStack X a).obj n)
    (hUh : IsEtaleSpaceHom Uh)
    (Bl : Spaces.AlgSpace.{u})
    (Bh : Bl ⟶ (strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm).obj n)
    (hBh : IsEtaleSpaceHom Bh)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (K : relativeCechEtaleLift hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) a ⟨⟨Ul, n, Uh⟩, hUh⟩ V)
    (γ : (⟨⟨Bl, n, Bh⟩, hBh⟩ : SimplicialSpaceEtaleSite
      (strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm)) ⟶
      pullbackObj π ⟨⟨Ul, n, Uh⟩, hUh⟩)
    (W₁ : AlgebraicSpaceEtaleObject
      (ofAlgSpace ((ChosenDiagram hX'.isAlgebraicStack X' a').obj n)).toSchPseudofunctor)
    (r₃ : (degreeInclusion (ChosenDiagram hX'.isAlgebraicStack X' a') n).obj W₁ ⟶
      pullbackObj p (⟨⟨Bl, n, Bh⟩, hBh⟩ : SimplicialSpaceEtaleSite
      (strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm)))
    (j : (degreeInclusion (ChosenDiagram hX'.isAlgebraicStack X' a') n).obj W₁ ⟶
      pullbackObj (relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g (IdSquare g)
        a a' k₀ cb) (⟨⟨Ul, n, Uh⟩, hUh⟩ : SimplicialSpaceEtaleSite
      (ChosenDiagram hX.isAlgebraicStack X a)))
    (hj : j.hom.left ≫ Proj(relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g (IdSquare g)
        a a' k₀ cb, (⟨⟨Ul, n, Uh⟩, hUh⟩ : SimplicialSpaceEtaleSite
      (ChosenDiagram hX.isAlgebraicStack X a))) =
      (r₃.hom.left ≫ Proj(p, (⟨⟨Bl, n, Bh⟩, hBh⟩ : SimplicialSpaceEtaleSite
      (strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm)))) ≫ γ.hom.left ≫ Proj(π, (⟨⟨Ul, n, Uh⟩, hUh⟩ : SimplicialSpaceEtaleSite
      (ChosenDiagram hX.isAlgebraicStack X a))))
    (T : Scheme.{u}ᵒᵖ)
    (x : ((degreeInclusion (ChosenDiagram hX'.isAlgebraicStack X' a') n).obj W₁).obj.left.obj.obj T)
    (δp : (((eAm n).inv.app ⟨T⟩).toFunctor.obj ⟨⟨Bh.hom.app T ((Proj(p, (⟨⟨Bl, n, Bh⟩, hBh⟩ : SimplicialSpaceEtaleSite
      (strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm)))).hom.app T
      (r₃.hom.left.hom.app T x))⟩⟩) ≅
      relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare g) (LiftOver ℓ a.map hb₁ cb₁)
        (Fin (n.unop.len + 1)) ⟨T⟩
        (((ChosenModels hX'.isAlgebraicStack X' a' n).1.2.inv.app ⟨T⟩).toFunctor.obj
      ⟨⟨((degreeInclusion (ChosenDiagram hX'.isAlgebraicStack X' a') n).obj W₁).obj.hom.hom.app T x⟩⟩)) :
    let w := ((Proj(p, (⟨⟨Bl, n, Bh⟩, hBh⟩ : SimplicialSpaceEtaleSite
      (strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm)))).hom.app T
      (r₃.hom.left.hom.app T x))
    let M := (restrictTwistedAm (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
        (DoubleCover a.map) Am eAm γ
        (relativeCechSquarePullbackLift_ofModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) (𝟙 X.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (IdSquare (𝟙 X.toSchPseudofunctor)) a
          (DoubleCover a.map) Am eAm kk ov π hπ
          (⟨⟨Ul, n, Uh⟩, hUh⟩ : SimplicialSpaceEtaleSite
      (ChosenDiagram hX.isAlgebraicStack X a)) V K))
    let R := (relativeCechEtaleLiftRestrict hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X') a' j
        (whiskerRightIso (relativeCechEtaleAugmentationNaturality hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') a' j) g ≪≫
          associator (HodgeAtoms.Stack.ofPresheafHom j.hom.left.hom)
            (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack
              (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') a'
              (pullbackObj (relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g (IdSquare g)
        a a' k₀ cb) (⟨⟨Ul, n, Uh⟩, hUh⟩ : SimplicialSpaceEtaleSite
      (ChosenDiagram hX.isAlgebraicStack X a)))) g)
        (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g (IdSquare g)
          a a' k₀ cb v
          (⟨⟨Ul, n, Uh⟩, hUh⟩ : SimplicialSpaceEtaleSite
      (ChosenDiagram hX.isAlgebraicStack X a)) V K))
    R.1.hom.app T x = M.1.hom.app T w ∧
      HEq ((R.2.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)
        (δp.inv.fst ≫ (M.2.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨w⟩⟩) := by
  intro w M R
  obtain ⟨ε, hε⟩ := liftPasteFst.{u + 1, u, u, u + 1}
    (C := Scheme.{u}) (X := X.toSchPseudofunctor) (Z := X'.toSchPseudofunctor)
    (A := (schemeStack a.U).toSchPseudofunctor)
    (B := (twoFibreProductStack a.map a.map).toSchPseudofunctor)
    (D := (schemeStack a'.U).toSchPseudofunctor)
    (a := a.map) (b := DoubleCover a.map) (d := a'.map) (h := g)
    (k := kk) (l := ℓ) (m := SchemeMap k₀)
    _ _ _ _ hra (Fin (n.unop.len + 1)) ⟨T⟩ _ _ δp
  have m₁ := restrictedCell_ofModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) a (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
    (𝟙 X.toSchPseudofunctor) (IdSquare (𝟙 X.toSchPseudofunctor)) (DoubleCover a.map) Am eAm
    kk ov π hπ ⟨⟨Ul, n, Uh⟩, hUh⟩ Bl Bh hBh γ V K T w
  have c₁ := restrictedCell_point hX hX' a a' g cb v ⟨⟨Ul, n, Uh⟩, hUh⟩ W₁ j V K T x
  have hy : (Proj(relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g (IdSquare g)
        a a' k₀ cb, (⟨⟨Ul, n, Uh⟩, hUh⟩ : SimplicialSpaceEtaleSite
      (ChosenDiagram hX.isAlgebraicStack X a)))).hom.app T (j.hom.left.hom.app T x) =
      (Proj(π, (⟨⟨Ul, n, Uh⟩, hUh⟩ : SimplicialSpaceEtaleSite
      (ChosenDiagram hX.isAlgebraicStack X a)))).hom.app T (γ.hom.left.hom.app T w) :=
    congrArg (fun φ => φ.hom.app T x) hj
  dsimp only at m₁ c₁
  rw [hy] at c₁
  obtain ⟨⟨δ'⟩, m₁'⟩ := m₁
  have s₁ := c₁.2 (δ' ≪≫ ε)
  have t₁ := m₁' δ'
  refine ⟨s₁.1.trans t₁.1.symm, s₁.2.trans ?_⟩
  change HEq ((ε.inv.fst ≫ δ'.inv.fst) ≫ _) _
  simp only [Category.assoc]
  refine heq_comp ?_ ?_ ?_ hε t₁.2.symm
  · rw [relativeCechSquarePoint_fst, relativeCechSquarePoint_fst]
  · exact relativeCechSquarePoint_fst _ _ _ _ _
  · exact congrArg (fun z => (V.v.app ⟨T⟩).toFunctor.obj ⟨⟨z⟩⟩) t₁.1.symm

set_option backward.isDefEq.respectTransparency false in
/-- If the pullback lifts along the two double-cover projections, restricted to a
common model chart, agree, then the pullback lifts along the two source maps,
restricted to a common chart of the lift, agree. -/
public theorem homotopyPasteHen2LiftAgree
    {X X' : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (a : SmoothAtlas X.toSchPseudofunctor) (a' : SmoothAtlas X'.toSchPseudofunctor)
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ℓ : (schemeStack a'.U).toSchPseudofunctor ⟶
      (twoFibreProductStack a.map a.map).toSchPseudofunctor)
    (k₁ k₂ : a'.U ⟶ a.U)
    (hb₁ : ℓ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map = SchemeMap k₁)
    (hb₂ : ℓ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map a.map = SchemeMap k₂)
    (cb₁ : SchemeMap k₁ ≫ a.map ≅ a'.map ≫ g)
    (cb₂ : SchemeMap k₂ ≫ a.map ≅ a'.map ≫ g)
    (hAug :
      (Bicategory.associator ℓ
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map) a.map).hom ≫
        (Bicategory.whiskerLeftIso ℓ
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} a.map a.map)).hom ≫
          (Bicategory.associator ℓ
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map a.map) a.map).inv =
        (eqToIso (congrArg (· ≫ a.map) hb₁)).hom ≫ cb₁.hom ≫
          cb₂.inv ≫ (eqToIso (congrArg (· ≫ a.map) hb₂)).inv)
    {Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u}}
    {eAm : ModelsFor (DoubleCover a.map) Am}
    {π₁ π₂ : strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm ⟶
      ChosenDiagram hX.isAlgebraicStack X a}
    {p : ChosenDiagram hX'.isAlgebraicStack X' a' ⟶
      strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm}
    (hπ₁ : SquarePoints (𝟙 X.toSchPseudofunctor) (FirstOver a.map)
      (fun n => (ChosenModels hX.isAlgebraicStack X a n).1.2) eAm π₁)
    (hπ₂ : SquarePoints (𝟙 X.toSchPseudofunctor) (SecondOver a.map)
      (fun n => (ChosenModels hX.isAlgebraicStack X a n).1.2) eAm π₂)
    (hp : SquarePoints g (LiftOver ℓ a.map hb₁ cb₁) eAm
      (fun n => (ChosenModels hX'.isAlgebraicStack X' a' n).1.2) p)
    {ρ₁ ρ₂ : ChosenDiagram hX'.isAlgebraicStack X' a' ⟶ ChosenDiagram hX.isAlgebraicStack X a}
    (hρ₁ : ρ₁ = relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g (IdSquare g)
        a a' k₁ cb₁)
    (hρ₂ : ρ₂ = relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g (IdSquare g)
        a a' k₂ cb₂)
    {q₁ : _} (v₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g (IdSquare g)
      a a' k₁ cb₁
      ρ₁ q₁)
    {q₂ : _} (v₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g (IdSquare g)
      a a' k₂ cb₂
      ρ₂ q₂)
    (n : SemiSimplexCategoryᵒᵖ)
    (Ul : Spaces.AlgSpace.{u}) (Uh : Ul ⟶ (ChosenDiagram hX.isAlgebraicStack X a).obj n)
    (hUh : IsEtaleSpaceHom Uh)
    (U₁l : Spaces.AlgSpace.{u}) (U₁h : U₁l ⟶ (ChosenDiagram hX.isAlgebraicStack X a).obj n)
    (hU₁h : IsEtaleSpaceHom U₁h)
    (Bl : Spaces.AlgSpace.{u})
    (Bh : Bl ⟶ (strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm).obj n)
    (hBh : IsEtaleSpaceHom Bh)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (K : relativeCechEtaleLift hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) a ⟨⟨Ul, n, Uh⟩, hUh⟩ V)
    (K₁ : relativeCechEtaleLift hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) a ⟨⟨U₁l, n, U₁h⟩, hU₁h⟩ V)
    (γ : (⟨⟨Bl, n, Bh⟩, hBh⟩ : SimplicialSpaceEtaleSite
        (strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm)) ⟶
      pullbackObj π₂ ⟨⟨Ul, n, Uh⟩, hUh⟩)
    (r₁ : (⟨⟨Bl, n, Bh⟩, hBh⟩ : SimplicialSpaceEtaleSite
        (strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm)) ⟶
      pullbackObj π₁ ⟨⟨U₁l, n, U₁h⟩, hU₁h⟩)
    (htwi : restrictTwistedAm (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
        (DoubleCover a.map) Am eAm r₁
        (relativeCechSquarePullbackLift_ofModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) (𝟙 X.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (IdSquare (𝟙 X.toSchPseudofunctor)) a
          (DoubleCover a.map) Am eAm
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map)
          (FirstOver a.map) π₁ hπ₁ _ V K₁) =
      restrictTwistedAm (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
        (DoubleCover a.map) Am eAm γ
        (relativeCechSquarePullbackLift_ofModels hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) (𝟙 X.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (IdSquare (𝟙 X.toSchPseudofunctor)) a
          (DoubleCover a.map) Am eAm
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map a.map)
          (SecondOver a.map) π₂ hπ₂ _ V K))
    (W₁ : AlgebraicSpaceEtaleObject
      (ofAlgSpace ((ChosenDiagram hX'.isAlgebraicStack X' a').obj n)).toSchPseudofunctor)
    (r₃ : (degreeInclusion (ChosenDiagram hX'.isAlgebraicStack X' a') n).obj W₁ ⟶
      pullbackObj p ⟨⟨Bl, n, Bh⟩, hBh⟩)
    (j₁ : (degreeInclusion (ChosenDiagram hX'.isAlgebraicStack X' a') n).obj W₁ ⟶
      pullbackObj ρ₁ ⟨⟨U₁l, n, U₁h⟩, hU₁h⟩)
    (j₂ : (degreeInclusion (ChosenDiagram hX'.isAlgebraicStack X' a') n).obj W₁ ⟶
      pullbackObj ρ₂ ⟨⟨Ul, n, Uh⟩, hUh⟩)
    (hρp₁ : ρ₁ = p ≫ π₁) (hρp₂ : ρ₂ = p ≫ π₂)
    (hj₁ : j₁ = r₃ ≫ (pullbackFunctor p).map r₁ ≫
      (pullbackFunctorCompIso π₁ p ≪≫
        eqToIso (congrArg pullbackFunctor hρp₁.symm)).hom.app ⟨⟨U₁l, n, U₁h⟩, hU₁h⟩)
    (hj₂ : j₂ = r₃ ≫ (pullbackFunctor p).map γ ≫
      (pullbackFunctorCompIso π₂ p ≪≫
        eqToIso (congrArg pullbackFunctor hρp₂.symm)).hom.app ⟨⟨Ul, n, Uh⟩, hUh⟩) :
    relativeCechEtaleLiftRestrict hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X') a' j₁
        (whiskerRightIso (relativeCechEtaleAugmentationNaturality hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') a' j₁) g ≪≫
          associator (HodgeAtoms.Stack.ofPresheafHom j₁.hom.left.hom)
            (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack
              (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') a'
              (pullbackObj ρ₁ ⟨⟨U₁l, n, U₁h⟩, hU₁h⟩)) g)
        (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g (IdSquare g)
          a a' k₁ cb₁ v₁
          ⟨⟨U₁l, n, U₁h⟩, hU₁h⟩ V K₁) =
      relativeCechEtaleLiftRestrict hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X') a' j₂
        (whiskerRightIso (relativeCechEtaleAugmentationNaturality hX'.isAlgebraicStack
          (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') a' j₂) g ≪≫
          associator (HodgeAtoms.Stack.ofPresheafHom j₂.hom.left.hom)
            (relativeCechEtaleObjectAugmentation hX'.isAlgebraicStack
              (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X') a'
              (pullbackObj ρ₂ ⟨⟨Ul, n, Uh⟩, hUh⟩)) g)
        (relativeCechSquarePullbackLift hX.isAlgebraicStack hX'.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g (IdSquare g)
          a a' k₂ cb₂ v₂
          ⟨⟨Ul, n, Uh⟩, hUh⟩ V K) := by
  subst hρ₁ hρ₂
  have hj₁' := relativeCechPasteProjection π₁ p _ hρp₁ r₁ r₃
  have hj₂' := relativeCechPasteProjection π₂ p _ hρp₂ γ r₃
  dsimp only at hj₁' hj₂'
  rw [← hj₁] at hj₁'
  rw [← hj₂] at hj₂'
  apply (lift_eq_iff_points _ _ V _ _).mpr
  intro T x
  let xb := ((degreeInclusion (ChosenDiagram hX'.isAlgebraicStack X' a') n).obj W₁).obj.hom.hom.app T x
  let w := (Proj(p, (⟨⟨Bl, n, Bh⟩, hBh⟩ : SimplicialSpaceEtaleSite
      (strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm)))).hom.app T
    (r₃.hom.left.hom.app T x)
  have hpb : (p.app n).hom.app T xb = Bh.hom.app T w := by
    have unique (n : SemiSimplexCategoryᵒᵖ) (s t : n ⟶ n) : s = t := by
      apply Quiver.Hom.unop_inj
      apply SemiSimplexCategory.homEquiv.injective
      let i := SemiSimplexCategory.homEquiv s.unop
      let j := SemiSimplexCategory.homEquiv t.unop
      let ei : Fin (n.unop.len + 1) ≃o Fin (n.unop.len + 1) :=
        OrderIso.ofSurjective i (Finite.surjective_of_injective i.injective)
      let ej : Fin (n.unop.len + 1) ≃o Fin (n.unop.len + 1) :=
        OrderIso.ofSurjective j (Finite.surjective_of_injective j.injective)
      apply RelEmbedding.ext
      intro x
      exact (OrderIso.ofSurjective_apply i _ x).symm.trans
        ((congrArg (fun f : Fin (n.unop.len + 1) ≃o Fin (n.unop.len + 1) => f x)
          (Subsingleton.elim ei ej)).trans (OrderIso.ofSurjective_apply j _ x))
    have hr : r₃.hom.right = 𝟙 n := unique n _ _
    have h1 := r₃.hom.w
    erw [hr, CategoryTheory.Functor.map_id, Category.comp_id] at h1
    have h2 : pullback.fst (p.app n).hom Bh.hom ≫ (p.app n).hom =
        pullback.snd (p.app n).hom Bh.hom ≫ Bh.hom := pullback.condition
    have h3 := congrArg (fun φ => φ.hom.app T x) h1
    have h4 := congrArg (fun φ => φ.app T (r₃.hom.left.hom.app T x)) h2
    exact (congrArg ((p.app n).hom.app T) h3).symm.trans h4
  obtain ⟨δp⟩ := hp n T xb
  rw [hpb] at δp
  obtain ⟨hra₁, _, _⟩ := HodgeAtoms.Stack.pasting_aux_first a a' g ℓ (SchemeMap k₁) hb₁ cb₁
  have hra₂ := pasting_aux_second a a' g ℓ (SchemeMap k₁) (SchemeMap k₂) hb₁ hb₂ cb₁ cb₂ hAug
  have s₁ := liftAgreeSide hX hX' a a' g ℓ k₁ k₁ hb₁ cb₁ cb₁
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map a.map) (FirstOver a.map)
    (eqToIso hb₁.symm) hra₁ hπ₁ v₁ n U₁l U₁h hU₁h Bl Bh hBh V K₁ r₁ W₁ r₃ j₁ hj₁' T x δp
  have s₂ := liftAgreeSide hX hX' a a' g ℓ k₁ k₂ hb₁ cb₁ cb₂
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map a.map) (SecondOver a.map)
    (eqToIso hb₂.symm) hra₂ hπ₂ v₂ n Ul Uh hUh Bl Bh hBh V K γ W₁ r₃ j₂ hj₂' T x δp
  dsimp only at s₁ s₂
  have both : ∀ (A B : TwistedLiftAm (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
        (DoubleCover a.map) Am eAm (⟨⟨Bl, n, Bh⟩, hBh⟩ : SimplicialSpaceEtaleSite
          (strictifyRepresentedDiagram (SelfCech (DoubleCover a.map)) Am eAm)) V), A = B →
      A.1.hom.app T w = B.1.hom.app T w ∧
        HEq ((A.2.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨w⟩⟩)
          ((B.2.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨w⟩⟩) := by
    rintro A _ rfl
    exact ⟨rfl, HEq.rfl⟩
  have tw := both _ _ htwi
  refine Sigma.ext (s₁.1.trans (tw.1.trans s₂.1.symm)) ?_
  refine s₁.2.trans (HEq.trans ?_ s₂.2.symm)
  refine heq_comp rfl rfl ?_ HEq.rfl tw.2
  exact congrArg (fun z => (V.v.app ⟨T⟩).toFunctor.obj ⟨⟨z⟩⟩) tw.1

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
