module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_rotate
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso

public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

set_option backward.isDefEq.respectTransparency false in
/-- A cartesian lift identifying the two base atlases gives a presentation
map to the closed immersion, with the identity on the common source. -/
theorem chartRotate_presentation
    {X X' S : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f) (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (e : g ≫ f ≅ f') (B : RelativeDmCotangentPresentation f')
    (P : RelativeDmCotangentPresentationMap A B g (𝟙 S.toSchPseudofunctor)
      (e ≪≫ (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := S.toSchPseudofunctor) f').symm))
    (hB : B.base = A.base) (hp : P.baseMap = eqToHom (congrArg SmoothAtlas.U hB))
    (cov : ∃ (r : (schemeStack B.source.U).toSchPseudofunctor ⟶
        (twoFibreProductStack g A.source.map).toSchPseudofunctor)
      (ex : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g A.source.map ≅ B.source.map)
      (es : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g A.source.map ≅
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.sourceMap)),
      Bicategory.whiskerRightIso ex g ≪≫ P.sourceComm.symm =
        Bicategory.associator r (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g A.source.map) g ≪≫
          Bicategory.whiskerLeftIso r (twoFibreProductComm.{u, u + 1} g A.source.map) ≪≫
            (Bicategory.associator r (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g A.source.map) A.source.map).symm ≪≫
              Bicategory.whiskerRightIso es A.source.map ∧
      IsRepresentableWith (HoldsViaSome @Etale) r ∧
      IsRepresentableWith (HoldsViaSome @Surjective) r) :
    let u : (SchemeMap (𝟙 A.base.U) :
        (schemeStack A.base.U).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id A.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj A.base.U)
    let ep := Bicategory.whiskerRightIso u A.base.map ≪≫
      (Bicategory.leftUnitor (a := (schemeStack A.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack A.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.base.map).symm
    let J : RelativeDmCotangentPresentation (X := X') (S := X)
        g := ⟨A.source, B.source, P.sourceMap, P.sourceComm, cov⟩
    let v : (SchemeMap (𝟙 B.source.U) :
        (schemeStack B.source.U).toSchPseudofunctor ⟶ (schemeStack B.source.U).toSchPseudofunctor) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id B.source.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj B.source.U)
    let ez := Bicategory.whiskerRightIso v B.source.map ≪≫
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) B.source.map) ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) B.source.map).symm
    HEq P.baseComm ep →
    ∃ R : RelativeDmCotangentPresentationMap B J (𝟙 X'.toSchPseudofunctor) f
        ((Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := S.toSchPseudofunctor) f') ≪≫ e.symm),
      R.sourceMap = 𝟙 B.source.U ∧ HEq R.baseMap A.chartMap ∧
      HEq R.sourceComm ez ∧ HEq R.baseComm A.chartComm := by
  rcases B with ⟨base, src, y, t, cover⟩
  change base = A.base at hB
  subst base
  rcases P with ⟨l, b, a, w, hb, h⟩
  change b = 𝟙 _ at hp
  subst b
  intro u ep J v ez hw
  have hw' : w = ep := eq_of_heq hw
  subst w
  have h' : 𝟙 src.U ≫ y = l ≫ A.chartMap := by
    change l ≫ A.chartMap = y ≫ 𝟙 _ at hb
    rw [hb, Category.id_comp, Category.comp_id]
  refine ⟨⟨𝟙 src.U, A.chartMap, ez, A.chartComm, h', ?_⟩, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  let r : SchemeMap y ≫ SchemeMap (𝟙 A.base.U) ≅ SchemeMap l ≫ SchemeMap A.chartMap :=
    (Pseudofunctor.ofPresheafMapComp (yoneda.map y) (yoneda.map (𝟙 A.base.U))).symm ≪≫
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (by simp only [← Functor.map_comp]; exact congrArg yoneda.map hb.symm)) ≪≫
      Pseudofunctor.ofPresheafMapComp (yoneda.map l) (yoneda.map A.chartMap)
  let s : SchemeMap l ≫ SchemeMap A.chartMap ≅ SchemeMap (𝟙 src.U) ≫ SchemeMap y :=
    (Pseudofunctor.ofPresheafMapComp (yoneda.map l) (yoneda.map A.chartMap)).symm ≪≫
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (by simp only [← Functor.map_comp]; exact congrArg yoneda.map h'.symm)) ≪≫
      Pseudofunctor.ofPresheafMapComp (yoneda.map (𝟙 src.U)) (yoneda.map y)
  have H := chartRotate_coherence (C := SchPseudofunctor.{u}) src.map (SchemeMap y)
    g f f' A.base.map _ u (SchemeMap l) A.source.map (SchemeMap A.chartMap)
    e t A.chartComm a r _ v s (by
      apply Iso.ext
      exact (subsingleton_strongTrans_hom_schemeStack (C := src.U) (T := A.base.U) _ _).elim _ _)
  apply Iso.ext
  have hh := congrArg Iso.hom h
  dsimp only at H hh ⊢
  simp only [Iso.trans_hom, Category.assoc] at hh ⊢
  have hh' := congrArg Iso.hom (H (by
    apply Iso.ext
    simp only [Iso.trans_hom]
    exact hh))
  simp only [Iso.trans_hom] at hh'
  exact hh'

end HodgeAtoms.Stack
