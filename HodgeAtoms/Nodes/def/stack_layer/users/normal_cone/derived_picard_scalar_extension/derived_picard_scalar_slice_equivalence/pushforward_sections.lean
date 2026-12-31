module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_section_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_public.existsAdditiveQuotientPushforward

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

section Chosen

variable {d e : Arrow (Sheaf J AddCommGrpCat.{w})} {sq : d ⟶ e}
  {g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
    (quotientPicardRestriction J d) (quotientPicardRestriction J e)}

private theorem app_of_trans {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
    {M M' S S'} (F : QuotientObject.MonoidalStackMorphism J A B A' B' d d' M M' S S')
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d')
    (t : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
    (ht : t = F.trans φ₀ φ₁ h) (U : C) :
    (t.app ⟨op U⟩).toFunctor = sliceChainPushforward φ₀ φ₁ h U := by
  subst ht
  exact congrArg Cat.Hom.toFunctor (F.trans_app φ₀ φ₁ h U)

/-- The fibre functors of the chosen additive pushforward are the slice pushforwards. -/
theorem IsAdditiveQuotientPushforward.app_eq (hg : IsAdditiveQuotientPushforward J sq g) (U : C) :
    (g.toStrongTrans.app ⟨op U⟩).toFunctor =
      sliceChainPushforward sq.left sq.right sq.w.symm U :=
  app_of_trans _ sq.left sq.right sq.w.symm g.toStrongTrans hg.1 U

/-- The image of a section under the chosen additive pushforward. -/
noncomputable abbrev IsAdditiveQuotientPushforward.sectionMap
    (hg : IsAdditiveQuotientPushforward J sq g) {U : C}
    (y : sliceQuotientObjects J d.left d.right d.hom U) (W : Over U)
    (p : y.torsor.sheaf.obj.obj (op W)) :
    ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj y).torsor.sheaf.obj.obj (op W) :=
  pushforwardSectionOf sq.left sq.right sq.w.symm (hg.app_eq U) y W p

theorem IsAdditiveQuotientPushforward.sectionMap_map (hg : IsAdditiveQuotientPushforward J sq g)
    {U : C} {y y' : sliceQuotientObjects J d.left d.right d.hom U} (f : y ⟶ y') (W : Over U)
    (p : y.torsor.sheaf.obj.obj (op W)) :
    ((g.toStrongTrans.app ⟨op U⟩).toFunctor.map f).toIso.hom.hom.hom.app (op W)
        (hg.sectionMap y W p) =
      hg.sectionMap y' W (f.toIso.hom.hom.hom.app (op W) p) :=
  pushforwardSectionOf_map _ _ _ (hg.app_eq U) f W p

private theorem res_of_trans {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
    {M M' S S'} (F : QuotientObject.MonoidalStackMorphism J A B A' B' d d' M M' S S')
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d')
    (t : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
    (ht : t = F.trans φ₀ φ₁ h) {U V : C} (k : V ⟶ U)
    (hu : (t.app ⟨op U⟩).toFunctor = sliceChainPushforward φ₀ φ₁ h U)
    (hv : (t.app ⟨op V⟩).toFunctor = sliceChainPushforward φ₀ φ₁ h V)
    (x : sliceQuotientObjects J A B d U) (W : Over V)
    (p : x.torsor.sheaf.obj.obj (op ((Over.map k).obj W))) :
    ((t.naturality k.op.toLoc).hom.toNatTrans.app x).toIso.hom.hom.hom.app (op W)
        (pushforwardSectionOf φ₀ φ₁ h hv ((QuotientObject.pullbackFunctor J A B d k).obj x) W p) =
      pushforwardSectionOf φ₀ φ₁ h hu x ((Over.map k).obj W) p := by
  subst ht
  exact pushforwardSectionOf_res φ₀ φ₁ h k _ _ (F.trans_app φ₀ φ₁ h U) (F.trans_app φ₀ φ₁ h V) _
    (F.trans_naturality φ₀ φ₁ h k) x W p

/-- The restriction comparison of the chosen additive pushforward carries the image of a restricted
section to the restriction of its image. -/
theorem IsAdditiveQuotientPushforward.sectionMap_res (hg : IsAdditiveQuotientPushforward J sq g)
    {U V : C} (k : V ⟶ U) (x : sliceQuotientObjects J d.left d.right d.hom U) (W : Over V)
    (p : x.torsor.sheaf.obj.obj (op ((Over.map k).obj W))) :
    ((g.toStrongTrans.naturality k.op.toLoc).hom.toNatTrans.app x).toIso.hom.hom.hom.app (op W)
        (hg.sectionMap ((QuotientObject.pullbackFunctor J d.left d.right d.hom k).obj x) W p) =
      hg.sectionMap x ((Over.map k).obj W) p :=
  res_of_trans _ sq.left sq.right sq.w.symm g.toStrongTrans hg.1 k (hg.app_eq U) (hg.app_eq V) x W p

/-- The tensorator of the chosen additive pushforward carries the contracted section of two images
to the image of the contracted section. -/
theorem IsAdditiveQuotientPushforward.sectionMap_ten (hg : IsAdditiveQuotientPushforward J sq g)
    (U : C) :
    letI := (PicardStackDiagram.ofArrow J d).monoidal ⟨op U⟩
    letI := (PicardStackDiagram.ofArrow J e).monoidal ⟨op U⟩
    ∀ (x y : (PicardStackDiagram.ofArrow J d).diagram.obj ⟨op U⟩) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (g.toStrongTrans.app ⟨op U⟩).toFunctor
          (g.braided ⟨op U⟩).toMonoidal.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W)
        (quotientPicardSection J e.left e.right e.hom U _ _ W
          (hg.sectionMap x W p) (hg.sectionMap y W q)) =
        hg.sectionMap (MonoidalCategoryStruct.tensorObj
          (C := (PicardStackDiagram.ofArrow J d).diagram.obj ⟨op U⟩) x y) W
          (quotientPicardSection J d.left d.right d.hom U x y W p q) := by
  obtain ⟨F, hF, hb⟩ :=
    exists_fiberCompatible_monoidalStackMorphism_of_isAdditiveQuotientPushforward J sq hg
  exact pushforwardSectionOf_ten sq.left sq.right sq.w.symm (hg.app_eq U) (g.braided ⟨op U⟩)
    ((hb ⟨op U⟩).trans (hF.2.1 sq.left sq.right sq.w.symm U))

end Chosen

section Scalar

variable {O : Sheaf J RingCat.{w}} {d e : Arrow (SheafOfModules.{w} O)} (m : d ⟶ e)
  {g : (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).Hom
    (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj e))
    (quotientPicardRestriction J _) (quotientPicardRestriction J _)}

private theorem scalar_of_eq (U : C) (s : O.obj.obj (op U))
    {G : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d.hom) U ⥤
      sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map e.hom) U}
    (h : (SheafOfModules.toSheaf O).map d.hom ≫ (SheafOfModules.toSheaf O).map m.right =
      (SheafOfModules.toSheaf O).map m.left ≫ (SheafOfModules.toSheaf O).map e.hom)
    (hG : G = sliceChainPushforward ((SheafOfModules.toSheaf O).map m.left)
      ((SheafOfModules.toSheaf O).map m.right) h U) :
    ∃ ρ : moduleScalar d.hom U s ⋙ G ≅ G ⋙ moduleScalar e.hom U s,
      ∀ (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d.hom) U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)),
        (ρ.hom.app x).toIso.hom.hom.hom.app (op W)
            (pushforwardSectionOf _ _ h hG ((moduleScalar d.hom U s).obj x) W
              (moduleScalarGen d.hom U s x W p)) =
          moduleScalarGen e.hom U s (G.obj x) W (pushforwardSectionOf _ _ h hG x W p) := by
  subst hG
  simp only [pushforwardSectionOf_rfl]
  exact QuotientObject.exists_pushforward_square (J := J.over U)
    (_root_.SheafOfModules.sliceSMul d.left U s) (_root_.SheafOfModules.sliceSMul d.right U s)
    (sliceSMul_comm d.hom U s) _ _
    (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk h)).w) _ _
    (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk h)).w)
    (_root_.SheafOfModules.sliceSMul e.left U s) (_root_.SheafOfModules.sliceSMul e.right U s)
    (sliceSMul_comm e.hom U s) (sliceSMul_comm m.left U s).symm (sliceSMul_comm m.right U s).symm

/-- The pushforward along a map of arrows of modules commutes with the scalar functors, and the
comparison carries the generator of an image to the image of the generator. -/
theorem IsAdditiveQuotientPushforward.exists_scalar_comparison
    (hg : IsAdditiveQuotientPushforward J ((SheafOfModules.toSheaf O).mapArrow.map m) g)
    (U : C) (s : O.obj.obj (op U)) :
    ∃ ρ : moduleScalar d.hom U s ⋙ (g.toStrongTrans.app ⟨op U⟩).toFunctor ≅
        (g.toStrongTrans.app ⟨op U⟩).toFunctor ⋙ moduleScalar e.hom U s,
      ∀ (x : (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).diagram.obj
          ⟨op U⟩) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
        (ρ.hom.app x).toIso.hom.hom.hom.app (op W)
            (hg.sectionMap ((moduleScalar d.hom U s).obj x) W (moduleScalarGen d.hom U s x W p)) =
          moduleScalarGen e.hom U s ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x) W
            (hg.sectionMap x W p) := by
  exact scalar_of_eq m U s _ (hg.app_eq U)

end Scalar

end HodgeAtoms.Stack
