module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

/-!
# General chart-arrow equation from `ChartClauseCompatible`

Unpacks `ChartClauseCompatible` for an arbitrary global 2-isomorphism `χ` into the explicit
Grothendieck-category equation for `(map w).map m ≫ B.arrow` in terms of `χ`, `hcomm`, `δ` and
`cTerm`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Functoriality of `evalArrow` under post-composition with a morphism of stacks. -/
theorem map_evalArrow {X Y : StackInGroupoids.{u}} (q : StackInGroupoids.Hom Y X)
    {U C : Scheme.{u}} (j' : StackInGroupoids.Hom (schemeStack U) Y) (f : C ⟶ U) :
    (Pseudofunctor.CoGrothendieck.map q).map (evalArrow j' f) = evalArrow (j'.vcomp q) f := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [Pseudofunctor.CoGrothendieck.map_map_fiber, evalArrow, eqToHom_refl,
    Category.comp_id]
  simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax_naturality,
    Oplax.StrongTrans.vcomp_naturality_hom]
  erw [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.comp_app,
    CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.comp_app,
    CategoryTheory.Cat.associator_inv_app, CategoryTheory.Cat.associator_hom_app,
    CategoryTheory.Cat.associator_inv_app, CategoryTheory.Cat.whiskerLeft_app,
    CategoryTheory.Cat.whiskerRight_app, Category.id_comp, Category.comp_id,
    eqToHom_refl, Category.id_comp]
  rfl

/-- Naturality of `evalArrow` with respect to a 2-isomorphism between morphisms from a scheme
stack. -/
theorem evalArrow_naturality {X : StackInGroupoids.{u}} {U U' : Scheme.{u}}
    {a b : StackInGroupoids.Hom (schemeStack U) X}
    (e : @Iso ((schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory a b) (f : U' ⟶ U) :
    evalArrow a f ≫ (coGrothendieckMapIso e).hom.app
        (⟨U, show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩⟩ :
          (schemeStack U).toSchPseudofunctor.CoGrothendieck) =
      (coGrothendieckMapIso e).hom.app
          (⟨U', show ULift.{u + 1} (Discrete (U' ⟶ U)) from ⟨⟨f⟩⟩⟩ :
            (schemeStack U).toSchPseudofunctor.CoGrothendieck) ≫
        evalArrow b f := by
  let ptHom : (⟨U', show ULift.{u + 1} (Discrete (U' ⟶ U)) from ⟨⟨f⟩⟩⟩ :
      (schemeStack U).toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨U, show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩⟩ :=
    ⟨f, eqToHom (by change (⟨⟨f⟩⟩ : ULift.{u + 1} (Discrete (U' ⟶ U))) = ⟨⟨f ≫ 𝟙 U⟩⟩; simp)⟩
  have hMap_ptHom : ∀ (q : StackInGroupoids.Hom (schemeStack U) X),
      (Pseudofunctor.CoGrothendieck.map q).map ptHom = evalArrow q f := fun q => by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp [ptHom, evalArrow, Pseudofunctor.CoGrothendieck.map_map_fiber]
  have hnat := (coGrothendieckMapIso e).hom.naturality ptHom
  rw [← hMap_ptHom a, ← hMap_ptHom b]
  exact hnat

/-- Compatibility of `evalArrow` with `schemeStackMapCompIso` for a factored scheme morphism
`f ≫ g = k`. -/
theorem compIso_evalArrow {X : StackInGroupoids.{u}} {C D E : Scheme.{u}}
    (q : StackInGroupoids.Hom (schemeStack E) X) (f : C ⟶ D) (g : D ⟶ E) (k : C ⟶ E)
    (hfg : f ≫ g = k) :
    (Pseudofunctor.CoGrothendieck.map q).map
        ((coGrothendieckMapIso (schemeStackMapCompIso f g k hfg)).hom.app
          (⟨C, show ULift.{u + 1} (Discrete (C ⟶ C)) from ⟨⟨𝟙 C⟩⟩⟩ :
            (schemeStack C).toSchPseudofunctor.CoGrothendieck)) ≫
      evalArrow q k =
    evalArrow ((schemeStackMap g).vcomp q) f ≫ evalArrow q g := by
  let ptHom : ∀ {U' U : Scheme.{u}} (m : U' ⟶ U),
      (⟨U', show ULift.{u + 1} (Discrete (U' ⟶ U)) from ⟨⟨m⟩⟩⟩ :
        (schemeStack U).toSchPseudofunctor.CoGrothendieck) ⟶
        ⟨U, show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩⟩ :=
    fun {U' U} m =>
      ⟨m, eqToHom (by change (⟨⟨m⟩⟩ : ULift.{u + 1} (Discrete (U' ⟶ U))) = ⟨⟨m ≫ 𝟙 U⟩⟩; simp)⟩
  have hMap_ptHom : ∀ {U U' : Scheme.{u}} (q' : StackInGroupoids.Hom (schemeStack U) X)
      (m : U' ⟶ U), (Pseudofunctor.CoGrothendieck.map q').map (ptHom m) = evalArrow q' m := by
    intro U U' q' m
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp [ptHom, evalArrow, Pseudofunctor.CoGrothendieck.map_map_fiber]
  have hSchemeExt : ∀ {E' : Scheme.{u}}
      {x y : (schemeStack E').toSchPseudofunctor.CoGrothendieck}
      (a b : x ⟶ y), a.base = b.base → a = b := by
    intro E' x y a b hab
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ hab
    have : IsDiscrete ((schemeStack E').toSchPseudofunctor.obj ⟨op x.base⟩) := by
      dsimp only [schemeStack]; infer_instance
    exact Subsingleton.elim _ _
  rw [← hMap_ptHom q k, ← Functor.map_comp]
  have h1 : (coGrothendieckMapIso (schemeStackMapCompIso f g k hfg)).hom.app
        (⟨C, show ULift.{u + 1} (Discrete (C ⟶ C)) from ⟨⟨𝟙 C⟩⟩⟩ :
          (schemeStack C).toSchPseudofunctor.CoGrothendieck) ≫
      ptHom k = ptHom (f ≫ g) := by
    apply hSchemeExt
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      coGrothendieckMapIso_hom_app, Pseudofunctor.CoGrothendieck.ι_map_base, ptHom]
    exact (Category.id_comp k).trans hfg.symm
  have h2 : evalArrow (schemeStackMap g) f ≫ ptHom g = ptHom (f ≫ g) := by
    apply hSchemeExt
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, evalArrow, ptHom]
  rw [h1, ← h2, Functor.map_comp, map_evalArrow q (schemeStackMap g) f, hMap_ptHom q g]

/-- From `ChartClauseCompatible` for any global 2-isomorphism `χ : emb.vcomp proj ≅ zp`, extract
the 2-cells `σ` and `θ` and their induced Grothendieck arrows `δ` and `cTerm`, together with the
identity expressing `(map w).map m ≫ B.arrow` via `χ`, `hcomm`, `δ` and `cTerm`. -/
theorem chartClauseCompatible_exists_arrows
    {Z W Dtot D0 Vtot : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {p : StackInGroupoids.Hom Dtot Z}
    {inc : StackInGroupoids.Hom D0 Dtot} {zp : StackInGroupoids.Hom D0 W}
    {emb : StackInGroupoids.Hom D0 Vtot} {proj : StackInGroupoids.Hom Vtot W}
    (χ : @Iso (D0.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ W.toSchPseudofunctor from emb.vcomp proj)
      (show D0.toSchPseudofunctor ⟶ W.toSchPseudofunctor from zp))
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp p))
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
    (hj : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber)
    (s : (Over.mk B.immersion.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
    (dB : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left) Dtot)
    (cB : StackInGroupoids.Hom (schemeStack (Over.mk B.immersion.normalConeToBase).left) D0)
    (hsg : s ≫ ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
        (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)) =
      (Over.mk B.immersion.normalConeToBase).hom ≫ B.immersion)
    (chartComparison : @Iso ((schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
        (schemeStackMap B.immersion).vcomp B.t)
      (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from j.vcomp w))
    (m : (Pseudofunctor.CoGrothendieck.map proj).obj
      (⟨(Over.mk B.immersion.normalConeToBase).left,
        ((cB.vcomp emb).app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩).toFunctor.obj
          ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩⟩ :
        Pseudofunctor.CoGrothendieck Vtot.toSchPseudofunctor) ⟶ B.u)
    (hm : m.base = (Over.mk B.immersion.normalConeToBase).hom)
    (h : ChartClauseCompatible χ hcomm B j hj s dB cB hsg chartComparison m hm) :
    ∃ (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
      (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB))
      (δ : (Pseudofunctor.CoGrothendieck.map inc).obj (schemePointObject cB) ⟶ schemePointObject dB)
      (cTerm : (Pseudofunctor.CoGrothendieck.map p).obj (schemePointObject dB) ⟶ schemePointObject B.t),
      δ.base = s ∧
      cTerm.base = (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
        (𝔸(PUnit.{u + 1}; B.T) ↘ B.T) ∧
      δ = (coGrothendieckMapIso θ).hom.app
            (⟨(Over.mk B.immersion.normalConeToBase).left,
              show ULift.{u + 1} (Discrete ((Over.mk B.immersion.normalConeToBase).left ⟶
                (Over.mk B.immersion.normalConeToBase).left)) from
                ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩⟩ :
              (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor.CoGrothendieck) ≫
          evalArrow dB s ∧
      cTerm = (coGrothendieckMapIso σ).hom.app
            (⟨(Scheme.IdealSheafData.deformationSpace B.immersion.ker).left,
              show ULift.{u + 1} (Discrete ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).left ⟶
                (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)) from
                ⟨⟨𝟙 (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left⟩⟩⟩ :
              (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor.CoGrothendieck) ≫
          evalArrow B.t ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
            (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)) ∧
      (Pseudofunctor.CoGrothendieck.map w).map m ≫ B.arrow =
        (Pseudofunctor.CoGrothendieck.map w).map
          ((coGrothendieckMapIso χ).hom.app (schemePointObject cB)) ≫
        (coGrothendieckMapIso hcomm).hom.app (schemePointObject cB) ≫
        (Pseudofunctor.CoGrothendieck.map p).map δ ≫ cTerm := by
  let pt : ∀ (P : Scheme.{u}), (schemeStack P).toSchPseudofunctor.CoGrothendieck :=
    fun P => ⟨P, show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩⟩
  have hMapIso_trans : ∀ {X : StackInGroupoids.{u}} {T : Scheme.{u}}
      {a b c : StackInGroupoids.Hom (schemeStack T) X}
      (e1 : @Iso ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory a b)
      (e2 : @Iso ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory b c)
      (x : (schemeStack T).toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso (e1 ≪≫ e2)).hom.app x =
        (coGrothendieckMapIso e1).hom.app x ≫ (coGrothendieckMapIso e2).hom.app x := by
    intro X T a b c e1 e2 x
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
      Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      CategoryTheory.Cat.Hom.toNatTrans_comp]
    simp only [CategoryTheory.NatTrans.comp_app]
    rw [Functor.map_comp]
  have hMapIso_inv : ∀ {X : StackInGroupoids.{u}} {T : Scheme.{u}}
      {a b : StackInGroupoids.Hom (schemeStack T) X}
      (e : @Iso ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory a b)
      (x : (schemeStack T).toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso e.symm).hom.app x = (coGrothendieckMapIso e).inv.app x := by
    intro X T a b e x
    have hc : (coGrothendieckMapIso e).hom.app x ≫ (coGrothendieckMapIso e.symm).hom.app x = 𝟙 _ := by
      rw [← hMapIso_trans e e.symm x]
      have he : e ≪≫ e.symm = @Iso.refl ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory a := by
        apply @CategoryTheory.Iso.ext ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory _ _ _ _
        simp
      rw [he, coGrothendieckMapIso_hom_app]
      simp only [Iso.refl_hom, Pseudofunctor.StrongTrans.homCategory_id_as_app,
        CategoryTheory.Cat.Hom₂.id_app]
      exact (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor x.base).map_id _
    simpa using CategoryTheory.IsIso.eq_inv_of_hom_inv_id hc
  have hMapIso_eqToIso : ∀ {F G : SchPseudofunctor.{u}}
      {a b : Pseudofunctor.StrongTrans F G} (he : a = b) (x : Pseudofunctor.CoGrothendieck F),
      (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory a b he)).hom.app x =
        eqToHom (congrArg (fun k => (Pseudofunctor.CoGrothendieck.map k).obj x) he) := by
    intro F G a b he x
    subst he
    change (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory a a rfl)).hom.app x =
      eqToHom (rfl : (Pseudofunctor.CoGrothendieck.map a).obj x =
        (Pseudofunctor.CoGrothendieck.map a).obj x)
    rw [eqToIso_refl, eqToHom_refl, coGrothendieckMapIso_hom_app]
    simp only [Iso.refl_hom, Pseudofunctor.StrongTrans.homCategory_id_as_app,
      CategoryTheory.Cat.Hom₂.id_app]
    exact (Pseudofunctor.CoGrothendieck.ι G x.base).map_id _
  have hAssoc_eval : ∀ {X Y Z' Q : StackInGroupoids.{u}}
      (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Y Z') (k : StackInGroupoids.Hom Z' Q)
      (x : X.toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
          ((f.vcomp g).vcomp k) (f.vcomp (g.vcomp k))
          (strongTrans_vcomp_assoc f g k))).hom.app x =
        𝟙 ((Pseudofunctor.CoGrothendieck.map ((f.vcomp g).vcomp k)).obj x) := by
    intro X Y Z' Q f g k x
    rw [hMapIso_eqToIso]
    exact eqToHom_refl _ _
  have hAssoc_symm_eval : ∀ {X Y Z' Q : StackInGroupoids.{u}}
      (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Y Z') (k : StackInGroupoids.Hom Z' Q)
      (x : X.toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
          (f.vcomp (g.vcomp k)) ((f.vcomp g).vcomp k)
          (strongTrans_vcomp_assoc f g k).symm)).hom.app x =
        𝟙 ((Pseudofunctor.CoGrothendieck.map (f.vcomp (g.vcomp k))).obj x) := by
    intro X Y Z' Q f g k x
    rw [hMapIso_eqToIso]
    exact eqToHom_refl _ _
  have hWhiskerR : ∀ {C : Scheme.{u}} {X Y : StackInGroupoids.{u}}
      (q : StackInGroupoids.Hom X Y) {f g : StackInGroupoids.Hom (schemeStack C) X}
      (e : @Iso ((schemeStack C).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory f g)
      (x : (schemeStack C).toSchPseudofunctor.CoGrothendieck),
      (Pseudofunctor.CoGrothendieck.map q).map ((coGrothendieckMapIso e).hom.app x) =
        (coGrothendieckMapIso
          (@Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
            X.toSchPseudofunctor Y.toSchPseudofunctor f g e q)).hom.app x := by
    intro C X Y q f g e x
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
      Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.whiskerRight_as_app,
      CategoryTheory.Cat.whiskerRight_app]
  have hWhiskerL : ∀ {C : Scheme.{u}} {D Q : StackInGroupoids.{u}}
      {a b : StackInGroupoids.Hom D Q} (f : StackInGroupoids.Hom (schemeStack C) D)
      (e : @Iso (D.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory a b)
      (x : (schemeStack C).toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso
        (@Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
          D.toSchPseudofunctor Q.toSchPseudofunctor f a b e)).hom.app x =
        (coGrothendieckMapIso e).hom.app ((Pseudofunctor.CoGrothendieck.map f).obj x) := by
    intro C D Q a b f e x
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
      Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      CategoryTheory.Cat.whiskerLeft_app]
    rfl
  have hMap_evalArrow := @map_evalArrow
  have hEval_nat := @evalArrow_naturality
  have hCompIso_eval := @compIso_evalArrow
  -- Unpack ChartClauseCompatible
  rcases h with ⟨hcomp, σ, θ, τ, hEq, hm_canon⟩
  let C := (Over.mk B.immersion.normalConeToBase).left
  let Dd := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left
  let Chom : C ⟶ B.u.base := (Over.mk B.immersion.normalConeToBase).hom
  let g0 : Dd ⟶ B.T := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
    (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)
  let k : C ⟶ B.T := Chom ≫ B.immersion
  let δ : (Pseudofunctor.CoGrothendieck.map inc).obj (schemePointObject cB) ⟶ schemePointObject dB :=
    (coGrothendieckMapIso θ).hom.app (pt C) ≫ evalArrow dB s
  let cTerm : (Pseudofunctor.CoGrothendieck.map p).obj (schemePointObject dB) ⟶ schemePointObject B.t :=
    (coGrothendieckMapIso σ).hom.app (pt Dd) ≫ evalArrow B.t g0
  have hδ_base : δ.base = s := by
    simp only [δ, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      coGrothendieckMapIso_hom_app, Pseudofunctor.CoGrothendieck.ι_map_base, evalArrow_base]
    exact Category.id_comp s
  have hcTerm_base : cTerm.base = g0 := by
    simp only [cTerm, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      coGrothendieckMapIso_hom_app, Pseudofunctor.CoGrothendieck.ι_map_base, evalArrow_base]
    exact Category.id_comp g0
  refine ⟨σ, θ, δ, cTerm, hδ_base, hcTerm_base, rfl, rfl, ?_⟩
  -- Rewrite m using canonicalArrow
  have hm_eq : m = (coGrothendieckMapIso χ).hom.app (schemePointObject cB) ≫
      (coGrothendieckMapIso τ).hom.app (pt C) ≫ evalArrow j Chom ≫ (pointIso B j hj).hom := by
    rw [hm_canon]
    simp only [canonicalArrow]
    have hsp : ∀ {X : StackInGroupoids.{u}} {T : Scheme.{u}}
        {a b : StackInGroupoids.Hom (schemeStack T) X}
        (e : @Iso ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory a b),
        (schemePointObjectIso e).hom = (coGrothendieckMapIso e).hom.app (pt T) := fun e => by
      rw [coGrothendieckMapIso_hom_app]; rfl
    rw [hsp, eqToHom_refl, Category.id_comp, hMapIso_trans, hMapIso_trans,
      hAssoc_eval cB emb proj (pt C), Category.id_comp, hWhiskerL cB χ (pt C),
      Category.assoc]
    rfl
  rw [hm_eq]
  simp only [Functor.map_comp, Category.assoc]
  have hcomp' : (coGrothendieckMapIso chartComparison.symm).hom.app (pt B.u.base) ≫
      evalArrow B.t B.immersion =
    (Pseudofunctor.CoGrothendieck.map w).map (pointIso B j hj).hom ≫ B.arrow := hcomp
  rw [← hcomp', hMap_evalArrow w j Chom]
  -- Evaluate hEq at pt C
  have hτ_eval : (Pseudofunctor.CoGrothendieck.map w).map ((coGrothendieckMapIso τ).hom.app (pt C)) =
      (coGrothendieckMapIso hcomm).hom.app (schemePointObject cB) ≫
      (Pseudofunctor.CoGrothendieck.map p).map ((coGrothendieckMapIso θ).hom.app (pt C)) ≫
      (coGrothendieckMapIso σ).hom.app
        ((Pseudofunctor.CoGrothendieck.map (schemeStackMap s)).obj (pt C)) ≫
      (Pseudofunctor.CoGrothendieck.map B.t).map
        ((coGrothendieckMapIso (schemeStackMapCompIso s g0 k hsg)).hom.app (pt C)) ≫
      (Pseudofunctor.CoGrothendieck.map B.t).map
        ((coGrothendieckMapIso (schemeStackMapCompIso Chom B.immersion k rfl).symm).hom.app (pt C)) ≫
      (coGrothendieckMapIso chartComparison).hom.app
        ((Pseudofunctor.CoGrothendieck.map (schemeStackMap Chom)).obj (pt C)) := by
    have hc := congrArg (fun e => (coGrothendieckMapIso e).hom.app (pt C)) hEq
    simp only [hMapIso_trans] at hc
    rw [hAssoc_eval cB zp w (pt C), hAssoc_symm_eval cB inc p (pt C),
      hAssoc_eval (schemeStackMap s) dB p (pt C),
      hAssoc_symm_eval (schemeStackMap s) (schemeStackMap g0) B.t (pt C),
      hAssoc_eval (schemeStackMap Chom) (schemeStackMap B.immersion) B.t (pt C),
      hAssoc_eval (schemeStackMap Chom) j w (pt C),
      hWhiskerL cB hcomm (pt C), hWhiskerL (schemeStackMap s) σ (pt C),
      hWhiskerL (schemeStackMap Chom) chartComparison (pt C),
      ← hWhiskerR p θ (pt C),
      ← hWhiskerR B.t (schemeStackMapCompIso s g0 k hsg) (pt C),
      ← hWhiskerR B.t (schemeStackMapCompIso Chom B.immersion k rfl).symm (pt C),
      ← hWhiskerR w τ (pt C)] at hc
    repeat erw [Category.id_comp] at hc
    repeat erw [Category.comp_id] at hc
    exact hc.symm
  -- Reduce the right side to match the left side
  have hRHS : (coGrothendieckMapIso hcomm).hom.app (schemePointObject cB) ≫
      (Pseudofunctor.CoGrothendieck.map p).map δ ≫ cTerm =
      (coGrothendieckMapIso hcomm).hom.app (schemePointObject cB) ≫
      (Pseudofunctor.CoGrothendieck.map p).map ((coGrothendieckMapIso θ).hom.app (pt C)) ≫
      (coGrothendieckMapIso σ).hom.app
        ((Pseudofunctor.CoGrothendieck.map (schemeStackMap s)).obj (pt C)) ≫
      evalArrow ((schemeStackMap g0).vcomp B.t) s ≫ evalArrow B.t g0 := by
    dsimp only [δ, cTerm]
    simp only [Functor.map_comp, Category.assoc]
    rw [hMap_evalArrow p dB s, ← Category.assoc (evalArrow (dB.vcomp p) s),
      hEval_nat σ s, Category.assoc]
    rfl
  rw [hRHS, hτ_eval]
  simp only [Category.assoc]
  -- Simplify chartComparison ≫ evalArrow ≫ chartComparison.symm ≫ evalArrow
  have hCh : (coGrothendieckMapIso chartComparison).hom.app
        ((Pseudofunctor.CoGrothendieck.map (schemeStackMap Chom)).obj (pt C)) ≫
      evalArrow (j.vcomp w) Chom ≫
      (coGrothendieckMapIso chartComparison.symm).hom.app (pt B.u.base) ≫
      evalArrow B.t B.immersion =
      evalArrow ((schemeStackMap B.immersion).vcomp B.t) Chom ≫ evalArrow B.t B.immersion := by
    rw [hMapIso_inv chartComparison (pt B.u.base),
      ← Category.assoc ((coGrothendieckMapIso chartComparison).hom.app _)]
    have h1 : (coGrothendieckMapIso chartComparison).hom.app
        ((Pseudofunctor.CoGrothendieck.map (schemeStackMap Chom)).obj (pt C)) =
      (coGrothendieckMapIso chartComparison).hom.app
        (⟨C, show ULift.{u + 1} (Discrete (C ⟶ B.u.base)) from ⟨⟨Chom⟩⟩⟩ :
          (schemeStack B.u.base).toSchPseudofunctor.CoGrothendieck) := rfl
    rw [h1, ← hEval_nat chartComparison Chom, Category.assoc,
      ← Category.assoc ((coGrothendieckMapIso chartComparison).hom.app (pt B.u.base)),
      CategoryTheory.Iso.hom_inv_id_app, Category.id_comp]
  rw [hCh, ← hCompIso_eval B.t Chom B.immersion k rfl, ← hCompIso_eval B.t s g0 k hsg]
  rw [← Category.assoc ((Pseudofunctor.CoGrothendieck.map B.t).map
        ((coGrothendieckMapIso (schemeStackMapCompIso Chom B.immersion k rfl).symm).hom.app (pt C))),
    ← Functor.map_comp, hMapIso_inv (schemeStackMapCompIso Chom B.immersion k rfl) (pt C),
    CategoryTheory.Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

end HodgeAtoms.Stack
