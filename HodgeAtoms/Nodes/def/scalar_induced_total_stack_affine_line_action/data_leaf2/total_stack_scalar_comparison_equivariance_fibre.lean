module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components_public.TotalStackComparisonNaturality
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app_lift
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_restriction_app_lift
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_j_hom_laws
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_equivariance_j_goal

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open _root_.CategoryTheory.Pseudofunctor.CoGrothendieck (ι forget cartesianLift)
open _root_.Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck (forgetComp)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
  (K : PicardStackScalarCompatibility LP LQ F)

set_option quotPrecheck false

set_option hygiene false in
local notation "D(" P ")" =>
  TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

local notation "Fₑ" => totalStackMorphism F.toStrongTrans
local notation "γ(" L ")" => nativeScalarAction L
local notation "z(" L ")" => scalarZeroSection L
local notation "Dₑ" => scalarDomainMorphism F.toStrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- The fibre components of the two sides of the equivariance modification equation agree after the transport specified by their base equality. -/
@[blueprint "total_stack_scalar_comparison_equivariance_fibre"]
theorem totalStackScalarComparison_equivariance_fibre
    (h : TotalStackComparisonNaturality LP LQ F K) :
    ∀ {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U) (a : (D(P)).obj T)
      (hbase : ((totalStackEquivarianceApp LP LQ F K U (((D(P)).map f).toFunctor.obj a)).hom ≫
        (γ(LQ).app U).toFunctor.map (((Dₑ).naturality f).hom.toNatTrans.app a) ≫
        (γ(LQ).naturality f).hom.toNatTrans.app (((Dₑ).app T).toFunctor.obj a)).base =
      ((((Fₑ).app U).toFunctor.map (((γ(LP)).naturality f).hom.toNatTrans.app a) ≫
        ((Fₑ).naturality f).hom.toNatTrans.app (((γ(LP)).app T).toFunctor.obj a)) ≫
        ((totalStack Q).map f).toFunctor.map (totalStackEquivarianceApp LP LQ F K T a).hom).base),
      ((totalStackEquivarianceApp LP LQ F K U (((D(P)).map f).toFunctor.obj a)).hom ≫
        (γ(LQ).app U).toFunctor.map (((Dₑ).naturality f).hom.toNatTrans.app a) ≫
        (γ(LQ).naturality f).hom.toNatTrans.app (((Dₑ).app T).toFunctor.obj a)).fiber =
      ((((Fₑ).app U).toFunctor.map (((γ(LP)).naturality f).hom.toNatTrans.app a) ≫
        ((Fₑ).naturality f).hom.toNatTrans.app (((γ(LP)).app T).toFunctor.obj a)) ≫
        ((totalStack Q).map f).toFunctor.map (totalStackEquivarianceApp LP LQ F K T a).hom).fiber ≫
        eqToHom (hbase ▸ rfl) := by
  intro T U f a hbase
  have hγQ : ((γ(LQ)).naturality f).hom.toNatTrans.app (((Dₑ).app T).toFunctor.obj a) =
      (nativeScalarRestrictionApp LQ f.as.unop (((Dₑ).app T).toFunctor.obj a)).hom := rfl
  have hγP : ((γ(LP)).naturality f).hom.toNatTrans.app a =
      (nativeScalarRestrictionApp LP f.as.unop a).hom := rfl
  have hFe : ((Fₑ).naturality f).hom.toNatTrans.app (((γ(LP)).app T).toFunctor.obj a) =
      (totalStackMorphismRestrictionApp F.toStrongTrans f.as.unop
        (((γ(LP)).app T).toFunctor.obj a)).hom := rfl
  have hDeSnd : (((Dₑ).naturality f).hom.toNatTrans.app a).snd =
      (totalStackMorphismRestrictionApp F.toStrongTrans f.as.unop a.snd).hom := rfl
  have hDeFst : (((Dₑ).naturality f).hom.toNatTrans.app a).fst = 𝟙 _ := rfl
  have hb1 : (totalStackEquivarianceApp LP LQ F K U (((D(P)).map f).toFunctor.obj a)).hom.base =
      𝟙 (((D(P)).map f).toFunctor.obj a).snd.base := rfl
  have hb2 : ((γ(LQ).app U).toFunctor.map (((Dₑ).naturality f).hom.toNatTrans.app a)).base =
      𝟙 (((D(P)).map f).toFunctor.obj a).snd.base := rfl
  have hb3 : ((γ(LQ).naturality f).hom.toNatTrans.app (((Dₑ).app T).toFunctor.obj a)).base =
      𝟙 (((D(P)).map f).toFunctor.obj a).snd.base := rfl
  have hb4 : (((Fₑ).app U).toFunctor.map (((γ(LP)).naturality f).hom.toNatTrans.app a)).base =
      𝟙 (((D(P)).map f).toFunctor.obj a).snd.base := rfl
  have hb5 : (((Fₑ).naturality f).hom.toNatTrans.app (((γ(LP)).app T).toFunctor.obj a)).base =
      𝟙 (((D(P)).map f).toFunctor.obj a).snd.base := rfl
  have hb6 : (((totalStack Q).map f).toFunctor.map (totalStackEquivarianceApp LP LQ F K T a).hom).base =
      𝟙 (((D(P)).map f).toFunctor.obj a).snd.base := by
    rw [show (((totalStack Q).map f).toFunctor.map (totalStackEquivarianceApp LP LQ F K T a).hom).base =
        (X.map f).toFunctor.map ((totalStackEquivarianceApp LP LQ F K T a).hom.base) from rfl,
      show (totalStackEquivarianceApp LP LQ F K T a).hom.base = 𝟙 a.snd.base from rfl]
    exact (X.map f).toFunctor.map_id _
  let JQ (t : C) := forgetComp Q (ι X t)
  let JP (t : C) := forgetComp P (ι X t)
  let JBQ := forgetComp (scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q) (ι X U.as.unop)
  let lqL : ∀ {S' S : C} (g : S' ⟶ S)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp Q)),
      (JQ S').obj ((totalStackMap Q g).obj e) ⟶ (JQ S).obj e :=
    fun g e => cartesianLift (F := Q) e.fiber (cartesianLift (F := X) e.base g)
  let lpL : ∀ {S' S : C} (g : S' ⟶ S)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P)),
      (JP S').obj ((totalStackMap P g).obj e) ⟶ (JP S).obj e :=
    fun g e => cartesianLift (F := P) e.fiber (cartesianLift (F := X) e.base g)
  have hNatQ : (JQ U.as.unop).map (nativeScalarRestrictionApp LQ f.as.unop
        (((Dₑ).app T).toFunctor.obj a)).hom ≫
      lqL f.as.unop (((γ(LQ)).app T).toFunctor.obj (((Dₑ).app T).toFunctor.obj a)) =
    (Pseudofunctor.CoGrothendieck.map
      (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LQ)).map
      (cartesianLift (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q)
        (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).fiber
        (cartesianLift (F := X)
          (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).base f.as.unop)) :=
    nativeScalarRestrictionApp_lift LQ f.as.unop (((Dₑ).app T).toFunctor.obj a)
  have hNatP : (JP U.as.unop).map (nativeScalarRestrictionApp LP f.as.unop a).hom ≫
      lpL f.as.unop (((γ(LP)).app T).toFunctor.obj a) =
    (Pseudofunctor.CoGrothendieck.map
      (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LP)).map
      (cartesianLift (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) P)
        (scalarActionDomainObj T.as.unop a).fiber
        (cartesianLift (F := X)
          (scalarActionDomainObj T.as.unop a).base f.as.unop)) :=
    nativeScalarRestrictionApp_lift LP f.as.unop a
  have JQ_mapHom : ∀ {S' S : C} (g : S' ⟶ S)
      {e e' : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp Q)}
      (q : e ⟶ e'),
      (JQ S').map (totalStackMapHom Q g q) ≫ lqL g e' = lqL g e ≫ (JQ S).map q :=
    totalStackJHom_mapHom
  have cancel_lqL : ∀ {T S : C} (g : T ⟶ S)
      (e : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp Q))
      {a : Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp Q)}
      {p r : a ⟶ (totalStackMap Q g).obj e},
      (JQ T).map p ≫ lqL g e = (JQ T).map r ≫ lqL g e → p = r :=
    totalStackJHom_cancel
  have hJact : (JQ U.as.unop).map (((γ(LQ)).app U).toFunctor.map (((Dₑ).naturality f).hom.toNatTrans.app a)) =
      (Pseudofunctor.CoGrothendieck.map
        (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LQ)).map
        (JBQ.map (scalarActionDomainMap U.as.unop (((Dₑ).naturality f).hom.toNatTrans.app a))) := rfl
  have hR3 : ((totalStack Q).map f).toFunctor.map (totalStackEquivarianceApp LP LQ F K T a).hom =
      totalStackMapHom Q f.as.unop (totalStackEquivarianceApp LP LQ F K T a).hom := rfl
  have hJind : (JQ U.as.unop).map (((Fₑ).app U).toFunctor.map
        (nativeScalarRestrictionApp LP f.as.unop a).hom) =
      (Pseudofunctor.CoGrothendieck.map F.toStrongTrans).map
        ((JP U.as.unop).map (nativeScalarRestrictionApp LP f.as.unop a).hom) := rfl
  have hAppLift : (JQ U.as.unop).map (totalStackMorphismRestrictionApp F.toStrongTrans f.as.unop
        (((γ(LP)).app T).toFunctor.obj a)).hom ≫
      lqL f.as.unop (((Fₑ).app T).toFunctor.obj (((γ(LP)).app T).toFunctor.obj a)) =
    (Pseudofunctor.CoGrothendieck.map F.toStrongTrans).map
      (lpL f.as.unop (((γ(LP)).app T).toFunctor.obj a)) :=
    totalStackMorphism_restriction_app_lift F.toStrongTrans f.as.unop
      (((γ(LP)).app T).toFunctor.obj a)
  have Hhom : ((totalStackEquivarianceApp LP LQ F K U (((D(P)).map f).toFunctor.obj a)).hom ≫
        (γ(LQ).app U).toFunctor.map (((Dₑ).naturality f).hom.toNatTrans.app a) ≫
        (γ(LQ).naturality f).hom.toNatTrans.app (((Dₑ).app T).toFunctor.obj a)) =
      ((((Fₑ).app U).toFunctor.map (((γ(LP)).naturality f).hom.toNatTrans.app a) ≫
        ((Fₑ).naturality f).hom.toNatTrans.app (((γ(LP)).app T).toFunctor.obj a)) ≫
        ((totalStack Q).map f).toFunctor.map (totalStackEquivarianceApp LP LQ F K T a).hom) := by
    apply cancel_lqL f.as.unop (((γ(LQ)).app T).toFunctor.obj (((Dₑ).app T).toFunctor.obj a))
    have hRHS : (JQ U.as.unop).map ((((Fₑ).app U).toFunctor.map (((γ(LP)).naturality f).hom.toNatTrans.app a) ≫
          ((Fₑ).naturality f).hom.toNatTrans.app (((γ(LP)).app T).toFunctor.obj a)) ≫
          ((totalStack Q).map f).toFunctor.map (totalStackEquivarianceApp LP LQ F K T a).hom) ≫
        lqL f.as.unop (((γ(LQ)).app T).toFunctor.obj (((Dₑ).app T).toFunctor.obj a)) =
      (Pseudofunctor.CoGrothendieck.map F.toStrongTrans).map
          ((JP U.as.unop).map (nativeScalarRestrictionApp LP f.as.unop a).hom ≫
            lpL f.as.unop (((γ(LP)).app T).toFunctor.obj a)) ≫
        (JQ T.as.unop).map (totalStackEquivarianceApp LP LQ F K T a).hom := by
      calc (JQ U.as.unop).map ((((Fₑ).app U).toFunctor.map (((γ(LP)).naturality f).hom.toNatTrans.app a) ≫
            ((Fₑ).naturality f).hom.toNatTrans.app (((γ(LP)).app T).toFunctor.obj a)) ≫
            ((totalStack Q).map f).toFunctor.map (totalStackEquivarianceApp LP LQ F K T a).hom) ≫
          lqL f.as.unop (((γ(LQ)).app T).toFunctor.obj (((Dₑ).app T).toFunctor.obj a))
        _ = ((JQ U.as.unop).map (((Fₑ).app U).toFunctor.map
              (nativeScalarRestrictionApp LP f.as.unop a).hom) ≫
            (JQ U.as.unop).map (totalStackMorphismRestrictionApp F.toStrongTrans f.as.unop
              (((γ(LP)).app T).toFunctor.obj a)).hom ≫
            (JQ U.as.unop).map (totalStackMapHom Q f.as.unop
              (totalStackEquivarianceApp LP LQ F K T a).hom)) ≫
          lqL f.as.unop (((γ(LQ)).app T).toFunctor.obj (((Dₑ).app T).toFunctor.obj a)) := by
          rw [(JQ U.as.unop).map_comp, (JQ U.as.unop).map_comp, hγP, hFe, hR3]
          simp only [CategoryTheory.Category.assoc]
        _ = (JQ U.as.unop).map (((Fₑ).app U).toFunctor.map
              (nativeScalarRestrictionApp LP f.as.unop a).hom) ≫
            ((JQ U.as.unop).map (totalStackMorphismRestrictionApp F.toStrongTrans f.as.unop
              (((γ(LP)).app T).toFunctor.obj a)).hom ≫
            lqL f.as.unop (((Fₑ).app T).toFunctor.obj (((γ(LP)).app T).toFunctor.obj a)) ≫
            (JQ T.as.unop).map (totalStackEquivarianceApp LP LQ F K T a).hom) := by
          simp only [CategoryTheory.Category.assoc]
          erw [JQ_mapHom]
          rfl
        _ = (JQ U.as.unop).map (((Fₑ).app U).toFunctor.map
              (nativeScalarRestrictionApp LP f.as.unop a).hom) ≫
            ((Pseudofunctor.CoGrothendieck.map F.toStrongTrans).map
              (lpL f.as.unop (((γ(LP)).app T).toFunctor.obj a)) ≫
            (JQ T.as.unop).map (totalStackEquivarianceApp LP LQ F K T a).hom) := by
          rw [← CategoryTheory.Category.assoc
            ((JQ U.as.unop).map (totalStackMorphismRestrictionApp F.toStrongTrans f.as.unop
              (((γ(LP)).app T).toFunctor.obj a)).hom)
            (lqL f.as.unop (((Fₑ).app T).toFunctor.obj (((γ(LP)).app T).toFunctor.obj a)))
            ((JQ T.as.unop).map (totalStackEquivarianceApp LP LQ F K T a).hom), hAppLift]
        _ = ((Pseudofunctor.CoGrothendieck.map F.toStrongTrans).map
              ((JP U.as.unop).map (nativeScalarRestrictionApp LP f.as.unop a).hom) ≫
            (Pseudofunctor.CoGrothendieck.map F.toStrongTrans).map
              (lpL f.as.unop (((γ(LP)).app T).toFunctor.obj a))) ≫
          (JQ T.as.unop).map (totalStackEquivarianceApp LP LQ F K T a).hom := by
          rw [hJind]
          exact (CategoryTheory.Category.assoc _ _ _).symm
        _ = (Pseudofunctor.CoGrothendieck.map F.toStrongTrans).map
              ((JP U.as.unop).map (nativeScalarRestrictionApp LP f.as.unop a).hom ≫
                lpL f.as.unop (((γ(LP)).app T).toFunctor.obj a)) ≫
            (JQ T.as.unop).map (totalStackEquivarianceApp LP LQ F K T a).hom := by
          rw [← CategoryTheory.Functor.map_comp]
    have hLHS : (JQ U.as.unop).map ((totalStackEquivarianceApp LP LQ F K U (((D(P)).map f).toFunctor.obj a)).hom ≫
          (γ(LQ).app U).toFunctor.map (((Dₑ).naturality f).hom.toNatTrans.app a) ≫
          (γ(LQ).naturality f).hom.toNatTrans.app (((Dₑ).app T).toFunctor.obj a)) ≫
        lqL f.as.unop (((γ(LQ)).app T).toFunctor.obj (((Dₑ).app T).toFunctor.obj a)) =
      (JQ U.as.unop).map (totalStackEquivarianceApp LP LQ F K U (((D(P)).map f).toFunctor.obj a)).hom ≫
        (Pseudofunctor.CoGrothendieck.map
          (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LQ)).map
          (JBQ.map (scalarActionDomainMap U.as.unop (((Dₑ).naturality f).hom.toNatTrans.app a)) ≫
            cartesianLift (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q)
              (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).fiber
              (cartesianLift (F := X)
                (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).base
                f.as.unop)) := by
      calc (JQ U.as.unop).map ((totalStackEquivarianceApp LP LQ F K U (((D(P)).map f).toFunctor.obj a)).hom ≫
            (γ(LQ).app U).toFunctor.map (((Dₑ).naturality f).hom.toNatTrans.app a) ≫
            (γ(LQ).naturality f).hom.toNatTrans.app (((Dₑ).app T).toFunctor.obj a)) ≫
          lqL f.as.unop (((γ(LQ)).app T).toFunctor.obj (((Dₑ).app T).toFunctor.obj a))
        _ = ((JQ U.as.unop).map (totalStackEquivarianceApp LP LQ F K U (((D(P)).map f).toFunctor.obj a)).hom ≫
            ((JQ U.as.unop).map (((γ(LQ)).app U).toFunctor.map (((Dₑ).naturality f).hom.toNatTrans.app a)) ≫
            (JQ U.as.unop).map (nativeScalarRestrictionApp LQ f.as.unop
              (((Dₑ).app T).toFunctor.obj a)).hom)) ≫
          lqL f.as.unop (((γ(LQ)).app T).toFunctor.obj (((Dₑ).app T).toFunctor.obj a)) := by
          rw [(JQ U.as.unop).map_comp, (JQ U.as.unop).map_comp, hγQ]
        _ = (JQ U.as.unop).map (totalStackEquivarianceApp LP LQ F K U (((D(P)).map f).toFunctor.obj a)).hom ≫
            ((JQ U.as.unop).map (((γ(LQ)).app U).toFunctor.map (((Dₑ).naturality f).hom.toNatTrans.app a)) ≫
            (Pseudofunctor.CoGrothendieck.map
              (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LQ)).map
              (cartesianLift (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q)
                (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).fiber
                (cartesianLift (F := X)
                  (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).base
                  f.as.unop))) := by
          simp only [CategoryTheory.Category.assoc]
          rw [hNatQ]
        _ = (JQ U.as.unop).map (totalStackEquivarianceApp LP LQ F K U (((D(P)).map f).toFunctor.obj a)).hom ≫
            (Pseudofunctor.CoGrothendieck.map
              (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LQ)).map
              (JBQ.map (scalarActionDomainMap U.as.unop
                  (((Dₑ).naturality f).hom.toNatTrans.app a)) ≫
                cartesianLift (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q)
                  (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).fiber
                  (cartesianLift (F := X)
                    (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).base
                    f.as.unop)) := by
          rw [hJact, ← CategoryTheory.Functor.map_comp]
    rw [hLHS, hRHS, hNatP]
    exact totalStackScalarComparison_equivariance_j_goal LP LQ F K f a
  have hfiber := Pseudofunctor.CoGrothendieck.Hom.congr Hhom
  change (((totalStackEquivarianceApp LP LQ F K U (((D(P)).map f).toFunctor.obj a)).hom ≫
        (γ(LQ).app U).toFunctor.map (((Dₑ).naturality f).hom.toNatTrans.app a) ≫
        (γ(LQ).naturality f).hom.toNatTrans.app (((Dₑ).app T).toFunctor.obj a)).fiber =
      ((((Fₑ).app U).toFunctor.map (((γ(LP)).naturality f).hom.toNatTrans.app a) ≫
        ((Fₑ).naturality f).hom.toNatTrans.app (((γ(LP)).app T).toFunctor.obj a)) ≫
        ((totalStack Q).map f).toFunctor.map (totalStackEquivarianceApp LP LQ F K T a).hom).fiber ≫
        eqToHom (hbase ▸ rfl)) at hfiber
  exact hfiber

end HodgeAtoms.Stack
