module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components_public.TotalStackComparisonNaturality
public import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_j_hom_laws
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app_lift
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open _root_.CategoryTheory.Pseudofunctor.CoGrothendieck (ι forget cartesianLift)
open _root_.Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck (forgetComp)

namespace HodgeAtoms.Stack

universe vc uc w v₁ u₁ v₂ u₂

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
local notation "Dₑ" => scalarDomainMorphism F.toStrongTrans

/-- The second component of the inverse identity comparison of the scalar product
pseudofunctor, along an endomorphism equal to the identity, is the inverse identity
comparison of the second factor. -/
private theorem scalarProd_mapId_inv_snd {𝒞 : Type u₁} [Category.{v₁} 𝒞]
    (O : 𝒞ᵒᵖ ⥤ CommRingCat.{w}) (Q' : Pseudofunctor (LocallyDiscrete 𝒞ᵒᵖ) Cat.{v₂, u₂})
    {c : LocallyDiscrete 𝒞ᵒᵖ} (φ : c ⟶ c) (hφ : φ = 𝟙 c)
    (z : (scalarProdPseudofunctor O Q').obj c) :
    (((scalarProdPseudofunctor O Q').mapId' φ hφ).inv.toNatTrans.app z).2 =
      (Q'.mapId' φ hφ).inv.toNatTrans.app z.2 := by
  subst hφ
  rw [Pseudofunctor.mapId'_eq_mapId, Pseudofunctor.mapId'_eq_mapId]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Fibre form of the transported equivariance equation in the total
Grothendieck category of `Q` over the site, given an equality of the base
components of the two sides. -/
@[blueprint "total_stack_scalar_comparison_equivariance_j_fiber"]
theorem totalStackScalarComparison_equivariance_j_fiber :
    ∀ {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U) (a : (D(P)).obj T)
      (hb : ((forgetComp Q (ι X U.as.unop)).map (totalStackEquivarianceApp LP LQ F K U
          (((D(P)).map f).toFunctor.obj a)).hom ≫
        (Pseudofunctor.CoGrothendieck.map
          (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LQ)).map
          ((forgetComp (scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q) (ι X U.as.unop)).map
              (scalarActionDomainMap U.as.unop (((Dₑ).naturality f).hom.toNatTrans.app a)) ≫
            cartesianLift (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q)
              (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).fiber
              (cartesianLift (F := X)
                (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).base
                f.as.unop))).base =
        ((Pseudofunctor.CoGrothendieck.map F.toStrongTrans).map
          ((Pseudofunctor.CoGrothendieck.map
            (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LP)).map
            (cartesianLift (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) P)
              (scalarActionDomainObj T.as.unop a).fiber
              (cartesianLift (F := X)
                (scalarActionDomainObj T.as.unop a).base f.as.unop))) ≫
        (forgetComp Q (ι X T.as.unop)).map (totalStackEquivarianceApp LP LQ F K T a).hom).base),
    ((forgetComp Q (ι X U.as.unop)).map (totalStackEquivarianceApp LP LQ F K U
          (((D(P)).map f).toFunctor.obj a)).hom ≫
        (Pseudofunctor.CoGrothendieck.map
          (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LQ)).map
          ((forgetComp (scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q) (ι X U.as.unop)).map
              (scalarActionDomainMap U.as.unop (((Dₑ).naturality f).hom.toNatTrans.app a)) ≫
            cartesianLift (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q)
              (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).fiber
              (cartesianLift (F := X)
                (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).base
                f.as.unop))).fiber =
      ((Pseudofunctor.CoGrothendieck.map F.toStrongTrans).map
          ((Pseudofunctor.CoGrothendieck.map
            (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LP)).map
            (cartesianLift (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) P)
              (scalarActionDomainObj T.as.unop a).fiber
              (cartesianLift (F := X)
                (scalarActionDomainObj T.as.unop a).base f.as.unop))) ≫
        (forgetComp Q (ι X T.as.unop)).map (totalStackEquivarianceApp LP LQ F K T a).hom).fiber ≫
      eqToHom (hb ▸ rfl) := by
  intro T U f a _
  apply Pseudofunctor.CoGrothendieck.Hom.congr
  have hιidU : (ι X U.as.unop).map (𝟙 (((D(P)).map f).toFunctor.obj a).snd.base) =
      𝟙 _ := (ι X U.as.unop).map_id _
  have hφ1 : ((ι X U.as.unop).map (𝟙 (((D(P)).map f).toFunctor.obj a).snd.base)).op.toLoc =
      𝟙 _ := by
    rw [hιidU]
    rfl
  let g := cartesianLift (F := X) a.snd.base f.as.unop
  have hK := K.restriction g a.fst.1.as a.snd.fiber
  have hKlift := congrArg (fun q => q ≫
      (LQ.scalarRestriction g a.fst.1.as).inv.app
        ((F.toStrongTrans.app
          ⟨op ({ base := T.as.unop, fiber := a.snd.base } : X.CoGrothendieck)⟩).toFunctor.obj
            a.snd.fiber)) hK
  simp only [Category.assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.comp_obj,
    CategoryTheory.Category.comp_id] at hKlift
  let A := (F.toStrongTrans.app
    ⟨op (Pseudofunctor.CoGrothendieck.domainCartesianLift a.snd.base f.as.unop)⟩).toFunctor.map
      ((LP.scalarRestriction g a.fst.1.as).hom.app a.snd.fiber)
  let Ainv := (F.toStrongTrans.app
    ⟨op (Pseudofunctor.CoGrothendieck.domainCartesianLift a.snd.base f.as.unop)⟩).toFunctor.map
      ((LP.scalarRestriction g a.fst.1.as).inv.app a.snd.fiber)
  let E := (F.toStrongTrans.naturality g.op.toLoc).hom.toNatTrans.app
    ((LP.scalar { base := T.as.unop, fiber := a.snd.base } a.fst.1.as).obj a.snd.fiber)
  let G := (Q.map g.op.toLoc).toFunctor.map
    ((K.scalarIso { base := T.as.unop, fiber := a.snd.base } a.fst.1.as).hom.app a.snd.fiber)
  have hA : A ≫ Ainv = 𝟙 _ := by
    dsimp [A, Ainv]
    rw [← CategoryTheory.Functor.map_comp]
    simp only [Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.comp_obj]
  have hKinv := (cancel_epi A).mp (by
    calc
      A ≫ _ = E ≫ G := by
        simpa only [Category.assoc, CategoryTheory.Category.comp_id,
          CategoryTheory.Functor.comp_obj] using hKlift
      _ = A ≫ (Ainv ≫ E ≫ G) := by
        simp only [← Category.assoc, hA, CategoryTheory.Category.id_comp]
    )
  have hPackU : (K.scalarIso ((ι X U.as.unop).obj (((D(P)).map f).toFunctor.obj a).snd.base)
        (((D(P)).map f).toFunctor.obj a).fst.1.as).hom.app
        (((D(P)).map f).toFunctor.obj a).snd.fiber ≫
      (LQ.scalar ((ι X U.as.unop).obj
          (scalarActionDomainObj U.as.unop
            (((Dₑ).app U).toFunctor.obj (((D(P)).map f).toFunctor.obj a))).base)
        (((Dₑ).app U).toFunctor.obj (((D(P)).map f).toFunctor.obj a)).fst.1.as).map
        ((F.toStrongTrans.naturality (cartesianLift (F := X) a.snd.base f.as.unop).op.toLoc).hom.toNatTrans.app
          a.snd.fiber) ≫
        (LQ.scalarRestriction (cartesianLift (F := X)
            (((Dₑ).app T).toFunctor.obj a).snd.base f.as.unop)
          (((Dₑ).app T).toFunctor.obj a).fst.1.as).inv.app
          (((Dₑ).app T).toFunctor.obj a).snd.fiber = Ainv ≫ E ≫ G := hKinv
  -- The comparison arrow of the scalar action domains, read in one fibre.
  let wD : (scalarActionDomainObj U.as.unop
        (((Dₑ).app U).toFunctor.obj (((D(P)).map f).toFunctor.obj a))).fiber ⟶
      (scalarActionDomainObj U.as.unop
        ((((Dₑ).app T) ≫ ((D(Q)).map f)).toFunctor.obj a)).fiber :=
    ((((Dₑ).naturality f).hom.toNatTrans.app a).fst.1,
      (F.toStrongTrans.naturality (cartesianLift (F := X) a.snd.base f.as.unop).op.toLoc).hom.toNatTrans.app
        a.snd.fiber)
  have hL1 : (forgetComp Q (ι X U.as.unop)).map (totalStackEquivarianceApp LP LQ F K U
        (((D(P)).map f).toFunctor.obj a)).hom =
      (ι Q ((ι X U.as.unop).obj (((D(P)).map f).toFunctor.obj a).snd.base)).map
        ((K.scalarIso ((ι X U.as.unop).obj (((D(P)).map f).toFunctor.obj a).snd.base)
          (((D(P)).map f).toFunctor.obj a).fst.1.as).hom.app
          (((D(P)).map f).toFunctor.obj a).snd.fiber) :=
    totalStackJHom_ι Q U.as.unop _ _
  have hR1 : (forgetComp Q (ι X T.as.unop)).map (totalStackEquivarianceApp LP LQ F K T a).hom =
      (ι Q ((ι X T.as.unop).obj a.snd.base)).map
        ((K.scalarIso ((ι X T.as.unop).obj a.snd.base) a.fst.1.as).hom.app a.snd.fiber) :=
    totalStackJHom_ι Q T.as.unop _ _
  have hDm : scalarActionDomainMap U.as.unop (((Dₑ).naturality f).hom.toNatTrans.app a) =
      (ι ((ι X U.as.unop).op.toPseudofunctor.comp
          (scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q))
        (((D(P)).map f).toFunctor.obj a).snd.base).map wD := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    apply CategoryTheory.Prod.hom_ext
    · apply Subsingleton.elim
    · have hs := scalarProd_mapId_inv_snd ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q _ hφ1
        (scalarActionDomainObj U.as.unop ((((Dₑ).app T) ≫ ((D(Q)).map f)).toFunctor.obj a)).fiber
      exact (congrArg (fun t =>
        (F.toStrongTrans.naturality
          (cartesianLift (F := X) a.snd.base f.as.unop).op.toLoc).hom.toNatTrans.app
          a.snd.fiber ≫ t) hs).symm
  have hβw : ((scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LQ).app
        ⟨op ((ι X U.as.unop).obj (((D(P)).map f).toFunctor.obj a).snd.base)⟩).toFunctor.map wD =
      (LQ.scalar ((ι X U.as.unop).obj (((D(P)).map f).toFunctor.obj a).snd.base)
          (((Dₑ).app U).toFunctor.obj (((D(P)).map f).toFunctor.obj a)).fst.1.as).map
        ((F.toStrongTrans.naturality (cartesianLift (F := X) a.snd.base f.as.unop).op.toLoc).hom.toNatTrans.app
          a.snd.fiber) := by
    exact Category.comp_id _
  have hFib :
      (K.scalarIso ((ι X U.as.unop).obj (((D(P)).map f).toFunctor.obj a).snd.base)
          (((D(P)).map f).toFunctor.obj a).fst.1.as).hom.app
          (((D(P)).map f).toFunctor.obj a).snd.fiber ≫
        (((scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LQ).app
            ⟨op ((ι X U.as.unop).obj (((D(P)).map f).toFunctor.obj a).snd.base)⟩).toFunctor.map
            (wD ≫ 𝟙 _) ≫
          ((scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LQ).naturality
            (cartesianLift (F := X) a.snd.base f.as.unop).op.toLoc).hom.toNatTrans.app
            (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).fiber) =
      ((F.toStrongTrans.app
          ⟨op ((ι X U.as.unop).obj (((D(P)).map f).toFunctor.obj a).snd.base)⟩).toFunctor.map
          (((scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LP).app
              ⟨op ((ι X U.as.unop).obj (((D(P)).map f).toFunctor.obj a).snd.base)⟩).toFunctor.map
              (𝟙 _) ≫
            ((scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LP).naturality
              (cartesianLift (F := X) a.snd.base f.as.unop).op.toLoc).hom.toNatTrans.app
              (scalarActionDomainObj T.as.unop a).fiber) ≫
        (F.toStrongTrans.naturality (cartesianLift (F := X) a.snd.base f.as.unop).op.toLoc).hom.toNatTrans.app
          (((scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LP).app
            ⟨op ((ι X T.as.unop).obj a.snd.base)⟩).toFunctor.obj
            (scalarActionDomainObj T.as.unop a).fiber)) ≫
      (Q.map (cartesianLift (F := X) a.snd.base f.as.unop).op.toLoc).toFunctor.map
        ((K.scalarIso ((ι X T.as.unop).obj a.snd.base) a.fst.1.as).hom.app a.snd.fiber) := by
    rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp, hβw, Category.assoc]
    exact hPackU
  rw [hL1, hR1, hDm, totalStackJHom_ι,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq
      (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q)
      (a := (ι X U.as.unop).obj (((D(P)).map f).toFunctor.obj a).snd.base) wD,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq (F := Q)
      (a := (ι X U.as.unop).obj (((D(P)).map f).toFunctor.obj a).snd.base)
      ((K.scalarIso ((ι X U.as.unop).obj (((D(P)).map f).toFunctor.obj a).snd.base)
          (((D(P)).map f).toFunctor.obj a).fst.1.as).hom.app
          (((D(P)).map f).toFunctor.obj a).snd.fiber),
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq (F := Q)
      (b := (ι X T.as.unop).obj a.snd.base)
      ((K.scalarIso ((ι X T.as.unop).obj a.snd.base) a.fst.1.as).hom.app a.snd.fiber)]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  exact hFib.trans (Category.comp_id _).symm

end HodgeAtoms.Stack
