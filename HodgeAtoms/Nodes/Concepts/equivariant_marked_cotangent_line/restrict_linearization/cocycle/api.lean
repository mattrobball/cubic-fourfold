module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.transport
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

set_option backward.isDefEq.respectTransparency false

/-- One side of the cocycle law for arbitrary maps `m`, `r` into `D`. -/
private def CocycleLeft {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (m r : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X) (c₁ : m ≫ₛ q = r ≫ₛ q)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M) :
    (dmModulePullback (m ≫ₛ a) hX hT).obj M ⟶ (dmModulePullback (r ≫ₛ q) hX hT).obj M :=
  (dmModulePullbackComp m a hT hD hX).inv.app M ≫
    (dmModulePullback m hD hT).map lin.inv ≫
    (dmModulePullbackComp m q hT hD hX).hom.app M ≫
    (dmModulePullbackCongr hX hT c₁).hom.app M

/-- The first factor of the other side of the cocycle law for arbitrary maps `m`, `b`. -/
private def CocycleToBq {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (m b : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X) (c₂ : m ≫ₛ a = b ≫ₛ a)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M) :
    (dmModulePullback (m ≫ₛ a) hX hT).obj M ⟶ (dmModulePullback (b ≫ₛ q) hX hT).obj M :=
  (dmModulePullbackCongr hX hT c₂).hom.app M ≫
    (dmModulePullbackComp b a hT hD hX).inv.app M ≫
    (dmModulePullback b hD hT).map lin.inv ≫
    (dmModulePullbackComp b q hT hD hX).hom.app M

/-- The last factor of the other side of the cocycle law for an arbitrary map `r`. -/
private def CocycleFromRa {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (r : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M) :
    (dmModulePullback (r ≫ₛ a) hX hT).obj M ⟶ (dmModulePullback (r ≫ₛ q) hX hT).obj M :=
  (dmModulePullbackComp r a hT hD hX).inv.app M ≫
    (dmModulePullback r hD hT).map lin.inv ≫
    (dmModulePullbackComp r q hT hD hX).hom.app M

/-- The cocycle law of a linearization, written for arbitrary maps. -/
private def CocycleBody {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (m b r : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M) : Prop :=
  CocycleLeft hX hD hT m r a q c₁ lin =
    CocycleToBq hX hD hT m b a q c₂ lin ≫ (dmModulePullbackCongr hX hT c₃).hom.app M ≫
      CocycleFromRa hX hD hT r a q lin

/-- Composites of three maps with matching factors match, in categories that agree. -/
private theorem comp_three_heq {C C' : Type (u + 2)} {i : CategoryStruct.{u + 1} C}
    {i' : CategoryStruct.{u + 1} C'} (hC : C = C') (hi : HEq i i')
    {A₁ A₂ A₃ A₄ : C} {B₁ B₂ B₃ B₄ : C'}
    {f₁ : A₁ ⟶ A₂} {f₂ : A₂ ⟶ A₃} {f₃ : A₃ ⟶ A₄}
    {g₁ : B₁ ⟶ B₂} {g₂ : B₂ ⟶ B₃} {g₃ : B₃ ⟶ B₄}
    (h₁ : HEq A₁ B₁) (h₂ : HEq A₂ B₂) (h₃ : HEq A₃ B₃) (h₄ : HEq A₄ B₄)
    (k₁ : HEq f₁ g₁) (k₂ : HEq f₂ g₂) (k₃ : HEq f₃ g₃) :
    HEq (f₁ ≫ f₂ ≫ f₃) (g₁ ≫ g₂ ≫ g₃) := by
  subst hC hi h₁ h₂ h₃ h₄ k₁ k₂ k₃
  exact HEq.rfl

/-- Composites of four maps with matching factors match, in categories that agree. -/
private theorem comp_four_heq {C C' : Type (u + 2)} {i : Category.{u + 1} C}
    {i' : Category.{u + 1} C'} (hC : C = C') (hi : HEq i i')
    {A₁ A₂ A₃ A₄ A₅ : C} {B₁ B₂ B₃ B₄ B₅ : C'}
    {f₁ : A₁ ⟶ A₂} {f₂ : A₂ ⟶ A₃} {f₃ : A₃ ⟶ A₄} {f₄ : A₄ ⟶ A₅}
    {g₁ : B₁ ⟶ B₂} {g₂ : B₂ ⟶ B₃} {g₃ : B₃ ⟶ B₄} {g₄ : B₄ ⟶ B₅}
    (h₁ : HEq A₁ B₁) (h₂ : HEq A₂ B₂) (h₃ : HEq A₃ B₃) (h₄ : HEq A₄ B₄) (h₅ : HEq A₅ B₅)
    (k₁ : HEq f₁ g₁) (k₂ : HEq f₂ g₂) (k₃ : HEq f₃ g₃) (k₄ : HEq f₄ g₄) :
    HEq (f₁ ≫ f₂ ≫ f₃ ≫ f₄) (g₁ ≫ g₂ ≫ g₃ ≫ g₄) := by
  subst hC
  subst hi h₁ h₂ h₃ h₄ h₅
  subst k₁ k₂ k₃ k₄
  exact HEq.rfl

/-- Components of matching isomorphisms of functors match, in categories that agree. -/
private theorem iso_app_heq {K K' C C' : Type (u + 2)} {iK : Category.{u + 1} K}
    {iK' : Category.{u + 1} K'} {i : Category.{u + 1} C} {i' : Category.{u + 1} C'}
    (hK : K = K') (hiK : HEq iK iK') (hC : C = C') (hi : HEq i i')
    {F G : K ⥤ C} {F' G' : K' ⥤ C'} {I : F ≅ G} {I' : F' ≅ G'} {M : K} {M' : K'}
    (hF : HEq F F') (hG : HEq G G') (hI : HEq I I') (hM : HEq M M') :
    HEq (I.hom.app M) (I'.hom.app M') := by
  subst hK hC
  subst hiK hi
  subst hF hG hM
  subst hI
  exact HEq.rfl

/-- Composites of four maps with matching factors match, in categories that agree, when the first
factor is a component of an isomorphism of functors. -/
private theorem app_comp_four_heq {K K' C C' : Type (u + 2)} {iK : Category.{u + 1} K}
    {iK' : Category.{u + 1} K'} {i : Category.{u + 1} C} {i' : Category.{u + 1} C'}
    (hK : K = K') (hiK : HEq iK iK') (hC : C = C') (hi : HEq i i')
    {M : K} {M' : K'} {F G : K ⥤ C} {F' G' : K' ⥤ C'} {I : F ≅ G} {I' : F' ≅ G'}
    {A₃ A₄ A₅ : C} {B₃ B₄ B₅ : C'}
    {f₂ : G.obj M ⟶ A₃} {f₃ : A₃ ⟶ A₄} {f₄ : A₄ ⟶ A₅}
    {g₂ : G'.obj M' ⟶ B₃} {g₃ : B₃ ⟶ B₄} {g₄ : B₄ ⟶ B₅}
    (hM : HEq M M') (hF : HEq F F') (hG : HEq G G')
    (h₃ : HEq A₃ B₃) (h₄ : HEq A₄ B₄) (h₅ : HEq A₅ B₅)
    (k₁ : HEq I I') (k₂ : HEq f₂ g₂) (k₃ : HEq f₃ g₃) (k₄ : HEq f₄ g₄) :
    HEq (I.hom.app M ≫ f₂ ≫ f₃ ≫ f₄) (I'.hom.app M' ≫ g₂ ≫ g₃ ≫ g₄) := by
  subst hK hC
  subst hiK hi
  subst hM hF hG h₃ h₄ h₅
  subst k₁ k₂ k₃ k₄
  exact HEq.rfl

/-- Two equations between a map and a composite of three maps with matching terms hold at the
same time, in categories that agree, when the middle factor is a component of an isomorphism of
functors. -/
private theorem eq_comp_app_comp_iff {K K' C C' : Type (u + 2)} {iK : Category.{u + 1} K}
    {iK' : Category.{u + 1} K'} {i : Category.{u + 1} C} {i' : Category.{u + 1} C'}
    (hK : K = K') (hiK : HEq iK iK') (hC : C = C') (hi : HEq i i')
    {M : K} {M' : K'} {F G : K ⥤ C} {F' G' : K' ⥤ C'} {I : F ≅ G} {I' : F' ≅ G'}
    {A₁ A₄ : C} {B₁ B₄ : C'} {f : A₁ ⟶ A₄} {f₁ : A₁ ⟶ F.obj M} {f₃ : G.obj M ⟶ A₄}
    {g : B₁ ⟶ B₄} {g₁ : B₁ ⟶ F'.obj M'} {g₃ : G'.obj M' ⟶ B₄}
    (hM : HEq M M') (hF : HEq F F') (hG : HEq G G') (h₁ : HEq A₁ B₁) (h₄ : HEq A₄ B₄)
    (kI : HEq I I') (k : HEq f g) (k₁ : HEq f₁ g₁) (k₃ : HEq f₃ g₃) :
    f = f₁ ≫ I.hom.app M ≫ f₃ ↔ g = g₁ ≫ I'.hom.app M' ≫ g₃ := by
  subst hK hC
  subst hiK hi
  subst hM hF hG h₁ h₄
  subst kI k k₁ k₃
  exact Iff.rfl

/-- The first side of the cocycle law is its version for arbitrary maps. -/
private theorem twoTermCocycleLeft_heq {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M) :
    HEq (twoTermCocycleLeft S G hX action hProd hTriple lin)
      (CocycleLeft hX hProd hTriple action.mulWhisker action.faceDrop action.smul
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        (action.mulWhisker_snd.trans action.faceDrop_snd.symm) lin) := by
  unfold twoTermCocycleLeft CocycleLeft
  refine comp_four_heq ?hC ?hi ?h₁ ?h₂ ?h₃ ?h₄ ?h₅ ?k₁ ?k₂ ?k₃ ?k₄
  case hC => as_aux_lemma => exact rfl
  case hi => as_aux_lemma => exact HEq.rfl
  case h₁ => as_aux_lemma => exact HEq.rfl
  case h₂ => as_aux_lemma => exact HEq.rfl
  case h₃ => as_aux_lemma => exact HEq.rfl
  case h₄ => as_aux_lemma => exact HEq.rfl
  case h₅ => as_aux_lemma => exact HEq.rfl
  case k₁ => as_aux_lemma => exact HEq.rfl
  case k₂ => as_aux_lemma => exact HEq.rfl
  case k₃ => as_aux_lemma => exact HEq.rfl
  case k₄ =>
    refine iso_app_heq ?hK ?hiK ?hC ?hi ?hF ?hG ?hI ?hM
    case hK => as_aux_lemma => exact rfl
    case hiK => as_aux_lemma => exact HEq.rfl
    case hC => as_aux_lemma => exact rfl
    case hi => as_aux_lemma => exact HEq.rfl
    case hF => as_aux_lemma => exact HEq.rfl
    case hG => as_aux_lemma => exact HEq.rfl
    case hI => as_aux_lemma => exact HEq.rfl
    case hM => as_aux_lemma => exact HEq.rfl

/-- The first factor of the other side of the cocycle law is its version for arbitrary maps. -/
private theorem twoTermCocycleToBq_heq {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M) :
    HEq (twoTermCocycleToBq S G hX action hProd hTriple lin)
      (CocycleToBq hX hProd hTriple action.mulWhisker (action.assoc ≫ₛ action.actWhisker)
        action.smul (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        action.mul_smul lin) := by
  unfold twoTermCocycleToBq CocycleToBq
  refine app_comp_four_heq ?hK ?hiK ?hC ?hi ?hM ?hF ?hG ?h₃ ?h₄ ?h₅ ?k₁ ?k₂ ?k₃ ?k₄
  case hK => as_aux_lemma => exact rfl
  case hiK => as_aux_lemma => exact HEq.rfl
  case hC => as_aux_lemma => exact rfl
  case hi => as_aux_lemma => exact HEq.rfl
  case hM => as_aux_lemma => exact HEq.rfl
  case hF => as_aux_lemma => exact HEq.rfl
  case hG => as_aux_lemma => exact HEq.rfl
  case h₃ => as_aux_lemma => exact HEq.rfl
  case h₄ => as_aux_lemma => exact HEq.rfl
  case h₅ => as_aux_lemma => exact HEq.rfl
  case k₁ => as_aux_lemma => exact HEq.rfl
  case k₂ => as_aux_lemma => exact HEq.rfl
  case k₃ => as_aux_lemma => exact HEq.rfl
  case k₄ => as_aux_lemma => exact HEq.rfl

/-- The last factor of the other side of the cocycle law is its version for arbitrary maps. -/
private theorem twoTermCocycleFromRa_heq {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M) :
    HEq (twoTermCocycleFromRa S G hX action hProd hTriple lin)
      (CocycleFromRa hX hProd hTriple action.faceDrop action.smul
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) lin) := by
  unfold twoTermCocycleFromRa CocycleFromRa
  refine comp_three_heq ?hC ?hi ?h₁ ?h₂ ?h₃ ?h₄ ?k₁ ?k₂ ?k₃
  case hC => as_aux_lemma => exact rfl
  case hi => as_aux_lemma => exact HEq.rfl
  case h₁ => as_aux_lemma => exact HEq.rfl
  case h₂ => as_aux_lemma => exact HEq.rfl
  case h₃ => as_aux_lemma => exact HEq.rfl
  case h₄ => as_aux_lemma => exact HEq.rfl
  case k₁ => as_aux_lemma => exact HEq.rfl
  case k₂ => as_aux_lemma => exact HEq.rfl
  case k₃ => as_aux_lemma => exact HEq.rfl

/-- The cocycle law with the comparison of the equal middle maps replaced by a variable. -/
private theorem twoTermCocycleLaw_iff_of_eq {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M)
    (I : dmModulePullback ((action.assoc ≫ₛ action.actWhisker) ≫ₛ
        groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hTriple ≅
      dmModulePullback (action.faceDrop ≫ₛ action.smul) hX hTriple)
    (hI : dmModulePullbackCongr hX hTriple (equivariantLinearization_hbq S G action) = I) :
    twoTermCocycleLaw S G hX action hProd hTriple lin ↔
      twoTermCocycleLeft S G hX action hProd hTriple lin =
        twoTermCocycleToBq S G hX action hProd hTriple lin ≫ I.hom.app M ≫
          twoTermCocycleFromRa S G hX action hProd hTriple lin := by
  unfold twoTermCocycleLaw
  rw [hI]

/-- The cocycle law for arbitrary maps with the comparison of the equal middle maps replaced by a
variable. -/
private theorem cocycleBody_iff_of_eq {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (m b r : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M)
    (I : dmModulePullback (b ≫ₛ q) hX hT ≅ dmModulePullback (r ≫ₛ a) hX hT)
    (hI : dmModulePullbackCongr hX hT c₃ = I) :
    CocycleBody hX hD hT m b r a q c₁ c₂ c₃ lin ↔
      CocycleLeft hX hD hT m r a q c₁ lin =
        CocycleToBq hX hD hT m b a q c₂ lin ≫ I.hom.app M ≫
          CocycleFromRa hX hD hT r a q lin := by
  unfold CocycleBody
  rw [hI]

/-- The two forms of the cocycle law agree for every comparison of the middle maps. -/
private theorem cocycle_forms_iff {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M)
    (I : dmModulePullback ((action.assoc ≫ₛ action.actWhisker) ≫ₛ
        groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hTriple ≅
      dmModulePullback (action.faceDrop ≫ₛ action.smul) hX hTriple) :
    twoTermCocycleLeft S G hX action hProd hTriple lin =
        twoTermCocycleToBq S G hX action hProd hTriple lin ≫ I.hom.app M ≫
          twoTermCocycleFromRa S G hX action hProd hTriple lin ↔
    CocycleLeft hX hProd hTriple action.mulWhisker action.faceDrop action.smul
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        (action.mulWhisker_snd.trans action.faceDrop_snd.symm) lin =
      CocycleToBq hX hProd hTriple action.mulWhisker (action.assoc ≫ₛ action.actWhisker)
        action.smul (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        action.mul_smul lin ≫ I.hom.app M ≫
        CocycleFromRa hX hProd hTriple action.faceDrop action.smul
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) lin := by
  refine eq_comp_app_comp_iff ?hK ?hiK ?hC ?hi ?hM ?hF ?hG ?h₁ ?h₄ ?kI ?k ?k₁ ?k₃
  case k => as_aux_lemma => exact twoTermCocycleLeft_heq hX action hProd hTriple lin
  case k₁ => as_aux_lemma => exact twoTermCocycleToBq_heq hX action hProd hTriple lin
  case k₃ => as_aux_lemma => exact twoTermCocycleFromRa_heq hX action hProd hTriple lin
  case hK => as_aux_lemma => exact rfl
  case hiK => as_aux_lemma => exact HEq.rfl
  case hC => as_aux_lemma => exact rfl
  case hi => as_aux_lemma => exact HEq.rfl
  case hM => as_aux_lemma => exact HEq.rfl
  case hF => as_aux_lemma => exact HEq.rfl
  case hG => as_aux_lemma => exact HEq.rfl
  case h₁ => as_aux_lemma => exact HEq.rfl
  case h₄ => as_aux_lemma => exact HEq.rfl
  case kI => as_aux_lemma => exact HEq.rfl

/-- The cocycle law of a linearization is the cocycle law for the three faces, the action and
the projection. -/
private theorem twoTermCocycleLaw_iff_cocycleBody {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M) :
    twoTermCocycleLaw S G hX action hProd hTriple lin ↔
      CocycleBody hX hProd hTriple action.mulWhisker (action.assoc ≫ₛ action.actWhisker)
        action.faceDrop action.smul (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        (action.mulWhisker_snd.trans action.faceDrop_snd.symm) action.mul_smul
        (equivariantLinearization_hbq S G action) lin := by
  obtain ⟨I, hI⟩ : ∃ I, dmModulePullbackCongr hX hTriple
      (equivariantLinearization_hbq S G action) = I := ⟨_, rfl⟩
  have h₁ := twoTermCocycleLaw_iff_of_eq hX action hProd hTriple lin I hI
  have h₂ := cocycle_forms_iff hX action hProd hTriple lin I
  have h₃ := cocycleBody_iff_of_eq hX hProd hTriple action.mulWhisker
    (action.assoc ≫ₛ action.actWhisker) action.faceDrop action.smul
    (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
    (action.mulWhisker_snd.trans action.faceDrop_snd.symm) action.mul_smul
    (equivariantLinearization_hbq S G action) lin I hI
  exact h₁.trans (h₂.trans h₃.symm)

/-- The cocycle law passes along maps `k`, `k3`, with every comparison of equal maps given as a
variable together with an equation. -/
private theorem cocycle_transport_of_eq {T T' D D' X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D) (hD' : IsDeligneMumford D')
    (hT : IsDeligneMumford T) (hT' : IsDeligneMumford T')
    (k : StackInGroupoids.Hom D' D) (k3 : StackInGroupoids.Hom T' T)
    (m b r : StackInGroupoids.Hom T D) (m' b' r' : StackInGroupoids.Hom T' D')
    (a q : StackInGroupoids.Hom D X) (a' q' : StackInGroupoids.Hom D' X)
    (hs : a' = k ≫ₛ a) (hpr : q' = k ≫ₛ q) (hm : m' ≫ₛ k = k3 ≫ₛ m)
    (hb : b' ≫ₛ k = k3 ≫ₛ b) (hr : r' ≫ₛ k = k3 ≫ₛ r)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    (d₁ : m' ≫ₛ q' = r' ≫ₛ q') (d₂ : m' ≫ₛ a' = b' ≫ₛ a') (d₃ : b' ≫ₛ q' = r' ≫ₛ a')
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (I₁ : dmModulePullback (m ≫ₛ q) hX hT ≅ dmModulePullback (r ≫ₛ q) hX hT)
    (I₂ : dmModulePullback (m ≫ₛ a) hX hT ≅ dmModulePullback (b ≫ₛ a) hX hT)
    (I₃ : dmModulePullback (b ≫ₛ q) hX hT ≅ dmModulePullback (r ≫ₛ a) hX hT)
    (J₁ : dmModulePullback (m' ≫ₛ q') hX hT' ≅ dmModulePullback (r' ≫ₛ q') hX hT')
    (J₂ : dmModulePullback (m' ≫ₛ a') hX hT' ≅ dmModulePullback (b' ≫ₛ a') hX hT')
    (J₃ : dmModulePullback (b' ≫ₛ q') hX hT' ≅ dmModulePullback (r' ≫ₛ a') hX hT')
    (hI₁ : dmModulePullbackCongr hX hT c₁ = I₁) (hI₂ : dmModulePullbackCongr hX hT c₂ = I₂)
    (hI₃ : dmModulePullbackCongr hX hT c₃ = I₃) (hJ₁ : dmModulePullbackCongr hX hT' d₁ = J₁)
    (hJ₂ : dmModulePullbackCongr hX hT' d₂ = J₂) (hJ₃ : dmModulePullbackCongr hX hT' d₃ = J₃)
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M)
    (lin' : (dmModulePullback q' hX hD').obj M ≅ (dmModulePullback a' hX hD').obj M)
    (hlin : HEq lin'.inv (dmModulePullbackHom k hD' hD hX lin.inv))
    (law : (dmModulePullbackComp m a hT hD hX).inv.app M ≫
          (dmModulePullback m hD hT).map lin.inv ≫
          (dmModulePullbackComp m q hT hD hX).hom.app M ≫ I₁.hom.app M =
        (I₂.hom.app M ≫ (dmModulePullbackComp b a hT hD hX).inv.app M ≫
            (dmModulePullback b hD hT).map lin.inv ≫
            (dmModulePullbackComp b q hT hD hX).hom.app M) ≫
          I₃.hom.app M ≫ (dmModulePullbackComp r a hT hD hX).inv.app M ≫
          (dmModulePullback r hD hT).map lin.inv ≫
          (dmModulePullbackComp r q hT hD hX).hom.app M) :
    (dmModulePullbackComp m' a' hT' hD' hX).inv.app M ≫
        (dmModulePullback m' hD' hT').map lin'.inv ≫
        (dmModulePullbackComp m' q' hT' hD' hX).hom.app M ≫ J₁.hom.app M =
      (J₂.hom.app M ≫ (dmModulePullbackComp b' a' hT' hD' hX).inv.app M ≫
          (dmModulePullback b' hD' hT').map lin'.inv ≫
          (dmModulePullbackComp b' q' hT' hD' hX).hom.app M) ≫
        J₃.hom.app M ≫ (dmModulePullbackComp r' a' hT' hD' hX).inv.app M ≫
        (dmModulePullback r' hD' hT').map lin'.inv ≫
        (dmModulePullbackComp r' q' hT' hD' hX).hom.app M := by
  subst hI₁ hI₂ hI₃ hJ₁ hJ₂ hJ₃
  exact dmModulePullback_cocycleBody_transport hX hD hD' hT hT' k k3 m b r m' b' r' a q a' q'
    hs hpr hm hb hr c₁ c₂ c₃ d₁ d₂ d₃ lin lin' hlin law

/-- One side of the cocycle law, written out with the comparison of the equal maps as a
variable. -/
private theorem cocycleLeft_eq_of_eq {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (m r : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X) (c₁ : m ≫ₛ q = r ≫ₛ q)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M)
    (I₁ : dmModulePullback (m ≫ₛ q) hX hT ≅ dmModulePullback (r ≫ₛ q) hX hT)
    (hI₁ : dmModulePullbackCongr hX hT c₁ = I₁) :
    CocycleLeft hX hD hT m r a q c₁ lin =
      (dmModulePullbackComp m a hT hD hX).inv.app M ≫
        (dmModulePullback m hD hT).map lin.inv ≫
        (dmModulePullbackComp m q hT hD hX).hom.app M ≫ I₁.hom.app M := by
  unfold CocycleLeft
  refine eq_of_heq (comp_four_heq ?hC ?hi ?h₁ ?h₂ ?h₃ ?h₄ ?h₅ ?k₁ ?k₂ ?k₃ ?k₄)
  case hC => as_aux_lemma => exact rfl
  case hi => as_aux_lemma => exact HEq.rfl
  case h₁ => as_aux_lemma => exact HEq.rfl
  case h₂ => as_aux_lemma => exact HEq.rfl
  case h₃ => as_aux_lemma => exact HEq.rfl
  case h₄ => as_aux_lemma => exact HEq.rfl
  case h₅ => as_aux_lemma => exact HEq.rfl
  case k₁ => as_aux_lemma => exact HEq.rfl
  case k₂ => as_aux_lemma => exact HEq.rfl
  case k₃ => as_aux_lemma => exact HEq.rfl
  case k₄ =>
    refine iso_app_heq ?hK ?hiK ?hC ?hi ?hF ?hG ?hI ?hM
    case hK => as_aux_lemma => exact rfl
    case hiK => as_aux_lemma => exact HEq.rfl
    case hC => as_aux_lemma => exact rfl
    case hi => as_aux_lemma => exact HEq.rfl
    case hF => as_aux_lemma => exact HEq.rfl
    case hG => as_aux_lemma => exact HEq.rfl
    case hI => as_aux_lemma => exact heq_of_eq hI₁
    case hM => as_aux_lemma => exact HEq.rfl

/-- The first factor of the other side of the cocycle law, written out with the comparison of the
equal maps as a variable. -/
private theorem cocycleToBq_eq_of_eq {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (m b : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X) (c₂ : m ≫ₛ a = b ≫ₛ a)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M)
    (I₂ : dmModulePullback (m ≫ₛ a) hX hT ≅ dmModulePullback (b ≫ₛ a) hX hT)
    (hI₂ : dmModulePullbackCongr hX hT c₂ = I₂) :
    CocycleToBq hX hD hT m b a q c₂ lin =
      I₂.hom.app M ≫ (dmModulePullbackComp b a hT hD hX).inv.app M ≫
        (dmModulePullback b hD hT).map lin.inv ≫
        (dmModulePullbackComp b q hT hD hX).hom.app M := by
  unfold CocycleToBq
  refine eq_of_heq
    (app_comp_four_heq ?hK ?hiK ?hC ?hi ?hM ?hF ?hG ?h₃ ?h₄ ?h₅ ?k₁ ?k₂ ?k₃ ?k₄)
  case hK => as_aux_lemma => exact rfl
  case hiK => as_aux_lemma => exact HEq.rfl
  case hC => as_aux_lemma => exact rfl
  case hi => as_aux_lemma => exact HEq.rfl
  case hM => as_aux_lemma => exact HEq.rfl
  case hF => as_aux_lemma => exact HEq.rfl
  case hG => as_aux_lemma => exact HEq.rfl
  case h₃ => as_aux_lemma => exact HEq.rfl
  case h₄ => as_aux_lemma => exact HEq.rfl
  case h₅ => as_aux_lemma => exact HEq.rfl
  case k₂ => as_aux_lemma => exact HEq.rfl
  case k₃ => as_aux_lemma => exact HEq.rfl
  case k₄ => as_aux_lemma => exact HEq.rfl
  case k₁ => as_aux_lemma => exact heq_of_eq hI₂

/-- The last factor of the other side of the cocycle law, written out. -/
private theorem cocycleFromRa_eq {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (r : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M) :
    CocycleFromRa hX hD hT r a q lin =
      (dmModulePullbackComp r a hT hD hX).inv.app M ≫
        (dmModulePullback r hD hT).map lin.inv ≫
        (dmModulePullbackComp r q hT hD hX).hom.app M := by
  unfold CocycleFromRa
  refine eq_of_heq (comp_three_heq ?hC ?hi ?h₁ ?h₂ ?h₃ ?h₄ ?k₁ ?k₂ ?k₃)
  case hC => as_aux_lemma => exact rfl
  case hi => as_aux_lemma => exact HEq.rfl
  case h₁ => as_aux_lemma => exact HEq.rfl
  case h₂ => as_aux_lemma => exact HEq.rfl
  case h₃ => as_aux_lemma => exact HEq.rfl
  case h₄ => as_aux_lemma => exact HEq.rfl
  case k₁ => as_aux_lemma => exact HEq.rfl
  case k₂ => as_aux_lemma => exact HEq.rfl
  case k₃ => as_aux_lemma => exact HEq.rfl

/-- The cocycle law for arbitrary maps, written out with the comparisons of the equal maps as
variables. -/
private theorem cocycleBody_iff_explicit {T D X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford T) (m b r : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M)
    (I₁ : dmModulePullback (m ≫ₛ q) hX hT ≅ dmModulePullback (r ≫ₛ q) hX hT)
    (I₂ : dmModulePullback (m ≫ₛ a) hX hT ≅ dmModulePullback (b ≫ₛ a) hX hT)
    (I₃ : dmModulePullback (b ≫ₛ q) hX hT ≅ dmModulePullback (r ≫ₛ a) hX hT)
    (hI₁ : dmModulePullbackCongr hX hT c₁ = I₁) (hI₂ : dmModulePullbackCongr hX hT c₂ = I₂)
    (hI₃ : dmModulePullbackCongr hX hT c₃ = I₃) :
    CocycleBody hX hD hT m b r a q c₁ c₂ c₃ lin ↔
      (dmModulePullbackComp m a hT hD hX).inv.app M ≫
          (dmModulePullback m hD hT).map lin.inv ≫
          (dmModulePullbackComp m q hT hD hX).hom.app M ≫ I₁.hom.app M =
        (I₂.hom.app M ≫ (dmModulePullbackComp b a hT hD hX).inv.app M ≫
            (dmModulePullback b hD hT).map lin.inv ≫
            (dmModulePullbackComp b q hT hD hX).hom.app M) ≫
          I₃.hom.app M ≫ (dmModulePullbackComp r a hT hD hX).inv.app M ≫
          (dmModulePullback r hD hT).map lin.inv ≫
          (dmModulePullbackComp r q hT hD hX).hom.app M := by
  rw [cocycleBody_iff_of_eq hX hD hT m b r a q c₁ c₂ c₃ lin I₃ hI₃,
    cocycleLeft_eq_of_eq hX hD hT m r a q c₁ lin I₁ hI₁,
    cocycleToBq_eq_of_eq hX hD hT m b a q c₂ lin I₂ hI₂,
    cocycleFromRa_eq hX hD hT r a q lin]

/-- The cocycle law for arbitrary maps passes along maps `k`, `k3`. -/
private theorem cocycleBody_transport {T T' D D' X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D) (hD' : IsDeligneMumford D')
    (hT : IsDeligneMumford T) (hT' : IsDeligneMumford T')
    (k : StackInGroupoids.Hom D' D) (k3 : StackInGroupoids.Hom T' T)
    (m b r : StackInGroupoids.Hom T D) (m' b' r' : StackInGroupoids.Hom T' D')
    (a q : StackInGroupoids.Hom D X) (a' q' : StackInGroupoids.Hom D' X)
    (hs : a' = k ≫ₛ a) (hpr : q' = k ≫ₛ q) (hm : m' ≫ₛ k = k3 ≫ₛ m)
    (hb : b' ≫ₛ k = k3 ≫ₛ b) (hr : r' ≫ₛ k = k3 ≫ₛ r)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    (d₁ : m' ≫ₛ q' = r' ≫ₛ q') (d₂ : m' ≫ₛ a' = b' ≫ₛ a') (d₃ : b' ≫ₛ q' = r' ≫ₛ a')
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M)
    (lin' : (dmModulePullback q' hX hD').obj M ≅ (dmModulePullback a' hX hD').obj M)
    (hlin : HEq lin'.inv (dmModulePullbackHom k hD' hD hX lin.inv))
    (law : CocycleBody hX hD hT m b r a q c₁ c₂ c₃ lin) :
    CocycleBody hX hD' hT' m' b' r' a' q' d₁ d₂ d₃ lin' := by
  obtain ⟨I₁, hI₁⟩ : ∃ I, dmModulePullbackCongr hX hT c₁ = I := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I, dmModulePullbackCongr hX hT c₂ = I := ⟨_, rfl⟩
  obtain ⟨I₃, hI₃⟩ : ∃ I, dmModulePullbackCongr hX hT c₃ = I := ⟨_, rfl⟩
  obtain ⟨J₁, hJ₁⟩ : ∃ I, dmModulePullbackCongr hX hT' d₁ = I := ⟨_, rfl⟩
  obtain ⟨J₂, hJ₂⟩ : ∃ I, dmModulePullbackCongr hX hT' d₂ = I := ⟨_, rfl⟩
  obtain ⟨J₃, hJ₃⟩ : ∃ I, dmModulePullbackCongr hX hT' d₃ = I := ⟨_, rfl⟩
  exact (cocycleBody_iff_explicit hX hD' hT' m' b' r' a' q' d₁ d₂ d₃ lin' J₁ J₂ J₃
    hJ₁ hJ₂ hJ₃).mpr
    (cocycle_transport_of_eq hX hD hD' hT hT' k k3 m b r m' b' r' a q a' q'
      hs hpr hm hb hr c₁ c₂ c₃ d₁ d₂ d₃ I₁ I₂ I₃ J₁ J₂ J₃ hI₁ hI₂ hI₃ hJ₁ hJ₂ hJ₃
      lin lin' hlin
      ((cocycleBody_iff_explicit hX hD hT m b r a q c₁ c₂ c₃ lin I₁ I₂ I₃
        hI₁ hI₂ hI₃).mp law))

/-- The cocycle law passes to a restricted action: if `lin'` is `lin` pulled back along a map
`k` of action domains, and `k3` is a map of triple domains compatible with the three faces. -/
theorem twoTermCocycleLaw_of_pullbackHom {S : Scheme.{u}} {G G' : Over S} [GrpObj G] [GrpObj G']
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) X toBase)
    (action' : DmStackGroupAction (G := G') X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hProd' : IsDeligneMumford (groupSchemeActionProduct G' ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    (hTriple' : IsDeligneMumford (tripDom (G := G') toBase))
    (k : StackInGroupoids.Hom (groupSchemeActionProduct G' ⟨X, toBase⟩).X
      (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (k3 : StackInGroupoids.Hom (tripDom (G := G') toBase) (tripDom (G := G) toBase))
    (hs : action'.smul = k ≫ₛ action.smul)
    (hpr : groupSchemeActionProjectionPseudofunctor G' ⟨X, toBase⟩ =
      k ≫ₛ groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
    (hm : action'.mulWhisker ≫ₛ k = k3 ≫ₛ action.mulWhisker)
    (hb : (action'.assoc ≫ₛ action'.actWhisker) ≫ₛ k =
      k3 ≫ₛ (action.assoc ≫ₛ action.actWhisker))
    (hr : action'.faceDrop ≫ₛ k = k3 ≫ₛ action.faceDrop)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M)
    (lin' : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G' ⟨X, toBase⟩)
        hX hProd').obj M ≅ (dmModulePullback action'.smul hX hProd').obj M)
    (hlin : HEq lin'.inv (dmModulePullbackHom k hProd' hProd hX lin.inv))
    (law : twoTermCocycleLaw S G hX action hProd hTriple lin) :
    twoTermCocycleLaw S G' hX action' hProd' hTriple' lin' := by
  exact (twoTermCocycleLaw_iff_cocycleBody hX action' hProd' hTriple' lin').mpr
    (cocycleBody_transport hX hProd hProd' hTriple hTriple' k k3
      action.mulWhisker (action.assoc ≫ₛ action.actWhisker) action.faceDrop
      action'.mulWhisker (action'.assoc ≫ₛ action'.actWhisker) action'.faceDrop
      action.smul (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
      action'.smul (groupSchemeActionProjectionPseudofunctor G' ⟨X, toBase⟩)
      hs hpr hm hb hr
      (action.mulWhisker_snd.trans action.faceDrop_snd.symm) action.mul_smul
      (equivariantLinearization_hbq S G action)
      (action'.mulWhisker_snd.trans action'.faceDrop_snd.symm) action'.mul_smul
      (equivariantLinearization_hbq S G' action')
      lin lin' hlin ((twoTermCocycleLaw_iff_cocycleBody hX action hProd hTriple lin).mp law))

/-- The cocycle condition for functors: if three composites satisfy the cocycle equation up to the
identifications of their ends, they satisfy it with the comparisons of the equal functors. -/
private theorem cocycle_of_heq {𝒜 ℬ : Type (u + 2)} [Category.{u + 1} 𝒜] [Category.{u + 1} ℬ]
    {F₁ F₂ F₃ F₄ F₅ F₆ : 𝒜 ⥤ ℬ} (I₁ : F₂ ≅ F₆) (I₂ : F₁ ≅ F₃) (I₃ : F₄ ≅ F₅)
    {M : 𝒜} {A₁ B₁ A₂ B₂ A₃ B₃ : ℬ}
    (f₁ : F₁.obj M ⟶ A₁) (g₁ : A₁ ⟶ B₁) (h₁ : B₁ ⟶ F₂.obj M)
    (f₂ : F₃.obj M ⟶ A₂) (g₂ : A₂ ⟶ B₂) (h₂ : B₂ ⟶ F₄.obj M)
    (f₃ : F₅.obj M ⟶ A₃) (g₃ : A₃ ⟶ B₃) (h₃ : B₃ ⟶ F₆.obj M)
    (φ₁ : F₁.obj M ⟶ F₂.obj M) (φ₂ : F₃.obj M ⟶ F₄.obj M) (φ₃ : F₅.obj M ⟶ F₆.obj M)
    (k₁ : φ₁ = f₁ ≫ g₁ ≫ h₁) (k₂ : φ₂ = f₂ ≫ g₂ ≫ h₂) (k₃ : φ₃ = f₃ ≫ g₃ ≫ h₃)
    (e₁ : F₂ = F₆) (e₂ : F₁ = F₃) (e₃ : F₄ = F₅) (hI₁ : I₁ = eqToIso e₁) (hI₂ : I₂ = eqToIso e₂)
    (hI₃ : I₃ = eqToIso e₃) (e : F₄.obj M = F₅.obj M) (h : HEq φ₁ (φ₂ ≫ eqToHom e ≫ φ₃)) :
    f₁ ≫ g₁ ≫ h₁ ≫ I₁.hom.app M =
      (I₂.hom.app M ≫ f₂ ≫ g₂ ≫ h₂) ≫ I₃.hom.app M ≫ f₃ ≫ g₃ ≫ h₃ := by
  subst e₁ e₂ e₃
  subst hI₁ hI₂ hI₃ k₁ k₂ k₃
  have h' := eq_of_heq h
  rw [eqToHom_refl, Category.id_comp] at h'
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp, Category.comp_id]
  exact h'

/-- The cocycle law for arbitrary maps holds when the pull-back of the inverse along `m` is the
composite of its pull-backs along `b` and `r`, up to the identifications of the ends. -/
private theorem cocycleBody_of_pullbackHom_heq {T D X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D) (hT : IsDeligneMumford T)
    (m b r : StackInGroupoids.Hom T D) (a q : StackInGroupoids.Hom D X)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M)
    (h : HEq (dmModulePullbackHom m hT hD hX lin.inv)
      (dmModulePullbackHom b hT hD hX lin.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hT).obj M) c₃) ≫
          dmModulePullbackHom r hT hD hX lin.inv)) :
    CocycleBody hX hD hT m b r a q c₁ c₂ c₃ lin := by
  obtain ⟨I₁, hI₁⟩ : ∃ I, dmModulePullbackCongr hX hT c₁ = I := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I, dmModulePullbackCongr hX hT c₂ = I := ⟨_, rfl⟩
  obtain ⟨I₃, hI₃⟩ : ∃ I, dmModulePullbackCongr hX hT c₃ = I := ⟨_, rfl⟩
  exact (cocycleBody_iff_explicit hX hD hT m b r a q c₁ c₂ c₃ lin I₁ I₂ I₃ hI₁ hI₂ hI₃).mpr
    (cocycle_of_heq I₁ I₂ I₃ _ _ _ _ _ _ _ _ _ _ _ _
      (dmModulePullbackHom_def m hT hD hX lin.inv) (dmModulePullbackHom_def b hT hD hX lin.inv)
      (dmModulePullbackHom_def r hT hD hX lin.inv) _ _ _
      (hI₁.symm.trans (dmModulePullbackCongr_def hX hT c₁))
      (hI₂.symm.trans (dmModulePullbackCongr_def hX hT c₂))
      (hI₃.symm.trans (dmModulePullbackCongr_def hX hT c₃)) _ h)

/-- The cocycle law of a linearization holds when the pull-back of its inverse along the
multiplication face is the composite of its pull-backs along the action face and the projection
face, up to the identifications of the ends. -/
@[blueprint "dm_linearization_cocycle_law_of_pullback"]
theorem twoTermCocycleLaw_of_pullbackHom_heq {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M)
    {m b r : StackInGroupoids.Hom (tripDom (G := G) toBase)
      (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {a q : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X}
    (hm : m = action.mulWhisker) (hb : b = action.assoc ≫ₛ action.actWhisker)
    (hr : r = action.faceDrop) (ha : a = action.smul)
    (hq : q = groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) (c₃ : b ≫ₛ q = r ≫ₛ a)
    {θ : (dmModulePullback a hX hProd).obj M ⟶ (dmModulePullback q hX hProd).obj M}
    (hθ : HEq lin.inv θ)
    (h : HEq (dmModulePullbackHom m hTriple hProd hX θ)
      (dmModulePullbackHom b hTriple hProd hX θ ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hTriple).obj M) c₃) ≫
          dmModulePullbackHom r hTriple hProd hX θ)) :
    twoTermCocycleLaw S G hX action hProd hTriple lin := by
  subst hm hb hr ha hq
  cases eq_of_heq hθ
  exact (twoTermCocycleLaw_iff_cocycleBody hX action hProd hTriple lin).mpr
    (cocycleBody_of_pullbackHom_heq hX hProd hTriple _ _ _ _ _
      (action.mulWhisker_snd.trans action.faceDrop_snd.symm) action.mul_smul c₃ lin h)

private theorem cocycle_heq_of_composite {𝒜 ℬ : Type (u + 2)} [Category.{u + 1} 𝒜] [Category.{u + 1} ℬ]
    {F₁ F₂ F₃ F₄ F₅ F₆ : 𝒜 ⥤ ℬ} (I₁ : F₂ ≅ F₆) (I₂ : F₁ ≅ F₃) (I₃ : F₄ ≅ F₅)
    {M : 𝒜} {A₁ B₁ A₂ B₂ A₃ B₃ : ℬ}
    (f₁ : F₁.obj M ⟶ A₁) (g₁ : A₁ ⟶ B₁) (h₁ : B₁ ⟶ F₂.obj M)
    (f₂ : F₃.obj M ⟶ A₂) (g₂ : A₂ ⟶ B₂) (h₂ : B₂ ⟶ F₄.obj M)
    (f₃ : F₅.obj M ⟶ A₃) (g₃ : A₃ ⟶ B₃) (h₃ : B₃ ⟶ F₆.obj M)
    (φ₁ : F₁.obj M ⟶ F₂.obj M) (φ₂ : F₃.obj M ⟶ F₄.obj M) (φ₃ : F₅.obj M ⟶ F₆.obj M)
    (k₁ : φ₁ = f₁ ≫ g₁ ≫ h₁) (k₂ : φ₂ = f₂ ≫ g₂ ≫ h₂) (k₃ : φ₃ = f₃ ≫ g₃ ≫ h₃)
    (e₁ : F₂ = F₆) (e₂ : F₁ = F₃) (e₃ : F₄ = F₅) (hI₁ : I₁ = eqToIso e₁) (hI₂ : I₂ = eqToIso e₂)
    (hI₃ : I₃ = eqToIso e₃) (e : F₄.obj M = F₅.obj M)
    (h : f₁ ≫ g₁ ≫ h₁ ≫ I₁.hom.app M =
      (I₂.hom.app M ≫ f₂ ≫ g₂ ≫ h₂) ≫ I₃.hom.app M ≫ f₃ ≫ g₃ ≫ h₃) :
    HEq φ₁ (φ₂ ≫ eqToHom e ≫ φ₃) := by
  subst e₁ e₂ e₃
  subst hI₁ hI₂ hI₃ k₁ k₂ k₃
  apply heq_of_eq
  simpa only [eqToHom_refl, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp, Category.comp_id] using h

private theorem cocycleBody_pullbackHom {T D X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D) (hT : IsDeligneMumford T)
    (m b r : StackInGroupoids.Hom T D) (a q : StackInGroupoids.Hom D X)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M)
    (h : CocycleBody hX hD hT m b r a q c₁ c₂ c₃ lin) :
    HEq (dmModulePullbackHom m hT hD hX lin.inv)
      (dmModulePullbackHom b hT hD hX lin.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hT).obj M) c₃) ≫
          dmModulePullbackHom r hT hD hX lin.inv) := by
  obtain ⟨I₁, hI₁⟩ : ∃ I, dmModulePullbackCongr hX hT c₁ = I := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I, dmModulePullbackCongr hX hT c₂ = I := ⟨_, rfl⟩
  obtain ⟨I₃, hI₃⟩ : ∃ I, dmModulePullbackCongr hX hT c₃ = I := ⟨_, rfl⟩
  exact cocycle_heq_of_composite I₁ I₂ I₃ _ _ _ _ _ _ _ _ _ _ _ _
      (dmModulePullbackHom_def m hT hD hX lin.inv) (dmModulePullbackHom_def b hT hD hX lin.inv)
      (dmModulePullbackHom_def r hT hD hX lin.inv) _ _ _
      (hI₁.symm.trans (dmModulePullbackCongr_def hX hT c₁))
      (hI₂.symm.trans (dmModulePullbackCongr_def hX hT c₂))
      (hI₃.symm.trans (dmModulePullbackCongr_def hX hT c₃)) _
    ((cocycleBody_iff_explicit hX hD hT m b r a q c₁ c₂ c₃ lin I₁ I₂ I₃ hI₁ hI₂ hI₃).mp h)

/-- Express the cocycle law as a comparison of pulled-back morphisms. -/
theorem twoTermCocycleLaw_pullbackHom {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        hX hProd).obj M ≅ (dmModulePullback action.smul hX hProd).obj M)
    {m b r : StackInGroupoids.Hom (tripDom (G := G) toBase)
      (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {a q : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X}
    (hm : m = action.mulWhisker) (hb : b = action.assoc ≫ₛ action.actWhisker)
    (hr : r = action.faceDrop) (ha : a = action.smul)
    (hq : q = groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) (c₃ : b ≫ₛ q = r ≫ₛ a)
    {θ : (dmModulePullback a hX hProd).obj M ⟶ (dmModulePullback q hX hProd).obj M}
    (hθ : HEq lin.inv θ)
    (h : twoTermCocycleLaw S G hX action hProd hTriple lin) :
    HEq (dmModulePullbackHom m hTriple hProd hX θ)
      (dmModulePullbackHom b hTriple hProd hX θ ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hTriple).obj M) c₃) ≫
          dmModulePullbackHom r hTriple hProd hX θ) := by
  subst hm hb hr ha hq
  cases eq_of_heq hθ
  exact cocycleBody_pullbackHom hX hProd hTriple _ _ _ _ _
    (action.mulWhisker_snd.trans action.faceDrop_snd.symm) action.mul_smul c₃ lin
    ((twoTermCocycleLaw_iff_cocycleBody hX action hProd hTriple lin).mp h)

end HodgeAtoms
