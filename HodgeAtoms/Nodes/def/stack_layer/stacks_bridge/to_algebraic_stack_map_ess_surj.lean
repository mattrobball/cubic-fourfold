module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_stack
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_local_lift
import StacksFrontier.CategoryTheory.Sites.Stack.LiftGluing
import StacksFrontier.Deformation.Artin.FormalObject.OfPredeformation
import StacksFrontier.CategoryTheory.FibredOneMorphism
import StacksFrontier.CategoryTheory.FiberedInGroupoids.LocallyGroupoid
import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.GlobalFunctionsAtlas
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import StacksFrontier.AlgebraicGeometry.Quot.PolarizedFamiliesForget
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- The value of a morphism out of the stack of `U` at `h : T ⟶ U`, as an object of the
big fppf total category. -/
private def psiBigObj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (𝒴 : StackOver S) {U : Scheme.{u}} (sU : U ⟶ S)
    (ψ : (schemeStack U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψ : ∀ (T : Scheme.{u}) (h : T ⟶ U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩)) = h ≫ sU)
    {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ U) :
    ToBigFppfObj B S hS 𝒴 :=
  { base := Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ sU)
    fiber := (ψ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩)
    str_eq := hψ T h }

/-- Pullback of a `ψ`-value along `f : T' ⟶ T` as a morphism of big fppf total
categories. -/
private def psiBigHomF (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (𝒴 : StackOver S) {U : Scheme.{u}} (sU : U ⟶ S)
    (ψ : (schemeStack U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψ : ∀ (T : Scheme.{u}) (h : T ⟶ U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩)) = h ≫ sU)
    {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
    (h : T ⟶ U) :
    psiBigObj B hS 𝒴 sU ψ hψ hT' (f ≫ h) ⟶ psiBigObj B hS 𝒴 sU ψ hψ hT h :=
  show ToBigFppfHom _ _ from (by
    exact
      { base := Over.homMk (ObjectProperty.homMk f) (by
          show ObjectProperty.homMk f ≫ (ObjectProperty.homMk (h ≫ sU) : B.obj hT ⟶ B.obj hS) =
            (ObjectProperty.homMk ((f ≫ h) ≫ sU) : B.obj hT' ⟶ B.obj hS)
          rw [Category.assoc]
          rfl)
        fiber := eqToHom (congrArg ((ψ.app (.mk (op T'))).toFunctor.obj)
          (show (show ULift.{u + 1} (Discrete (T' ⟶ U)) from ⟨⟨f ≫ h⟩⟩) =
            ((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩) from
            (show ((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩) = (show ULift.{u + 1} (Discrete (T' ⟶ U)) from ⟨⟨f ≫ h⟩⟩) from HodgeAtoms.Stack.pt_injective rfl).symm)) ≫
        (Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).hom.app _ })

/-- A descent identification of `ψ`-values over `T` as a morphism of big fppf total
categories over the identity. -/
private def thetaBigHom (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (𝒴 : StackOver S) {U : Scheme.{u}} (sU : U ⟶ S)
    (ψ : (schemeStack U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψ : ∀ (T : Scheme.{u}) (h : T ⟶ U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩)) = h ≫ sU)
    {T : Scheme.{u}} (hT : B.Contains T) {a b : T ⟶ U}
    (θe : (ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨a⟩⟩) ≅
      (ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨b⟩⟩)) :
    psiBigObj B hS 𝒴 sU ψ hψ hT a ⟶ psiBigObj B hS 𝒴 sU ψ hψ hT b :=
  show ToBigFppfHom _ _ from (by
    exact ⟨Over.homMk (𝟙 (B.obj hT)) (by
        show 𝟙 (B.obj hT) ≫ (ObjectProperty.homMk (b ≫ sU) : B.obj hT ⟶ B.obj hS) =
          (ObjectProperty.homMk (a ≫ sU) : B.obj hT ⟶ B.obj hS)
        rw [Category.id_comp]
        congr 1
        exact (hψ T b).symm.trans
          ((str_eq_of_hom 𝒴 θe.hom).symm.trans (hψ T a))),
      θe.hom ≫
        (Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).inv.app _⟩)

/-- The atlas point `h : T ⟶ A.U` as an object of the big fppf total category of `𝒳`. -/
private def atlasBigObj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U) :
    ToBigFppfObj B S hS 𝒳 :=
  psiBigObj B hS 𝒳 (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A) hT h

/-- An isomorphism of atlas points over `T` as a morphism of big fppf total categories
over the identity. -/
private def atlasBigMorphE (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    {T : Scheme.{u}} (hT : B.Contains T) {a b : T ⟶ A.U}
    (e : (A.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨a⟩⟩) ≅
      (A.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨b⟩⟩)) :
    atlasBigObj B hS 𝒳 A hT a ⟶ atlasBigObj B hS 𝒳 A hT b :=
  thetaBigHom B hS 𝒳 (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A) hT e

/-- Pullback of an atlas point along `f : T' ⟶ T` as a morphism of big fppf total
categories. -/
private def atlasBigMorphF (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
    (h : T ⟶ A.U) :
    atlasBigObj B hS 𝒳 A hT' (f ≫ h) ⟶ atlasBigObj B hS 𝒳 A hT h :=
  psiBigHomF B hS 𝒳 (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A) f hT' hT h

/-- The identity functor from the big fppf total category of `𝒳` to the total category of
its restricted algebraic stack (the two categories are equal, but the equality is not
definitional through the sealed `toAlgebraicStack`). -/
private noncomputable def toAlgBigCat (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U) :
    ToBigFppfObj B S hS 𝒳 ⥤ (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA).val.val.obj := by
  have hval : (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA).val =
      toCatFiberedInGroupoids B S hS 𝒳 :=
    congrArg Subtype.val (toAlgebraicStack_eq B S hS 𝒳 h𝒳 hA)
  rw [hval, toCatFiberedInGroupoids_val]
  exact 𝟭 _

/-- The identity functor back from the total category of the restricted algebraic stack of
`𝒳` to its big fppf total category. -/
private noncomputable def fromAlgBigCat (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U) :
    (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA).val.val.obj ⥤ ToBigFppfObj B S hS 𝒳 := by
  have hval : (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA).val =
      toCatFiberedInGroupoids B S hS 𝒳 :=
    congrArg Subtype.val (toAlgebraicStack_eq B S hS 𝒳 h𝒳 hA)
  rw [hval]
  exact toCatFiberedInGroupoidsToObj B S hS 𝒳

/-- The transported functor of a restricted morphism still commutes with the projection. -/
private theorem transportedHom_comp_proj
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY) :
    (toAlgBigCat B S hS 𝒳 h𝒳 hAX ⋙ g.hom.hom.toFunctor ⋙
        fromAlgBigCat B S hS 𝒴 h𝒴 hAY) ⋙ toBigFppfProj B S hS 𝒴 =
      toBigFppfProj B S hS 𝒳 := by
  have to_proj : toAlgBigCat B S hS 𝒳 h𝒳 hAX ⋙
      (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX).val.val.p =
      toBigFppfProj B S hS 𝒳 := by
    have cast_comp (C D : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)) (e : C = D)
        (F : ToBigFppfObj B S hS 𝒳 ⥤ C.obj) :
        (cast (congrArg (fun E : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS) =>
          ToBigFppfObj B S hS 𝒳 ⥤ E.obj) e) F) ⋙ D.p = F ⋙ C.p := by
      cases e
      rfl
    have hval : (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX).val.val =
        (toCatFiberedInGroupoids B S hS 𝒳).val :=
      congrArg Subtype.val (congrArg Subtype.val (toAlgebraicStack_eq B S hS 𝒳 h𝒳 hAX))
    unfold toAlgBigCat
    exact (cast_comp _ _ hval.symm _).trans
      ((cast_comp _ _ (toCatFiberedInGroupoids_val B S hS 𝒳).symm
        (𝟭 (ToBigFppfObj B S hS 𝒳))).trans (Functor.id_comp _))
  have from_proj : fromAlgBigCat B S hS 𝒴 h𝒴 hAY ⋙ toBigFppfProj B S hS 𝒴 =
      (toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY).val.val.p := by
    have cast_comp (C D : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)) (e : C = D)
        (F : C.obj ⥤ ToBigFppfObj B S hS 𝒴)
        (hF : F ⋙ toBigFppfProj B S hS 𝒴 = C.p) :
        (cast (congrArg (fun E : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS) =>
          E.obj ⥤ ToBigFppfObj B S hS 𝒴) e) F) ⋙ toBigFppfProj B S hS 𝒴 = D.p := by
      cases e
      exact hF
    have hval : (toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY).val.val =
        (toCatFiberedInGroupoids B S hS 𝒴).val :=
      congrArg Subtype.val (congrArg Subtype.val (toAlgebraicStack_eq B S hS 𝒴 h𝒴 hAY))
    unfold fromAlgBigCat
    exact cast_comp _ _ hval.symm _ (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒴)
  rw [Functor.assoc, Functor.assoc, from_proj, g.hom.hom.w, to_proj]

/-- The value at an atlas point of a 1-morphism `g` of restricted stacks, as an object of the
big fppf total category of `𝒴`. -/
private noncomputable def gAtlasBigObj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY)
    {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U) :
    ToBigFppfObj B S hS 𝒴 :=
  (fromAlgBigCat B S hS 𝒴 h𝒴 hAY).obj
    (g.hom.hom.obj ((toAlgBigCat B S hS 𝒳 h𝒳 hAX).obj (atlasBigObj B hS 𝒳 A hT h)))

/-- Pullback of an atlas point, mapped by `g`, as a morphism of big fppf total categories. -/
private noncomputable def gAtlasBigMorphF (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY)
    {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
    (h : T ⟶ A.U) :
    gAtlasBigObj B S hS h𝒳 h𝒴 hAX hAY A hAU g hT' (f ≫ h) ⟶
      gAtlasBigObj B S hS h𝒳 h𝒴 hAX hAY A hAU g hT h :=
  (fromAlgBigCat B S hS 𝒴 h𝒴 hAY).map (g.hom.hom.map
    ((toAlgBigCat B S hS 𝒳 h𝒳 hAX).map (atlasBigMorphF B hS 𝒳 A f hT' hT h)))

/-- An isomorphism of atlas points, mapped by `g`, as a morphism of big fppf total
categories. -/
private noncomputable def gAtlasBigMorphE (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY)
    {T : Scheme.{u}} (hT : B.Contains T) {a b : T ⟶ A.U}
    (e : (A.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨a⟩⟩) ≅
      (A.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨b⟩⟩)) :
    gAtlasBigObj B S hS h𝒳 h𝒴 hAX hAY A hAU g hT a ⟶
      gAtlasBigObj B S hS h𝒳 h𝒴 hAX hAY A hAU g hT b :=
  (fromAlgBigCat B S hS 𝒴 h𝒴 hAY).map (g.hom.hom.map
    ((toAlgBigCat B S hS 𝒳 h𝒳 hAX).map (atlasBigMorphE B hS 𝒳 A hT e)))

/-- The morphism `ψ` from the universal atlas point (step of D2): the fibre of `g` at the
identity atlas point over `A.U`, transported to an object `β` of `𝒴` over `A.U`, defines by
point pullback (`pointTrans`) a morphism `ψ : h_(A.U) ⟶ 𝒴` over all schemes whose value at
`h : T ⟶ A.U` is the pullback of `β` along `h`, and whose structure map is `h ≫ atlasStr`. -/
private theorem exists_psi_pointTrans
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩ ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY) :
    ∃ (β : 𝒴.X.toSchPseudofunctor.obj (.mk (op A.U)))
      (hbase : (gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hAU
          (𝟙 A.U)).base.left.obj = A.U)
      (_hβ : β = Eq.mpr (congrArg (fun X : Scheme.{u} =>
          ↑(𝒴.X.toSchPseudofunctor.obj (.mk (op X)))) hbase).symm
        (gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hAU (𝟙 A.U)).fiber)
      (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
      (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
        𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A),
      ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
        (ψ.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩) =
          (𝒴.X.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj β := by
  have hcast_p : ∀ {C D : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)} (e : C = D)
      (x : C.obj),
      D.p.obj (cast (congrArg (fun W : BasedCategory.{u, u + 1}
        (Stacks.AlgebraicGeometry.BigFppfOver B S hS) => W.obj) e) x) = C.p.obj x := by
    intro C D e x
    cases e
    rfl
  have hcastF : ∀ {C D : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)} (e : C = D)
      (F : C.obj ⥤ ToBigFppfObj B S hS 𝒴) (z : D.obj),
      ((cast (congrArg (fun W : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS) =>
        W.obj ⥤ ToBigFppfObj B S hS 𝒴) e) F).obj z).base =
      (cast (congrArg (fun W : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS) =>
        W.obj ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS) e) (F ⋙ toBigFppfProj B S hS 𝒴)).obj z := by
    intro C D e F z
    cases e
    simp [toBigFppfProj_obj]
  have hcastFobj : ∀ {C D : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)} (e : C = D)
      {P : Type (u + 1)} [Category P] (G : C.obj ⥤ P) (z : D.obj),
      ((cast (congrArg (fun W : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS) =>
        W.obj ⥤ P) e) G).obj z) =
      G.obj (cast (congrArg (fun W : BasedCategory.{u, u + 1}
        (Stacks.AlgebraicGeometry.BigFppfOver B S hS) => W.obj) e.symm) z) := by
    intro C D e P _ G z
    cases e
    rfl
  have hcastG : ∀ {C D : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)} (e : C = D)
      (F : ToBigFppfObj B S hS 𝒳 ⥤ C.obj) (a : ToBigFppfObj B S hS 𝒳),
      D.p.obj ((cast (congrArg (fun W : BasedCategory.{u, u + 1}
        (Stacks.AlgebraicGeometry.BigFppfOver B S hS) => ToBigFppfObj B S hS 𝒳 ⥤ W.obj) e) F).obj a) =
      C.p.obj (F.obj a) := by
    intro C D e F a
    cases e
    rfl
  have hval𝒴 : (toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY).val.val =
      (toCatFiberedInGroupoids B S hS 𝒴).val :=
    congrArg Subtype.val (congrArg Subtype.val (toAlgebraicStack_eq B S hS 𝒴 h𝒴 hAY))
  have hval𝒳 : (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).val.val =
      (toCatFiberedInGroupoids B S hS 𝒳).val :=
    congrArg Subtype.val (congrArg Subtype.val
      (toAlgebraicStack_eq B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩))
  have hfrom : ∀ z, ((fromAlgBigCat B S hS 𝒴 h𝒴 hAY).obj z).base =
      (toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY).val.val.p.obj z := by
    intro z
    calc ((fromAlgBigCat B S hS 𝒴 h𝒴 hAY).obj z).base
        = (cast (congrArg (fun W : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS) =>
            W.obj ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS) hval𝒴.symm)
            (toCatFiberedInGroupoidsToObj B S hS 𝒴 ⋙
              toBigFppfProj B S hS 𝒴)).obj z :=
          hcastF hval𝒴.symm (toCatFiberedInGroupoidsToObj B S hS 𝒴) z
      _ = (toCatFiberedInGroupoids B S hS 𝒴).val.p.obj
            (cast (congrArg (fun W : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS) =>
              W.obj) hval𝒴) z) := by
          rw [hcastFobj hval𝒴.symm _ z, toCatFiberedInGroupoidsToObj_comp_proj]
      _ = (toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY).val.val.p.obj z :=
          hcast_p hval𝒴 z
  have htoAlg : ∀ a : ToBigFppfObj B S hS 𝒳,
      (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).val.val.p.obj
        ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).obj a) = a.base := by
    intro a
    simp only [toAlgBigCat]
    exact (hcastG hval𝒳.symm _ a).trans
      ((hcastG (toCatFiberedInGroupoids_val B S hS 𝒳).symm
        (𝟭 (ToBigFppfObj B S hS 𝒳)) a).trans (toBigFppfProj_obj B S hS 𝒳 a))
  have hbase : (gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hAU
      (𝟙 A.U)).base.left.obj = A.U := by
    have hw : (toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY).val.val.p.obj
        (g.hom.hom.obj ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).obj
          (atlasBigObj B hS 𝒳 A hAU (𝟙 A.U)))) =
        (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).val.val.p.obj
          ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).obj
            (atlasBigObj B hS 𝒳 A hAU (𝟙 A.U))) :=
      g.hom.hom.w_obj _
    calc (gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hAU
          (𝟙 A.U)).base.left.obj
        = ((toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY).val.val.p.obj
            (g.hom.hom.obj ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).obj
              (atlasBigObj B hS 𝒳 A hAU (𝟙 A.U))))).left.obj :=
          congrArg (fun X : Stacks.AlgebraicGeometry.BigFppfOver B S hS => X.left.obj) (hfrom _)
      _ = ((toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).val.val.p.obj
            ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).obj
              (atlasBigObj B hS 𝒳 A hAU (𝟙 A.U)))).left.obj :=
          congrArg (fun X : Stacks.AlgebraicGeometry.BigFppfOver B S hS => X.left.obj) hw
      _ = (atlasBigObj B hS 𝒳 A hAU (𝟙 A.U)).base.left.obj :=
          congrArg (fun X : Stacks.AlgebraicGeometry.BigFppfOver B S hS => X.left.obj) (htoAlg _)
      _ = A.U := rfl
  let β0 : 𝒴.X.toSchPseudofunctor.obj (.mk (op A.U)) :=
    Eq.mpr (congrArg (fun X : Scheme.{u} =>
      (↑(𝒴.X.toSchPseudofunctor.obj (.mk (op X))) : Type (u + 1))) hbase).symm
    (gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hAU
      (𝟙 A.U)).fiber
  have hw2 : (toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY).val.val.p.obj
      (g.hom.hom.obj ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).obj
        (atlasBigObj B hS 𝒳 A hAU (𝟙 A.U)))) =
      (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).val.val.p.obj
        ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).obj
          (atlasBigObj B hS 𝒳 A hAU (𝟙 A.U))) :=
    g.hom.hom.w_obj _
  have hbaseObj : (gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hAU
      (𝟙 A.U)).base = Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝟙 A.U ≫ 𝒳.atlasStr A) :=
    calc (gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hAU
          (𝟙 A.U)).base
        = (toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY).val.val.p.obj
            (g.hom.hom.obj ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).obj
              (atlasBigObj B hS 𝒳 A hAU (𝟙 A.U)))) := hfrom _
      _ = (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).val.val.p.obj
            ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).obj
              (atlasBigObj B hS 𝒳 A hAU (𝟙 A.U))) := hw2
      _ = (atlasBigObj B hS 𝒳 A hAU (𝟙 A.U)).base := htoAlg _
      _ = Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝟙 A.U ≫ 𝒳.atlasStr A) := rfl
  have hstrβ : 𝒴.str β0 = 𝒳.atlasStr A := by
    have h1 : ∀ {X Y : Scheme.{u}} (e : X = Y)
        (x : 𝒴.X.toSchPseudofunctor.obj (.mk (op X))),
        𝒴.str (cast (congrArg (fun Z : Scheme.{u} =>
          (↑(𝒴.X.toSchPseudofunctor.obj (.mk (op Z))) : Type (u + 1))) e) x) =
        cast (congrArg (fun Z : Scheme.{u} => (Z ⟶ S)) e) (𝒴.str x) := by
      intro X Y e x
      cases e
      rfl
    have h3 : ∀ {X Y : Scheme.{u}} (e : X = Y) (m : X ⟶ S),
        cast (congrArg (fun Z : Scheme.{u} => (Z ⟶ S)) e) m =
          eqToHom e.symm ≫ m := by
      intro X Y e m
      cases e
      simp
    have key3 : ∀ (X : Stacks.AlgebraicGeometry.BigFppfOver B S hS),
        X = Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝟙 A.U ≫ 𝒳.atlasStr A) →
        ∀ (e : X.left.obj = A.U), eqToHom e.symm ≫ X.hom.hom = 𝒳.atlasStr A := by
      intro X hX e
      cases hX
      simp [Stacks.AlgebraicGeometry.siteObject]
    show 𝒴.str (cast (congrArg (fun Z : Scheme.{u} =>
      (↑(𝒴.X.toSchPseudofunctor.obj (.mk (op Z))) : Type (u + 1))) hbase)
      (gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hAU
        (𝟙 A.U)).fiber) = 𝒳.atlasStr A
    rw [h1 hbase (gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hAU
      (𝟙 A.U)).fiber, (gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hAU
      (𝟙 A.U)).str_eq, h3 hbase]
    exact key3 _ hbaseObj hbase
  let ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} 𝒴.X.toSchPseudofunctor A.U β0
  have hψchar (T : Scheme.{u}) (h : T ⟶ A.U) :
      (ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩) =
      (𝒴.X.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj β0 := by
    dsimp only [ψ]
    rw [Pseudofunctor.yonedaPullbackObj_app]
    exact Pseudofunctor.yonedaPullbackApp_toFunctor_obj
      𝒴.X.toSchPseudofunctor A.U β0 (.mk (op T))
      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)
  refine ⟨β0, hbase, rfl, ψ, ?_, hψchar⟩
  intro T h
  rw [hψchar T h, str_pullback, hstrβ]

/-- Pullbacks of point values compose with their maps to the universal point. -/
private theorem psiBigHomF_comp_to_universal
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    {𝒳 : StackOver S} (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U)
    {𝒵 : StackOver S}
    (τ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒵.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒵.str ((τ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
    {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
    (h : T ⟶ A.U) :
    psiBigHomF B hS 𝒵 (𝒳.atlasStr A) τ hτ f hT' hT h ≫
        eqToHom (congrArg (psiBigObj B hS 𝒵 (𝒳.atlasStr A) τ hτ hT) (Category.comp_id h).symm) ≫
        psiBigHomF B hS 𝒵 (𝒳.atlasStr A) τ hτ h hT hAU (𝟙 A.U) =
      eqToHom (congrArg (psiBigObj B hS 𝒵 (𝒳.atlasStr A) τ hτ hT')
          (Category.comp_id (f ≫ h)).symm) ≫
        psiBigHomF B hS 𝒵 (𝒳.atlasStr A) τ hτ (f ≫ h) hT' hAU (𝟙 A.U) := by
  have hCG_inj : ∀ {a b : ToBigFppfObj B S hS 𝒵} {u v : a ⟶ b},
      (toCoGroth B S hS 𝒵).map u = (toCoGroth B S hS 𝒵).map v → u = v := by
    intro a b u v huv
    rw [toCoGroth_def] at huv
    have hb : (show ToBigFppfHom a b from u).base = (show ToBigFppfHom a b from v).base := by
      ext
      exact congrArg Pseudofunctor.CoGrothendieck.Hom.base huv
    exact ToBigFppfHom.ext hb (Pseudofunctor.CoGrothendieck.Hom.congr huv)
  apply hCG_inj
  rw [(toCoGroth B S hS 𝒵).map_comp, (toCoGroth B S hS 𝒵).map_comp,
    (toCoGroth B S hS 𝒵).map_comp, toCoGroth_def]
  let ptS : ∀ {W : Scheme.{u}} (k : W ⟶ A.U),
      Pseudofunctor.CoGrothendieck (schemeStack A.U).toSchPseudofunctor :=
    fun {W} k => ⟨W, show ULift.{u + 1} (Discrete (W ⟶ A.U)) from ⟨⟨k⟩⟩⟩
  let mkZ : ∀ {W₁ W₂ : Scheme.{u}} {x₁ x₂} (u : W₁ ⟶ W₂)
      (f : x₁ ⟶ (𝒵.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj x₂),
      (⟨W₁, x₁⟩ : Pseudofunctor.CoGrothendieck 𝒵.X.toSchPseudofunctor) ⟶
        ⟨W₂, x₂⟩ := fun u f => ⟨u, f⟩
  let mkS : ∀ {W₁ W₂ : Scheme.{u}} (u : W₁ ⟶ W₂) (k : W₂ ⟶ A.U),
      ptS (u ≫ k) ⟶ ptS k :=
    fun {W₁ W₂} u k =>
      ⟨u, eqToHom (show (ptS (u ≫ k)).fiber =
        ((schemeStack A.U).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj (ptS k).fiber from
        (show ((schemeStack A.U).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj (ptS k).fiber =
            (ptS (u ≫ k)).fiber from
          HodgeAtoms.Stack.pt_injective rfl).symm)⟩
  have hF_eq : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
      {x y : C} (e : x = y), F.map (eqToHom e) = eqToHom (congrArg F.obj e) := by
    intro C D _ _ F x y e; cases e; simp
  have hmap_psi : ∀ {W₁ W₂ : Scheme.{u}} (u : W₁ ⟶ W₂) (hW₁ : B.Contains W₁)
      (hW₂ : B.Contains W₂) (k : W₂ ⟶ A.U),
      mkZ (psiBigHomF B hS 𝒵 (𝒳.atlasStr A) τ hτ u hW₁ hW₂ k).base.left.hom
        (psiBigHomF B hS 𝒵 (𝒳.atlasStr A) τ hτ u hW₁ hW₂ k).fiber =
        (Pseudofunctor.CoGrothendieck.map τ).map (mkS u k) := by
    intro W₁ W₂ u hW₁ hW₂ k
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    let hpt : (ptS (u ≫ k)).fiber =
        ((schemeStack A.U).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj (ptS k).fiber :=
      (show ((schemeStack A.U).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj (ptS k).fiber =
          (ptS (u ≫ k)).fiber from
        HodgeAtoms.Stack.pt_injective rfl).symm
    change (psiBigHomF B hS 𝒵 (𝒳.atlasStr A) τ hτ u hW₁ hW₂ k).fiber =
      ((τ.app (.mk (op W₁))).toFunctor.map (eqToHom hpt) ≫
        (τ.naturality u.op.toLoc).hom.toNatTrans.app (ptS k).fiber) ≫ eqToHom rfl
    rw [eqToHom_refl, Category.comp_id, hF_eq]
    rfl
  have hmap_eq : ∀ {W : Scheme.{u}} (hW : B.Contains W) {k₁ k₂ : W ⟶ A.U} (hk : k₁ = k₂),
      mkZ (eqToHom (congrArg (psiBigObj B hS 𝒵 (𝒳.atlasStr A) τ hτ hW) hk)).base.left.hom
        (eqToHom (congrArg (psiBigObj B hS 𝒵 (𝒳.atlasStr A) τ hτ hW) hk)).fiber =
      (Pseudofunctor.CoGrothendieck.map τ).map (eqToHom (congrArg ptS hk)) := by
    intro W hW k₁ k₂ hk
    cases hk
    rw [eqToHom_refl, eqToHom_refl, (Pseudofunctor.CoGrothendieck.map τ).map_id]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change (show ToBigFppfHom _ _ from
      𝟙 (psiBigObj B hS 𝒵 (𝒳.atlasStr A) τ hτ hW k₁)).fiber = _ ≫ eqToHom rfl
    erw [eqToHom_refl, Category.comp_id]
    exact toBigFppfObj_id_fiber B S hS (psiBigObj B hS 𝒵 (𝒳.atlasStr A) τ hτ hW k₁)
  dsimp only
  change mkZ _ _ ≫ mkZ _ _ ≫ mkZ _ _ = mkZ _ _ ≫ mkZ _ _
  rw [hmap_psi f hT' hT h, hmap_psi h hT hAU (𝟙 A.U), hmap_psi (f ≫ h) hT' hAU (𝟙 A.U),
    hmap_eq hT (Category.comp_id h).symm, hmap_eq hT' (Category.comp_id (f ≫ h)).symm]
  erw [← (Pseudofunctor.CoGrothendieck.map τ).map_comp,
    ← (Pseudofunctor.CoGrothendieck.map τ).map_comp,
    ← (Pseudofunctor.CoGrothendieck.map τ).map_comp]
  refine congrArg (Pseudofunctor.CoGrothendieck.map τ).map ?_
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_
    ((instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (yoneda.obj A.U) _ _).elim _ _)
  have hbase_eq : ∀ {W : Scheme.{u}} {k₁ k₂ : W ⟶ A.U} (hk : k₁ = k₂),
      (eqToHom (congrArg ptS hk)).base = 𝟙 W := by
    intro W k₁ k₂ hk; cases hk; rfl
  simp only [hbase_eq, mkS, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
  erw [Category.id_comp, Category.id_comp]

/-- The coherent comparison `γ` from the point-pullback description of `ψ` (step of D2):
given `ψ` whose value at `h : T ⟶ A.U` is the pullback of the transported universal fibre
`β`, the cartesian property of `g` comparing `ψ` with `g` on atlas points over schemes of
`B` exists and is natural in base change. -/
private theorem exists_gamma_of_psi_char
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩ ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY)
    (β : 𝒴.X.toSchPseudofunctor.obj (.mk (op A.U)))
    (hbase : (gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hAU
        (𝟙 A.U)).base.left.obj = A.U)
    (_hβ : β = Eq.mpr (congrArg (fun X : Scheme.{u} =>
        ↑(𝒴.X.toSchPseudofunctor.obj (.mk (op X)))) hbase).symm
      (gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hAU (𝟙 A.U)).fiber)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
    (hψchar : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      (ψ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩) =
        (𝒴.X.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj β) :
    ∃ (γ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
        psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h ≅
          gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT h),
      (∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
        (h : T ⟶ A.U),
        psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h ≫ (γ hT h).hom =
          (γ hT' (f ≫ h)).hom ≫
            gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h) ∧
      ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
        (toBigFppfProj B S hS 𝒴).IsHomLift
          (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (γ hT h).hom := by
  have hproj := transportedHom_comp_proj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY g
  have hgobj : ∀ a : ToBigFppfObj B S hS 𝒳,
      ((fromAlgBigCat B S hS 𝒴 h𝒴 hAY).obj
        (g.hom.hom.obj ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).obj a))).base = a.base :=
    fun a => (toBigFppfProj_obj B S hS 𝒴 _).symm.trans
      ((Functor.congr_obj hproj a).trans (toBigFppfProj_obj B S hS 𝒳 a))
  have hgmap : ∀ {a b : ToBigFppfObj B S hS 𝒳} (m : a ⟶ b),
      ((fromAlgBigCat B S hS 𝒴 h𝒴 hAY).map
        (g.hom.hom.map ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).map m))).base =
        eqToHom (hgobj a) ≫ m.base ≫ eqToHom (hgobj b).symm := by
    intro a b m
    have hm := Functor.congr_hom hproj m
    simp only [Functor.comp_map, toBigFppfProj_map] at hm
    simpa [Category.assoc] using
      congrArg (fun k => eqToHom (toBigFppfProj_obj B S hS 𝒴 _).symm ≫
        k ≫ eqToHom (toBigFppfProj_obj B S hS 𝒴 _)) hm
  have hgLift : ∀ {a b : ToBigFppfObj B S hS 𝒳} (m : a ⟶ b),
      (toBigFppfProj B S hS 𝒴).IsHomLift m.base
        ((fromAlgBigCat B S hS 𝒴 h𝒴 hAY).map
          (g.hom.hom.map ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).map m))) :=
    fun {a b} m => IsHomLift.of_fac' _ _ _
      ((toBigFppfProj_obj B S hS 𝒴 _).trans (hgobj a))
      ((toBigFppfProj_obj B S hS 𝒴 _).trans (hgobj b))
      (by rw [toBigFppfProj_map, hgmap]; simp [Category.assoc])
  have hpsiLift : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      (h : T ⟶ A.U),
      (toBigFppfProj B S hS 𝒴).IsHomLift
        (atlasBigMorphF B hS 𝒳 A f hT' hT h).base
        (psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h) :=
    fun f hT' hT h => IsHomLift.of_fac' _ _ _ (toBigFppfProj_obj B S hS 𝒴 _)
      (toBigFppfProj_obj B S hS 𝒴 _) (by rw [toBigFppfProj_map]; rfl)
  -- Step 1: comparison isomorphism `γ0` over `𝟙` at the universal point `(hAU, 𝟙 A.U)`
  have hγ0_ex : ∃ γ0 : psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hAU (𝟙 A.U) ⟶
        gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hAU (𝟙 A.U),
      (toBigFppfProj B S hS 𝒴).IsHomLift (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝟙 A.U ≫ 𝒳.atlasStr A))) γ0 := by
    have hgen0 : ∀ (y0 : ToBigFppfObj B S hS 𝒴)
        (hy0 : y0.base = Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝟙 A.U ≫ 𝒳.atlasStr A))
        (hb0 : y0.base.left.obj = A.U)
        (β' : 𝒴.X.toSchPseudofunctor.obj (.mk (op A.U)))
        (hβ' : β' = Eq.mpr (congrArg (fun X : Scheme.{u} =>
          ↑(𝒴.X.toSchPseudofunctor.obj (.mk (op X)))) hb0).symm y0.fiber)
        (hc : (ψ.app (.mk (op A.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩) =
          (𝒴.X.toSchPseudofunctor.map (𝟙 A.U).op.toLoc).toFunctor.obj β'),
        ∃ γ0 : psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hAU (𝟙 A.U) ⟶ y0,
          (toBigFppfProj B S hS 𝒴).IsHomLift
            (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝟙 A.U ≫ 𝒳.atlasStr A))) γ0 := by
      rintro ⟨⟨b, fib⟩, hstr⟩ hy0 hb0 β' hβ' hc
      dsimp only at hy0 hb0 hβ'
      cases hy0
      subst hβ'
      refine ⟨show ToBigFppfHom _ _ from ⟨𝟙 _, eqToHom hc⟩, ?_⟩
      exact IsHomLift.of_fac' _ _ _ (toBigFppfProj_obj B S hS 𝒴 _)
        (toBigFppfProj_obj B S hS 𝒴 _) (by
          rw [toBigFppfProj_map]
          simp only [Category.id_comp, eqToHom_trans]
          rfl)
    exact hgen0 _ (hgobj (atlasBigObj B hS 𝒳 A hAU (𝟙 A.U))) hbase β _hβ (hψchar A.U (𝟙 A.U))
  obtain ⟨γ0, hγ0lift⟩ := hγ0_ex
  -- Step 3: construct `γ hT h` via cartesian factorization through `gAtlasBigMorphF h`
  let baseH : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A) ⟶
        Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝟙 A.U ≫ 𝒳.atlasStr A) :=
    fun hT h => Over.homMk (ObjectProperty.homMk h) (by
      ext; change h ≫ (𝟙 A.U ≫ 𝒳.atlasStr A) = h ≫ 𝒳.atlasStr A; rw [Category.id_comp])
  let m₁ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h ⟶
        gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hAU (𝟙 A.U) :=
    fun hT h =>
      eqToHom (congrArg (psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT) (Category.comp_id h).symm) ≫
        psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr h hT hAU (𝟙 A.U) ≫ γ0
  let m₂ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT h ⟶
        gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hAU (𝟙 A.U) :=
    fun hT h =>
      eqToHom (congrArg (gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT)
          (Category.comp_id h).symm) ≫
        gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g h hT hAU (𝟙 A.U)
  have hlift_of_base : ∀ {x y : ToBigFppfObj B S hS 𝒴} {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      (hx : x.base = X) (hy : y.base = Y) (b : X ⟶ Y) (φ : x ⟶ y),
      φ.base = eqToHom hx ≫ b ≫ eqToHom hy.symm →
      (toBigFppfProj B S hS 𝒴).IsHomLift b φ := fun hx hy b φ hφ =>
    IsHomLift.of_fac' _ _ φ ((toBigFppfProj_obj B S hS 𝒴 _).trans hx)
      ((toBigFppfProj_obj B S hS 𝒴 _).trans hy) (by
        rw [toBigFppfProj_map, hφ]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc])
  have hbase_of_lift : ∀ {x y : ToBigFppfObj B S hS 𝒴} {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      (hx : x.base = X) (hy : y.base = Y) (b : X ⟶ Y) (φ : x ⟶ y),
      (toBigFppfProj B S hS 𝒴).IsHomLift b φ →
      φ.base = eqToHom hx ≫ b ≫ eqToHom hy.symm := by
    intro x y X Y hx hy b φ hφ
    have h1 := IsHomLift.fac' (toBigFppfProj B S hS 𝒴) b φ
    rw [toBigFppfProj_map] at h1
    have h2 := congrArg (fun t => eqToHom (toBigFppfProj_obj B S hS 𝒴 x).symm ≫ t ≫
      eqToHom (toBigFppfProj_obj B S hS 𝒴 y)) h1
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h2
  have heq_base : ∀ {x y : ToBigFppfObj B S hS 𝒴} (e : x = y),
      (eqToHom e).base = eqToHom (congrArg (·.base) e) := by
    intro x y e; cases e; rfl
  have hleft : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (e : X = Y),
      (eqToHom e).left.hom = eqToHom (congrArg (fun Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS => Z.left.obj) e) :=
    fun e => by cases e; rfl
  have hleft_over : ∀ {X Y : Over (B.obj hS)} (e : X = Y),
      (eqToHom e).left.hom = eqToHom (congrArg (fun Z : Over (B.obj hS) => Z.left.obj) e) :=
    fun e => by cases e; rfl
  have hcomp_left : ∀ {X Y Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (u : X ⟶ Y) (v : Y ⟶ Z),
      (u ≫ v).left.hom = u.left.hom ≫ v.left.hom := fun _ _ => rfl
  have hid_left : ∀ {X : Stacks.AlgebraicGeometry.BigFppfOver B S hS}, (Over.Hom.left (𝟙 X)).hom = 𝟙 X.left.obj := rfl
  have hm₁Lift : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfProj B S hS 𝒴).IsHomLift (baseH hT h) (m₁ hT h) := by
    intro T hT h
    refine hlift_of_base (rfl : (psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h).base =
        Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))
      (hgobj (atlasBigObj B hS 𝒳 A hAU (𝟙 A.U))) (baseH hT h) (m₁ hT h) ?_
    have hγ0b := hbase_of_lift (rfl : (psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hAU (𝟙 A.U)).base =
        Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝟙 A.U ≫ 𝒳.atlasStr A))
      (hgobj (atlasBigObj B hS 𝒳 A hAU (𝟙 A.U)))
      (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝟙 A.U ≫ 𝒳.atlasStr A))) γ0 hγ0lift
    change (eqToHom (congrArg (psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT)
        (Category.comp_id h).symm)).base ≫
      (psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr h hT hAU (𝟙 A.U)).base ≫ γ0.base = _
    rw [heq_base, hγ0b]
    simp only [eqToHom_refl, Category.id_comp]
    ext
    simp only [Over.comp_left, ObjectProperty.FullSubcategory.comp_hom, hleft, baseH,
      psiBigHomF]
    change eqToHom rfl ≫ h ≫ _ = h ≫ _
    simp only [eqToHom_refl, Category.id_comp]
    erw [Category.id_comp]
  have hm₂Lift : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfProj B S hS 𝒴).IsHomLift (baseH hT h) (m₂ hT h) := by
    intro T hT h
    refine hlift_of_base (hgobj (atlasBigObj B hS 𝒳 A hT h))
      (hgobj (atlasBigObj B hS 𝒳 A hAU (𝟙 A.U))) (baseH hT h) (m₂ hT h) ?_
    change (eqToHom (congrArg (gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT)
        (Category.comp_id h).symm)).base ≫
      (gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g h hT hAU (𝟙 A.U)).base = _
    rw [heq_base]
    dsimp only [gAtlasBigMorphF, gAtlasBigObj]
    rw [hgmap]
    have haux : ∀ {X₁ X₂ Y₁ Y₂ Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
        (e1 : X₁ = X₂) (e2 : X₂ = Y₁) (e3 : X₁ = Y₂)
        (u : Y₁ ⟶ Z) (v : Y₂ ⟶ Z),
        (eqToHom (e1.trans e2) ≫ u).left.hom = (eqToHom e3 ≫ v).left.hom →
        eqToHom e1 ≫ eqToHom e2 ≫ u = eqToHom e3 ≫ v := by
      intro X₁ X₂ Y₁ Y₂ Z e1 e2 e3 u v huv
      cases e1; cases e2; cases e3
      ext
      simpa using huv
    refine haux _ _ _ _ _ ?_
    simp only [Over.comp_left, ObjectProperty.FullSubcategory.comp_hom, hleft]
    change _ = _ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (baseH hT h ≫ eqToHom _)
    rw [(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_comp]
    have targetBase := hgobj (atlasBigObj B hS 𝒳 A hAU (𝟙 A.U))
    have sourceBase := hgobj (atlasBigObj B hS 𝒳 A hT h)
    exact (congrArg (fun k =>
      eqToHom (congrArg (fun W : Stacks.AlgebraicGeometry.BigFppfOver B S hS => W.left.obj) sourceBase) ≫ h ≫ k)
      (eqToHom_map (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS) targetBase.symm)).symm
  have hm₂Cart : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfProj B S hS 𝒴).IsStronglyCartesian (baseH hT h) (m₂ hT h) :=
    fun hT h => by
      have := hm₂Lift hT h
      exact (toBigFppfProj_isFiberedInGroupoids B S hS 𝒴).isStronglyCartesian_homLift
        (baseH hT h) (m₂ hT h)
  let γhom : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h ⟶
        gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT h :=
    fun hT h => by
      have := hm₁Lift hT h
      have := hm₂Cart hT h
      exact Functor.IsCartesian.map (toBigFppfProj B S hS 𝒴) (baseH hT h) (m₂ hT h) (m₁ hT h)
  have hγLift : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfProj B S hS 𝒴).IsHomLift (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A)))
        (γhom hT h) :=
    fun hT h => by
      have := hm₁Lift hT h
      have := hm₂Cart hT h
      exact Functor.IsCartesian.map_isHomLift (toBigFppfProj B S hS 𝒴) (baseH hT h)
        (m₂ hT h) (m₁ hT h)
  have hγIso : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U), IsIso (γhom hT h) :=
    fun hT h => by
      have := hγLift hT h
      have := (toBigFppfProj_isFiberedInGroupoids B S hS 𝒴).isStronglyCartesian_homLift
        (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (γhom hT h)
      exact Functor.IsStronglyCartesian.isIso_of_base_isIso (toBigFppfProj B S hS 𝒴)
        (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (γhom hT h)
  have hγFac : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      γhom hT h ≫ m₂ hT h = m₁ hT h :=
    fun hT h => by
      have := hm₁Lift hT h
      have := hm₂Cart hT h
      exact Functor.IsCartesian.fac (toBigFppfProj B S hS 𝒴) (baseH hT h) (m₂ hT h) (m₁ hT h)
  refine ⟨fun {T} hT h => @asIso _ _ _ _ (γhom hT h) (hγIso hT h), ?_, ?_⟩
  intro T' T f hT' hT h
  dsimp only [asIso_hom]
  have := hm₂Cart hT h
  have := hpsiLift f hT' hT h
  have := hγLift hT h
  have := hγLift hT' (f ≫ h)
  have := hgLift (atlasBigMorphF B hS 𝒳 A f hT' hT h)
  let baseF : Stacks.AlgebraicGeometry.siteObject B S hS hT' ((f ≫ h) ≫ 𝒳.atlasStr A) ⟶
      Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A) :=
    (atlasBigMorphF B hS 𝒳 A f hT' hT h).base
  have hl1 : (toBigFppfProj B S hS 𝒴).IsHomLift baseF
      (psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h ≫ γhom hT h) := by
    refine hlift_of_base
      (rfl : (psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT' (f ≫ h)).base =
        Stacks.AlgebraicGeometry.siteObject B S hS hT' ((f ≫ h) ≫ 𝒳.atlasStr A))
      (hgobj (atlasBigObj B hS 𝒳 A hT h) : _ = Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))
      baseF _ ?_
    have hγb := hbase_of_lift
      (rfl : (psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h).base =
        Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))
      (hgobj (atlasBigObj B hS 𝒳 A hT h) : _ = Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))
      (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (γhom hT h) (hγLift hT h)
    change (psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h).base ≫ (γhom hT h).base = _
    rw [hγb]
    simp only [eqToHom_refl, Category.id_comp, baseF, atlasBigMorphF, psiBigHomF]
    erw [Category.id_comp]
    rfl
  have hl2 : (toBigFppfProj B S hS 𝒴).IsHomLift baseF
      (γhom hT' (f ≫ h) ≫
        gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h) := by
    refine hlift_of_base
      (rfl : (psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT' (f ≫ h)).base =
        Stacks.AlgebraicGeometry.siteObject B S hS hT' ((f ≫ h) ≫ 𝒳.atlasStr A))
      (hgobj (atlasBigObj B hS 𝒳 A hT h) : _ = Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))
      baseF _ ?_
    have hγb := hbase_of_lift
      (rfl : (psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT' (f ≫ h)).base =
        Stacks.AlgebraicGeometry.siteObject B S hS hT' ((f ≫ h) ≫ 𝒳.atlasStr A))
      (hgobj (atlasBigObj B hS 𝒳 A hT' (f ≫ h)) :
        _ = Stacks.AlgebraicGeometry.siteObject B S hS hT' ((f ≫ h) ≫ 𝒳.atlasStr A))
      (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT' ((f ≫ h) ≫ 𝒳.atlasStr A))) (γhom hT' (f ≫ h)) (hγLift hT' (f ≫ h))
    change (γhom hT' (f ≫ h)).base ≫
      (gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h).base = _
    rw [hγb]
    dsimp only [gAtlasBigMorphF]
    rw [hgmap]
    have haux2 : ∀ {X Y Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (e : Y = X) (v : X ⟶ Z),
        (eqToHom (rfl : X = X) ≫ 𝟙 X ≫ eqToHom e.symm) ≫ eqToHom e ≫ v =
        eqToHom (rfl : X = X) ≫ v := by
      intro X Y Z e v; cases e; simp
    exact haux2 (hgobj (atlasBigObj B hS 𝒳 A hT' (f ≫ h)))
      (baseF ≫ eqToHom (hgobj (atlasBigObj B hS 𝒳 A hT h)).symm)
  have : (toBigFppfProj B S hS 𝒴).IsStronglyCartesian (baseH hT h) (m₂ hT h) := hm₂Cart hT h
  refine Functor.IsStronglyCartesian.ext (toBigFppfProj B S hS 𝒴) (baseH hT h) (m₂ hT h) baseF ?_
  rw [Category.assoc, hγFac hT h]
  have hF_eq2 : ∀ (F : ToBigFppfObj B S hS 𝒳 ⥤ ToBigFppfObj B S hS 𝒴)
      {x y : ToBigFppfObj B S hS 𝒳} (e : x = y),
      eqToHom (congrArg F.obj e) = F.map (eqToHom e) := fun F e => by cases e; simp
  have hfun_comp : ∀ (F : ToBigFppfObj B S hS 𝒳 ⥤ ToBigFppfObj B S hS 𝒴),
      F.map (atlasBigMorphF B hS 𝒳 A f hT' hT h) ≫
        eqToHom (congrArg F.obj (congrArg (atlasBigObj B hS 𝒳 A hT) (Category.comp_id h).symm)) ≫
        F.map (atlasBigMorphF B hS 𝒳 A h hT hAU (𝟙 A.U)) =
      eqToHom (congrArg F.obj (congrArg (atlasBigObj B hS 𝒳 A hT')
          (Category.comp_id (f ≫ h)).symm)) ≫
        F.map (atlasBigMorphF B hS 𝒳 A (f ≫ h) hT' hAU (𝟙 A.U)) := by
    intro F
    rw [hF_eq2 F (congrArg (atlasBigObj B hS 𝒳 A hT) (Category.comp_id h).symm),
      hF_eq2 F (congrArg (atlasBigObj B hS 𝒳 A hT') (Category.comp_id (f ≫ h)).symm),
      ← F.map_comp, ← F.map_comp, ← F.map_comp]
    exact congrArg F.map (psiBigHomF_comp_to_universal B hS A hAU A.map (str_atlasMap 𝒳 A) f hT' hT h)
  have hm₂_comp : gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h ≫
      m₂ hT h = m₂ hT' (f ≫ h) :=
    hfun_comp (toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩ ⋙ g.hom.hom.toFunctor ⋙
      fromAlgBigCat B S hS 𝒴 h𝒴 hAY)
  rw [Category.assoc, hm₂_comp, hγFac hT' (f ≫ h)]
  dsimp only [m₁]
  rw [← Category.assoc, ← Category.assoc,
    Category.assoc (psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h),
    psiBigHomF_comp_to_universal B hS A hAU ψ hψstr f hT' hT h, Category.assoc]
  intro T hT h
  dsimp only [asIso_hom]
  exact hγLift hT h

/-- The morphism `ψ` and comparison `γ` from a restricted 1-morphism (step of D2):
applying `g` to the universal atlas point over `A.U` (a scheme of `B`) gives an object of
`𝒴` over `A.U`, hence by pullback along atlas points a morphism `ψ : h_(A.U) ⟶ 𝒴` over
all schemes; over schemes of `B` the cartesian property of `g` compares `ψ` with `g` on
atlas points, naturally in base change. Route: 2-Yoneda pullback from the universal
object, transport along the cartesian lifts of `g`, and the pseudofunctor coherences of
`𝒴`. -/
private theorem exists_psi_gamma_of_map
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩ ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY) :
    ∃ (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
      (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
        𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
      (γ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
        psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h ≅
          gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT h),
      (∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
        (h : T ⟶ A.U),
        psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h ≫ (γ hT h).hom =
          (γ hT' (f ≫ h)).hom ≫
            gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h) ∧
      ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
        (toBigFppfProj B S hS 𝒴).IsHomLift
          (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (γ hT h).hom := by
  obtain ⟨β, hbase, hβeq, ψ, hψstr, hψchar⟩ :=
    exists_psi_pointTrans B S hS h𝒳 h𝒴 hAY A R π hAU hπU g
  obtain ⟨γ, hγF, hγlift⟩ := exists_gamma_of_psi_char B S hS h𝒳 h𝒴 hAY A R π hAU hπU g
    β hbase hβeq ψ hψstr hψchar
  exact ⟨ψ, hψstr, γ, hγF, hγlift⟩

/-- Composition of vertical big morphisms from fibre isomorphisms. -/
private theorem thetaBigHom_comp
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    {𝒵 : StackOver S} {U : Scheme.{u}} (sU : U ⟶ S)
    (τ : (schemeStack U).toSchPseudofunctor.StrongTrans 𝒵.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ U),
      𝒵.str ((τ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩)) = h ≫ sU)
    {T : Scheme.{u}} (hT : B.Contains T) {a b c : T ⟶ U}
    (e₁ : (τ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨a⟩⟩) ≅
      (τ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨b⟩⟩))
    (e₂ : (τ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨b⟩⟩) ≅
      (τ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨c⟩⟩)) :
    thetaBigHom B hS 𝒵 sU τ hτ hT (e₁ ≪≫ e₂) =
      thetaBigHom B hS 𝒵 sU τ hτ hT e₁ ≫ thetaBigHom B hS 𝒵 sU τ hτ hT e₂ := by
  have hCG_inj : ∀ {a b : ToBigFppfObj B S hS 𝒵} {u v : a ⟶ b},
      (toCoGroth B S hS 𝒵).map u = (toCoGroth B S hS 𝒵).map v → u = v := by
    intro a b u v huv
    rw [toCoGroth_def] at huv
    have hb : (show ToBigFppfHom a b from u).base = (show ToBigFppfHom a b from v).base := by
      ext
      exact congrArg Pseudofunctor.CoGrothendieck.Hom.base huv
    exact ToBigFppfHom.ext hb (Pseudofunctor.CoGrothendieck.Hom.congr huv)
  let mkZ : ∀ {X Y : Scheme.{u}} {a : 𝒵.X.toSchPseudofunctor.obj ⟨op X⟩}
      {b : 𝒵.X.toSchPseudofunctor.obj ⟨op Y⟩} (u : X ⟶ Y)
      (f : a ⟶ (𝒵.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj b),
      (⟨X, a⟩ : Pseudofunctor.CoGrothendieck 𝒵.X.toSchPseudofunctor) ⟶ ⟨Y, b⟩ :=
    fun u f => ⟨u, f⟩
  have hCG_vert_comp : ∀ {X Y : Scheme.{u}} (u : X ⟶ Y)
      {a b : 𝒵.X.toSchPseudofunctor.obj ⟨op X⟩} {z : 𝒵.X.toSchPseudofunctor.obj ⟨op Y⟩}
      (k : a ⟶ b) (m : b ⟶ (𝒵.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj z),
      mkZ (𝟙 X) (k ≫ (𝒵.X.toSchPseudofunctor.mapId ⟨op X⟩).inv.toNatTrans.app b) ≫ mkZ u m =
      mkZ u (k ≫ m) := by
    intro X Y u a b z k m
    have h := Pseudofunctor.CoGrothendieck.Hom.congr (Category.id_comp (mkZ u m))
    change (𝒵.X.toSchPseudofunctor.mapId ⟨op X⟩).inv.toNatTrans.app b ≫
        (𝒵.X.toSchPseudofunctor.map (𝟙 X).op.toLoc).toFunctor.map m ≫
        (𝒵.X.toSchPseudofunctor.mapComp u.op.toLoc (𝟙 X).op.toLoc).inv.toNatTrans.app z =
      m ≫ eqToHom _ at h
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.id_comp u) ?_
    change (k ≫ (𝒵.X.toSchPseudofunctor.mapId ⟨op X⟩).inv.toNatTrans.app b) ≫
        (𝒵.X.toSchPseudofunctor.map (𝟙 X).op.toLoc).toFunctor.map m ≫
        (𝒵.X.toSchPseudofunctor.mapComp u.op.toLoc (𝟙 X).op.toLoc).inv.toNatTrans.app z =
      (k ≫ m) ≫ eqToHom _
    simpa only [Category.assoc] using congrArg (fun t => k ≫ t) h
  apply hCG_inj
  rw [(toCoGroth B S hS 𝒵).map_comp, toCoGroth_def]
  dsimp only [thetaBigHom, psiBigObj, Stacks.AlgebraicGeometry.siteObject]
  refine Eq.trans ?_ (hCG_vert_comp (𝟙 T) e₁.hom (e₂.hom ≫
    (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId (.mk (op T)))).inv.app _)).symm
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  erw [eqToHom_refl, Category.comp_id]
  dsimp only [mkZ]
  rw [Iso.trans_hom]
  exact Category.assoc _ _ _

/-- Base change of a vertical big morphism from a fibre isomorphism. -/
private theorem psiBigHomF_thetaBigHom_comm
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    {𝒵 : StackOver S} {U : Scheme.{u}} (sU : U ⟶ S)
    (τ : (schemeStack U).toSchPseudofunctor.StrongTrans 𝒵.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ U),
      𝒵.str ((τ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩)) = h ≫ sU)
    {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
    {h₁ h₂ : T ⟶ U}
    (e : (τ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h₁⟩⟩) ≅
      (τ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h₂⟩⟩)) :
    psiBigHomF B hS 𝒵 sU τ hτ f hT' hT h₁ ≫ thetaBigHom B hS 𝒵 sU τ hτ hT e =
      thetaBigHom B hS 𝒵 sU τ hτ hT'
        ((Cat.Hom.toNatIso (τ.naturality f.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h₁⟩⟩) ≪≫
          (𝒵.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
          ((Cat.Hom.toNatIso (τ.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h₂⟩⟩)).symm) ≫
        psiBigHomF B hS 𝒵 sU τ hτ f hT' hT h₂ := by
  have hCG_inj : ∀ {a b : ToBigFppfObj B S hS 𝒵} {u v : a ⟶ b},
      (toCoGroth B S hS 𝒵).map u = (toCoGroth B S hS 𝒵).map v → u = v := by
    intro a b u v huv
    rw [toCoGroth_def] at huv
    have hb : (show ToBigFppfHom a b from u).base = (show ToBigFppfHom a b from v).base := by
      ext
      exact congrArg Pseudofunctor.CoGrothendieck.Hom.base huv
    exact ToBigFppfHom.ext hb (Pseudofunctor.CoGrothendieck.Hom.congr huv)
  let mkZ : ∀ {X Y : Scheme.{u}} {a : 𝒵.X.toSchPseudofunctor.obj ⟨op X⟩}
      {b : 𝒵.X.toSchPseudofunctor.obj ⟨op Y⟩} (u : X ⟶ Y)
      (f : a ⟶ (𝒵.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj b),
      (⟨X, a⟩ : Pseudofunctor.CoGrothendieck 𝒵.X.toSchPseudofunctor) ⟶ ⟨Y, b⟩ :=
    fun u f => ⟨u, f⟩
  have hCG_vert_comp : ∀ {X Y : Scheme.{u}} (u : X ⟶ Y)
      {a b : 𝒵.X.toSchPseudofunctor.obj ⟨op X⟩} {z : 𝒵.X.toSchPseudofunctor.obj ⟨op Y⟩}
      (k : a ⟶ b) (m : b ⟶ (𝒵.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj z),
      mkZ (𝟙 X) (k ≫ (𝒵.X.toSchPseudofunctor.mapId ⟨op X⟩).inv.toNatTrans.app b) ≫ mkZ u m =
      mkZ u (k ≫ m) := by
    intro X Y u a b z k m
    have h := Pseudofunctor.CoGrothendieck.Hom.congr (Category.id_comp (mkZ u m))
    change (𝒵.X.toSchPseudofunctor.mapId ⟨op X⟩).inv.toNatTrans.app b ≫
        (𝒵.X.toSchPseudofunctor.map (𝟙 X).op.toLoc).toFunctor.map m ≫
        (𝒵.X.toSchPseudofunctor.mapComp u.op.toLoc (𝟙 X).op.toLoc).inv.toNatTrans.app z =
      m ≫ eqToHom _ at h
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.id_comp u) ?_
    change (k ≫ (𝒵.X.toSchPseudofunctor.mapId ⟨op X⟩).inv.toNatTrans.app b) ≫
        (𝒵.X.toSchPseudofunctor.map (𝟙 X).op.toLoc).toFunctor.map m ≫
        (𝒵.X.toSchPseudofunctor.mapComp u.op.toLoc (𝟙 X).op.toLoc).inv.toNatTrans.app z =
      (k ≫ m) ≫ eqToHom _
    simpa only [Category.assoc] using congrArg (fun t => k ≫ t) h
  have hCG_cart_comp : ∀ {X Y : Scheme.{u}} (u : X ⟶ Y)
      {a : 𝒵.X.toSchPseudofunctor.obj ⟨op X⟩} {z z' : 𝒵.X.toSchPseudofunctor.obj ⟨op Y⟩}
      (m : a ⟶ (𝒵.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj z) (k : z ⟶ z'),
      mkZ u m ≫ mkZ (𝟙 Y) (k ≫ (𝒵.X.toSchPseudofunctor.mapId ⟨op Y⟩).inv.toNatTrans.app z') =
      mkZ u (m ≫ (𝒵.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map k) := by
    intro X Y u a z z' m k
    have h := Pseudofunctor.CoGrothendieck.Hom.congr
      (Category.comp_id (mkZ u (m ≫ (𝒵.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map k)))
    change (m ≫ (𝒵.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map k) ≫
        (𝒵.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map
          ((𝒵.X.toSchPseudofunctor.mapId ⟨op Y⟩).inv.toNatTrans.app z') ≫
        (𝒵.X.toSchPseudofunctor.mapComp (𝟙 Y).op.toLoc u.op.toLoc).inv.toNatTrans.app z' =
      (m ≫ (𝒵.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map k) ≫ eqToHom _ at h
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id u) ?_
    change m ≫ (𝒵.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map
        (k ≫ (𝒵.X.toSchPseudofunctor.mapId ⟨op Y⟩).inv.toNatTrans.app z') ≫
        (𝒵.X.toSchPseudofunctor.mapComp (𝟙 Y).op.toLoc u.op.toLoc).inv.toNatTrans.app z' =
      (m ≫ (𝒵.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map k) ≫ eqToHom _
    rw [(𝒵.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map_comp]
    erw [Category.assoc]
    rw [Category.assoc] at h
    exact h
  apply hCG_inj
  rw [(toCoGroth B S hS 𝒵).map_comp, (toCoGroth B S hS 𝒵).map_comp, toCoGroth_def]
  dsimp only [psiBigHomF, thetaBigHom, psiBigObj, Stacks.AlgebraicGeometry.siteObject]
  refine (hCG_cart_comp f _ _).trans (Eq.trans ?_ (hCG_vert_comp f _ _).symm)
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  dsimp only [mkZ]
  erw [eqToHom_refl, Category.comp_id]
  change ((𝟙 _) ≫ ((Cat.Hom.toNatIso (τ.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h₁⟩⟩)).hom) ≫
      (𝒵.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map e.hom =
    (((Cat.Hom.toNatIso (τ.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h₁⟩⟩)).hom ≫
      (𝒵.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map e.hom ≫
      ((Cat.Hom.toNatIso (τ.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h₂⟩⟩)).inv) ≫
      ((𝟙 _) ≫ ((Cat.Hom.toNatIso (τ.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h₂⟩⟩)).hom)
  simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A vertical big morphism between values of `τ` comes from a fibre isomorphism. -/
private theorem eq_thetaBigHom_of_base_left_hom_id
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    {𝒵 : StackOver S} {U : Scheme.{u}} (sU : U ⟶ S)
    (τ : (schemeStack U).toSchPseudofunctor.StrongTrans 𝒵.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ U),
      𝒵.str ((τ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩)) = h ≫ sU)
    {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ U}
    (β : psiBigObj B hS 𝒵 sU τ hτ hT h₁ ⟶ psiBigObj B hS 𝒵 sU τ hτ hT h₂)
    (hβ : β.base.left.hom = 𝟙 T) :
    ∃ e : (τ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h₁⟩⟩) ≅
        (τ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h₂⟩⟩),
      thetaBigHom B hS 𝒵 sU τ hτ hT e = β := by
  haveI : IsGroupoid (𝒵.X.toSchPseudofunctor.obj (.mk (op T))) := 𝒵.X.isGroupoid T
  refine ⟨@asIso _ _ _ _
    (β.fiber ≫ eqToHom (congrArg
      (fun v : T ⟶ T => (𝒵.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (psiBigObj B hS 𝒵 sU τ hτ hT h₂).fiber) hβ) ≫
      (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId (.mk (op T)))).hom.app _)
    (IsGroupoid.all_isIso _), ?_⟩
  refine ToBigFppfHom.ext ?_ ?_
  · ext
    change 𝟙 T = β.base.left.hom
    exact hβ.symm
  · change (β.fiber ≫ eqToHom (congrArg
        (fun v : T ⟶ T => (𝒵.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (psiBigObj B hS 𝒵 sU τ hτ hT h₂).fiber) hβ) ≫
        (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId (.mk (op T)))).hom.app _) ≫
        (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId (.mk (op T)))).inv.app _ =
      β.fiber ≫ eqToHom _
    erw [Category.assoc, Category.assoc,
      (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId (.mk (op T)))).hom_inv_id_app,
      Category.comp_id]
    rfl

/-- The conjugate comparison arrow at an atlas point is vertical: its underlying
scheme morphism is the identity. -/
private theorem gamma_comp_base_left_hom
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩ ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
    (γ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h ≅
        gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT h)
    (hγlift : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfProj B S hS 𝒴).IsHomLift
        (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (γ hT h).hom) :
    ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      ((γ hT h₁).hom ≫
        gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e ≫
        (γ hT h₂).inv).base.left.hom = 𝟙 T := by
  have hproj := transportedHom_comp_proj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY g
  have hgobj : ∀ a : ToBigFppfObj B S hS 𝒳,
      ((fromAlgBigCat B S hS 𝒴 h𝒴 hAY).obj
        (g.hom.hom.obj ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).obj a))).base = a.base :=
    fun a => (toBigFppfProj_obj B S hS 𝒴 _).symm.trans
      ((Functor.congr_obj hproj a).trans (toBigFppfProj_obj B S hS 𝒳 a))
  have hgmap : ∀ {a b : ToBigFppfObj B S hS 𝒳} (m : a ⟶ b),
      ((fromAlgBigCat B S hS 𝒴 h𝒴 hAY).map
        (g.hom.hom.map ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).map m))).base =
        eqToHom (hgobj a) ≫ m.base ≫ eqToHom (hgobj b).symm := by
    intro a b m
    have hm := Functor.congr_hom hproj m
    simp only [Functor.comp_map, toBigFppfProj_map] at hm
    simpa [Category.assoc] using
      congrArg (fun k => eqToHom (toBigFppfProj_obj B S hS 𝒴 _).symm ≫
        k ≫ eqToHom (toBigFppfProj_obj B S hS 𝒴 _)) hm
  have hgg : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT h).base =
        Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A) :=
    fun hT h => hgobj _
  have hbase_of_lift : ∀ {x y : ToBigFppfObj B S hS 𝒴} {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      (hx : x.base = X) (hy : y.base = Y) (b : X ⟶ Y) (φ : x ⟶ y),
      (toBigFppfProj B S hS 𝒴).IsHomLift b φ →
      φ.base = eqToHom hx ≫ b ≫ eqToHom hy.symm := by
    intro x y X Y hx hy b φ hφ
    have h1 := IsHomLift.fac' (toBigFppfProj B S hS 𝒴) b φ
    rw [toBigFppfProj_map] at h1
    have h2 := congrArg (fun t => eqToHom (toBigFppfProj_obj B S hS 𝒴 x).symm ≫ t ≫
      eqToHom (toBigFppfProj_obj B S hS 𝒴 y)) h1
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h2
  have hleft_of_eqToHom : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (e : X = Y),
      (eqToHom e).left.hom =
        eqToHom (congrArg (fun Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS => Z.left.obj) e) :=
    fun e => by cases e; rfl
  have hbase_ext : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {u v : X ⟶ Y},
      u.left.hom = v.left.hom → u = v := by
    intro X Y u v h
    ext
    exact h
  have hsite : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      Stacks.AlgebraicGeometry.siteObject B S hS hT (h₁ ≫ 𝒳.atlasStr A) =
        Stacks.AlgebraicGeometry.siteObject B S hS hT (h₂ ≫ 𝒳.atlasStr A) :=
    fun {T} hT {h₁ h₂} e => congrArg (Stacks.AlgebraicGeometry.siteObject B S hS hT)
      ((str_atlasMap 𝒳 A T h₁).symm.trans
        ((str_eq_of_hom 𝒳 e.hom).trans (str_atlasMap 𝒳 A T h₂)))
  have hatlasEleft : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      (atlasBigMorphE B hS 𝒳 A hT e).base.left.hom = 𝟙 T :=
    fun {T} hT {h₁ h₂} e => rfl
  have hatlasEbase : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      (atlasBigMorphE B hS 𝒳 A hT e).base = eqToHom (hsite hT e) := by
    intro T hT h₁ h₂ e
    apply hbase_ext
    rw [hatlasEleft hT e, hleft_of_eqToHom]
    rfl
  have hgElift : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      (toBigFppfProj B S hS 𝒴).IsHomLift (eqToHom (hsite hT e))
        (gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e) := by
    intro T hT h₁ h₂ e
    haveI hElift : (toBigFppfProj B S hS 𝒳).IsHomLift (eqToHom (hsite hT e))
        (atlasBigMorphE B hS 𝒳 A hT e) := by
      refine IsHomLift.of_fac' _ _ _ (toBigFppfProj_obj B S hS 𝒳 _)
        (toBigFppfProj_obj B S hS 𝒳 _) ?_
      rw [toBigFppfProj_map, hatlasEbase hT e]
      rfl
    exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hproj (eqToHom (hsite hT e))
      (atlasBigMorphE B hS 𝒳 A hT e)
  have hcompLift : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      (toBigFppfProj B S hS 𝒴).IsHomLift (eqToHom (hsite hT e))
        ((γ hT h₁).hom ≫
          gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e ≫
          (γ hT h₂).inv) := by
    intro T hT h₁ h₂ e
    haveI := hγlift hT h₁
    haveI := hγlift hT h₂
    haveI := hgElift hT e
    simpa only [Category.id_comp, Category.comp_id] using
      (inferInstance : (toBigFppfProj B S hS 𝒴).IsHomLift
        ((𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h₁ ≫ 𝒳.atlasStr A)) ≫ eqToHom (hsite hT e)) ≫
          𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h₂ ≫ 𝒳.atlasStr A)))
        ((γ hT h₁).hom ≫
          gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e ≫
          (γ hT h₂).inv))
  have hcompBase : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      ((γ hT h₁).hom ≫
        gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e ≫
        (γ hT h₂).inv).base = eqToHom (hsite hT e) := by
    intro T hT h₁ h₂ e
    have h := hbase_of_lift
      (rfl : (psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h₁).base =
        Stacks.AlgebraicGeometry.siteObject B S hS hT (h₁ ≫ 𝒳.atlasStr A))
      (rfl : (psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h₂).base =
        Stacks.AlgebraicGeometry.siteObject B S hS hT (h₂ ≫ 𝒳.atlasStr A))
      (eqToHom (hsite hT e))
      ((γ hT h₁).hom ≫
        gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e ≫
        (γ hT h₂).inv) (hcompLift hT e)
    rw [h]
    simp
    rfl
  intro T hT h₁ h₂ e
  rw [hcompBase hT e, hleft_of_eqToHom]
  rfl

/-- The fibre identification at atlas points from conjugation along `γ`, before
extending it from points to general objects of the scheme stack. -/
private theorem exists_thetaPt_of_gamma
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩ ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
    (γ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h ≅
        gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT h)
    (hγF : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      (h : T ⟶ A.U),
      psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h ≫ (γ hT h).hom =
        (γ hT' (f ≫ h)).hom ≫
          gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h)
    (hγlift : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfProj B S hS 𝒴).IsHomLift
        (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (γ hT h).hom) :
    ∃ (θpt : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U},
        ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
          (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)) →
        ((ψ.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
          (ψ.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩))),
      ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
        (e : (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
          (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
        thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT (θpt hT e) =
          (γ hT h₁).hom ≫
            gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e ≫
            (γ hT h₂).inv := by
  have hex : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      ∃ θe : (ψ.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
          (ψ.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩),
        thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT θe =
          (γ hT h₁).hom ≫
            gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e ≫
            (γ hT h₂).inv :=
    fun {T} hT {h₁ h₂} e => eq_thetaBigHom_of_base_left_hom_id B hS (𝒳.atlasStr A) ψ hψstr hT
      ((γ hT h₁).hom ≫
        gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e ≫
        (γ hT h₂).inv)
      (gamma_comp_base_left_hom B S hS h𝒳 h𝒴 hAY A R π hAU hπU g ψ hψstr γ hγlift hT e)
  exact ⟨fun {T} hT {h₁ h₂} e => Classical.choose (hex hT e),
    fun {T} hT {h₁ h₂} e => Classical.choose_spec (hex hT e)⟩

/-- Naturality, cocycle and `γ`-compatibility of the fibre identification at
atlas points. -/
private theorem thetaPt_properties
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩ ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
    (γ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h ≅
        gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT h)
    (hγF : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      (h : T ⟶ A.U),
      psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h ≫ (γ hT h).hom =
        (γ hT' (f ≫ h)).hom ≫
          gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h)
    (θpt : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U},
        ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
          (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)) →
        ((ψ.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
          (ψ.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)))
    (hθpt : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
        (e : (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
          (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
        thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT (θpt hT e) =
          (γ hT h₁).hom ≫
            gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e ≫
            (γ hT h₂).inv) :
    (∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
        {h₁ h₂ : T ⟶ A.U}
        (e : (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
          (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩)).hom ≫
          ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (θpt hT e).hom) =
        (θpt hT' ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
            (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
            ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm)).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).hom) ∧
    (∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ h₃ : T ⟶ A.U}
        (e₁ : (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
          (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩))
        (e₂ : (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩) ≅
          (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₃⟩⟩)),
        θpt hT (e₁ ≪≫ e₂) = θpt hT e₁ ≪≫ θpt hT e₂) ∧
    (∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
        (e : (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
          (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
        thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT (θpt hT e) ≫ (γ hT h₂).hom =
          (γ hT h₁).hom ≫
            gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e) := by
  have theta_inj : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      {e₁ e₂ : (ψ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (ψ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)},
      thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT e₁ =
        thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT e₂ → e₁ = e₂ := by
    intro T hT h₁ h₂ e₁ e₂ h
    apply Iso.ext
    have hf := Pseudofunctor.CoGrothendieck.Hom.congr h
    change e₁.hom ≫
        (Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).inv.app _ =
      (e₂.hom ≫
        (Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).inv.app _) ≫
        eqToHom _ at hf
    erw [eqToHom_refl, Category.comp_id] at hf
    exact (cancel_mono
      ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).inv.app _)).mp hf
  refine ⟨?_, ?_, ?_⟩
  · intro T' T f hT' hT h₁ h₂ e
    have hgFE : gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h₁ ≫
        gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e =
        gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT'
          (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
            (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
            ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm)) ≫
        gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h₂ := by
      have h := congrArg (fun u => (fromAlgBigCat B S hS 𝒴 h𝒴 hAY).map
        (g.hom.hom.map ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).map u)))
        (psiBigHomF_thetaBigHom_comm B hS (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
          f hT' hT e)
      simp only [Functor.map_comp] at h
      exact h
    have hgF2γ : gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h₂ ≫
        (γ hT h₂).inv =
        (γ hT' (f ≫ h₂)).inv ≫
          psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h₂ := by
      have h := congrArg (fun u => (γ hT' (f ≫ h₂)).inv ≫ u ≫ (γ hT h₂).inv)
        (hγF f hT' hT h₂)
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
        Iso.hom_inv_id, Category.id_comp, Category.comp_id] at h
      exact h.symm
    have hgFE' : ((γ hT' (f ≫ h₁)).hom ≫
        gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h₁) ≫
        gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e =
        ((γ hT' (f ≫ h₁)).hom ≫
        gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT'
          (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
            (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
            ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm))) ≫
        gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h₂ := by
      rw [Category.assoc, hgFE, ← Category.assoc]
    have hEqTot : psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h₁ ≫
        ((γ hT h₁).hom ≫
          gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e ≫
          (γ hT h₂).inv) =
        ((γ hT' (f ≫ h₁)).hom ≫
          gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT'
            (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
              (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
              ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm)) ≫
          (γ hT' (f ≫ h₂)).inv) ≫
        psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h₂ := by
      calc psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h₁ ≫
            ((γ hT h₁).hom ≫
              gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e ≫
              (γ hT h₂).inv)
          = (((γ hT' (f ≫ h₁)).hom ≫
              gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h₁) ≫
              gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e) ≫
              (γ hT h₂).inv := by
            simp only [← Category.assoc, hγF f hT' hT h₁]
        _ = (((γ hT' (f ≫ h₁)).hom ≫
              gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT'
                (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
                  (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
                  ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm))) ≫
              gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h₂) ≫
              (γ hT h₂).inv := by
            rw [hgFE']
        _ = ((γ hT' (f ≫ h₁)).hom ≫
              gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT'
                (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
                  (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
                  ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm))) ≫
              ((γ hT' (f ≫ h₂)).inv ≫
                psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h₂) := by
            rw [Category.assoc ((γ hT' (f ≫ h₁)).hom ≫
              gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT'
                (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
                  (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
                  ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm)))
              (gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h₂)
              (γ hT h₂).inv, hgF2γ]
        _ = ((γ hT' (f ≫ h₁)).hom ≫
              gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT'
                (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
                  (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
                  ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm)) ≫
              (γ hT' (f ≫ h₂)).inv) ≫
            psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h₂ := by
          simp only [← Category.assoc]
    have heq : θpt hT' (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
          (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
          ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm)) =
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
          (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso (θpt hT e) ≪≫
          ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm) := by
      apply theta_inj hT'
      haveI hψ1lift : (toBigFppfProj B S hS 𝒴).IsHomLift
          (thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT'
            (θpt hT' (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
              (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
              ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm)))).base
          (thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT'
            (θpt hT' (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
              (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
              ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm)))) :=
        IsHomLift.of_fac' _ _ _ (toBigFppfProj_obj B S hS 𝒴 _)
          (toBigFppfProj_obj B S hS 𝒴 _) (toBigFppfProj_map B S hS 𝒴 _)
      haveI hψ2lift : (toBigFppfProj B S hS 𝒴).IsHomLift
          (thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT'
            (θpt hT' (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
              (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
              ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm)))).base
          (thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT'
            (((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
              (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso (θpt hT e) ≪≫
              ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm))) := by
        refine IsHomLift.of_fac' _ _ _ (toBigFppfProj_obj B S hS 𝒴 _)
          (toBigFppfProj_obj B S hS 𝒴 _) ?_
        rw [toBigFppfProj_map]
        rfl
      haveI hpsiFlift : (toBigFppfProj B S hS 𝒴).IsHomLift
          (psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h₂).base
          (psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h₂) :=
        IsHomLift.of_fac' _ _ _ (toBigFppfProj_obj B S hS 𝒴 _)
          (toBigFppfProj_obj B S hS 𝒴 _) (toBigFppfProj_map B S hS 𝒴 _)
      haveI : (toBigFppfProj B S hS 𝒴).IsStronglyCartesian
          (psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h₂).base
          (psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h₂) :=
        (toBigFppfProj_isFiberedInGroupoids B S hS 𝒴).isStronglyCartesian_homLift _ _
      refine Functor.IsStronglyCartesian.ext (toBigFppfProj B S hS 𝒴)
        (psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h₂).base
        (psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h₂)
        (thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT'
          (θpt hT' (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
            (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
            ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm)))).base
        (ψ := thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT'
          (θpt hT' (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
            (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e ≪≫
            ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm))))
        (ψ' := thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT'
          (((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≪≫
            (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso (θpt hT e) ≪≫
            ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)).symm))) ?_
      rw [hθpt hT']
      erw [← hEqTot, ← hθpt hT e]
      exact psiBigHomF_thetaBigHom_comm B hS (𝒳.atlasStr A) ψ hψstr f hT' hT (θpt hT e)
    rw [heq]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · intro T hT h₁ h₂ h₃ e₁ e₂
    apply theta_inj hT
    rw [hθpt hT (e₁ ≪≫ e₂),
      thetaBigHom_comp B hS (𝒳.atlasStr A) ψ hψstr hT (θpt hT e₁) (θpt hT e₂),
      hθpt hT e₁, hθpt hT e₂]
    have hgEcomp : gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT (e₁ ≪≫ e₂) =
        gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e₁ ≫
        gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e₂ := by
      have h := congrArg (fun u => (fromAlgBigCat B S hS 𝒴 h𝒴 hAY).map
        (g.hom.hom.map ((toAlgBigCat B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩).map u)))
        (thetaBigHom_comp B hS (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A) hT e₁ e₂)
      simp only [Functor.map_comp] at h
      exact h
    simp only [hgEcomp, Category.assoc, Iso.inv_hom_id_assoc]
  · intro T hT h₁ h₂ e
    rw [hθpt hT e]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Construct the descent identifications on the restricted site by conjugation
along the atlas comparison. -/
private theorem exists_atlas_identification_on_big_site
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩ ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
    (γ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h ≅
        gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT h)
    (hγF : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      (h : T ⟶ A.U),
      psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h ≫ (γ hT h).hom =
        (γ hT' (f ≫ h)).hom ≫
          gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h)
    (hγlift : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfProj B S hS 𝒴).IsHomLift
        (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (γ hT h).hom) :
    ∃ (θ : ∀ {T : Scheme.{u}} (hT : B.Contains T)
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
        ((A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b) →
        ((ψ.app (.mk (op T))).toFunctor.obj a ≅
          (ψ.app (.mk (op T))).toFunctor.obj b))
      (hθnat : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
        (hT' : B.Contains T') (hT : B.Contains T)
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b),
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a).hom ≫
          ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (θ hT e).hom) =
        (θ hT' ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a ≪≫
          ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
          ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app b).symm)).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app b).hom)
      (hθcoc : ∀ {T : Scheme.{u}} (hT : B.Contains T)
        {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b)
        (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅
          (A.map.app (.mk (op T))).toFunctor.obj c),
        θ hT (e₁ ≪≫ e₂) = θ hT e₁ ≪≫ θ hT e₂),
      ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
        (e : (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
          (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
        thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT (θ hT e) ≫ (γ hT h₂).hom =
          (γ hT h₁).hom ≫
            gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e := by
  obtain ⟨θpt, hθpt⟩ := exists_thetaPt_of_gamma B S hS h𝒳 h𝒴 hAY A R π hAU hπU g ψ
    hψstr γ hγF hγlift
  obtain ⟨hnat, hcoc, hfinal⟩ := thetaPt_properties B S hS h𝒳 h𝒴 hAY A R π hAU hπU g ψ
    hψstr γ hγF θpt hθpt
  let θgen : ∀ {T : Scheme.{u}} (hT : B.Contains T)
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b) :=
    fun {T} hT {a b} e => by
      obtain ⟨⟨h₁⟩⟩ := a
      obtain ⟨⟨h₂⟩⟩ := b
      exact θpt hT e
  refine ⟨θgen, ?_, ?_, ?_⟩
  · intro T' T f hT' hT a b e
    obtain ⟨⟨h₁⟩⟩ := a
    obtain ⟨⟨h₂⟩⟩ := b
    exact hnat f hT' hT e
  · intro T hT a b c e₁ e₂
    obtain ⟨⟨h₁⟩⟩ := a
    obtain ⟨⟨h₂⟩⟩ := b
    obtain ⟨⟨h₃⟩⟩ := c
    exact hcoc hT e₁ e₂
  · intro T hT h₁ h₂ e
    exact hfinal hT e

/-- Étale descent extends the restricted identifications across the atlas relation. -/
private theorem exists_atlas_identification_extension
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (h𝒴 : IsAlgebraicStack 𝒴.X)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (hπU : B.Contains π.U)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (θB : ∀ {T : Scheme.{u}} (hT : B.Contains T)
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
        ((A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b) →
        ((ψ.app (.mk (op T))).toFunctor.obj a ≅
          (ψ.app (.mk (op T))).toFunctor.obj b))
    (hθBnat : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
        (hT' : B.Contains T') (hT : B.Contains T)
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b),
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a).hom ≫
          ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (θB hT e).hom) =
        (θB hT' ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a ≪≫
          ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
          ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app b).symm)).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app b).hom)
    (hθBcoc : ∀ {T : Scheme.{u}} (hT : B.Contains T)
        {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b)
        (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅
          (A.map.app (.mk (op T))).toFunctor.obj c),
        θB hT (e₁ ≪≫ e₂) = θB hT e₁ ≪≫ θB hT e₂) :
    ∃ (θ : ∀ {T : Scheme.{u}}
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
        ((A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b) →
        ((ψ.app (.mk (op T))).toFunctor.obj a ≅
          (ψ.app (.mk (op T))).toFunctor.obj b))
      (hθnat : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b),
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a).hom ≫
          ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (θ e).hom) =
        (θ ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a ≪≫
          ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
          ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app b).symm)).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app b).hom)
      (hθcoc : ∀ {T : Scheme.{u}}
        {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b)
        (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅
          (A.map.app (.mk (op T))).toFunctor.obj c),
        θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂),
      ∀ {T : Scheme.{u}} (hT : B.Contains T)
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b), θ e = θB hT e := by
  obtain ⟨Q, -⟩ := (h𝒴.diagonal A.U ψ).2.2 A.U ψ
  have homEq : ∀ {T : Scheme.{u}} (a a' : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))
      (f g : a ⟶ a'), f = g := by
    intro T a a' f g
    change (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj A.U)).obj
      (.mk (op T)) at a a'
    exact @Subsingleton.elim (a ⟶ a') inferInstance f g
  have objEq : ∀ {T : Scheme.{u}} (a a' : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      (a ⟶ a') → a = a' := by
    intro T a a' h
    change (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj A.U)).obj
      (.mk (op T)) at a a'
    exact (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv _).injective
      (CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom h)
  have isoA : ∀ {T : Scheme.{u}} (a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))
      (j j' : (A.map.app (.mk (op T))).toFunctor.obj a ≅ (A.map.app (.mk (op T))).toFunctor.obj b),
      ((⟨a, b, j⟩ : CategoricalPullback (A.map.app (.mk (op T))).toFunctor
        (A.map.app (.mk (op T))).toFunctor) ≅ ⟨a, b, j'⟩) → j = j' := by
    intro T a b j j' i
    have h1 : i.hom.fst = 𝟙 a := homEq _ _ _ _
    have h2 : i.hom.snd = 𝟙 b := homEq _ _ _ _
    have w := i.hom.w
    rw [h1, h2] at w
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at w
    exact Iso.ext w.symm
  have isoψ : ∀ {T : Scheme.{u}} (a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))
      (j j' : (ψ.app (.mk (op T))).toFunctor.obj a ≅ (ψ.app (.mk (op T))).toFunctor.obj b),
      ((⟨a, b, j⟩ : CategoricalPullback (ψ.app (.mk (op T))).toFunctor
        (ψ.app (.mk (op T))).toFunctor) ≅ ⟨a, b, j'⟩) → j = j' := by
    intro T a b j j' i
    have h1 : i.hom.fst = 𝟙 a := homEq _ _ _ _
    have h2 : i.hom.snd = 𝟙 b := homEq _ _ _ _
    have w := i.hom.w
    rw [h1, h2] at w
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at w
    exact Iso.ext w.symm
  -- restriction of identifications
  let resA : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅ (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((A.map.app (.mk (op T'))).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) ≅
        (A.map.app (.mk (op T'))).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj b)) :=
    fun {T' T} f {a b} e =>
      (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a ≪≫
        ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app b).symm
  let resψ : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅ (ψ.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T'))).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) ≅
        (ψ.app (.mk (op T'))).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj b)) :=
    fun {T' T} f {a b} e =>
      (Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a ≪≫
        ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app b).symm
  have resA_trans : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
      {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅ (A.map.app (.mk (op T))).toFunctor.obj b)
      (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅ (A.map.app (.mk (op T))).toFunctor.obj c),
      resA f (e₁ ≪≫ e₂) = resA f e₁ ≪≫ resA f e₂ := by
    intro T' T f a b c e₁ e₂
    ext
    simp [resA]
  have resψ_trans : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
      {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e₁ : (ψ.app (.mk (op T))).toFunctor.obj a ≅ (ψ.app (.mk (op T))).toFunctor.obj b)
      (e₂ : (ψ.app (.mk (op T))).toFunctor.obj b ≅ (ψ.app (.mk (op T))).toFunctor.obj c),
      resψ f (e₁ ≪≫ e₂) = resψ f e₁ ≪≫ resψ f e₂ := by
    intro T' T f a b c e₁ e₂
    ext
    simp [resψ]
  -- the map of fibre products over schemes of `B`
  let φ : ∀ {T : Scheme.{u}} (_ : B.Contains T),
      CategoricalPullback (A.map.app (.mk (op T))).toFunctor (A.map.app (.mk (op T))).toFunctor →
      CategoricalPullback (ψ.app (.mk (op T))).toFunctor (ψ.app (.mk (op T))).toFunctor :=
    fun hT c => ⟨c.fst, c.snd, θB hT c.iso⟩
  have φ_congr : ∀ {T : Scheme.{u}} (hT : B.Contains T)
      (c c' : CategoricalPullback (A.map.app (.mk (op T))).toFunctor
        (A.map.app (.mk (op T))).toFunctor), (c ≅ c') → Q.pointOf (φ hT c) = Q.pointOf (φ hT c') := by
    intro T hT c c' i
    obtain ⟨a, b, e⟩ := c
    obtain ⟨a', b', e'⟩ := c'
    obtain rfl := objEq a a' i.hom.fst
    obtain rfl := objEq b b' i.hom.snd
    obtain rfl := isoA a b e e' i
    rfl
  have θBres : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅ (A.map.app (.mk (op T))).toFunctor.obj b),
      θB hT' (resA f e) = resψ f (θB hT e) := by
    intro T' T f hT' hT a b e
    ext
    change _ = _ ≫ _ ≫ _
    rw [← Category.assoc]
    erw [hθBnat f hT' hT e, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have φ_res : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      (c : CategoricalPullback (A.map.app (.mk (op T))).toFunctor
        (A.map.app (.mk (op T))).toFunctor),
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ψ ψ f.op).obj (φ hT c) =
        φ hT' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map f.op).obj c) := by
    intro T' T f hT' hT c
    exact congrArg (CategoricalPullback.mk _ _) (θBres f hT' hT c.iso).symm
  have hterm : Limits.IsTerminal (Stacks.AlgebraicGeometry.integerBase.{u}) := specULiftZIsTerminal
  have hZ : B.Contains Stacks.AlgebraicGeometry.integerBase.{u} := B.contains_integerBase
  let qT : ∀ F : SchemePresheaf.{u}, F ⟶ yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u} := fun F =>
    { app := fun T => TypeCat.ofHom fun _ => hterm.from T.unop
      naturality := fun _ _ _ => by
        ext x
        exact hterm.hom_ext _ _ }
  have toZ : ∀ {F : SchemePresheaf.{u}} (k k' : F ⟶ yoneda.obj Stacks.AlgebraicGeometry.integerBase.{u}), k = k' := by
    intro F k k'
    ext T x
    exact hterm.hom_ext _ _
  have mem : ∀ (F : SchemePresheaf.{u}) (X : (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ)ᵒᵖ)
      (y : F.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj X.unop))),
      y ∈ (spaceRestriction B Stacks.AlgebraicGeometry.integerBase hZ F (qT F)).obj X := by
    intro F X y
    rw [mem_spaceRestriction_iff]
    exact hterm.hom_ext _ _
  have extU : ∀ (k k' : R.space ⟶ yoneda.obj A.U),
      (∀ (T : Scheme.{u}), B.Contains T → ∀ x : R.space.obj (op T),
        k.app (op T) x = k'.app (op T) x) → k = k' := by
    intro k k' h
    let g : (spaceRestriction B Stacks.AlgebraicGeometry.integerBase hZ R.space (qT _)).toFunctor ⟶
        (spaceRestriction B Stacks.AlgebraicGeometry.integerBase hZ (yoneda.obj A.U) (qT _)).toFunctor :=
      { app := fun X => TypeCat.ofHom fun x => ⟨k.app _ x.1, mem _ X _⟩
        naturality := fun X Y f => by
          ext x
          apply Subtype.ext
          exact k.naturality_apply _ _ }
    have hu := existsUnique_hom_of_spaceRestriction B Stacks.AlgebraicGeometry.integerBase hZ R.isAlgebraicSpace.isSheaf
      (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj A.U).isSheaf (qT _) (qT _) π hπU g
    exact hu.unique ⟨toZ _ _, fun X x => rfl⟩
      ⟨toZ _ _, fun X x => h _ (X.unop.left.property) x.1⟩
  have gmem : ∀ {T : Scheme.{u}} (hT : B.Contains T) {T' : Scheme.{u}} (v : T' ⟶ T)
      (hT' : B.Contains T') (x : R.space.obj (op T)),
      Q.pointOf (φ hT' (R.objOf (R.space.map v.op x))) =
        Q.space.map v.op (Q.pointOf (φ hT (R.objOf x))) := by
    intro T hT T' v hT' x
    obtain ⟨i⟩ := (R.pointOf_eq_iff (c := R.objOf (R.space.map v.op x))
      (d := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map v.op).obj (R.objOf x))).1
      (by rw [R.pointOf_restrict, R.pointOf_objOf, R.pointOf_objOf])
    rw [φ_congr hT' _ _ i, ← φ_res v hT' hT, Q.pointOf_restrict]
  have hY : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ)ᵒᵖ),
      B.Contains ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj X.unop) := fun X => X.unop.left.property
  let g : (spaceRestriction B Stacks.AlgebraicGeometry.integerBase hZ R.space (qT _)).toFunctor ⟶
      (spaceRestriction B Stacks.AlgebraicGeometry.integerBase hZ Q.space (qT _)).toFunctor :=
    { app := fun X => TypeCat.ofHom fun x => ⟨Q.pointOf (φ (hY X) (R.objOf x.1)), mem _ X _⟩
      naturality := fun X Y f => by
        ext x
        apply Subtype.ext
        exact gmem (hY X) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).map f.unop) (hY Y) x.1 }
  obtain ⟨F, ⟨-, hF⟩, -⟩ := existsUnique_hom_of_spaceRestriction B Stacks.AlgebraicGeometry.integerBase hZ
    R.isAlgebraicSpace.isSheaf Q.isAlgebraicSpace.isSheaf (qT _) (qT _) π hπU g
  have hFB : ∀ {T : Scheme.{u}} (hT : B.Contains T) (x : R.space.obj (op T)),
      F.app (op T) x = Q.pointOf (φ hT (R.objOf x)) := by
    intro T hT x
    exact (hF (op (Stacks.AlgebraicGeometry.siteObject B Stacks.AlgebraicGeometry.integerBase hZ hT (hterm.from T))) ⟨x, mem _ _ _⟩).symm
  have objPt : ∀ {T : Scheme.{u}} (c : CategoricalPullback (ψ.app (.mk (op T))).toFunctor
      (ψ.app (.mk (op T))).toFunctor), Nonempty (Q.objOf (Q.pointOf c) ≅ c) := fun c =>
    Q.pointOf_eq_iff.1 (Q.pointOf_objOf _)
  have objPtR : ∀ {T : Scheme.{u}} (c : CategoricalPullback (A.map.app (.mk (op T))).toFunctor
      (A.map.app (.mk (op T))).toFunctor), Nonempty (R.objOf (R.pointOf c) ≅ c) := fun c =>
    R.pointOf_eq_iff.1 (R.pointOf_objOf _)
  have hsrc : F ≫ Q.toSource = R.toSource := by
    refine extU _ _ fun T hT x => ?_
    change Q.toSource.app (op T) (F.app (op T) x) = R.toSource.app (op T) x
    rw [hFB hT, Q.toSource_app, R.toSource_app]
    obtain ⟨i⟩ := objPt (φ hT (R.objOf x))
    exact congrArg _ (objEq _ _ i.hom.fst)
  have hbase : F ≫ Q.toBase = R.toBase := by
    refine extU _ _ fun T hT x => ?_
    change Q.toBase.app (op T) (F.app (op T) x) = R.toBase.app (op T) x
    rw [hFB hT, Q.toBase_app, R.toBase_app]
    obtain ⟨i⟩ := objPt (φ hT (R.objOf x))
    exact congrArg _ (objEq _ _ i.hom.snd)
  have ex : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅ (A.map.app (.mk (op T))).toFunctor.obj b),
      ∃ j : (ψ.app (.mk (op T))).toFunctor.obj a ≅ (ψ.app (.mk (op T))).toFunctor.obj b,
        Q.pointOf (⟨a, b, j⟩ : CategoricalPullback (ψ.app (.mk (op T))).toFunctor
          (ψ.app (.mk (op T))).toFunctor) = F.app (op T) (R.pointOf ⟨a, b, e⟩) := by
    intro T a b e
    obtain ⟨i⟩ := objPtR ⟨a, b, e⟩
    set x := R.pointOf (⟨a, b, e⟩ : CategoricalPullback (A.map.app (.mk (op T))).toFunctor
      (A.map.app (.mk (op T))).toFunctor) with hx
    have h1 : (Q.objOf (F.app (op T) x)).fst = a := by
      have h := congrArg (fun k => k.app (op T) x) hsrc
      change Q.toSource.app (op T) (F.app (op T) x) = R.toSource.app (op T) x at h
      rw [Q.toSource_app, R.toSource_app] at h
      exact ((Pseudofunctor.ofPresheaf.objEquiv _).injective h).trans (objEq _ _ i.hom.fst)
    have h2 : (Q.objOf (F.app (op T) x)).snd = b := by
      have h := congrArg (fun k => k.app (op T) x) hbase
      change Q.toBase.app (op T) (F.app (op T) x) = R.toBase.app (op T) x at h
      rw [Q.toBase_app, R.toBase_app] at h
      exact ((Pseudofunctor.ofPresheaf.objEquiv _).injective h).trans (objEq _ _ i.hom.snd)
    have hy := Q.pointOf_objOf (F.app (op T) x)
    revert h1 h2 hy
    generalize Q.objOf (F.app (op T) x) = d
    obtain ⟨d1, d2, j⟩ := d
    rintro rfl rfl hy
    exact ⟨j, hy⟩
  choose θ hθ using @ex
  have uniq : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅ (A.map.app (.mk (op T))).toFunctor.obj b)
      (j : (ψ.app (.mk (op T))).toFunctor.obj a ≅ (ψ.app (.mk (op T))).toFunctor.obj b),
      Q.pointOf (⟨a, b, j⟩ : CategoricalPullback (ψ.app (.mk (op T))).toFunctor
          (ψ.app (.mk (op T))).toFunctor) = F.app (op T) (R.pointOf ⟨a, b, e⟩) → θ e = j := by
    intro T a b e j h
    obtain ⟨i⟩ := Q.pointOf_eq_iff.1 ((hθ e).trans h.symm)
    exact isoψ _ _ _ _ i
  have θB_eq : ∀ {T : Scheme.{u}} (hT : B.Contains T)
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅ (A.map.app (.mk (op T))).toFunctor.obj b),
      θ e = θB hT e := by
    intro T hT a b e
    refine uniq e _ ?_
    obtain ⟨i⟩ := objPtR ⟨a, b, e⟩
    rw [hFB hT]
    exact (φ_congr hT _ _ i).symm
  have θres : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅ (A.map.app (.mk (op T))).toFunctor.obj b),
      θ (resA f e) = resψ f (θ e) := by
    intro T' T f a b e
    refine uniq _ _ ?_
    change Q.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ψ ψ f.op).obj ⟨a, b, θ e⟩) =
      F.app (op T') (R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map f.op).obj
        ⟨a, b, e⟩))
    rw [Q.pointOf_restrict, R.pointOf_restrict, hθ e]
    exact (F.naturality_apply f.op _).symm
  have coc : ∀ {T : Scheme.{u}}
      {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅ (A.map.app (.mk (op T))).toFunctor.obj b)
      (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅ (A.map.app (.mk (op T))).toFunctor.obj c),
      θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂ := by
    -- restriction preserves the cocycle identity
    have coc_res : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
        {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅ (A.map.app (.mk (op T))).toFunctor.obj b)
        (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅ (A.map.app (.mk (op T))).toFunctor.obj c),
        θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂ → θ (resA f e₁ ≪≫ resA f e₂) = θ (resA f e₁) ≪≫ θ (resA f e₂) := by
      intro T' T f a b c e₁ e₂ h
      rw [← resA_trans, θres, θres, θres, h, resψ_trans]
    -- the identity only depends on the objects of the fibre product
    have coc_congr : ∀ {T : Scheme.{u}}
        (a b c a' b' c' : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))
        (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅ (A.map.app (.mk (op T))).toFunctor.obj b)
        (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅ (A.map.app (.mk (op T))).toFunctor.obj c)
        (e₁' : (A.map.app (.mk (op T))).toFunctor.obj a' ≅ (A.map.app (.mk (op T))).toFunctor.obj b')
        (e₂' : (A.map.app (.mk (op T))).toFunctor.obj b' ≅ (A.map.app (.mk (op T))).toFunctor.obj c'),
        R.pointOf ⟨a, b, e₁⟩ = R.pointOf ⟨a', b', e₁'⟩ →
        R.pointOf ⟨b, c, e₂⟩ = R.pointOf ⟨b', c', e₂'⟩ →
        θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂ → θ (e₁' ≪≫ e₂') = θ e₁' ≪≫ θ e₂' := by
      intro T a b c a' b' c' e₁ e₂ e₁' e₂' h1 h2 h
      obtain ⟨i⟩ := R.pointOf_eq_iff.1 h1
      obtain ⟨k⟩ := R.pointOf_eq_iff.1 h2
      obtain rfl := objEq a a' i.hom.fst
      obtain rfl := objEq b b' i.hom.snd
      obtain rfl := objEq c c' k.hom.snd
      obtain rfl := isoA a b e₁ e₁' i
      obtain rfl := isoA b c e₂ e₂' k
      exact h
    intro T a b c e₁ e₂
    set x₁ := R.pointOf (⟨a, b, e₁⟩ : CategoricalPullback (A.map.app (.mk (op T))).toFunctor
      (A.map.app (.mk (op T))).toFunctor) with hx₁
    set x₂ := R.pointOf (⟨b, c, e₂⟩ : CategoricalPullback (A.map.app (.mk (op T))).toFunctor
      (A.map.app (.mk (op T))).toFunctor) with hx₂
    -- an étale cover of `T` on which both points lift to the chart
    have hr := π.isEtaleAtlas.relativelyRepresentable
    have lift : ∀ x : R.space.obj (op T), ∃ (V : Scheme.{u}) (r : V ⟶ T) (v : V ⟶ π.U),
        Etale r ∧ Surjective r ∧ π.a.app (op V) v = R.space.map r.op x := by
      intro x
      let k : yoneda.obj T ⟶ R.space := yonedaEquiv.symm x
      refine ⟨hr.pullback k, hr.snd k, hr.fst' k, ?_, ?_, ?_⟩
      · exact (π.isEtaleAtlas.etale).property k _ _ (hr.isPullback k)
      · exact (π.isEtaleAtlas.surjective).property k _ _ (hr.isPullback k)
      · have h := congrArg yonedaEquiv (hr.isPullback' k).w
        simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] at h
        exact h.trans (yonedaEquiv_symm_app_apply x _ _)
    obtain ⟨V₁, r₁, v₁, het₁, hsu₁, hv₁⟩ := lift x₁
    obtain ⟨V₂, r₂, v₂, het₂, hsu₂, hv₂⟩ := lift x₂
    let W := Limits.pullback r₁ r₂
    let r : W ⟶ T := Limits.pullback.fst r₁ r₂ ≫ r₁
    have hr₂ : Limits.pullback.snd r₁ r₂ ≫ r₂ = r := Limits.pullback.condition.symm
    let w₁ : W ⟶ π.U := Limits.pullback.fst r₁ r₂ ≫ v₁
    let w₂ : W ⟶ π.U := Limits.pullback.snd r₁ r₂ ≫ v₂
    have hw₁ : π.a.app (op W) w₁ = R.space.map r.op x₁ := by
      have h := π.a.naturality_apply (Limits.pullback.fst r₁ r₂).op v₁
      rw [hv₁] at h
      refine h.trans ?_
      simp only [r, op_comp, Functor.map_comp]
      rfl
    have hw₂ : π.a.app (op W) w₂ = R.space.map r.op x₂ := by
      have h := π.a.naturality_apply (Limits.pullback.snd r₁ r₂).op v₂
      rw [hv₂] at h
      refine h.trans ?_
      rw [← hr₂]
      simp only [op_comp, Functor.map_comp]
      rfl
    -- the scheme of composable pairs of chart points lies in `B`
    let p : π.U ⟶ A.U := yonedaEquiv (π.a ≫ R.toBase)
    let q : π.U ⟶ A.U := yonedaEquiv (π.a ≫ R.toSource)
    let P := Limits.pullback p q
    have hP : B.Contains P := by
      let m : P ⟶ Limits.pullback (hterm.from π.U) (hterm.from π.U) :=
        Limits.pullback.lift (Limits.pullback.fst p q) (Limits.pullback.snd p q)
          (hterm.hom_ext _ _)
      have : Mono m := by
        constructor
        intro Z g g' h
        apply Limits.pullback.hom_ext
        · simpa [m] using congrArg (· ≫ Limits.pullback.fst _ _) h
        · simpa [m] using congrArg (· ≫ Limits.pullback.snd _ _) h
      exact Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B m (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hπU hπU)
    have hpq : ∀ (j : R.space ⟶ yoneda.obj A.U) {Z : Scheme.{u}}
        (w : Z ⟶ π.U), w ≫ yonedaEquiv (π.a ≫ j) = j.app (op Z) (π.a.app (op Z) w) := by
      intro j Z w
      exact (yonedaEquiv_naturality (π.a ≫ j) w).trans (by
        rw [yonedaEquiv_apply]
        simp)
    have hbase : ∀ (y : R.space.obj (op T))
        (z : CategoricalPullback (A.map.app (.mk (op T))).toFunctor
          (A.map.app (.mk (op T))).toFunctor), y = R.pointOf z →
        R.toBase.app (op T) y = CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
            (P := yoneda.obj A.U) (op T) z.snd ∧
        R.toSource.app (op T) y = CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
            (P := yoneda.obj A.U) (op T) z.fst := by
      intro y z hy
      obtain ⟨i⟩ := objPtR z
      rw [hy, R.toBase_app, R.toSource_app]
      exact ⟨congrArg _ (objEq _ _ i.hom.snd), congrArg _ (objEq _ _ i.hom.fst)⟩
    have hcomp : w₁ ≫ p = w₂ ≫ q := by
      rw [hpq R.toBase w₁, hpq R.toSource w₂, hw₁, hw₂,
        R.toBase.naturality_apply, R.toSource.naturality_apply, (hbase x₁ _ hx₁).1,
        (hbase x₂ _ hx₂).2]
    let g : W ⟶ P := Limits.pullback.lift w₁ w₂ hcomp
    let z₁ : R.space.obj (op P) := π.a.app (op P) (Limits.pullback.fst p q)
    let z₂ : R.space.obj (op P) := π.a.app (op P) (Limits.pullback.snd p q)
    have hg₁ : R.space.map g.op z₁ = R.space.map r.op x₁ := by
      rw [← hw₁]
      refine (π.a.naturality_apply g.op _).symm.trans ?_
      exact congrArg (π.a.app (op W)) (Limits.pullback.lift_fst w₁ w₂ hcomp)
    have hg₂ : R.space.map g.op z₂ = R.space.map r.op x₂ := by
      rw [← hw₂]
      refine (π.a.naturality_apply g.op _).symm.trans ?_
      exact congrArg (π.a.app (op W)) (Limits.pullback.lift_snd w₁ w₂ hcomp)
    -- the identity over `P`, a scheme of `B`
    have hz : R.toBase.app (op P) z₁ = R.toSource.app (op P) z₂ := by
      change R.toBase.app (op P) (π.a.app (op P) _) = R.toSource.app (op P) (π.a.app (op P) _)
      rw [← hpq R.toBase, ← hpq R.toSource]
      exact Limits.pullback.condition
    obtain ⟨α, β, ε₁, h₁⟩ : ∃ α β e, R.pointOf (⟨α, β, e⟩ : CategoricalPullback
        (A.map.app (.mk (op P))).toFunctor (A.map.app (.mk (op P))).toFunctor) = z₁ :=
      ⟨_, _, (R.objOf z₁).iso, R.pointOf_objOf z₁⟩
    obtain ⟨β', γ, ε₂, h₂⟩ : ∃ β' γ e, R.pointOf (⟨β', γ, e⟩ : CategoricalPullback
        (A.map.app (.mk (op P))).toFunctor (A.map.app (.mk (op P))).toFunctor) = z₂ :=
      ⟨_, _, (R.objOf z₂).iso, R.pointOf_objOf z₂⟩
    obtain rfl : β = β' := by
      apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U) (op P)).injective
      obtain ⟨i⟩ := objPtR ⟨α, β, ε₁⟩
      obtain ⟨k⟩ := objPtR ⟨β', γ, ε₂⟩
      rw [h₁] at i
      rw [h₂] at k
      rw [R.toBase_app, R.toSource_app] at hz
      exact ((congrArg _ (objEq _ _ i.hom.snd)).symm.trans hz).trans
        (congrArg _ (objEq _ _ k.hom.fst))
    have cocP : θ (ε₁ ≪≫ ε₂) = θ ε₁ ≪≫ θ ε₂ := by
      rw [θB_eq hP, θB_eq hP, θB_eq hP, hθBcoc]
    have cocW := coc_res g ε₁ ε₂ cocP
    have P1 : R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map g.op).obj
          ⟨α, β, ε₁⟩) =
        R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map r.op).obj
          ⟨a, b, e₁⟩) := by
      rw [R.pointOf_restrict, R.pointOf_restrict, h₁]
      exact hg₁
    have P2 : R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map g.op).obj
          ⟨β, γ, ε₂⟩) =
        R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map r.op).obj
          ⟨b, c, e₂⟩) := by
      rw [R.pointOf_restrict, R.pointOf_restrict, h₂]
      exact hg₂
    have cocr := coc_congr _ _ _ _ _ _ _ _ (resA r e₁) (resA r e₂) P1 P2 cocW
    rw [← resA_trans, θres, θres, θres, ← resψ_trans] at cocr
    -- descend along the cover, using that the representing space is a sheaf
    refine uniq _ _ ?_
    have : Etale r := by
      dsimp only [r]
      have := het₁
      have := het₂
      infer_instance
    have : Surjective r := by
      have := hsu₁
      have := hsu₂
      dsimp only [r]
      infer_instance
    have hsheaf : Presieve.IsSheafFor Q.space (Presieve.singleton r) := by
      have hr_mem : Presieve.singleton r ∈ Scheme.fppfPrecoverage T := by
        refine ⟨?_, ?_⟩
        · rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
          intro t
          obtain ⟨t', ht'⟩ := r.surjective t
          exact ⟨W, r, Presieve.singleton_self r, t', ht'⟩
        · intro Z k hk
          cases hk
          exact ⟨inferInstance, inferInstance⟩
      rw [Presieve.isSheafFor_iff_generate]
      exact (isSheaf_iff_isSheaf_of_type _ _).1 Q.isAlgebraicSpace.isSheaf _
        (Precoverage.generate_mem_toGrothendieck hr_mem)
    have key : Q.space.map r.op (Q.pointOf (⟨a, c, θ e₁ ≪≫ θ e₂⟩ : CategoricalPullback
          (ψ.app (.mk (op T))).toFunctor (ψ.app (.mk (op T))).toFunctor)) =
        Q.space.map r.op (F.app (op T) (R.pointOf ⟨a, c, e₁ ≪≫ e₂⟩)) := by
      rw [← hθ (e₁ ≪≫ e₂), ← Q.pointOf_restrict, ← Q.pointOf_restrict]
      change Q.pointOf ⟨_, _, resψ r (θ e₁ ≪≫ θ e₂)⟩ = Q.pointOf ⟨_, _, resψ r (θ (e₁ ≪≫ e₂))⟩
      rw [cocr]
    refine Presieve.isSeparatedFor_singleton.1 hsheaf.isSeparatedFor key
  refine ⟨θ, ?_, coc, θB_eq⟩
  intro T' T f a b e
  have h := congrArg Iso.hom (θres f e)
  change (θ (resA f e)).hom = _ ≫ _ ≫ _ at h
  change _ = (θ (resA f e)).hom ≫ _
  rw [h]
  simp

/-- The descent identification `θ` from `ψ` and `γ` (step of D2): over schemes of `B`,
`θ` is transported from `g` along `γ`; over a general scheme it is obtained from the
identification over the étale chart `π.U` of `R = U ×_𝒳 U` by the sheaf property of the
`Isom` spaces of `𝒴`, and naturality and the cocycle condition follow from uniqueness in
that sheaf. Route: define `θ` on `π.U` from `g` and `γ`, descend along the étale
presentation `π` to `R`, then pull back along the classifying morphism of an isomorphism
of atlas points. -/
private theorem exists_theta_of_psi_gamma
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩ ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
    (γ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h ≅
        gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT h)
    (hγF : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      (h : T ⟶ A.U),
      psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h ≫ (γ hT h).hom =
        (γ hT' (f ≫ h)).hom ≫
          gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h)
    (hγlift : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfProj B S hS 𝒴).IsHomLift
        (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (γ hT h).hom) :
    ∃ (θ : ∀ {T : Scheme.{u}}
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
        ((A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b) →
        ((ψ.app (.mk (op T))).toFunctor.obj a ≅
          (ψ.app (.mk (op T))).toFunctor.obj b))
      (hθnat : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b),
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a).hom ≫
          ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (θ e).hom) =
        (θ ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a ≪≫
          ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
          ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app b).symm)).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app b).hom)
      (hθcoc : ∀ {T : Scheme.{u}}
        {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b)
        (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅
          (A.map.app (.mk (op T))).toFunctor.obj c),
        θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂),
      ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
        (e : (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
          (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
        thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT (θ e) ≫ (γ hT h₂).hom =
          (γ hT h₁).hom ≫
            gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e := by
  obtain ⟨θB, hθBnat, hθBcoc, hθBg⟩ :=
    exists_atlas_identification_on_big_site B S hS h𝒳 h𝒴 hAY A R π hAU hπU g ψ hψstr γ hγF hγlift
  obtain ⟨θ, hθnat, hθcoc, hθeq⟩ :=
    exists_atlas_identification_extension B h𝒴 A R π hπU ψ θB hθBnat hθBcoc
  refine ⟨θ, hθnat, hθcoc, ?_⟩
  intro T hT h₁ h₂ e
  dsimp only
  rw [hθeq hT e]
  exact hθBg hT e

/-- D2 (descent data from a restricted 1-morphism): applying `g` to the atlas point of `𝒳`
over each scheme of `B` gives a morphism `ψ` out of the atlas scheme into `𝒴` over all
schemes, with descent identification `θ` on atlas points with isomorphic images in `𝒳`,
natural and cocycle-compatible, together with a coherent family of isomorphisms `γ`
comparing `ψ` with `g` on atlas points over schemes of `B`: natural in base change and in
isomorphisms of atlas points (through `θ`). A bare pointwise iso would not force the
conclusion of D3; the coherence is the true hypothesis.
The identification over `R = U ×_𝒳 U` is obtained on its étale chart `π.U` (a scheme of
`B`, where `g` applies) and extended to `R` by the sheaf property of the `Isom` spaces of
`𝒴`. -/
private theorem exists_atlasDescentData_of_map
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 ⟨A, R, π, hAU, hπU⟩ ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY) :
    ∃ (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
      (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
        𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
      (θ : ∀ {T : Scheme.{u}}
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
        ((A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b) →
        ((ψ.app (.mk (op T))).toFunctor.obj a ≅
          (ψ.app (.mk (op T))).toFunctor.obj b))
      (hθnat : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b),
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a).hom ≫
          ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (θ e).hom) =
        (θ ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a ≪≫
          ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
          ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app b).symm)).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app b).hom)
      (hθcoc : ∀ {T : Scheme.{u}}
        {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
        (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅
          (A.map.app (.mk (op T))).toFunctor.obj b)
        (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅
          (A.map.app (.mk (op T))).toFunctor.obj c),
        θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂)
      (γ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
        psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h ≅
          gAtlasBigObj B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT h)
      (hγF : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
        (h : T ⟶ A.U),
        psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h ≫ (γ hT h).hom =
          (γ hT' (f ≫ h)).hom ≫
            gAtlasBigMorphF B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g f hT' hT h)
      (hγE : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
        (e : (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
          (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
        thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT (θ e) ≫ (γ hT h₂).hom =
          (γ hT h₁).hom ≫
            gAtlasBigMorphE B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY A hAU g hT e),
      ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
        (toBigFppfProj B S hS 𝒴).IsHomLift
          (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (γ hT h).hom := by
  obtain ⟨ψ, hψstr, γ, hγF, hγlift⟩ :=
    exists_psi_gamma_of_map B S hS h𝒳 h𝒴 hAY A R π hAU hπU g
  obtain ⟨θ, hθnat, hθcoc, hγE⟩ :=
    exists_theta_of_psi_gamma B S hS h𝒳 h𝒴 hAY A R π hAU hπU g ψ hψstr γ hγF hγlift
  exact ⟨ψ, hψstr, θ, hθnat, hθcoc, γ, hγF, hγE, hγlift⟩

/-- Transport of the invertible modification `η` to the total category (step of D3):
at an atlas point over a scheme of `B`, the `η`-component is an isomorphism in the fibre
of `𝒴`, hence an isomorphism over the identity in the big fppf total category from the
image of the atlas point under `p` to its `ψ`-value; this transported family is natural
in base change (by `η`-naturality) and compatible with isomorphisms of atlas points
through `θ` (by `hηθ`). -/
private theorem exists_etaBigIso_F_E
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (p : StackOver.Hom 𝒳 𝒴)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
    (η : Pseudofunctor.StrongTrans.Modification
      (A.map.vcomp (p.left : 𝒳.X.toSchPseudofunctor.StrongTrans
        𝒴.X.toSchPseudofunctor)) ψ)
    (θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b))
    (hη : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((η.app (.mk (op T))).toNatTrans.app a))
    (hηθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((p.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (η.app (.mk (op T))).toNatTrans.app b =
      (η.app (.mk (op T))).toNatTrans.app a ≫ (θ e).hom) :
    ∃ (ηpts : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
        (toBigFppfFunctor B S hS p).obj (atlasBigObj B hS 𝒳 A hT h) ≅
          psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h),
      (∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
        (h : T ⟶ A.U),
        (toBigFppfFunctor B S hS p).map (atlasBigMorphF B hS 𝒳 A f hT' hT h) ≫
            (ηpts hT h).hom =
          (ηpts hT' (f ≫ h)).hom ≫
            psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h) ∧
      (∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
        (e : (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
          (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
        (toBigFppfFunctor B S hS p).map (atlasBigMorphE B hS 𝒳 A hT e) ≫
            (ηpts hT h₂).hom =
          (ηpts hT h₁).hom ≫
            thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT (θ e)) ∧
      ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
        (toBigFppfProj B S hS 𝒴).IsHomLift
          (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (ηpts hT h).hom := by
  have hCG_inj : ∀ {a b : ToBigFppfObj B S hS 𝒴} {u v : a ⟶ b},
      (toCoGroth B S hS 𝒴).map u = (toCoGroth B S hS 𝒴).map v → u = v := by
    intro a b u v huv
    rw [toCoGroth_def] at huv
    have hb : (show ToBigFppfHom a b from u).base = (show ToBigFppfHom a b from v).base := by
      ext
      exact congrArg Pseudofunctor.CoGrothendieck.Hom.base huv
    exact ToBigFppfHom.ext hb (Pseudofunctor.CoGrothendieck.Hom.congr huv)
  let mkY : ∀ {X Y : Scheme.{u}} {a : 𝒴.X.toSchPseudofunctor.obj ⟨op X⟩}
      {b : 𝒴.X.toSchPseudofunctor.obj ⟨op Y⟩} (u : X ⟶ Y)
      (f : a ⟶ (𝒴.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj b),
      (⟨X, a⟩ : Pseudofunctor.CoGrothendieck 𝒴.X.toSchPseudofunctor) ⟶ ⟨Y, b⟩ :=
    fun u f => ⟨u, f⟩
  have hCG_vert_comp : ∀ {X Y : Scheme.{u}} (u : X ⟶ Y)
      {a b : 𝒴.X.toSchPseudofunctor.obj ⟨op X⟩} {z : 𝒴.X.toSchPseudofunctor.obj ⟨op Y⟩}
      (k : a ⟶ b) (m : b ⟶ (𝒴.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj z),
      mkY (𝟙 X) (k ≫ (𝒴.X.toSchPseudofunctor.mapId ⟨op X⟩).inv.toNatTrans.app b) ≫ mkY u m =
      mkY u (k ≫ m) := by
    intro X Y u a b z k m
    have h := Pseudofunctor.CoGrothendieck.Hom.congr (Category.id_comp (mkY u m))
    change (𝒴.X.toSchPseudofunctor.mapId ⟨op X⟩).inv.toNatTrans.app b ≫
        (𝒴.X.toSchPseudofunctor.map (𝟙 X).op.toLoc).toFunctor.map m ≫
        (𝒴.X.toSchPseudofunctor.mapComp u.op.toLoc (𝟙 X).op.toLoc).inv.toNatTrans.app z =
      m ≫ eqToHom _ at h
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.id_comp u) ?_
    change (k ≫ (𝒴.X.toSchPseudofunctor.mapId ⟨op X⟩).inv.toNatTrans.app b) ≫
        (𝒴.X.toSchPseudofunctor.map (𝟙 X).op.toLoc).toFunctor.map m ≫
        (𝒴.X.toSchPseudofunctor.mapComp u.op.toLoc (𝟙 X).op.toLoc).inv.toNatTrans.app z =
      (k ≫ m) ≫ eqToHom _
    simpa only [Category.assoc] using congrArg (fun t => k ≫ t) h
  have hCG_cart_comp : ∀ {X Y : Scheme.{u}} (u : X ⟶ Y)
      {a : 𝒴.X.toSchPseudofunctor.obj ⟨op X⟩} {z z' : 𝒴.X.toSchPseudofunctor.obj ⟨op Y⟩}
      (m : a ⟶ (𝒴.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj z) (k : z ⟶ z'),
      mkY u m ≫ mkY (𝟙 Y) (k ≫ (𝒴.X.toSchPseudofunctor.mapId ⟨op Y⟩).inv.toNatTrans.app z') =
      mkY u (m ≫ (𝒴.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map k) := by
    intro X Y u a z z' m k
    have h := Pseudofunctor.CoGrothendieck.Hom.congr
      (Category.comp_id (mkY u (m ≫ (𝒴.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map k)))
    change (m ≫ (𝒴.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map k) ≫
        (𝒴.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.mapId ⟨op Y⟩).inv.toNatTrans.app z') ≫
        (𝒴.X.toSchPseudofunctor.mapComp (𝟙 Y).op.toLoc u.op.toLoc).inv.toNatTrans.app z' =
      (m ≫ (𝒴.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map k) ≫ eqToHom _ at h
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id u) ?_
    change m ≫ (𝒴.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map
        (k ≫ (𝒴.X.toSchPseudofunctor.mapId ⟨op Y⟩).inv.toNatTrans.app z') ≫
        (𝒴.X.toSchPseudofunctor.mapComp (𝟙 Y).op.toLoc u.op.toLoc).inv.toNatTrans.app z' =
      (m ≫ (𝒴.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map k) ≫ eqToHom _
    rw [(𝒴.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map_comp]
    erw [Category.assoc]
    rw [Category.assoc] at h
    exact h
  have hCG_map_id : ∀ {X : Scheme.{u}} (x : 𝒳.X.toSchPseudofunctor.obj ⟨op X⟩),
      (p.left.app ⟨op X⟩).toFunctor.map
          ((𝒳.X.toSchPseudofunctor.mapId ⟨op X⟩).inv.toNatTrans.app x) ≫
        (p.left.naturality (𝟙 X).op.toLoc).hom.toNatTrans.app x =
      (𝒴.X.toSchPseudofunctor.mapId ⟨op X⟩).inv.toNatTrans.app
        ((p.left.app ⟨op X⟩).toFunctor.obj x) := by
    intro X x
    have h := Pseudofunctor.CoGrothendieck.Hom.congr
      ((Pseudofunctor.CoGrothendieck.map p.left).map_id
        (⟨X, x⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor))
    change (p.left.app ⟨op X⟩).toFunctor.map
        ((𝒳.X.toSchPseudofunctor.mapId ⟨op X⟩).inv.toNatTrans.app x) ≫
      (p.left.naturality (𝟙 X).op.toLoc).hom.toNatTrans.app x =
      (𝒴.X.toSchPseudofunctor.mapId ⟨op X⟩).inv.toNatTrans.app
        ((p.left.app ⟨op X⟩).toFunctor.obj x) ≫ eqToHom rfl at h
    simpa only [eqToHom_refl, Category.comp_id] using h
  rw [toBigFppfFunctor_def]
  let φ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (⟨⟨Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A),
        (p.left.app (.mk (op T))).toFunctor.obj
          ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩))⟩,
        (p.str_app T _).trans (str_atlasMap 𝒳 A T h)⟩ : ToBigFppfObj B S hS 𝒴) ⟶
      psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h :=
    fun {T} hT h =>
      show ToBigFppfHom _ _ from
      { base := 𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))
        fiber := (η.app (.mk (op T))).toNatTrans.app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩) ≫
          (Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).inv.app _ }
  have hφIso : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U), IsIso (φ hT h) := by
    intro T hT h
    have : (toBigFppfProj B S hS 𝒴).IsHomLift
        (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (φ hT h) :=
      IsHomLift.of_fac' _ _ (φ hT h) (toBigFppfProj_obj B S hS 𝒴 _)
        (toBigFppfProj_obj B S hS 𝒴 _) (by
          rw [toBigFppfProj_map]
          simp only [φ, eqToHom_refl, Category.id_comp, Category.comp_id]
          rfl)
    have := (toBigFppfProj_isFiberedInGroupoids B S hS 𝒴).isStronglyCartesian_homLift
      (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (φ hT h)
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso (toBigFppfProj B S hS 𝒴)
      (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (φ hT h)
  refine ⟨fun {T} hT h => @asIso _ _ _ _ (φ hT h) (hφIso hT h), ?_, ?_, ?_⟩
  · intro T' T f hT' hT h
    dsimp only [asIso_hom]
    apply hCG_inj
    rw [(toCoGroth B S hS 𝒴).map_comp, (toCoGroth B S hS 𝒴).map_comp, toCoGroth_def]
    dsimp only [φ, atlasBigMorphF, psiBigHomF, atlasBigObj, psiBigObj, Stacks.AlgebraicGeometry.siteObject]
    refine (hCG_cart_comp f _ _).trans (Eq.trans ?_ (hCG_vert_comp f _ _).symm)
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    dsimp only [mkY]
    erw [eqToHom_refl, Category.comp_id]
    have hpt : (show (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')) from
          show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ h⟩⟩) =
        ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩) :=
      (show ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩) =
          (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ h⟩⟩) from
        HodgeAtoms.Stack.pt_injective rfl).symm
    have hF_eq3 : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
        {x y : C} (e : x = y), F.map (eqToHom e) = eqToHom (congrArg F.obj e) := by
      intro C D _ _ F x y e; cases e; simp
    have hη_eq : (η.app (.mk (op T'))).toNatTrans.app
          (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ h⟩⟩) ≫
        eqToHom (congrArg ((ψ.app (.mk (op T'))).toFunctor.obj) hpt) =
        eqToHom (congrArg (((A.map.vcomp p.left).app (.mk (op T'))).toFunctor.obj) hpt) ≫
        (η.app (.mk (op T'))).toNatTrans.app
          (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) := by
      have hn := (η.app (.mk (op T'))).toNatTrans.naturality (eqToHom hpt)
      rw [hF_eq3, hF_eq3] at hn
      exact hn.symm
    let pt : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)) :=
      show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩
    have hηnat := congrArg (fun t => t.toNatTrans.app pt) (η.naturality f.op.toLoc)
    have hvcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app A.map
      (p.left : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor) f.op.toLoc pt
    change (η.app (.mk (op T'))).toNatTrans.app _ ≫
        (Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).hom.app pt =
      ((A.map ≫ (p.left : 𝒳.X.toSchPseudofunctor.StrongTrans
          𝒴.X.toSchPseudofunctor)).naturality f.op.toLoc).hom.toNatTrans.app pt ≫
        (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((η.app (.mk (op T))).toNatTrans.app pt) at hηnat
    have hηnat2 : (η.app (.mk (op T'))).toNatTrans.app
          (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj pt) ≫
        (Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).hom.app pt =
      (((p.left.app (.mk (op T'))).toFunctor.map
          ((A.map.naturality f.op.toLoc).hom.toNatTrans.app pt) ≫
        (p.left.naturality f.op.toLoc).hom.toNatTrans.app
          ((A.map.app (.mk (op T))).toFunctor.obj pt)) ≫
        (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((η.app (.mk (op T))).toNatTrans.app pt)) :=
      hηnat.trans (congrArg (· ≫ (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        ((η.app (.mk (op T))).toNatTrans.app pt)) hvcomp)
    let P := (p.left.app (.mk (op T'))).toFunctor
    let kA := eqToHom (congrArg ((A.map.app (.mk (op T'))).toFunctor.obj) hpt)
    let kψ := eqToHom (congrArg ((ψ.app (.mk (op T'))).toFunctor.obj) hpt)
    change (P.map (kA ≫ (A.map.naturality f.op.toLoc).hom.toNatTrans.app pt) ≫
        (p.left.naturality f.op.toLoc).hom.toNatTrans.app
          ((A.map.app (.mk (op T))).toFunctor.obj pt)) ≫
          (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((η.app (.mk (op T))).toNatTrans.app pt) =
      (η.app (.mk (op T'))).toNatTrans.app _ ≫
        (kψ ≫ (ψ.naturality f.op.toLoc).hom.toNatTrans.app pt)
    have hk : P.map kA =
        eqToHom (congrArg (((A.map.vcomp p.left).app (.mk (op T'))).toFunctor.obj) hpt) := by
      exact eqToHom_map P (congrArg ((A.map.app (.mk (op T'))).toFunctor.obj) hpt)
    have hmap := P.map_comp kA ((A.map.naturality f.op.toLoc).hom.toNatTrans.app pt)
    rw [hmap, hk]
    let j := eqToHom (congrArg (((A.map.vcomp p.left).app (.mk (op T'))).toFunctor.obj) hpt)
    let stepA := P.map ((A.map.naturality f.op.toLoc).hom.toNatTrans.app pt)
    let stepP := (p.left.naturality f.op.toLoc).hom.toNatTrans.app
      ((A.map.app (.mk (op T))).toFunctor.obj pt)
    let pullη := (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
      ((η.app (.mk (op T))).toNatTrans.app pt)
    let stepψ := (ψ.naturality f.op.toLoc).hom.toNatTrans.app pt
    let η₀ := (η.app (.mk (op T'))).toNatTrans.app
      (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ h⟩⟩)
    let η₁ := (η.app (.mk (op T'))).toNatTrans.app
      (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj pt)
    change ((j ≫ stepA) ≫ stepP) ≫ pullη = η₀ ≫ (kψ ≫ stepψ)
    have comm : η₀ ≫ kψ = j ≫ η₁ := hη_eq
    have nat : η₁ ≫ stepψ = (stepA ≫ stepP) ≫ pullη := hηnat2
    have hleft :
        ((j ≫ stepA) ≫ stepP) ≫ pullη = j ≫ ((stepA ≫ stepP) ≫ pullη) :=
      (congrArg (fun k => k ≫ pullη) (Category.assoc j stepA stepP)).trans
        (Category.assoc j (stepA ≫ stepP) pullη)
    have hright : η₀ ≫ (kψ ≫ stepψ) = j ≫ (η₁ ≫ stepψ) :=
      (Category.assoc η₀ kψ stepψ).symm.trans
        ((congrArg (fun k => k ≫ stepψ) comm).trans (Category.assoc j η₁ stepψ))
    exact hleft.trans ((congrArg (fun k => j ≫ k) nat.symm).trans hright.symm)
  · intro T hT h₁ h₂ e
    simp only [asIso_hom]
    apply hCG_inj
    rw [(toCoGroth B S hS 𝒴).map_comp, (toCoGroth B S hS 𝒴).map_comp, toCoGroth_def]
    dsimp only [φ, atlasBigMorphE, thetaBigHom, atlasBigObj, psiBigObj, Stacks.AlgebraicGeometry.siteObject]
    have hL1 : ((p.left.app (.mk (op T))).toFunctor.map
          (e.hom ≫ (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op T)))).inv.app _) ≫
        (Cat.Hom.toNatIso (p.left.naturality (𝟙 T).op.toLoc)).hom.app _) =
        ((p.left.app (.mk (op T))).toFunctor.map e.hom) ≫
        (𝒴.X.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app _ := by
      erw [(p.left.app (.mk (op T))).toFunctor.map_comp, Category.assoc]
      exact congrArg (fun t => (p.left.app (.mk (op T))).toFunctor.map e.hom ≫ t)
        (hCG_map_id ((A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)))
    have hL2 : ({ base := 𝟙 T, fiber := ((p.left.app (.mk (op T))).toFunctor.map
          (e.hom ≫ (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op T)))).inv.app _) ≫
        (Cat.Hom.toNatIso (p.left.naturality (𝟙 T).op.toLoc)).hom.app _) } :
          Pseudofunctor.CoGrothendieck.Hom
            (⟨T, _⟩ : Pseudofunctor.CoGrothendieck 𝒴.X.toSchPseudofunctor) ⟨T, _⟩) =
      ({ base := 𝟙 T, fiber := ((p.left.app (.mk (op T))).toFunctor.map e.hom) ≫
          (𝒴.X.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app _ } :
        Pseudofunctor.CoGrothendieck.Hom
          (⟨T, _⟩ : Pseudofunctor.CoGrothendieck 𝒴.X.toSchPseudofunctor) ⟨T, _⟩) :=
      Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (by
        rw [eqToHom_refl, Category.comp_id]
        exact hL1)
    refine (congrArg (· ≫ _) hL2).trans ?_
    refine (hCG_vert_comp (𝟙 T) _ _).trans (Eq.trans ?_ (hCG_vert_comp (𝟙 T) _ _).symm)
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    erw [eqToHom_refl, Category.comp_id]
    change ((p.left.app (.mk (op T))).toFunctor.map e.hom) ≫
        ((η.app (.mk (op T))).toNatTrans.app _ ≫
          (Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).inv.app _) =
      (η.app (.mk (op T))).toNatTrans.app _ ≫
        ((θ e).hom ≫
          (Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).inv.app _)
    erw [← Category.assoc, ← Category.assoc]
    congr 1
    exact hηθ e
  intro T hT h
  dsimp only [asIso_hom]
  exact IsHomLift.of_fac' _ _ (φ hT h) (toBigFppfProj_obj B S hS 𝒴 _)
    (toBigFppfProj_obj B S hS 𝒴 _) (by
      rw [toBigFppfProj_map]
      simp only [φ, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl)

/-- Assembly of the atlas component from its two naturalities (step of D3): composing
the transported `η`-isomorphisms with `γ` gives the comparison `κ` between the images
under `p` and under `g`, natural in base change by `hηF` with `hγF` and in atlas-point
isomorphisms by `hηE` with `hγE`, by associativity alone. -/
private theorem etaBigIso_nat_gamma
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U)
    (p : StackOver.Hom 𝒳 𝒴)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
    (θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b))
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY)
    (γ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h ≅
        gAtlasBigObj B S hS h𝒳 h𝒴 hAX hAY A hAU g hT h)
    (hγF : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      (h : T ⟶ A.U),
      psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h ≫ (γ hT h).hom =
        (γ hT' (f ≫ h)).hom ≫
          gAtlasBigMorphF B S hS h𝒳 h𝒴 hAX hAY A hAU g f hT' hT h)
    (hγE : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT (θ e) ≫ (γ hT h₂).hom =
        (γ hT h₁).hom ≫
          gAtlasBigMorphE B S hS h𝒳 h𝒴 hAX hAY A hAU g hT e)
    (ηpts : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfFunctor B S hS p).obj (atlasBigObj B hS 𝒳 A hT h) ≅
        psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h)
    (hηF : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      (h : T ⟶ A.U),
      (toBigFppfFunctor B S hS p).map (atlasBigMorphF B hS 𝒳 A f hT' hT h) ≫
          (ηpts hT h).hom =
        (ηpts hT' (f ≫ h)).hom ≫
          psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h)
    (hηE : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      (toBigFppfFunctor B S hS p).map (atlasBigMorphE B hS 𝒳 A hT e) ≫
          (ηpts hT h₂).hom =
        (ηpts hT h₁).hom ≫
          thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT (θ e)) :
    (∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      (h : T ⟶ A.U),
      (toBigFppfFunctor B S hS p).map (atlasBigMorphF B hS 𝒳 A f hT' hT h) ≫
          ((ηpts hT h) ≪≫ γ hT h).hom =
        ((ηpts hT' (f ≫ h)) ≪≫ γ hT' (f ≫ h)).hom ≫
          gAtlasBigMorphF B S hS h𝒳 h𝒴 hAX hAY A hAU g f hT' hT h) ∧
    (∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      (toBigFppfFunctor B S hS p).map (atlasBigMorphE B hS 𝒳 A hT e) ≫
          ((ηpts hT h₂) ≪≫ γ hT h₂).hom =
        ((ηpts hT h₁) ≪≫ γ hT h₁).hom ≫
          gAtlasBigMorphE B S hS h𝒳 h𝒴 hAX hAY A hAU g hT e) := by
  constructor
  · intro T' T f hT' hT h
    simp only [Iso.trans_hom]
    calc (toBigFppfFunctor B S hS p).map (atlasBigMorphF B hS 𝒳 A f hT' hT h) ≫
          ((ηpts hT h).hom ≫ (γ hT h).hom)
        = ((toBigFppfFunctor B S hS p).map (atlasBigMorphF B hS 𝒳 A f hT' hT h) ≫
            (ηpts hT h).hom) ≫ (γ hT h).hom := (Category.assoc _ _ _).symm
      _ = ((ηpts hT' (f ≫ h)).hom ≫
            psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h) ≫ (γ hT h).hom := by
          rw [hηF f hT' hT h]
      _ = (ηpts hT' (f ≫ h)).hom ≫
            (psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h ≫ (γ hT h).hom) :=
          Category.assoc _ _ _
      _ = (ηpts hT' (f ≫ h)).hom ≫
            ((γ hT' (f ≫ h)).hom ≫
              gAtlasBigMorphF B S hS h𝒳 h𝒴 hAX hAY A hAU g f hT' hT h) := by
          rw [hγF f hT' hT h]
      _ = ((ηpts hT' (f ≫ h)).hom ≫ (γ hT' (f ≫ h)).hom) ≫
            gAtlasBigMorphF B S hS h𝒳 h𝒴 hAX hAY A hAU g f hT' hT h :=
          (Category.assoc _ _ _).symm
  · intro T hT h₁ h₂ e
    simp only [Iso.trans_hom]
    calc (toBigFppfFunctor B S hS p).map (atlasBigMorphE B hS 𝒳 A hT e) ≫
          ((ηpts hT h₂).hom ≫ (γ hT h₂).hom)
        = ((toBigFppfFunctor B S hS p).map (atlasBigMorphE B hS 𝒳 A hT e) ≫
            (ηpts hT h₂).hom) ≫ (γ hT h₂).hom := (Category.assoc _ _ _).symm
      _ = ((ηpts hT h₁).hom ≫
            thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT (θ e)) ≫ (γ hT h₂).hom := by
          rw [hηE hT e]
      _ = (ηpts hT h₁).hom ≫
            (thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT (θ e) ≫ (γ hT h₂).hom) :=
          Category.assoc _ _ _
      _ = (ηpts hT h₁).hom ≫
            ((γ hT h₁).hom ≫
              gAtlasBigMorphE B S hS h𝒳 h𝒴 hAX hAY A hAU g hT e) := by
          rw [hγE hT e]
      _ = ((ηpts hT h₁).hom ≫ (γ hT h₁).hom) ≫
            gAtlasBigMorphE B S hS h𝒳 h𝒴 hAX hAY A hAU g hT e :=
          (Category.assoc _ _ _).symm

/-- The component isomorphism at atlas points (step of D3): at an atlas point over a
scheme of `B`, the image under `p` and the image under `g` are compared by the composite
of `γ` with the inverse of `η` transported to the total category, and this comparison is
natural in base change and in isomorphisms of atlas points. Route: `thetaBigHom` for the
`η`-component, composed with `γ`; naturality is `η`-naturality plus `hγF`, and the
atlas-isomorphism equation is `hηθ` plus `hγE`. -/
private theorem exists_atlasComponent_iso
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    (p : StackOver.Hom 𝒳 𝒴)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
    (η : Pseudofunctor.StrongTrans.Modification
      (A.map.vcomp (p.left : 𝒳.X.toSchPseudofunctor.StrongTrans
        𝒴.X.toSchPseudofunctor)) ψ)
    (θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b))
    (hη : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((η.app (.mk (op T))).toNatTrans.app a))
    (hηθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((p.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (η.app (.mk (op T))).toNatTrans.app b =
      (η.app (.mk (op T))).toNatTrans.app a ≫ (θ e).hom)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY)
    (γ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h ≅
        gAtlasBigObj B S hS h𝒳 h𝒴 hAX hAY A hAU g hT h)
    (hγF : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      (h : T ⟶ A.U),
      psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h ≫ (γ hT h).hom =
        (γ hT' (f ≫ h)).hom ≫
          gAtlasBigMorphF B S hS h𝒳 h𝒴 hAX hAY A hAU g f hT' hT h)
    (hγE : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT (θ e) ≫ (γ hT h₂).hom =
        (γ hT h₁).hom ≫
          gAtlasBigMorphE B S hS h𝒳 h𝒴 hAX hAY A hAU g hT e)
    (hγlift : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfProj B S hS 𝒴).IsHomLift
        (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (γ hT h).hom) :
    ∃ (κ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
        (toBigFppfFunctor B S hS p).obj (atlasBigObj B hS 𝒳 A hT h) ≅
          gAtlasBigObj B S hS h𝒳 h𝒴 hAX hAY A hAU g hT h),
      (∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
        (h : T ⟶ A.U),
        (toBigFppfFunctor B S hS p).map (atlasBigMorphF B hS 𝒳 A f hT' hT h) ≫
            (κ hT h).hom =
          (κ hT' (f ≫ h)).hom ≫
            gAtlasBigMorphF B S hS h𝒳 h𝒴 hAX hAY A hAU g f hT' hT h) ∧
      (∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
        (e : (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
          (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
        (toBigFppfFunctor B S hS p).map (atlasBigMorphE B hS 𝒳 A hT e) ≫
            (κ hT h₂).hom =
          (κ hT h₁).hom ≫
            gAtlasBigMorphE B S hS h𝒳 h𝒴 hAX hAY A hAU g hT e) ∧
      ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
        (toBigFppfProj B S hS 𝒴).IsHomLift
          (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (κ hT h).hom := by
  obtain ⟨ηpts, hηF, hηE, hηlift⟩ := exists_etaBigIso_F_E B S hS A p ψ hψstr η θ hη hηθ
  obtain ⟨hκF, hκE⟩ := etaBigIso_nat_gamma B S hS h𝒳 h𝒴 hAX hAY A hAU p ψ hψstr θ g γ
    hγF hγE ηpts hηF hηE
  refine ⟨fun {T} hT h => (ηpts hT h) ≪≫ γ hT h, hκF, hκE, ?_⟩
  intro T hT h
  haveI := hηlift hT h
  haveI := hγlift hT h
  simpa only [Iso.trans_hom, Category.id_comp] using
    (inferInstance : (toBigFppfProj B S hS 𝒴).IsHomLift
      (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A)) ≫
        𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) ((ηpts hT h).hom ≫ (γ hT h).hom))

/-- The functor on big fppf total categories induced by a 1-morphism `g` of restricted
stacks, transported along the identifications of total categories. -/
private noncomputable def gBigFunctor (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY) :
    ToBigFppfObj B S hS 𝒳 ⥤ ToBigFppfObj B S hS 𝒴 where
  obj a := (fromAlgBigCat B S hS 𝒴 h𝒴 hAY).obj
    (g.hom.hom.obj ((toAlgBigCat B S hS 𝒳 h𝒳 hAX).obj a))
  map f := (fromAlgBigCat B S hS 𝒴 h𝒴 hAY).map
    (g.hom.hom.map ((toAlgBigCat B S hS 𝒳 h𝒳 hAX).map f))
  map_id a := by simp
  map_comp f₁ f₂ := by simp

/-- The arrows that admit lifts to the atlas contain a covering sieve. -/
private theorem exists_atlas_lifting_sieve (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 : StackOver S} (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (a : ToBigFppfObj B S hS 𝒳) :
    ∃ (R_a : Sieve a.base), R_a ∈ Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS a.base ∧
      ∀ ⦃V : Stacks.AlgebraicGeometry.BigFppfOver B S hS⦄ (c : V ⟶ a.base), R_a c →
        ∃ (h : V.left.obj ⟶ A.U) (m : atlasBigObj B hS 𝒳 A V.left.property h ⟶ a)
          (heq : Stacks.AlgebraicGeometry.siteObject B S hS V.left.property (h ≫ 𝒳.atlasStr A) = V),
          m.base = eqToHom heq ≫ c := by
  obtain ⟨V', e, s, hV', he, hs, ⟨iso⟩⟩ :=
    exists_etale_local_lift_atlas B A a.base.left.property
      (HodgeAtoms.Stack.pointTrans 𝒳.X.toSchPseudofunctor a.base.left.obj a.fiber)
  have he_str : e ≫ a.base.hom.hom = s ≫ 𝒳.atlasStr A := by
    rw [← a.str_eq, ← str_pullback 𝒳 e a.fiber, ← str_atlasMap 𝒳 A V' s]
    exact HodgeAtoms.Stack.hom_eq (yoneda.obj S)
      ((𝒳.toBase.app (.mk (op V'))).toFunctor.map iso.hom)
  let e_over : Stacks.AlgebraicGeometry.siteObject B S hS hV' (s ≫ 𝒳.atlasStr A) ⟶ a.base :=
    Over.homMk (ObjectProperty.homMk e) (by ext; exact he_str)
  let m₀ : atlasBigObj B hS 𝒳 A hV' s ⟶ a :=
    show ToBigFppfHom (atlasBigObj B hS 𝒳 A hV' s) a from
      { base := e_over, fiber := iso.inv }
  refine ⟨Sieve.generate (Presieve.singleton e_over),
    Stacks.AlgebraicGeometry.Space.generate_singleton_mem_bigFppfOver_topology B S hS e_over hs he, ?_⟩
  intro V c hc
  obtain ⟨_, d, _, ⟨⟩, hdc⟩ := hc
  let w : V.left.obj ⟶ V' := d.left.hom
  have hV_eq : Stacks.AlgebraicGeometry.siteObject B S hS V.left.property ((w ≫ s) ≫ 𝒳.atlasStr A) = V := by
    cases V with
    | mk l r hm =>
      cases r
      dsimp only [Stacks.AlgebraicGeometry.siteObject]
      congr 1
      ext
      change (w ≫ s) ≫ 𝒳.atlasStr A = hm.hom
      rw [Category.assoc]
      exact congrArg (fun t : l ⟶ B.obj hS => t.hom) (Over.w d)
  refine ⟨w ≫ s, atlasBigMorphF B hS 𝒳 A w V.left.property hV' s ≫ m₀, hV_eq, ?_⟩
  ext
  have hleft_eq : (eqToHom hV_eq).left.hom = 𝟙 V.left.obj := by
    have : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (eq : X = Y),
        (eqToHom eq).left.hom = eqToHom (congrArg (fun Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS => Z.left.obj) eq) :=
      fun eq => by cases eq; rfl
    rw [this hV_eq]
    rfl
  change w ≫ e = (eqToHom hV_eq).left.hom ≫ c.left.hom
  rw [hleft_eq]
  erw [Category.id_comp]
  exact congrArg (fun t : V ⟶ a.base => t.left.hom) hdc

/-- Base transport for an atlas test arrow in the big fppf total category: an arrow `ξ`
between the images under `p` of atlas points satisfying
`ξ ≫ (toBigFppfFunctor B S hS p).map m = (toBigFppfFunctor B S hS p).map m'` factors, under
the projection functor `toBigFppfProj`, through the canonical pullback `atlasBigMorphF`
of the atlas point along the underlying scheme morphism and through `m` in the source
big fppf total category, by `eqToHom` base morphisms. -/
private theorem atlasTest_base_transport
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (p : StackOver.Hom 𝒳 𝒴)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (a : ToBigFppfObj B S hS 𝒳)
    {T T' : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U)
    (m : atlasBigObj B hS 𝒳 A hT h ⟶ a)
    (hT' : B.Contains T') (h' : T' ⟶ A.U)
    (m' : atlasBigObj B hS 𝒳 A hT' h' ⟶ a)
    (ξ : (toBigFppfFunctor B S hS p).obj (atlasBigObj B hS 𝒳 A hT' h') ⟶
      (toBigFppfFunctor B S hS p).obj (atlasBigObj B hS 𝒳 A hT h))
    (hξ : ξ ≫ (toBigFppfFunctor B S hS p).map m =
      (toBigFppfFunctor B S hS p).map m') :
    ∃ (f : T' ⟶ T)
      (gξ : (toBigFppfProj B S hS 𝒴).obj
          ((toBigFppfFunctor B S hS p).obj (atlasBigObj B hS 𝒳 A hT' h')) ⟶
        (toBigFppfProj B S hS 𝒴).obj
          ((toBigFppfFunctor B S hS p).obj (atlasBigObj B hS 𝒳 A hT' (f ≫ h))))
      (gε : (toBigFppfProj B S hS 𝒳).obj (atlasBigObj B hS 𝒳 A hT' h') ⟶
        (toBigFppfProj B S hS 𝒳).obj (atlasBigObj B hS 𝒳 A hT' (f ≫ h)))
      (eY : (toBigFppfProj B S hS 𝒴).obj
            ((toBigFppfFunctor B S hS p).obj (atlasBigObj B hS 𝒳 A hT' h')) =
          (toBigFppfProj B S hS 𝒴).obj
            ((toBigFppfFunctor B S hS p).obj (atlasBigObj B hS 𝒳 A hT' (f ≫ h))))
      (eX : (toBigFppfProj B S hS 𝒳).obj (atlasBigObj B hS 𝒳 A hT' h') =
        (toBigFppfProj B S hS 𝒳).obj (atlasBigObj B hS 𝒳 A hT' (f ≫ h))),
      (toBigFppfProj B S hS 𝒴).map ξ =
          gξ ≫ (toBigFppfProj B S hS 𝒴).map
            ((toBigFppfFunctor B S hS p).map (atlasBigMorphF B hS 𝒳 A f hT' hT h)) ∧
        (toBigFppfProj B S hS 𝒳).map m' =
          gε ≫ (toBigFppfProj B S hS 𝒳).map (atlasBigMorphF B hS 𝒳 A f hT' hT h ≫ m) ∧
        gξ = eqToHom eY ∧ gε = eqToHom eX := by
  have hcomp_left : ∀ {X Y Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (u : X ⟶ Y) (v : Y ⟶ Z),
      (u ≫ v).left.hom = u.left.hom ≫ v.left.hom := fun u v => rfl
  have hleft_eqToHom : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (eq : X = Y),
      (eqToHom eq).left.hom =
        eqToHom (congrArg (fun Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS => (Z.left.obj : Scheme.{u})) eq) :=
    fun eq => by cases eq; rfl
  have heqself_sch : ∀ {X : Scheme.{u}} (p : X = X), eqToHom p = 𝟙 X :=
    fun p => by cases p; rfl
  have heqself_over : ∀ {X : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (p : X = X), eqToHom p = 𝟙 X :=
    fun p => by cases p; rfl
  have hbaseF' : ((toBigFppfFunctor B S hS p).obj (atlasBigObj B hS 𝒳 A hT' h')).base =
      Stacks.AlgebraicGeometry.siteObject B S hS hT' (h' ≫ 𝒳.atlasStr A) :=
    (toBigFppfFunctor_obj_base B S hS p _).trans rfl
  have hbaseF : ((toBigFppfFunctor B S hS p).obj (atlasBigObj B hS 𝒳 A hT h)).base =
      Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A) :=
    (toBigFppfFunctor_obj_base B S hS p _).trans rfl
  let ξb : Stacks.AlgebraicGeometry.siteObject B S hS hT' (h' ≫ 𝒳.atlasStr A) ⟶
      Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A) :=
    eqToHom hbaseF'.symm ≫ ξ.base ≫ eqToHom hbaseF
  let f : T' ⟶ T := ξb.left.hom
  have hfξ : ξ.base.left.hom =
      eqToHom (congrArg (fun Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS => (Z.left.obj : Scheme.{u}))
          hbaseF'.symm).symm ≫ f ≫
        eqToHom (congrArg (fun Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS => (Z.left.obj : Scheme.{u}))
          hbaseF).symm := by
    have hfexp : f = eqToHom (congrArg
        (fun Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS => (Z.left.obj : Scheme.{u})) hbaseF'.symm) ≫
        ξ.base.left.hom ≫
        eqToHom (congrArg (fun Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS => (Z.left.obj : Scheme.{u}))
          hbaseF) := by
      show ξb.left.hom = _
      change (eqToHom hbaseF'.symm ≫ ξ.base ≫ eqToHom hbaseF).left.hom = _
      rw [hcomp_left, hcomp_left, hleft_eqToHom, hleft_eqToHom]
    rw [hfexp]
    simp only [eqToHom_trans_assoc, eqToHom_trans, Category.assoc, heqself_sch,
      Category.id_comp, Category.comp_id]
  have hfst : f ≫ (h ≫ 𝒳.atlasStr A) = h' ≫ 𝒳.atlasStr A :=
    congrArg (fun t => t.hom) (Over.w ξb)
  have hfst' : h' ≫ 𝒳.atlasStr A = (f ≫ h) ≫ 𝒳.atlasStr A := by
    rw [Category.assoc]
    exact hfst.symm
  have hbaseFfh : ((toBigFppfFunctor B S hS p).obj
        (atlasBigObj B hS 𝒳 A hT' (f ≫ h))).base =
      Stacks.AlgebraicGeometry.siteObject B S hS hT' ((f ≫ h) ≫ 𝒳.atlasStr A) :=
    (toBigFppfFunctor_obj_base B S hS p _).trans rfl
  have eY : (toBigFppfProj B S hS 𝒴).obj
        ((toBigFppfFunctor B S hS p).obj (atlasBigObj B hS 𝒳 A hT' h')) =
      (toBigFppfProj B S hS 𝒴).obj
        ((toBigFppfFunctor B S hS p).obj (atlasBigObj B hS 𝒳 A hT' (f ≫ h))) :=
    ((toBigFppfProj_obj B S hS 𝒴 _).trans (hbaseF'.trans
      ((congrArg (Stacks.AlgebraicGeometry.siteObject B S hS hT') hfst').trans hbaseFfh.symm))).trans
      (toBigFppfProj_obj B S hS 𝒴 _).symm
  have eX : (toBigFppfProj B S hS 𝒳).obj (atlasBigObj B hS 𝒳 A hT' h') =
      (toBigFppfProj B S hS 𝒳).obj (atlasBigObj B hS 𝒳 A hT' (f ≫ h)) :=
    (toBigFppfProj_obj B S hS 𝒳 _).trans
      ((show (atlasBigObj B hS 𝒳 A hT' h').base =
          Stacks.AlgebraicGeometry.siteObject B S hS hT' (h' ≫ 𝒳.atlasStr A) from rfl).trans
        ((congrArg (Stacks.AlgebraicGeometry.siteObject B S hS hT') hfst').trans
          ((show Stacks.AlgebraicGeometry.siteObject B S hS hT' ((f ≫ h) ≫ 𝒳.atlasStr A) =
              (atlasBigObj B hS 𝒳 A hT' (f ≫ h)).base from rfl).trans
            (toBigFppfProj_obj B S hS 𝒳 _).symm)))
  have hnF : (atlasBigMorphF B hS 𝒳 A f hT' hT h).base.left.hom = f := rfl
  have hmrel : m'.base.left.hom = f ≫ m.base.left.hom := by
    have h1 := congrArg (fun φ : (toBigFppfFunctor B S hS p).obj
        (atlasBigObj B hS 𝒳 A hT' h') ⟶ (toBigFppfFunctor B S hS p).obj a =>
      φ.base.left.hom) hξ
    rw [toBigFppfObj_comp_base, toBigFppfFunctor_map_base,
      toBigFppfFunctor_map_base] at h1
    simp only [hcomp_left, hleft_eqToHom, hfξ, eqToHom_trans_assoc, eqToHom_trans,
      Category.assoc, heqself_sch, Category.id_comp, Category.comp_id] at h1
    simp only [← Category.assoc] at h1
    have h1' := (cancel_mono (eqToHom (congrArg
      (fun Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS => (Z.left.obj : Scheme.{u}))
      (toBigFppfFunctor_obj_base B S hS p a).symm))).mp h1
    simp only [Category.assoc] at h1'
    have hidmid : eqToHom ((congrArg
        (fun Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS => (Z.left.obj : Scheme.{u})) hbaseF).symm.trans
        (congrArg (fun Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS => (Z.left.obj : Scheme.{u}))
          (toBigFppfFunctor_obj_base B S hS p (atlasBigObj B hS 𝒳 A hT h)))) = 𝟙 _ :=
      heqself_sch _
    have hidstart : eqToHom ((congrArg
        (fun Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS => (Z.left.obj : Scheme.{u}))
        (toBigFppfFunctor_obj_base B S hS p (atlasBigObj B hS 𝒳 A hT' h'))).symm.trans
        (congrArg (fun Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS => (Z.left.obj : Scheme.{u}))
          hbaseF'.symm).symm) = 𝟙 _ :=
      heqself_sch _
    have h3 := congrArg (fun t => eqToHom (congrArg
      (fun Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS => (Z.left.obj : Scheme.{u}))
      (toBigFppfFunctor_obj_base B S hS p (atlasBigObj B hS 𝒳 A hT' h'))).symm ≫ t)
      h1'.symm
    simp only [← Category.assoc, eqToHom_trans, heqself_sch, hidmid, hidstart,
      Category.id_comp, Category.comp_id] at h3
    exact h3
  have hgoal1 : (toBigFppfProj B S hS 𝒴).map ξ =
      eqToHom eY ≫ (toBigFppfProj B S hS 𝒴).map
        ((toBigFppfFunctor B S hS p).map (atlasBigMorphF B hS 𝒳 A f hT' hT h)) := by
    ext
    rw [toBigFppfProj_map, toBigFppfProj_map, toBigFppfFunctor_map_base]
    simp only [hcomp_left, hleft_eqToHom, hfξ, hnF, eqToHom_trans_assoc, eqToHom_trans,
      Category.assoc, heqself_sch, Category.id_comp, Category.comp_id] <;> rfl
  have hgoal2 : (toBigFppfProj B S hS 𝒳).map m' =
      eqToHom eX ≫ (toBigFppfProj B S hS 𝒳).map
        (atlasBigMorphF B hS 𝒳 A f hT' hT h ≫ m) := by
    ext
    rw [toBigFppfProj_map, toBigFppfProj_map, toBigFppfObj_comp_base]
    simp only [hcomp_left, hleft_eqToHom, hnF, hmrel, eqToHom_trans_assoc, eqToHom_trans,
      Category.assoc, heqself_sch, Category.id_comp, Category.comp_id] <;> rfl
  exact ⟨f, eqToHom eY, eqToHom eX, eY, eX, hgoal1, hgoal2, rfl, rfl⟩

/-- A morphism between atlas points in the big fppf total category over the same scheme
lifting the identity comparison of their bases is the atlasBigMorphE of an isomorphism of
the underlying atlas points. -/
private theorem atlasBigMorphE_of_lift_eqToHom
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 : StackOver S} (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    {T' : Scheme.{u}} (hT' : B.Contains T') {h₁ h₂ : T' ⟶ A.U}
    (e : (toBigFppfProj B S hS 𝒳).obj (atlasBigObj B hS 𝒳 A hT' h₁) =
      (toBigFppfProj B S hS 𝒳).obj (atlasBigObj B hS 𝒳 A hT' h₂))
    (eps : atlasBigObj B hS 𝒳 A hT' h₁ ⟶ atlasBigObj B hS 𝒳 A hT' h₂)
    (heps : (toBigFppfProj B S hS 𝒳).IsHomLift (eqToHom e) eps) :
    ∃ eiso : (A.map.app (.mk (op T'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨h₂⟩⟩),
      eps = atlasBigMorphE B hS 𝒳 A hT' eiso := by
  haveI := heps
  have hbase : eps.base =
      eqToHom (toBigFppfProj_obj B S hS 𝒳 (atlasBigObj B hS 𝒳 A hT' h₁)).symm ≫
        eqToHom e ≫
        eqToHom (toBigFppfProj_obj B S hS 𝒳 (atlasBigObj B hS 𝒳 A hT' h₂)) := by
    have h1 := IsHomLift.fac' (toBigFppfProj B S hS 𝒳) (eqToHom e) eps
    rw [toBigFppfProj_map] at h1
    have h2 := congrArg (fun t => eqToHom (toBigFppfProj_obj B S hS 𝒳
        (atlasBigObj B hS 𝒳 A hT' h₁)).symm ≫ t ≫
          eqToHom (toBigFppfProj_obj B S hS 𝒳 (atlasBigObj B hS 𝒳 A hT' h₂))) h1
    simpa only [eqToHom_trans_assoc, eqToHom_trans, Category.assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h2
  have hleft_eqToHom : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (eq : X = Y),
      (eqToHom eq).left.hom =
        eqToHom (congrArg (fun Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS => Z.left.obj) eq) :=
    fun eq => by cases eq; rfl
  have hleft : eps.base.left.hom = 𝟙 T' := by
    rw [hbase]
    change ((eqToHom (toBigFppfProj_obj B S hS 𝒳 (atlasBigObj B hS 𝒳 A hT' h₁)).symm ≫
      eqToHom e ≫ eqToHom (toBigFppfProj_obj B S hS 𝒳
        (atlasBigObj B hS 𝒳 A hT' h₂))).left.hom) = 𝟙 T'
    rw [show ((eqToHom (toBigFppfProj_obj B S hS 𝒳 (atlasBigObj B hS 𝒳 A hT' h₁)).symm ≫
        eqToHom e ≫ eqToHom (toBigFppfProj_obj B S hS 𝒳
          (atlasBigObj B hS 𝒳 A hT' h₂))).left.hom) =
      (eqToHom (toBigFppfProj_obj B S hS 𝒳 (atlasBigObj B hS 𝒳 A hT' h₁)).symm).left.hom ≫
        (eqToHom e).left.hom ≫
        (eqToHom (toBigFppfProj_obj B S hS 𝒳
          (atlasBigObj B hS 𝒳 A hT' h₂))).left.hom from rfl]
    rw [hleft_eqToHom, hleft_eqToHom, hleft_eqToHom]
    rw [eqToHom_trans, eqToHom_trans]
    rfl
  obtain ⟨eiso, heiso⟩ := eq_thetaBigHom_of_base_left_hom_id B hS (𝒳.atlasStr A)
    A.map (str_atlasMap 𝒳 A) hT' eps hleft
  exact ⟨eiso, heiso.symm⟩

/-- Glue the comparison at one object with its values on all incoming atlas arrows. -/
private theorem exists_glued_atlas_component
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    (p : StackOver.Hom 𝒳 𝒴)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY)
    (κ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfFunctor B S hS p).obj (atlasBigObj B hS 𝒳 A hT h) ≅
        gAtlasBigObj B S hS h𝒳 h𝒴 hAX hAY A hAU g hT h)
    (hκF : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      (h : T ⟶ A.U),
      (toBigFppfFunctor B S hS p).map (atlasBigMorphF B hS 𝒳 A f hT' hT h) ≫
          (κ hT h).hom =
        (κ hT' (f ≫ h)).hom ≫
          gAtlasBigMorphF B S hS h𝒳 h𝒴 hAX hAY A hAU g f hT' hT h)
    (hκE : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      (toBigFppfFunctor B S hS p).map (atlasBigMorphE B hS 𝒳 A hT e) ≫
          (κ hT h₂).hom =
        (κ hT h₁).hom ≫
          gAtlasBigMorphE B S hS h𝒳 h𝒴 hAX hAY A hAU g hT e)
    (hκlift : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfProj B S hS 𝒴).IsHomLift
        (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (κ hT h).hom)
    (a : ToBigFppfObj B S hS 𝒳) :
    ∃ (φ : (toBigFppfFunctor B S hS p).obj a ⟶
        (gBigFunctor B S hS h𝒳 h𝒴 hAX hAY g).obj a),
      (toBigFppfProj B S hS 𝒴).IsHomLift (𝟙 a.base) φ ∧
      ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U)
        (m : atlasBigObj B hS 𝒳 A hT h ⟶ a),
        (κ hT h).hom ≫ (gBigFunctor B S hS h𝒳 h𝒴 hAX hAY g).map m =
          (toBigFppfFunctor B S hS p).map m ≫ φ := by
  let F := toBigFppfFunctor B S hS p
  let G := gBigFunctor B S hS h𝒳 h𝒴 hAX hAY g
  let pY := toBigFppfProj B S hS 𝒴
  let pX := toBigFppfProj B S hS 𝒳
  have hF : F ⋙ pY = pX := toBigFppfFunctor_comp_proj B S hS p
  have hG : G ⋙ pY = pX := transportedHom_comp_proj B S hS h𝒳 h𝒴 hAX hAY g
  have hpY := toBigFppfProj_isFiberedInGroupoids B S hS 𝒴
  have hst : (Stacks.CategoryTheory.Functor.IsStack pY) (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) := by
    have h := isStack_toCatFiberedInGroupoids B S hS 𝒴
    rw [toCatFiberedInGroupoids_val] at h
    exact h
  have hpX := toBigFppfProj_isFiberedInGroupoids B S hS 𝒳
  have eqF : pY.obj (F.obj a) = a.base :=
    (toBigFppfProj_obj B S hS 𝒴 (F.obj a)).trans (toBigFppfFunctor_obj_base B S hS p a)
  have eqG : pY.obj (G.obj a) = a.base :=
    (Functor.congr_obj hG a).trans (toBigFppfProj_obj B S hS 𝒳 a)
  obtain ⟨R_a, hR_a, hlift_sieve⟩ := exists_atlas_lifting_sieve B S hS A a
  let Q : ∀ ⦃x' : ToBigFppfObj B S hS 𝒴⦄, (x' ⟶ F.obj a) → (x' ⟶ G.obj a) → Prop :=
    fun {x'} φ ψ => pY.IsHomLift (pY.map φ) ψ ∧
      ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U)
        (m : atlasBigObj B hS 𝒳 A hT h ⟶ a)
        (ξ : F.obj (atlasBigObj B hS 𝒳 A hT h) ⟶ x'),
        ξ ≫ φ = F.map m → ξ ≫ ψ = (κ hT h).hom ≫ G.map m
  have hliftQ : ∀ ⦃V : Stacks.AlgebraicGeometry.BigFppfOver B S hS⦄ ⦃x' : ToBigFppfObj B S hS 𝒴⦄
      (g0 : V ⟶ a.base) (φ : x' ⟶ F.obj a) (ψ : x' ⟶ G.obj a),
      pY.IsHomLift (pY.map φ) ψ → pY.IsHomLift g0 φ → pY.IsHomLift g0 ψ := by
    intro V x' g0 φ ψ hψ hφ
    haveI := hφ
    have h2 := IsHomLift.fac' pY g0 φ
    have hψ2 : pY.IsHomLift (eqToHom (IsHomLift.domain_eq pY g0 φ) ≫ g0 ≫
        eqToHom (IsHomLift.codomain_eq pY g0 φ).symm) ψ := h2 ▸ hψ
    exact (IsHomLift.lift_eqToHom_comp_iff pY g0 ψ (IsHomLift.domain_eq pY g0 φ)).mp
      ((IsHomLift.lift_comp_eqToHom_iff pY
        (eqToHom (IsHomLift.domain_eq pY g0 φ) ≫ g0) ψ
        (IsHomLift.codomain_eq pY g0 φ).symm).mp hψ2)
  have hres : ∀ ⦃x' x'' : ToBigFppfObj B S hS 𝒴⦄ (χ : x'' ⟶ x')
      (φ : x' ⟶ F.obj a) (ψ : x' ⟶ G.obj a), Q φ ψ → Q (χ ≫ φ) (χ ≫ ψ) := by
    intro x' x'' χ φ ψ hQ
    refine ⟨?_, ?_⟩
    · haveI := hQ.1
      have hcomp : pY.IsHomLift (pY.map χ ≫ pY.map φ) (χ ≫ ψ) := inferInstance
      rwa [← pY.map_comp] at hcomp
    · intro T hT h m ξ hξ
      have htest := hQ.2 hT h m (ξ ≫ χ) (by rw [Category.assoc]; exact hξ)
      rw [← Category.assoc]
      exact htest
  have hfunQ : ∀ ⦃V : Stacks.AlgebraicGeometry.BigFppfOver B S hS⦄ ⦃x' : ToBigFppfObj B S hS 𝒴⦄
      (g0 : V ⟶ a.base) (φ : x' ⟶ F.obj a) (ψ ψ' : x' ⟶ G.obj a),
      pY.IsHomLift g0 φ → Q φ ψ → Q φ ψ' → ψ = ψ' := by
    intro V x' g0 φ ψ ψ' hφ hQψ hQψ'
    haveI := hφ
    haveI := hliftQ g0 φ ψ hQψ.1 hφ
    haveI := hliftQ g0 φ ψ' hQψ'.1 hφ
    refine hst.eq_of_locally hpY (g := g0) ψ ψ'
      ((Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS).pullback_stable g0 hR_a) ?_
    intro W c hc
    have hc' : R_a (c ≫ g0) := hc
    obtain ⟨h, m, heq, hm⟩ := hlift_sieve (c ≫ g0) hc'
    have hmliftX : pX.IsHomLift m.base m :=
      IsHomLift.of_fac' pX m.base m (toBigFppfProj_obj B S hS 𝒳 _)
        (toBigFppfProj_obj B S hS 𝒳 a) (toBigFppfProj_map B S hS 𝒳 m)
    haveI := hmliftX
    have hθbase : pY.IsHomLift m.base (F.map m) :=
      Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hF m.base m
    have hθ : pY.IsHomLift ((eqToHom heq ≫ c) ≫ g0) (F.map m) := by
      have he : ((eqToHom heq ≫ c) ≫ g0) = m.base := by
        rw [hm, Category.assoc]
      rw [he]
      exact hθbase
    haveI := hθ
    haveI := hpY.isStronglyCartesian_homLift g0 φ
    obtain ⟨χ, ⟨hχlift_eq, hχfac⟩, -⟩ :=
      Functor.IsStronglyCartesian.universal_property pY g0 φ (eqToHom heq ≫ c)
        ((eqToHom heq ≫ c) ≫ g0) rfl (F.map m)
    have hχlift : pY.IsHomLift c χ :=
      (IsHomLift.lift_eqToHom_comp_iff pY c χ heq).mp hχlift_eq
    refine ⟨F.obj (atlasBigObj B hS 𝒳 A W.left.property h), χ, hχlift, ?_⟩
    rw [hQψ.2 W.left.property h m χ hχfac, hQψ'.2 W.left.property h m χ hχfac]
  have hQcand : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U)
      (m : atlasBigObj B hS 𝒳 A hT h ⟶ a),
      Q (F.map m) ((κ hT h).hom ≫ G.map m) := by
    intro T hT h m
    have hmliftX : pX.IsHomLift m.base m :=
      IsHomLift.of_fac' pX m.base m (toBigFppfProj_obj B S hS 𝒳 _)
        (toBigFppfProj_obj B S hS 𝒳 a) (toBigFppfProj_map B S hS 𝒳 m)
    haveI := hmliftX
    have hGlift : pY.IsHomLift m.base (G.map m) :=
      Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hG m.base m
    haveI := hGlift
    have hFlift : pY.IsHomLift m.base (F.map m) :=
      Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hF m.base m
    haveI := hFlift
    refine ⟨?_, ?_⟩
    · haveI := hκlift hT h
      have hcomp : pY.IsHomLift (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A)) ≫ m.base)
          ((κ hT h).hom ≫ G.map m) :=
        @IsHomLift.comp _ _ _ _ pY _ _ _ _ _ _
          (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) m.base
          (κ hT h).hom (G.map m) (hκlift hT h) hGlift
      have hid : (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A)) ≫ m.base) = m.base :=
        Category.id_comp m.base
      haveI hcomp' : pY.IsHomLift m.base ((κ hT h).hom ≫ G.map m) := hid ▸ hcomp
      refine IsHomLift.of_fac' pY (pY.map (F.map m)) ((κ hT h).hom ≫ G.map m) rfl
        (eqG.trans eqF.symm) ?_
      have e3 := IsHomLift.fac' pY m.base (F.map m)
      rw [e3]
      exact (IsHomLift.fac' pY m.base ((κ hT h).hom ≫ G.map m)).trans
        (by simp only [eqToHom_trans_assoc, eqToHom_trans, Category.assoc, eqToHom_refl,
          Category.id_comp, Category.comp_id])
    · intro T' hT' h' m' ξ hξ
      obtain ⟨f, gξ, gε, eY, eX, hf', hfX, hgξdef, hgεdef⟩ :=
        atlasTest_base_transport B S hS p A a hT h m hT' h' m' ξ hξ
      set nF := atlasBigMorphF B hS 𝒳 A f hT' hT h with hnFdef
      haveI : pY.IsHomLift (pY.map (F.map nF)) (F.map nF) := inferInstance
      haveI : pY.IsHomLift (pY.map ξ) ξ := inferInstance
      haveI : pY.IsStronglyCartesian (pY.map (F.map nF)) (F.map nF) :=
        hpY.isStronglyCartesian_homLift _ _
      obtain ⟨ν, ⟨hνlift, hνfac⟩, -⟩ :=
        Functor.IsStronglyCartesian.universal_property pY (pY.map (F.map nF))
          (F.map nF) gξ (pY.map ξ) hf' ξ
      haveI : pX.IsHomLift (pX.map m') m' := inferInstance
      haveI : pX.IsStronglyCartesian (pX.map (nF ≫ m)) (nF ≫ m) :=
        hpX.isStronglyCartesian_homLift _ _
      obtain ⟨eps, ⟨hεlift, hεfac⟩, -⟩ :=
        Functor.IsStronglyCartesian.universal_property pX (pX.map (nF ≫ m))
          (nF ≫ m) gε (pX.map m') hfX m'
      rw [hgεdef] at hεlift
      obtain ⟨eiso, hεE⟩ := atlasBigMorphE_of_lift_eqToHom B S hS A hT' eX eps hεlift
      have hνeq : ν = F.map eps := by
        rw [← hgεdef] at hεlift
        haveI : pY.IsHomLift (pY.map (F.map (nF ≫ m))) (F.map (nF ≫ m)) :=
          inferInstance
        haveI : pY.IsStronglyCartesian (pY.map (F.map (nF ≫ m))) (F.map (nF ≫ m)) :=
          hpY.isStronglyCartesian_homLift _ _
        haveI := hνlift
        have hεbase : eps.base =
            eqToHom (toBigFppfProj_obj B S hS 𝒳 (atlasBigObj B hS 𝒳 A hT' h')).symm ≫
              gε ≫ eqToHom (toBigFppfProj_obj B S hS 𝒳
                (atlasBigObj B hS 𝒳 A hT' (f ≫ h))) := by
          haveI := hεlift
          have h1 := IsHomLift.fac' pX gε eps
          rw [toBigFppfProj_map] at h1
          have h2 := congrArg
            (fun t => eqToHom (toBigFppfProj_obj B S hS 𝒳
                (atlasBigObj B hS 𝒳 A hT' h')).symm ≫ t ≫
              eqToHom (toBigFppfProj_obj B S hS 𝒳
                (atlasBigObj B hS 𝒳 A hT' (f ≫ h)))) h1
          simpa only [eqToHom_trans_assoc, eqToHom_trans, Category.assoc, eqToHom_refl,
            Category.id_comp, Category.comp_id] using h2
        have hFb : (F.map eps).base =
            eqToHom (toBigFppfFunctor_obj_base B S hS p
                (atlasBigObj B hS 𝒳 A hT' h')) ≫ eps.base ≫
              eqToHom (toBigFppfFunctor_obj_base B S hS p
                (atlasBigObj B hS 𝒳 A hT' (f ≫ h))).symm :=
          toBigFppfFunctor_map_base B S hS p eps
        have hcore : pY.map (F.map eps) = gξ := by
          show (toBigFppfProj B S hS 𝒴).map (F.map eps) = gξ
          rw [toBigFppfProj_map, hFb, hεbase]
          simp only [hgξdef, hgεdef, eqToHom_trans_assoc, eqToHom_trans, Category.assoc,
            eqToHom_refl, Category.id_comp, Category.comp_id]
        have hεY : pY.IsHomLift gξ (F.map eps) :=
          IsHomLift.of_fac' pY gξ (F.map eps) rfl rfl (by rw [hcore]; simp)
        haveI := hεY
        refine Functor.IsStronglyCartesian.ext pY (pY.map (F.map (nF ≫ m)))
          (F.map (nF ≫ m)) gξ ?_
        calc ν ≫ F.map (nF ≫ m) = ν ≫ (F.map nF ≫ F.map m) := by
              rw [F.map_comp]
          _ = (ν ≫ F.map nF) ≫ F.map m := (Category.assoc _ _ _).symm
          _ = ξ ≫ F.map m := by rw [hνfac]
          _ = F.map m' := hξ
          _ = F.map (eps ≫ (nF ≫ m)) := by rw [hεfac]
          _ = F.map eps ≫ F.map (nF ≫ m) := by rw [F.map_comp]
      have hgF : gAtlasBigMorphF B S hS h𝒳 h𝒴 hAX hAY A hAU g f hT' hT h =
          G.map nF := rfl
      have hgE : gAtlasBigMorphE B S hS h𝒳 h𝒴 hAX hAY A hAU g hT' eiso =
          G.map (atlasBigMorphE B hS 𝒳 A hT' eiso) := rfl
      calc ξ ≫ ((κ hT h).hom ≫ G.map m)
          = (ν ≫ F.map nF) ≫ ((κ hT h).hom ≫ G.map m) := by rw [hνfac]
        _ = ν ≫ (F.map nF ≫ ((κ hT h).hom ≫ G.map m)) := Category.assoc _ _ _
        _ = ν ≫ ((F.map nF ≫ (κ hT h).hom) ≫ G.map m) :=
            congrArg (ν ≫ ·) (Category.assoc _ _ _).symm
        _ = ν ≫ (((κ hT' (f ≫ h)).hom ≫ G.map nF) ≫ G.map m) :=
            congrArg (fun t => ν ≫ (t ≫ G.map m)) (by
              rw [hnFdef, hκF f hT' hT h, hgF, ← hnFdef]; rfl)
        _ = ν ≫ ((κ hT' (f ≫ h)).hom ≫ (G.map nF ≫ G.map m)) :=
            congrArg (ν ≫ ·) (Category.assoc _ _ _)
        _ = ν ≫ ((κ hT' (f ≫ h)).hom ≫ G.map (nF ≫ m)) :=
            congrArg (ν ≫ ·) (congrArg ((κ hT' (f ≫ h)).hom ≫ ·)
              (G.map_comp nF m).symm)
        _ = F.map eps ≫ ((κ hT' (f ≫ h)).hom ≫ G.map (nF ≫ m)) := by
            rw [hνeq]
        _ = (F.map eps ≫ (κ hT' (f ≫ h)).hom) ≫ G.map (nF ≫ m) :=
            (Category.assoc _ _ _).symm
        _ = ((κ hT' h').hom ≫ G.map (atlasBigMorphE B hS 𝒳 A hT' eiso)) ≫
              G.map (nF ≫ m) :=
            congrArg (· ≫ G.map (nF ≫ m)) (by
              rw [hεE, hκE hT' eiso, hgE]; rfl)
        _ = (κ hT' h').hom ≫ G.map (atlasBigMorphE B hS 𝒳 A hT' eiso ≫ (nF ≫ m)) :=
            (Category.assoc _ _ _).trans
              (congrArg ((κ hT' h').hom ≫ ·) (G.map_comp _ _).symm)
        _ = (κ hT' h').hom ≫ G.map m' :=
            congrArg (fun t : atlasBigObj B hS 𝒳 A hT' h' ⟶ a =>
              (κ hT' h').hom ≫ G.map t) (by rw [← hεE]; exact hεfac)
  have hFliftAll : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U)
      (m : atlasBigObj B hS 𝒳 A hT h ⟶ a), pY.IsHomLift m.base (F.map m) := by
    intro T hT h m
    have hmliftX : pX.IsHomLift m.base m :=
      IsHomLift.of_fac' pX m.base m (toBigFppfProj_obj B S hS 𝒳 _)
        (toBigFppfProj_obj B S hS 𝒳 a) (toBigFppfProj_map B S hS 𝒳 m)
    haveI := hmliftX
    exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hF m.base m
  have hloc : ∀ ⦃V : Stacks.AlgebraicGeometry.BigFppfOver B S hS⦄ (g0 : V ⟶ a.base), R_a g0 →
      ∃ (x' : ToBigFppfObj B S hS 𝒴) (φ : x' ⟶ F.obj a) (ψ : x' ⟶ G.obj a),
        pY.IsHomLift g0 φ ∧ Q φ ψ := by
    intro V g0 hg0
    obtain ⟨h, m, heq, hm⟩ := hlift_sieve g0 hg0
    have hmliftX : pX.IsHomLift m.base m :=
      IsHomLift.of_fac' pX m.base m (toBigFppfProj_obj B S hS 𝒳 _)
        (toBigFppfProj_obj B S hS 𝒳 a) (toBigFppfProj_map B S hS 𝒳 m)
    haveI := hmliftX
    have hFlift : pY.IsHomLift m.base (F.map m) :=
      Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hF m.base m
    haveI := hFlift
    have hφlift : pY.IsHomLift g0 (F.map m) := by
      have hψ2 : pY.IsHomLift (eqToHom heq ≫ g0) (F.map m) :=
        hm ▸ hFliftAll V.left.property h m
      exact (IsHomLift.lift_eqToHom_comp_iff pY g0 (F.map m) heq).mp hψ2
    exact ⟨F.obj (atlasBigObj B hS 𝒳 A V.left.property h), F.map m,
      (κ V.left.property h).hom ≫ G.map m, hφlift,
      hQcand V.left.property h m⟩
  have hliftArg : ∀ ⦃V : Stacks.AlgebraicGeometry.BigFppfOver B S hS⦄ ⦃x' : ToBigFppfObj B S hS 𝒴⦄
      (g0 : V ⟶ a.base) (φ : x' ⟶ F.obj a) (ψ : x' ⟶ G.obj a),
      Q φ ψ → pY.IsHomLift g0 φ → pY.IsHomLift g0 ψ := by
    intro V x' g0 φ ψ hQ hφ
    exact hliftQ g0 φ ψ hQ.1 hφ
  obtain ⟨φg, hφlift, hφQ⟩ := hst.exists_hom_of_locally hpY eqF eqG Q hfunQ hres
    hliftArg hR_a hloc
  refine ⟨φg, hφlift, ?_⟩
  intro T hT h m
  exact hφQ m.base (F.map m) ((κ hT h).hom ≫ G.map m) (hFliftAll hT h m)
    (hQcand hT h m)

/-- Glueing the component isomorphism from the atlas (step of D3): given the atlas
comparison `κ`, there is a single coherent family of isomorphisms, each lying over the
identity of the base of its object, comparing the image of every object of the big fppf
total category of `𝒳` under `p` with its image under `g`, natural in morphisms. Route: over
an étale cover lifting the object to the atlas, transport `κ`; independence of the lift
uses the atlas-isomorphism naturality of `κ`, and the resulting local isomorphisms glue
by the sheaf property of morphisms in `𝒴`. -/
private theorem exists_component_iso_of_atlas
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    (p : StackOver.Hom 𝒳 𝒴)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
    (η : Pseudofunctor.StrongTrans.Modification
      (A.map.vcomp (p.left : 𝒳.X.toSchPseudofunctor.StrongTrans
        𝒴.X.toSchPseudofunctor)) ψ)
    (θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b))
    (hη : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((η.app (.mk (op T))).toNatTrans.app a))
    (hηθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((p.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (η.app (.mk (op T))).toNatTrans.app b =
      (η.app (.mk (op T))).toNatTrans.app a ≫ (θ e).hom)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY)
    (γ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h ≅
        gAtlasBigObj B S hS h𝒳 h𝒴 hAX hAY A hAU g hT h)
    (hγF : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      (h : T ⟶ A.U),
      psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h ≫ (γ hT h).hom =
        (γ hT' (f ≫ h)).hom ≫
          gAtlasBigMorphF B S hS h𝒳 h𝒴 hAX hAY A hAU g f hT' hT h)
    (hγE : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT (θ e) ≫ (γ hT h₂).hom =
        (γ hT h₁).hom ≫
          gAtlasBigMorphE B S hS h𝒳 h𝒴 hAX hAY A hAU g hT e)
    (κ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfFunctor B S hS p).obj (atlasBigObj B hS 𝒳 A hT h) ≅
        gAtlasBigObj B S hS h𝒳 h𝒴 hAX hAY A hAU g hT h)
    (hκF : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      (h : T ⟶ A.U),
      (toBigFppfFunctor B S hS p).map (atlasBigMorphF B hS 𝒳 A f hT' hT h) ≫
          (κ hT h).hom =
        (κ hT' (f ≫ h)).hom ≫
          gAtlasBigMorphF B S hS h𝒳 h𝒴 hAX hAY A hAU g f hT' hT h)
    (hκE : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      (toBigFppfFunctor B S hS p).map (atlasBigMorphE B hS 𝒳 A hT e) ≫
          (κ hT h₂).hom =
        (κ hT h₁).hom ≫
          gAtlasBigMorphE B S hS h𝒳 h𝒴 hAX hAY A hAU g hT e)
    (hκlift : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfProj B S hS 𝒴).IsHomLift
        (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (κ hT h).hom) :
    ∃ (Φ : ∀ (a : ToBigFppfObj B S hS 𝒳),
        (toBigFppfFunctor B S hS p).obj a ≅
          (gBigFunctor B S hS h𝒳 h𝒴 hAX hAY g).obj a),
      (∀ {a b : ToBigFppfObj B S hS 𝒳} (f : a ⟶ b),
        (toBigFppfFunctor B S hS p).map f ≫ (Φ b).hom =
          (Φ a).hom ≫
            (gBigFunctor B S hS h𝒳 h𝒴 hAX hAY g).map f) ∧
      (∀ (a : ToBigFppfObj B S hS 𝒳),
        ∃ h : ((gBigFunctor B S hS h𝒳 h𝒴 hAX hAY g).obj a).base = a.base,
          (toBigFppfProj B S hS 𝒴).IsHomLift (eqToHom h.symm) (Φ a).hom) := by
  let F := toBigFppfFunctor B S hS p
  let G := gBigFunctor B S hS h𝒳 h𝒴 hAX hAY g
  let pX := toBigFppfProj B S hS 𝒳
  let pY := toBigFppfProj B S hS 𝒴
  have hF : F ⋙ pY = pX := toBigFppfFunctor_comp_proj B S hS p
  have hG : G ⋙ pY = pX := transportedHom_comp_proj B S hS h𝒳 h𝒴 hAX hAY g
  have hpY := toBigFppfProj_isFiberedInGroupoids B S hS 𝒴
  have hst : (Stacks.CategoryTheory.Functor.IsStack pY) (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) := by
    have h := isStack_toCatFiberedInGroupoids B S hS 𝒴
    rw [toCatFiberedInGroupoids_val] at h
    exact h
  choose φ hφ hφatlas using
    fun a => exists_glued_atlas_component B S hS h𝒳 h𝒴 hAX hAY A R π hAU hπU
      p g κ hκF hκE hκlift a
  have hφIso (a : ToBigFppfObj B S hS 𝒳) : IsIso (φ a) := by
    have := hφ a
    have := hpY.isStronglyCartesian_homLift (𝟙 a.base) (φ a)
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso pY (𝟙 a.base) (φ a)
  refine ⟨fun a => @asIso _ _ _ _ (φ a) (hφIso a), ?_, ?_⟩
  · intro a b f
    dsimp only [asIso_hom]
    have hf : pX.IsHomLift f.base f :=
      IsHomLift.of_fac' _ _ _ (toBigFppfProj_obj B S hS 𝒳 a)
        (toBigFppfProj_obj B S hS 𝒳 b) (toBigFppfProj_map B S hS 𝒳 f)
    have hfF := Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hF f.base f
    have hfG := Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hG f.base f
    have ha := hφ a
    have hb := hφ b
    have hL : pY.IsHomLift f.base (F.map f ≫ φ b) := inferInstance
    have hR : pY.IsHomLift f.base (φ a ≫ G.map f) := inferInstance
    obtain ⟨Rₐ, hRₐ, hlift⟩ := exists_atlas_lifting_sieve B S hS A a
    refine hst.eq_of_locally hpY (g := f.base) (F.map f ≫ φ b) (φ a ≫ G.map f) hRₐ ?_
    intro V c hc
    obtain ⟨h, m, e, hm⟩ := hlift c hc
    refine ⟨F.obj (atlasBigObj B hS 𝒳 A V.left.property h), F.map m, ?_, ?_⟩
    · have hLift : pX.IsHomLift c m := by
        refine IsHomLift.of_fac' _ _ _ ((toBigFppfProj_obj B S hS 𝒳 _).trans e)
          (toBigFppfProj_obj B S hS 𝒳 a) ?_
        rw [toBigFppfProj_map, hm]
        let ea := toBigFppfProj_obj B S hS 𝒳 (atlasBigObj B hS 𝒳 A V.left.property h)
        let eb := toBigFppfProj_obj B S hS 𝒳 a
        exact (congrArg (eqToHom ea ≫ ·)
          (Category.assoc (eqToHom e) c (eqToHom eb.symm))).trans
            (eqToHom_trans_assoc ea e (c ≫ eqToHom eb.symm))
      exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hF c m
    · rw [← Category.assoc, ← F.map_comp,
        ← hφatlas b V.left.property h (m ≫ f), G.map_comp]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ G.map f) (hφatlas a V.left.property h m)).trans
          (Category.assoc _ _ _))
  · intro a
    have e := (toBigFppfProj_obj B S hS 𝒴 (G.obj a)).symm.trans
      ((Functor.congr_obj hG a).trans (toBigFppfProj_obj B S hS 𝒳 a))
    refine ⟨e, ?_⟩
    have transport {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (e' : Y = X)
        {x y : ToBigFppfObj B S hS 𝒴} (f : x ⟶ y) (hf : pY.IsHomLift (𝟙 X) f) :
        pY.IsHomLift (eqToHom e'.symm) f := by
      cases e'
      simpa using hf
    exact transport e (φ a) (hφ a)

/-- A componentwise isomorphism is a 2-isomorphism (step of D3): a natural family of
isomorphisms between the functors on total categories induced by the restriction of `p`
and by `g` gives an isomorphism of the underlying CatFiberedInGroupoids 1-morphisms.
Route: transport the natural isomorphism along the identification of the total
categories of the restricted stacks with the big fppf total categories, and use the
hom-construction for morphisms over the big site. -/
private theorem iso_hom_of_component_iso
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    (p : StackOver.Hom 𝒳 𝒴)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
    (η : Pseudofunctor.StrongTrans.Modification
      (A.map.vcomp (p.left : 𝒳.X.toSchPseudofunctor.StrongTrans
        𝒴.X.toSchPseudofunctor)) ψ)
    (θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b))
    (hη : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((η.app (.mk (op T))).toNatTrans.app a))
    (hηθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((p.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (η.app (.mk (op T))).toNatTrans.app b =
      (η.app (.mk (op T))).toNatTrans.app a ≫ (θ e).hom)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY)
    (γ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h ≅
        gAtlasBigObj B S hS h𝒳 h𝒴 hAX hAY A hAU g hT h)
    (hγF : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      (h : T ⟶ A.U),
      psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h ≫ (γ hT h).hom =
        (γ hT' (f ≫ h)).hom ≫
          gAtlasBigMorphF B S hS h𝒳 h𝒴 hAX hAY A hAU g f hT' hT h)
    (hγE : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT (θ e) ≫ (γ hT h₂).hom =
        (γ hT h₁).hom ≫
          gAtlasBigMorphE B S hS h𝒳 h𝒴 hAX hAY A hAU g hT e)
    (hγlift : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfProj B S hS 𝒴).IsHomLift
        (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (γ hT h).hom)
    (Φ : ∀ (a : ToBigFppfObj B S hS 𝒳),
      (toBigFppfFunctor B S hS p).obj a ≅
        (gBigFunctor B S hS h𝒳 h𝒴 hAX hAY g).obj a)
    (hΦ : ∀ {a b : ToBigFppfObj B S hS 𝒳} (f : a ⟶ b),
      (toBigFppfFunctor B S hS p).map f ≫ (Φ b).hom =
        (Φ a).hom ≫
          (gBigFunctor B S hS h𝒳 h𝒴 hAX hAY g).map f) :
    Nonempty ((toAlgebraicStackMap.{u, w} B S hS h𝒳 hAX h𝒴 hAY p).hom ≅ g.hom) := by
  obtain ⟨κ, hκF, hκE, hκlift⟩ :=
    exists_atlasComponent_iso B S hS h𝒳 h𝒴 hAX hAY A R π hAU hπU p ψ hψstr η θ
      hη hηθ g γ hγF hγE hγlift
  obtain ⟨Φv, hΦv, hΦvert⟩ :=
    exists_component_iso_of_atlas B S hS h𝒳 h𝒴 hAX hAY A R π hAU hπU p ψ hψstr η θ
      hη hηθ g γ hγF hγE κ hκF hκE hκlift
  have hΦlift (a : ToBigFppfObj B S hS 𝒳) :
      (toBigFppfProj B S hS 𝒴).IsHomLift (𝟙 a.base) (Φv a).hom := by
    have lift_id {x y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (e : y = x)
        {b c : ToBigFppfObj B S hS 𝒴} (f : b ⟶ c)
        (hf : (toBigFppfProj B S hS 𝒴).IsHomLift (eqToHom e.symm) f) :
        (toBigFppfProj B S hS 𝒴).IsHomLift (𝟙 x) f := by
      cases e
      simpa using hf
    obtain ⟨e, he⟩ := hΦvert a
    exact lift_id e _ he
  have htransport :
      ∀ (X' Y' : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS))
        (eX : X' = toCatFiberedInGroupoids B S hS 𝒳)
        (eY : Y' = toCatFiberedInGroupoids B S hS 𝒴)
        (f₁ g₁ : X' ⟶ Y')
        (hf₁ : HEq f₁ (toCatFiberedInGroupoidsMap B S hS p))
        (toA : ToBigFppfObj B S hS 𝒳 ⥤ X'.val.obj)
        (fromA : Y'.val.obj ⥤ ToBigFppfObj B S hS 𝒴)
        (htoA : HEq toA (𝟭 (ToBigFppfObj B S hS 𝒳)))
        (hfromA : HEq fromA (𝟭 (ToBigFppfObj B S hS 𝒴)))
        (Φ' : ∀ a : ToBigFppfObj B S hS 𝒳,
          (toBigFppfFunctor B S hS p).obj a ≅ fromA.obj (g₁.hom.obj (toA.obj a)))
        (hΦ' : ∀ {a b : ToBigFppfObj B S hS 𝒳} (f : a ⟶ b),
          (toBigFppfFunctor B S hS p).map f ≫ (Φ' b).hom =
            (Φ' a).hom ≫ fromA.map (g₁.hom.map (toA.map f)))
        (hΦ'lift : ∀ a : ToBigFppfObj B S hS 𝒳,
          (toBigFppfProj B S hS 𝒴).IsHomLift (𝟙 a.base) (Φ' a).hom),
        Nonempty (f₁ ≅ g₁) := by
    intro X' Y' eX eY f₁ g₁ hf₁ toA fromA htoA hfromA Φ' hΦ' hΦ'lift
    subst eX eY
    have hf₁' : f₁ = toCatFiberedInGroupoidsMap B S hS p := eq_of_heq hf₁
    subst hf₁'
    have hinner :
        ∀ (CX CY : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS))
          (hCX : CX = { obj := ToBigFppfObj B S hS 𝒳, p := toBigFppfProj B S hS 𝒳 })
          (hCY : CY = { obj := ToBigFppfObj B S hS 𝒴, p := toBigFppfProj B S hS 𝒴 })
          (hFX : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids CX.p)) (hFY : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids CY.p))
          (f₂ g₂ : Stacks.CategoryTheory.CatFiberedInGroupoids.mk CX hFX ⟶ Stacks.CategoryTheory.CatFiberedInGroupoids.mk CY hFY)
          (hf₂ : HEq f₂.hom.toFunctor (toBigFppfFunctor B S hS p))
          (toA' : ToBigFppfObj B S hS 𝒳 ⥤ CX.obj)
          (fromA' : CY.obj ⥤ ToBigFppfObj B S hS 𝒴)
          (htoA' : HEq toA' (𝟭 (ToBigFppfObj B S hS 𝒳)))
          (hfromA' : HEq fromA' (𝟭 (ToBigFppfObj B S hS 𝒴)))
          (Φ'' : ∀ a : ToBigFppfObj B S hS 𝒳,
            (toBigFppfFunctor B S hS p).obj a ≅ fromA'.obj (g₂.hom.obj (toA'.obj a)))
          (hΦ'' : ∀ {a b : ToBigFppfObj B S hS 𝒳} (f : a ⟶ b),
            (toBigFppfFunctor B S hS p).map f ≫ (Φ'' b).hom =
              (Φ'' a).hom ≫ fromA'.map (g₂.hom.map (toA'.map f)))
          (hΦ''lift : ∀ a : ToBigFppfObj B S hS 𝒳,
            (toBigFppfProj B S hS 𝒴).IsHomLift (𝟙 a.base) (Φ'' a).hom),
          Nonempty (f₂ ≅ g₂) := by
      intro CX CY hCX hCY hFX hFY f₂ g₂ hf₂ toA' fromA' htoA' hfromA' Φ'' hΦ'' hΦ''lift
      subst hCX hCY
      have hto1 : toA' = 𝟭 (ToBigFppfObj B S hS 𝒳) := eq_of_heq htoA'
      have hfrom1 : fromA' = 𝟭 (ToBigFppfObj B S hS 𝒴) := eq_of_heq hfromA'
      subst hto1 hfrom1
      have hf2eq : f₂.hom.toFunctor = toBigFppfFunctor B S hS p := eq_of_heq hf₂
      let nt : f₂.hom.toFunctor ⟶ g₂.hom.toFunctor :=
        { app := fun a => eqToHom (congrArg (fun F => F.obj a) hf2eq) ≫ (Φ'' a).hom
          naturality := fun {a b} f => by
            have hfn := Functor.congr_hom hf2eq f
            calc f₂.hom.toFunctor.map f ≫ eqToHom (congrArg (fun F => F.obj b) hf2eq) ≫ (Φ'' b).hom
                = (eqToHom (congrArg (fun F => F.obj a) hf2eq) ≫
                    (toBigFppfFunctor B S hS p).map f) ≫ (Φ'' b).hom := by
                  rw [← Category.assoc, hfn]; simp [Category.assoc]
              _ = eqToHom (congrArg (fun F => F.obj a) hf2eq) ≫ (Φ'' a).hom ≫ g₂.hom.toFunctor.map f := by
                  rw [Category.assoc, hΦ'' f]; rfl
              _ = (eqToHom (congrArg (fun F => F.obj a) hf2eq) ≫ (Φ'' a).hom) ≫
                    g₂.hom.toFunctor.map f := (Category.assoc _ _ _).symm }
      let bnt : BasedNatTrans f₂.hom g₂.hom :=
        { toNatTrans := nt
          isHomLift' := fun a => by
            have h1 := hΦ''lift a
            refine IsHomLift.of_fac' (toBigFppfProj B S hS 𝒴) (𝟙 ((toBigFppfProj B S hS 𝒳).obj a))
              (nt.app a) (f₂.hom.w_obj a) (g₂.hom.w_obj a) ?_
            dsimp only [nt]
            rw [Functor.map_comp, IsHomLift.fac' (toBigFppfProj B S hS 𝒴) (𝟙 a.base) (Φ'' a).hom,
              toBigFppfProj_map, toBigFppfHom_eqToHom_base]
            simp [Category.assoc, toBigFppfProj_obj] }
      exact ⟨Stacks.CategoryTheory.CatFiberedInGroupoids.twoIso (Bicategory.InducedBicategory.mkHom₂ bnt)⟩
    have hf_heq : HEq (toCatFiberedInGroupoidsMap B S hS p).hom.toFunctor
        (toBigFppfFunctor B S hS p) := by
      rw [toCatFiberedInGroupoidsMap_eq]
      exact toCatFiberedInGroupoids_mkHom_hom_toFunctor_heq B S hS
        (toBigFppfFunctor B S hS p) (toBigFppfFunctor_comp_proj B S hS p)
    exact hinner (toCatFiberedInGroupoids B S hS 𝒳).val (toCatFiberedInGroupoids B S hS 𝒴).val
      (toCatFiberedInGroupoids_val B S hS 𝒳) (toCatFiberedInGroupoids_val B S hS 𝒴)
      (toCatFiberedInGroupoids B S hS 𝒳).property (toCatFiberedInGroupoids B S hS 𝒴).property
      (toCatFiberedInGroupoidsMap B S hS p) g₁ hf_heq toA fromA htoA hfromA Φ' hΦ' hΦ'lift
  have hval𝒳 : (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX).val.val =
      (toCatFiberedInGroupoids B S hS 𝒳).val :=
    congrArg Subtype.val (congrArg Subtype.val (toAlgebraicStack_eq B S hS 𝒳 h𝒳 hAX))
  have hval𝒴 : (toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY).val.val =
      (toCatFiberedInGroupoids B S hS 𝒴).val :=
    congrArg Subtype.val (congrArg Subtype.val (toAlgebraicStack_eq B S hS 𝒴 h𝒴 hAY))
  have htoAlg_heq : HEq (toAlgBigCat B S hS 𝒳 h𝒳 hAX) (𝟭 (ToBigFppfObj B S hS 𝒳)) := by
    have hgen : ∀ {C D : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)} (e : C = D)
        (F : ToBigFppfObj B S hS 𝒳 ⥤ C.obj),
        HEq (cast (congrArg (fun W : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS) =>
          ToBigFppfObj B S hS 𝒳 ⥤ W.obj) e) F) F := by
      intro C D e F; cases e; exact HEq.rfl
    dsimp only [toAlgBigCat]
    exact (hgen hval𝒳.symm _).trans (hgen (toCatFiberedInGroupoids_val B S hS 𝒳).symm _)
  have hfromAlg_heq : HEq (fromAlgBigCat B S hS 𝒴 h𝒴 hAY) (𝟭 (ToBigFppfObj B S hS 𝒴)) := by
    have hgen : ∀ {C D : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)} (e : C = D)
        (F : C.obj ⥤ ToBigFppfObj B S hS 𝒴),
        HEq (cast (congrArg (fun W : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS) =>
          W.obj ⥤ ToBigFppfObj B S hS 𝒴) e) F) F := by
      intro C D e F; cases e; exact HEq.rfl
    dsimp only [fromAlgBigCat]
    exact (hgen hval𝒴.symm _).trans (toCatFiberedInGroupoidsToObj_heq B S hS 𝒴)
  exact htransport
    (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX).val
    (toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY).val
    (congrArg Subtype.val (toAlgebraicStack_eq B S hS 𝒳 h𝒳 hAX))
    (congrArg Subtype.val (toAlgebraicStack_eq B S hS 𝒴 h𝒴 hAY))
    (toAlgebraicStackMap.{u, w} B S hS h𝒳 hAX h𝒴 hAY p).hom g.hom
    (toAlgebraicStackMap_hom_heq.{u, w} B S hS h𝒳 hAX h𝒴 hAY p)
    (toAlgBigCat B S hS 𝒳 h𝒳 hAX) (fromAlgBigCat B S hS 𝒴 h𝒴 hAY)
    htoAlg_heq hfromAlg_heq Φv hΦv hΦlift

/-- D3 (1-morphisms out of the restricted stack are determined on the atlas, Stacks
04X3/046Q): if `p` agrees with `ψ` on the atlas `A` (invertible modification `η`) and
`ψ` agrees with `g` on atlas points over schemes of `B` through a coherent family `γ`
(natural in base change and in atlas-point isos via `θ`, with `θ` the `η`-conjugate of
the image under `p` of the atlas iso), then the restriction of `p` is
2-isomorphic to `g` (stated for the underlying CatFiberedInGroupoids 1-morphisms).
The earlier bare pointwise `Nonempty` hypothesis was false for this conclusion: with no
naturality it cannot force `p ≅ g`.
The library descent for 2-morphisms along étale coverings of algebraic spaces
(`exists_hom₂_of_isEtaleCovering` in StacksFrontier) does not apply to a smooth atlas of
an algebraic stack, and no other provider was found; the proof is left open here. -/
private theorem iso_hom_of_atlasAgreement
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X) (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    (p : StackOver.Hom 𝒳 𝒴)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
    (η : Pseudofunctor.StrongTrans.Modification
      (A.map.vcomp (p.left : 𝒳.X.toSchPseudofunctor.StrongTrans
        𝒴.X.toSchPseudofunctor)) ψ)
    (θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b))
    (hη : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((η.app (.mk (op T))).toNatTrans.app a))
    (hηθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((p.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (η.app (.mk (op T))).toNatTrans.app b =
      (η.app (.mk (op T))).toNatTrans.app a ≫ (θ e).hom)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY)
    (γ : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      psiBigObj B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT h ≅
        gAtlasBigObj B S hS h𝒳 h𝒴 hAX hAY A hAU g hT h)
    (hγF : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (hT' : B.Contains T') (hT : B.Contains T)
      (h : T ⟶ A.U),
      psiBigHomF B hS 𝒴 (𝒳.atlasStr A) ψ hψstr f hT' hT h ≫ (γ hT h).hom =
        (γ hT' (f ≫ h)).hom ≫
          gAtlasBigMorphF B S hS h𝒳 h𝒴 hAX hAY A hAU g f hT' hT h)
    (hγE : ∀ {T : Scheme.{u}} (hT : B.Contains T) {h₁ h₂ : T ⟶ A.U}
      (e : (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₁⟩⟩) ≅
        (A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h₂⟩⟩)),
      thetaBigHom B hS 𝒴 (𝒳.atlasStr A) ψ hψstr hT (θ e) ≫ (γ hT h₂).hom =
        (γ hT h₁).hom ≫
          gAtlasBigMorphE B S hS h𝒳 h𝒴 hAX hAY A hAU g hT e)
    (hγlift : ∀ {T : Scheme.{u}} (hT : B.Contains T) (h : T ⟶ A.U),
      (toBigFppfProj B S hS 𝒴).IsHomLift
        (𝟙 (Stacks.AlgebraicGeometry.siteObject B S hS hT (h ≫ 𝒳.atlasStr A))) (γ hT h).hom) :
    Nonempty ((toAlgebraicStackMap.{u, w} B S hS h𝒳 hAX h𝒴 hAY p).hom ≅ g.hom) := by
  obtain ⟨κ, hκF, hκE, hκlift⟩ := exists_atlasComponent_iso B S hS h𝒳 h𝒴 hAX hAY
    A R π hAU hπU p ψ hψstr η θ hη hηθ g γ hγF hγE hγlift
  obtain ⟨Φ, hΦ, -⟩ := exists_component_iso_of_atlas B S hS h𝒳 h𝒴 hAX hAY
    A R π hAU hπU p ψ hψstr η θ hη hηθ g γ hγF hγE κ hκF hκE hκlift
  exact iso_hom_of_component_iso B S hS h𝒳 h𝒴 hAX hAY
    A R π hAU hπU p ψ hψstr η θ hη hηθ g γ hγF hγE hγlift Φ hΦ

/-- Reverse stack bridge, 1-morphisms: between two algebraic stacks over `S` whose presentations
lie in `B`, every 1-morphism of their restrictions to `B` is 2-isomorphic to the restriction of a
morphism of stacks over `S` on all schemes (descent along the atlas `U ⟶ 𝒳`, whose data live on
schemes of `B`). -/
@[blueprint "def.stack_layer.stacks_bridge.to_algebraic_stack_map_ess_surj"]
theorem exists_toAlgebraicStackMap_iso
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (g : toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX ⟶ toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY) :
    ∃ p : StackOver.Hom 𝒳 𝒴,
      Nonempty (toAlgebraicStackMap.{u, w} B S hS h𝒳 hAX h𝒴 hAY p ≅ g) := by
  obtain ⟨A, R, π, hAU, hπU⟩ := hAX
  obtain ⟨ψ, hψstr, θ, hθnat, hθcoc, γ, hγF, hγE, hγlift⟩ :=
    exists_atlasDescentData_of_map B S hS h𝒳 h𝒴 hAY A R π hAU hπU g
  obtain ⟨p, η, hη, hηθ⟩ :=
    exists_hom_of_atlasDescent_toStack A h𝒴 ψ hψstr θ hθnat hθcoc
  refine ⟨p, ?_⟩
  obtain ⟨iso⟩ := iso_hom_of_atlasAgreement B S hS h𝒳 h𝒴 ⟨A, R, π, hAU, hπU⟩ hAY
    A R π hAU hπU p ψ hψstr η θ hη hηθ g γ hγF hγE hγlift
  exact ⟨Bicategory.InducedBicategory.isoMk iso⟩

end HodgeAtoms.Stack.StacksBridge
