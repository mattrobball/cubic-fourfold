module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.mem_of_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.laws

/-!
# Membership in a closed substack and classes in the homology of a derived Picard stack
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe t

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite S F)
  {J : GrothendieckTopology (AsSmall.{1} F.CoGrothendieck)}
  (hJ : J = (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
  [HasSheafify J AddCommGrpCat.{1}]
  [∀ U, HasWeakSheafify (J.over U) (Type 1)] [∀ U, (J.over U).WEqualsLocallyBijective (Type 1)]
  {E : StackInGroupoids.{0}} (D : ClosedSubstack E)

/-- An isomorphism of sheaves of abelian groups is injective on sections. -/
private theorem sections_injective_of_isIso {X Y : Sheaf J AddCommGrpCat.{1}} (f : X ⟶ Y) (hf : IsIso f)
    (U : AsSmall.{1} F.CoGrothendieck) {a b : X.obj.obj (op U)}
    (h : f.hom.app (op U) a = f.hom.app (op U) b) : a = b := by
  have hg : ∀ s : X.obj.obj (op U), (inv f).hom.app (op U) (f.hom.app (op U) s) = s := fun s =>
    ConcreteCategory.congr_hom (congrArg (fun q : X ⟶ X => q.hom.app (op U)) (IsIso.hom_inv_id f)) s
  exact (hg a).symm.trans ((congrArg ((inv f).hom.app (op U)) h).trans (hg b))

include site hJ in
/-- Let `M` be a full functor from the total category of `E` to that of the quotient stack of an arrow of
sheaves, over the underlying schemes, and let `γ` be an isomorphism from the cokernel of the arrow to a
sheaf. If the value under `γ` of the image of `a` is the restriction of the value of the image of `b`, and
`b` lies in a closed substack, then so does `a`. -/
private theorem prop_of_diagramValue_eq {A : Arrow (Sheaf J AddCommGrpCat.{1})}
    {Pic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J A).diagram) {H : Sheaf J AddCommGrpCat.{1}}
    (γ : cokernel A.hom ⟶ H) (hγ : IsIso γ)
    (M : E.toSchPseudofunctor.CoGrothendieck ⥤ Pic.CoGrothendieck) [M.Full]
    (hM : M ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S ≅
      Pseudofunctor.CoGrothendieck.forget E.toSchPseudofunctor)
    (a b : E.toSchPseudofunctor.CoGrothendieck) (ρ : (M.obj a).base ⟶ (M.obj b).base)
    (hclass : diagramValue hP γ (M.obj a).base (M.obj a).fiber =
      H.obj.map ρ.op (diagramValue hP γ (M.obj b).base (M.obj b).fiber))
    (hb : D.objects.prop ⟨op b.base⟩ b.fiber) : D.objects.prop ⟨op a.base⟩ a.fiber := by
  subst hP
  have e : ∀ (U : AsSmall.{1} F.CoGrothendieck) (o : sliceQuotientObjects J A.left A.right A.hom U),
      diagramValue (a := A) rfl γ U o = γ.hom.app (op U) (quotientObjectClass U o) :=
    fun U o => (diagramValue_rfl γ U o).trans (quotientObjectValue_eq γ U o)
  refine D.prop_of_quotientObjectClass_eq site hJ (A := A.left) (B := A.right) (d := A.hom) M hM a b ρ ?_ hb
  refine sections_injective_of_isIso γ hγ _ ?_
  refine (e _ (M.obj a).fiber).symm.trans (hclass.trans ?_)
  refine (congrArg (H.obj.map ρ.op) (e _ (M.obj b).fiber)).trans ?_
  exact (ConcreteCategory.congr_hom (γ.hom.naturality ρ.op) (quotientObjectClass (M.obj b).base
    (M.obj b).fiber)).symm

variable [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{1})]

include site hJ in
/-- Let `M` be a full functor from the total category of `E` to that of the Picard stack of an object `P` of
the derived category of sheaves on the big flat site, over the underlying schemes. Let `a` and `b` be points
of `E`, and `ρ` a map between the points of the site under their images, such that the class of the image of
`a` in the homology of `P` in degree one is the restriction along `ρ` of the class of the image of `b`. If `b`
lies in a closed substack of `E`, then so does `a`. -/
theorem ClosedSubstack.prop_of_derivedPicardStackClass_eq (P : DerivedCategory (Sheaf J AddCommGrpCat.{1}))
    {Pic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{1})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{1})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage P))).diagram)
    (M : E.toSchPseudofunctor.CoGrothendieck ⥤ Pic.CoGrothendieck) [M.Full]
    (hM : M ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S ≅
      Pseudofunctor.CoGrothendieck.forget E.toSchPseudofunctor)
    (a b : E.toSchPseudofunctor.CoGrothendieck) (ρ : (M.obj a).base ⟶ (M.obj b).base)
    (hclass : derivedPicardStackClass P hP (M.obj a).base (M.obj a).fiber =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map ρ.op
        (derivedPicardStackClass P hP (M.obj b).base (M.obj b).fiber))
    (hb : D.objects.prop ⟨op b.base⟩ b.fiber) : D.objects.prop ⟨op a.base⟩ a.fiber := by
  have e₁ := derivedPicardStackClass_eq P hP (M.obj a).base (M.obj a).fiber
  have e₂ := derivedPicardStackClass_eq P hP (M.obj b).base (M.obj b).fiber
  have e₃ : ∀ s t, s = t → ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map ρ.op s =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map ρ.op t :=
    fun s t hst => congrArg _ hst
  have hiso : IsIso (truncationCokernelMap (A := Sheaf J AddCommGrpCat.{1})
      (DerivedCategory.Q.objPreimage P) (DerivedCategory.Q.objObjPreimageIso P)) := by
    rw [truncationCokernelMap_eq]
    infer_instance
  with_reducible
    exact prop_of_diagramValue_eq site hJ D hP (truncationCokernelMap (A := Sheaf J AddCommGrpCat.{1})
      (DerivedCategory.Q.objPreimage P) (DerivedCategory.Q.objObjPreimageIso P)) hiso M hM a b ρ
        (e₁.symm.trans (hclass.trans (e₃ _ _ e₂))) hb

end HodgeAtoms.Stack
