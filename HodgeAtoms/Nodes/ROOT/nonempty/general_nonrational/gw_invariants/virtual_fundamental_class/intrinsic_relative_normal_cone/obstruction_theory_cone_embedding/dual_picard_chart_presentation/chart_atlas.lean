module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.cone_stack_presentation_public.ConeStackPresentation
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A smooth surjective atlas on the chart restriction with the prescribed Čech groupoid
gives a presentation, retaining any property of the algebra and the actual atlas map. -/
theorem ConeStackPresentation.exists_of_chartAtlas
    {X E : StackInGroupoids.{u}} (p : E.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {U : Scheme.{u}} (v : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Smooth) v)
    (F : FiniteLocallyFreeSheaf U) (B : HodgeAtoms.Cones.GradedConeAlgebra U)
    (a : (schemeStack (gradedConeScheme B)).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p v)
    (ha : IsRepresentableWith (HoldsViaSome @Smooth) a)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (hq : a ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v ≅
      Pseudofunctor.ofPresheafMap (yoneda.map (gradedConeProj B)))
    (hg :
      let G := (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj F)
      letI : AddGrpObj G := addGrpObjTotalSpaceScheme F
      ∃ act : AddModObj G (Over.mk (gradedConeProj B)),
        letI := act
        IsAddActionGroupoidPresentation G (Over.mk (gradedConeProj B))
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} p v)
          ((a.app ⟨op (gradedConeScheme B)⟩).toFunctor.obj ⟨⟨𝟙 (gradedConeScheme B)⟩⟩))
    (R : ∀ D : HodgeAtoms.Cones.GradedConeAlgebra U,
      ((schemeStack (gradedConeScheme D)).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} p v) → Prop)
    (hR : R B a) :
    ∃ P : ConeStackPresentation p U v, R P.B P.π_pullback := by
  obtain ⟨act, hact⟩ := hg
  let f := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v
  have hf : IsRepresentableWith (HoldsViaSome @Smooth) f :=
    twoFiberProductFst_isRepresentableWith_gen p v E.isGroupoid (schemeStack U).isGroupoid hv
  have hc := B.oneComponent_coherent
  refine ⟨{
    F₁ := F.obj
    isFiniteLocallyFree_F₁ := F.property
    M := B.B.obj.X 1
    isQuasicoherent_M := hc.isQuasicoherent
    isFiniteType_M := hc.isFiniteType
    B := B
    M_is_degreeOne := rfl
    action := act
    π := a ≫ f
    isSmooth_π := compositionRepresentableSmooth a f ha hf
    π_over := ⟨(α_ a f p) ≪≫
      whiskerLeftIso a (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p v) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso hq v⟩
    isGroupoid_restriction := ha.2.1
    isStack_restriction := (StackInGroupoids.twoFiberProduct (X := E) (Y := schemeStack U) (Z := X) p v).isStack
    π_pullback := a
    isSmooth_π_pullback := ha
    isSurjective_π_pullback := hs
    π_pullback_fst := ⟨Iso.refl _⟩
    π_pullback_snd := ⟨hq⟩
    actionGroupoid := hact
  }, hR⟩

end HodgeAtoms.Stack
