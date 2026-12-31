module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- A chart `p : h_U ⟶ 𝒳` of a stack over `S` lies over a definite structure morphism
`U ⟶ S`: the structure morphism of the `U`-point `p(𝟙_U)`, and every `T`-point of `p` along
`h : T ⟶ U` has structure morphism `h ≫ bU`. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_atlas_str"]
theorem exists_atlas_str_comp {S U : Scheme.{u}} (𝒳 : StackOver S)
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor) :
    ∃ bU : U ⟶ S, ∀ (T : Scheme.{u}) (h : T ⟶ U),
      𝒳.str ((p.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩)) = h ≫ bU := by
  refine ⟨𝒳.str ((p.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)), fun T h => ?_⟩
  have hptsrc : pt (yoneda.obj U)
        (((schemeStack U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
      = (yoneda.obj U).map h.op
          (pt (yoneda.obj U) (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) :=
    pt_map (yoneda.obj U) h _
  have hsrc : ((schemeStack U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
      = (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩) := by
    apply pt_injective
    rw [hptsrc]
    exact Category.comp_id h
  have hiso_p := (p.naturalityObjIso h.op.toLoc
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)).hom
  rw [hsrc] at hiso_p
  have step1 := hom_eq (yoneda.obj S)
    ((𝒳.toBase.app (.mk (op T))).toFunctor.map hiso_p)
  have step2 := hom_eq (yoneda.obj S)
    (𝒳.toBase.naturalityObjIso h.op.toLoc
      ((p.app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))).hom
  have step3 : pt (yoneda.obj S)
        (((schemeStack S).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          ((𝒳.toBase.app (.mk (op U))).toFunctor.obj
            ((p.app (.mk (op U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))))
      = (yoneda.obj S).map h.op
          (pt (yoneda.obj S)
            ((𝒳.toBase.app (.mk (op U))).toFunctor.obj
              ((p.app (.mk (op U))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))) :=
    pt_map (yoneda.obj S) h _
  exact step1.trans (step2.trans step3)

end HodgeAtoms.Stack.IntegralSubstack
