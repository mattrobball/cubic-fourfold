module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `A` be a smooth atlas of a stack `𝒳` over `S`, and `q : h_V ⟶ 𝒳` a morphism whose
composite with the structure morphism is `g : V ⟶ S`. If `ι : V ⟶ A.U` is such that the atlas
map sends `ι` to an object isomorphic to `q(id_V)`, then `ι` followed by the structure map of
the atlas is `g`. -/
@[blueprint "comp_atlasStr_of_chart"]
theorem StackOver.comp_atlasStr_of_chart {S : Scheme.{u}} (𝒳 : StackOver S)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) {V : Scheme.{u}} (g : V ⟶ S)
    (q : StackInGroupoids.Hom (schemeStack V) 𝒳.X)
    (hq : homOfStrongTrans (q.vcomp 𝒳.toBase) = yoneda.map g)
    (ι : V ⟶ A.U)
    (e : (A.map.app (.mk (op V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨ι⟩⟩) ≅
      (q.app (.mk (op V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)) :
    ι ≫ 𝒳.atlasStr A = g := by
  have hchart : 𝒳.str ((q.app (.mk (op V))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)) = g := by
    have h := congrArg (fun ψ : yoneda.obj V ⟶ yoneda.obj S => ψ.app (op V) (𝟙 V)) hq
    exact ((homOfStrongTrans_app (q.vcomp 𝒳.toBase) (op V) (𝟙 V)).symm.trans h).trans
      (Category.id_comp g)
  exact (StacksBridge.str_atlasMap 𝒳 A V ι).symm.trans
    ((StacksBridge.str_eq_of_hom 𝒳 e.hom).trans hchart)

end HodgeAtoms.Stack
