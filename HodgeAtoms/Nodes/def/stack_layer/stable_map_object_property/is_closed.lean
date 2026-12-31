module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.postcomp_iff
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.pullback

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Stability of genus-zero marked maps is preserved by the restriction functors of the
pseudofunctor of marked maps on `Sch/S`: the base change of a stable marked map along a morphism
of `Sch/S`, followed by the change of target, is stable. -/
@[blueprint "def.stack_layer.stable_map_object_property.is_closed"]
theorem stableMapObjectProperty_isClosed {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ) :
    (stableMapObjectProperty sY n).IsClosedUnderMapObj := by
  constructor
  intro T T' M hM a
  have hiso : IsIso (pullback.map (pullback.snd sY T.as.unop.hom) a.as.unop.left
      sY T'.as.unop.hom (pullback.fst sY T.as.unop.hom) (𝟙 T'.as.unop.left)
      T.as.unop.hom (pullback.condition.symm)
      ((Over.w a.as.unop).trans (Category.id_comp _).symm) :
      pullback (pullback.snd sY T.as.unop.hom) a.as.unop.left ⟶ pullback sY T'.as.unop.hom) := by
    have he : (pullback.map (pullback.snd sY T.as.unop.hom) a.as.unop.left
        sY T'.as.unop.hom (pullback.fst sY T.as.unop.hom) (𝟙 T'.as.unop.left)
        T.as.unop.hom (pullback.condition.symm)
        ((Over.w a.as.unop).trans (Category.id_comp _).symm) :
        pullback (pullback.snd sY T.as.unop.hom) a.as.unop.left ⟶ pullback sY T'.as.unop.hom) =
        (pullbackLeftPullbackSndIso sY T.as.unop.hom a.as.unop.left).hom ≫
          (pullback.congrHom rfl (Over.w a.as.unop)).hom := by
      ext <;> simp
    rw [he]
    infer_instance
  change TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ((M.of.obj.pullback a.as.unop.left).postcomp
    (pullback.map (pullback.snd sY T.as.unop.hom) a.as.unop.left
      sY T'.as.unop.hom (pullback.fst sY T.as.unop.hom) (𝟙 T'.as.unop.left)
      T.as.unop.hom (pullback.condition.symm)
      ((Over.w a.as.unop).trans (Category.id_comp _).symm) :
      pullback (pullback.snd sY T.as.unop.hom) a.as.unop.left ⟶ pullback sY T'.as.unop.hom)
    (by simp))
  rw [isStableMap_postcomp_iff]
  exact IsStableMap.pullback hM _

end HodgeAtoms.Stack
