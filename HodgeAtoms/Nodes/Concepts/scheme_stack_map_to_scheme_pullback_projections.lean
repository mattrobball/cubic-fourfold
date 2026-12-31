module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.scheme_stack_map_to_scheme_pullback

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

variable {K : StackInGroupoids.{u}} {S Y T : Scheme.{u}} (y : Y ⟶ S) (t : T ⟶ S)
variable (F : StackInGroupoids.Hom K (schemeStack Y)) (g : StackInGroupoids.Hom K (schemeStack T))
variable (w : F.vcomp (schemeStackMap y) = g.vcomp (schemeStackMap t))

/-- Both projections agree with the given morphisms on every test object. -/
@[blueprint "scheme_stack_map_to_scheme_pullback_projections"]
theorem schemeStackMapToSchemePullbackProjections (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : K.toSchPseudofunctor.obj V) :
    let q := (((schemeStackMapToSchemePullback y t F g w).app V).toFunctor.obj x).down.as
    q ≫ pullback.fst y t = ((F.app V).toFunctor.obj x).down.as ∧
    q ≫ pullback.snd y t = ((g.app V).toFunctor.obj x).down.as ∧
    ∀ u : V.as.unop ⟶ pullback y t, u ≫ pullback.fst y t = ((F.app V).toFunctor.obj x).down.as →
      u ≫ pullback.snd y t = ((g.app V).toFunctor.obj x).down.as → u = q := by
  refine ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩
  intro u hf hg
  exact pullback.hom_ext (hf.trans (pullback.lift_fst _ _ _).symm)
    (hg.trans (pullback.lift_snd _ _ _).symm)

end HodgeAtoms
