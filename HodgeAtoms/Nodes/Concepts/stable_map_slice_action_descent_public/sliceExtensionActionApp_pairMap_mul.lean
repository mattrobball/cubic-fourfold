module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent_public.stackActionPairMap
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r
















/-- The multiplication law for the descended action on arrows of each test-scheme fiber. -/
theorem sliceExtensionActionApp_pairMap_mul {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {a b : (StackOver.ofSlice F hG hS).X.toSchPseudofunctor.obj V}
    (φ : a ⟶ b)
    (ga₁ ga₂ : (yonedaGrp.obj T).obj (op (Over.mk (SliceExtension.g a))))
    (gb₁ gb₂ : (yonedaGrp.obj T).obj (op (Over.mk (SliceExtension.g b))))
    (h₁ : (ga₁ : Over.mk (SliceExtension.g a) ⟶ T.X).left =
      (gb₁ : Over.mk (SliceExtension.g b) ⟶ T.X).left)
    (h₂ : (ga₂ : Over.mk (SliceExtension.g a) ⟶ T.X).left =
      (gb₂ : Over.mk (SliceExtension.g b) ⟶ T.X).left)
    (h₁₂ : ((ga₁ * ga₂ : (yonedaGrp.obj T).obj (op (Over.mk (SliceExtension.g a)))) :
      Over.mk (SliceExtension.g a) ⟶ T.X).left =
      ((gb₁ * gb₂ : (yonedaGrp.obj T).obj (op (Over.mk (SliceExtension.g b)))) :
      Over.mk (SliceExtension.g b) ⟶ T.X).left) :
    let M := StackOver.ofSlice F hG hS
    let A := sliceExtensionActionApp hG hS act V
    let φ₂ := stackActionPairMap T M V φ ga₂ gb₂ h₂
    HEq (A.map (stackActionPairMap T M V (A.map φ₂) ga₁ gb₁ h₁))
      (A.map (stackActionPairMap T M V φ (ga₁ * ga₂) (gb₁ * gb₂) h₁₂)) := by
  intro M A φ₂
  let φ₁ := stackActionPairMap T M V (A.map φ₂) ga₁ gb₁ h₁
  let φ₁₂ := stackActionPairMap T M V φ (ga₁ * ga₂) (gb₁ * gb₂) h₁₂
  let point (z : M.X.toSchPseudofunctor.obj V)
      (g : (yonedaGrp.obj T).obj (op (Over.mk (SliceExtension.g z)))) :
      (yonedaGrp.obj T).obj (op z.1.base) :=
    sliceExtensionActionGroupPoint hG hS V.as.unop (stackActionPair T M V z g)
  have hpoint (z : M.X.toSchPseudofunctor.obj V)
      (g₁ g₂ : (yonedaGrp.obj T).obj (op (Over.mk (SliceExtension.g z)))) :
      point z (g₁ * g₂) = point z g₁ * point z g₂ := by
    have h (g : (yonedaGrp.obj T).obj (op (Over.mk (SliceExtension.g z)))) :=
      sliceExtensionActionGroupPoint_pair T hG hS V z g
    exact (h (g₁ * g₂)).trans ((map_mul _ g₁ g₂).trans (congrArg₂ (· * ·) (h g₁).symm (h g₂).symm))
  let a₁ := point a ga₁
  let a₂ := point a ga₂
  let b₁ := point b gb₁
  let b₂ := point b gb₂
  have hp₂ : (yonedaGrp.obj T).map φ.1.base.op b₂ = a₂ :=
    sliceExtensionActionGroupPoint_comp hG hS V.as.unop φ₂
  have hp₁ : (yonedaGrp.obj T).map φ.1.base.op b₁ = a₁ :=
    sliceExtensionActionGroupPoint_comp hG hS V.as.unop φ₁
  have hp₁₂ : (yonedaGrp.obj T).map φ.1.base.op (b₁ * b₂) = a₁ * a₂ :=
    (map_mul _ b₁ b₂).trans (congrArg₂ (· * ·) hp₁ hp₂)
  have htransport (ga ga' : (yonedaGrp.obj T).obj (op a.1.base))
      (gb gb' : (yonedaGrp.obj T).obj (op b.1.base))
      (ha : ga = ga') (hb : gb = gb')
      (hp : (yonedaGrp.obj T).map φ.1.base.op gb = ga)
      (hp' : (yonedaGrp.obj T).map φ.1.base.op gb' = ga') :
      HEq (act.fiberMap φ hp) (act.fiberMap φ hp') := by
    subst ga'
    subst gb'
    rfl
  exact (act.fiberMap_mul φ a₁ a₂ b₁ b₂ hp₂ hp₁ hp₁₂).trans
    (htransport _ _ _ _ (hpoint a ga₁ ga₂).symm (hpoint b gb₁ gb₂).symm hp₁₂
      (sliceExtensionActionGroupPoint_comp hG hS V.as.unop φ₁₂))

end HodgeAtoms
