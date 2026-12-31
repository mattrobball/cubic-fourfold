module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_unit_square
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Comp
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.SliceProduct
import StacksFrontier.CategoryTheory.Sites.Gerbe.Localization
import StacksCore.CategoryTheory.FiberedInGroupoidsEquiv

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1})

/-- For a slice pseudofunctor in groupoids and an object a, the total category of the scheme stack of its base is equivalent over schemes to the category of arrows to a. -/
theorem frameChartEquivalence
    (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (a : F.CoGrothendieck) :
    ∃ c : (schemeStack a.base.left).toSchPseudofunctor.CoGrothendieck ⥤ Over a,
      c.IsEquivalence ∧ c ⋙ Over.forget a ⋙ totalProj F =
        Pseudofunctor.CoGrothendieck.forget (schemeStack a.base.left).toSchPseudofunctor := by
  haveI : ∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩) := fun T => hG (op T)
  have hForget : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids
      (Pseudofunctor.CoGrothendieck.forget F) :=
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.mk'
      (fun S => inferInstance)
  have hP : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (totalProj F) :=
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.comp _ _ hForget
      (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.over_forget S)
  let J := Over.post (X := a) (totalProj F)
  haveI : J.IsEquivalence :=
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.isEquivalence_overPost hP a
  have hPa : (totalProj F).obj a = a.base.left := rfl
  let q : Over a.base.left → Over a := fun b =>
    Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift a.fiber
      (show Over.mk (b.hom ≫ a.base.hom) ⟶ a.base from Over.homMk b.hom))
  let i : Over a.base.left ⥤ Over a :=
    { obj := q
      map := fun {b b'} φ => J.preimage φ
      map_id := fun b => by
        apply J.map_injective
        simp
        rfl
      map_comp := fun {b b' b''} φ ψ => by
        apply J.map_injective
        simp }
  have hJi : i ⋙ J = 𝟭 (Over a.base.left) := by
    refine CategoryTheory.Functor.ext (fun b => rfl) ?_
    intro b b' φ
    have hmap : i.map φ = J.preimage (X := q b) (Y := q b') φ := rfl
    rw [CategoryTheory.Functor.comp_map, hmap, Functor.map_preimage]
    simp
  haveI : i.IsEquivalence := by
    haveI : (i ⋙ J).IsEquivalence := by
      rw [hJi]
      infer_instance
    exact Functor.isEquivalence_of_comp_right i J
  refine ⟨schemeStackTotalFunctor a.base.left ⋙ i, inferInstance, ?_⟩
  have hJi' : i ⋙ Over.post (totalProj F) = 𝟭 (Over a.base.left) := hJi
  have h1 : i ⋙ Over.forget a ⋙ totalProj F = Over.forget a.base.left :=
    calc i ⋙ Over.forget a ⋙ totalProj F
        = i ⋙ Over.post (totalProj F) ⋙ Over.forget ((totalProj F).obj a) :=
          congrArg (i ⋙ ·) (Over.post_forget_eq_forget_comp (totalProj F) a).symm
      _ = (i ⋙ Over.post (totalProj F)) ⋙ Over.forget ((totalProj F).obj a) := rfl
      _ = 𝟭 (Over a.base.left) ⋙ Over.forget ((totalProj F).obj a) :=
          congrArg (· ⋙ Over.forget ((totalProj F).obj a)) hJi'
      _ = Over.forget a.base.left := CategoryTheory.Functor.id_comp _
  calc (schemeStackTotalFunctor a.base.left ⋙ i) ⋙ Over.forget a ⋙ totalProj F
      = schemeStackTotalFunctor a.base.left ⋙
          (i ⋙ Over.forget a ⋙ totalProj F) := rfl
    _ = schemeStackTotalFunctor a.base.left ⋙ Over.forget a.base.left := by
        rw [h1]
    _ = Pseudofunctor.CoGrothendieck.forget
          (schemeStack a.base.left).toSchPseudofunctor :=
        schemeStackTotalFunctor_forget

end HodgeAtoms
