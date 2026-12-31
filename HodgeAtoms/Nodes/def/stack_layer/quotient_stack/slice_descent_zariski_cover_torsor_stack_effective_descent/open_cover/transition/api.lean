module
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.transition
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.transport
import all HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.transition
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.transport.api
public section

open CategoryTheory Limits AlgebraicGeometry

universe u t

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} {G P : Over S} [GrpObj G] [ModObj G P]
  {T : Over S} {I : Type t} {U : I → Over S} {f : ∀ i, U i ⟶ T}
  (D : (quotientSlice G P).DescentData f) (i j : I)

theorem quotientSliceDescentTransition_def :
    quotientSliceDescentTransition D i j =
      (D.hom (pullback.fst (f i) (f j) ≫ f i) (pullback.fst (f i) (f j))
        (pullback.snd (f i) (f j)) rfl pullback.condition.symm).u ≫
      pullback.map (D.obj j).π (pullback.snd (f i) (f j)) (D.obj j).π (pullback.fst (f j) (f i))
        (𝟙 _) (pullbackSymmetry (f i) (f j)).hom (𝟙 _) (by simp) (by simp) := by
  rfl

@[reassoc]
theorem quotientSliceDescentTransition_fst :
    quotientSliceDescentTransition D i j ≫ pullback.fst _ _ =
      quotientSliceDescentTransport D (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd _ _)
        (by rw [pullback.condition, Category.assoc, pullback.condition, Category.assoc]) := by
  let d : pullback (D.obj i).π (pullback.fst (f i) (f j)) ⟶
      pullback (D.obj j).π (pullback.snd (f i) (f j)) :=
    (D.hom (pullback.fst (f i) (f j) ≫ f i) (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j))
      rfl pullback.condition.symm).u
  have h1 : quotientSliceDescentTransition D i j ≫ pullback.fst _ _ =
      d ≫ pullback.fst (D.obj j).π (pullback.snd (f i) (f j)) := by
    change (d ≫ _) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, Category.comp_id]
  have h2 : ∀ (q : pullback (f i) (f j) ⟶ T) (hq : pullback.fst (f i) (f j) ≫ f i = q)
      (hq' : pullback.snd (f i) (f j) ≫ f j = q),
      (D.hom q (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j)) hq hq').u ≫
        pullback.fst (D.obj j).π (pullback.snd (f i) (f j)) =
      (D.hom (pullback.snd (f i) (f j) ≫ f j) (pullback.fst (f i) (f j))
        (pullback.snd (f i) (f j)) pullback.condition rfl).u ≫
        pullback.fst (D.obj j).π (pullback.snd (f i) (f j)) := by
    rintro _ hq rfl; rfl
  have h3 := quotientSliceDescentTransport_of_hom D (pullback.fst (f i) (f j))
    (pullback.snd (f i) (f j)) pullback.condition
    (pullback.fst (D.obj i).π (pullback.fst (f i) (f j))) (pullback.snd _ _) pullback.condition
  have h4 : pullback.lift (pullback.fst (D.obj i).π (pullback.fst (f i) (f j)))
      (pullback.snd _ _) pullback.condition = 𝟙 _ := by
    apply pullback.hom_ext <;> simp
  rw [h1, ← h3, h4]
  exact (h2 _ rfl pullback.condition.symm).trans (Category.id_comp _).symm

@[reassoc]
theorem quotientSliceDescentTransition_snd :
    quotientSliceDescentTransition D i j ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (pullbackSymmetry (f i) (f j)).hom := by
  let d : pullback (D.obj i).π (pullback.fst (f i) (f j)) ⟶
      pullback (D.obj j).π (pullback.snd (f i) (f j)) :=
    (D.hom (pullback.fst (f i) (f j) ≫ f i) (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j))
      rfl pullback.condition.symm).u
  have hd : d ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (D.hom (pullback.fst (f i) (f j) ≫ f i) (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j))
      rfl pullback.condition.symm).overT
  change (d ≫ _) ≫ _ = _
  rw [Category.assoc, pullback.lift_snd, reassoc_of% hd]

end HodgeAtoms.Stack
