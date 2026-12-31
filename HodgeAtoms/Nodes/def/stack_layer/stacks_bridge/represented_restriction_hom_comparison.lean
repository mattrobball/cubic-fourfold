module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
public import StacksFrontier.CategoryTheory.TwoYoneda.PullbackComparison

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Stacks 004B and its pullback comparison identify 2-cells between represented
points with morphisms between their evaluated strict-fibre objects. Restriction
corresponds to the chosen cartesian pullback on morphisms, including its marking. -/
@[blueprint "represented_restriction_hom_comparison"]
theorem represented_restriction_hom_comparison
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    [(toCatFiberedInGroupoids B S hS 𝒳).val.p.IsPreFibered]
    (U V : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (r : U ⟶ V)
    (j : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS U ⟶
      Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
    (hj : j.hom.toFunctor = Over.map r)
    (a b : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V ⟶
      toCatFiberedInGroupoids B S hS 𝒳) :
    let p := (toCatFiberedInGroupoids B S hS 𝒳).val.p
    let ev := Stacks.CategoryTheory.Functor.twoYonedaEvaluation p V
    Function.Bijective (fun θ : a ⟶ b => ev.map θ.hom) ∧
    ∃ (EK : ((j ≫ a) ⟶ (j ≫ b)) ≃
        ((Stacks.CategoryTheory.Functor.pullbackFiber p) (ev.obj a.hom) r ⟶ (Stacks.CategoryTheory.Functor.pullbackFiber p) (ev.obj b.hom) r)),
      ∀ θ : a ⟶ b, EK (Bicategory.whiskerLeft j θ) =
        Stacks.CategoryTheory.Functor.pullbackFiberHom (ev.map θ.hom) r := by
  let p := (toCatFiberedInGroupoids B S hS 𝒳).val.p
  let evV := Stacks.CategoryTheory.Functor.twoYonedaEvaluation p V
  let evU := Stacks.CategoryTheory.Functor.twoYonedaEvaluation p U
  have hp := (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids
  have evbij (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      (f g : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS W ⟶
        toCatFiberedInGroupoids B S hS 𝒳) :
      Function.Bijective (fun θ : f ⟶ g => (Stacks.CategoryTheory.Functor.twoYonedaEvaluation p W).map θ.hom) := by
    let ev := Stacks.CategoryTheory.Functor.twoYonedaEvaluation p W
    have := Stacks.CategoryTheory.Functor.twoYonedaEvaluation_isEquivalence p hp W
    constructor
    · intro θ ψ h
      apply Bicategory.InducedBicategory.hom₂_ext
      exact ev.map_injective h
    · intro φ
      exact ⟨Bicategory.InducedBicategory.mkHom₂ (ev.preimage φ), ev.map_preimage φ⟩
  let EU := Equiv.ofBijective (fun θ : (j ≫ a) ⟶ (j ≫ b) => evU.map θ.hom)
    (evbij U (j ≫ a) (j ≫ b))
  have ha : evU.obj (j ≫ a).hom = Stacks.CategoryTheory.Functor.TwoYoneda.sliceObjFiber p r a.hom := by
    apply Subtype.ext
    change a.hom.toFunctor.obj (j.hom.toFunctor.obj (Over.mk (𝟙 U))) =
      a.hom.toFunctor.obj (Over.mk r)
    rw [hj]
    apply congrArg a.hom.toFunctor.obj
    apply congrArg Over.mk
    exact Category.id_comp r
  let ca := eqToIso ha ≪≫ (Stacks.CategoryTheory.Functor.TwoYoneda.pullbackFiberTwoYonedaIso p hp r a.hom).symm
  have hb : evU.obj (j ≫ b).hom = Stacks.CategoryTheory.Functor.TwoYoneda.sliceObjFiber p r b.hom := by
    apply Subtype.ext
    change b.hom.toFunctor.obj (j.hom.toFunctor.obj (Over.mk (𝟙 U))) =
      b.hom.toFunctor.obj (Over.mk r)
    rw [hj]
    apply congrArg b.hom.toFunctor.obj
    apply congrArg Over.mk
    exact Category.id_comp r
  let cb := eqToIso hb ≪≫ (Stacks.CategoryTheory.Functor.TwoYoneda.pullbackFiberTwoYonedaIso p hp r b.hom).symm
  let C : (evU.obj (j ≫ a).hom ⟶ evU.obj (j ≫ b).hom) ≃
      ((Stacks.CategoryTheory.Functor.pullbackFiber p) (evV.obj a.hom) r ⟶ (Stacks.CategoryTheory.Functor.pullbackFiber p) (evV.obj b.hom) r) :=
    { toFun := fun φ => ca.inv ≫ φ ≫ cb.hom
      invFun := fun φ => ca.hom ≫ φ ≫ cb.inv
      left_inv := fun φ => by simp [Category.assoc]
      right_inv := fun φ => by simp [Category.assoc] }
  refine ⟨evbij V a b, EU.trans C, ?_⟩
  intro θ
  change ca.inv ≫ evU.map (Bicategory.whiskerLeft j θ).hom ≫ cb.hom =
    Stacks.CategoryTheory.Functor.pullbackFiberHom (evV.map θ.hom) r

  let Pa := Stacks.CategoryTheory.Functor.TwoYoneda.pullbackFiberTwoYonedaIso p hp r a.hom
  let Pb := Stacks.CategoryTheory.Functor.TwoYoneda.pullbackFiberTwoYonedaIso p hp r b.hom
  apply (cancel_epi Pa.inv).mp
  apply (cancel_mono Pb.hom).mp
  dsimp only [ca, cb, Pa, Pb, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  apply Functor.Fiber.hom_ext
  have h := Stacks.CategoryTheory.Functor.TwoYoneda.twoYonedaEvaluation_app_eq_pullbackFiberHom p hp r a.hom b.hom θ.hom
  have hr' : j.hom.toFunctor.obj (Over.mk (𝟙 U)) = Over.mk r := by
    rw [hj]
    apply congrArg Over.mk
    exact Category.id_comp r
  have hn := θ.hom.toNatTrans.naturality (eqToHom hr')
  simp only [eqToHom_map] at hn
  simp only [Functor.map_comp, eqToIso.inv, eqToIso.hom, eqToHom_map]
  change eqToHom (congrArg a.hom.toFunctor.obj hr').symm ≫
    θ.hom.app (j.hom.toFunctor.obj (Over.mk (𝟙 U))) ≫
    eqToHom (congrArg b.hom.toFunctor.obj hr') = _
  rw [← hn]
  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  simpa only [Functor.map_comp, Category.assoc] using h

end HodgeAtoms.Stack.StacksBridge
