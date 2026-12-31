module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.represented_restriction_hom_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.valuative_fiber_hom_transport

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- The marked 2-Yoneda comparison for a generic-point inclusion. Evaluation on the
identity and transport along the displayed scheme isomorphisms identify 2-cells between
represented points with fibre isomorphisms, compatibly with restriction. No valuative
existence or uniqueness hypothesis is used in this comparison. -/
@[blueprint "valuative_restriction_hom_comparison"]
theorem valuative_restriction_hom_comparison
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    (R : Type u) [CommRing R] [IsDomain R]
    (U V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (eU : U.left.obj ≅ Spec (CommRingCat.of (FractionRing R)))
    (eV : V.left.obj ≅ Spec (CommRingCat.of R))
    (r : U ⟶ V)
    (hr : r.left.hom = eU.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) ≫ eV.inv)
    (j : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS U ⟶
      Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
    (hj : j.hom.toFunctor = Over.map r)
    (a b : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V ⟶
      toCatFiberedInGroupoids B S hS 𝒳) :
    ∃ (sR : Spec (CommRingCat.of R) ⟶ S)
      (x y : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R))⟩),
      𝒳.str x = sR ∧ 𝒳.str y = sR ∧
      ∃ (E : (a ⟶ b) ≃ (x ≅ y))
        (EK : ((j ≫ a) ⟶ (j ≫ b)) ≃
          ((𝒳.X.toSchPseudofunctor.map
            (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))).op.toLoc).toFunctor.obj x ≅
           (𝒳.X.toSchPseudofunctor.map
            (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))).op.toLoc).toFunctor.obj y)),
        ∀ θ : a ⟶ b, EK (Bicategory.whiskerLeft j θ) =
          (𝒳.X.toSchPseudofunctor.map
            (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))).op.toLoc).toFunctor.mapIso (E θ) := by
  let a₀ := (toCatFiberedInGroupoidsToObj B S hS 𝒳).obj
    (a.hom.toFunctor.obj (Over.mk (𝟙 V)))
  let b₀ := (toCatFiberedInGroupoidsToObj B S hS 𝒳).obj
    (b.hom.toFunctor.obj (Over.mk (𝟙 V)))
  have ha₀ : a₀.base = V :=
    (toCatFiberedInGroupoids_p_obj_toObj B S hS _).symm.trans (a.hom.w_obj _)
  have hb₀ : b₀.base = V :=
    (toCatFiberedInGroupoids_p_obj_toObj B S hS _).symm.trans (b.hom.w_obj _)
  let fa := eV.inv ≫ eqToHom (congrArg
    (fun T : Stacks.AlgebraicGeometry.BigFppfOver B S hS => T.left.obj) ha₀.symm)
  let fb := eV.inv ≫ eqToHom (congrArg
    (fun T : Stacks.AlgebraicGeometry.BigFppfOver B S hS => T.left.obj) hb₀.symm)
  let x := (𝒳.X.toSchPseudofunctor.map fa.op.toLoc).toFunctor.obj a₀.fiber
  let y := (𝒳.X.toSchPseudofunctor.map fb.op.toLoc).toFunctor.obj b₀.fiber
  have hstr : ∀ {T T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (h : T = T'),
      eqToHom (congrArg (fun T : Stacks.AlgebraicGeometry.BigFppfOver B S hS => T.left.obj) h) ≫ T'.hom.hom =
        T.hom.hom := by
    intro T T' h
    subst h
    exact Category.id_comp _
  refine ⟨eV.inv ≫ V.hom.hom, x, y, ?_, ?_, ?_⟩
  · exact (str_pullback 𝒳 fa a₀.fiber).trans
      ((congrArg (fun t => fa ≫ t) a₀.str_eq).trans
        ((Category.assoc _ _ _).trans (congrArg (fun t => eV.inv ≫ t) (hstr ha₀.symm))))
  · exact (str_pullback 𝒳 fb b₀.fiber).trans
      ((congrArg (fun t => fb ≫ t) b₀.str_eq).trans
        ((Category.assoc _ _ _).trans (congrArg (fun t => eV.inv ≫ t) (hstr hb₀.symm))))
  · let p := (toCatFiberedInGroupoids B S hS 𝒳).val.p
    have := (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids.isFibered
    let ev := Stacks.CategoryTheory.Functor.twoYonedaEvaluation p V
    obtain ⟨hER, EK, hE⟩ :=
      represented_restriction_hom_comparison B S hS 𝒳 U V r j hj a b
    let ER := Equiv.ofBijective (fun θ : a ⟶ b => ev.map θ.hom) hER
    obtain ⟨F, FK, hF⟩ := valuative_fiber_hom_transport B S hS 𝒳 R U V eU eV r hr
      (ev.obj a.hom) (ev.obj b.hom)
    refine ⟨ER.trans F, EK.trans FK, ?_⟩
    intro θ
    change FK (EK (Bicategory.whiskerLeft j θ)) = _
    rw [hE]
    exact hF (ER θ)

end HodgeAtoms.Stack.StacksBridge
