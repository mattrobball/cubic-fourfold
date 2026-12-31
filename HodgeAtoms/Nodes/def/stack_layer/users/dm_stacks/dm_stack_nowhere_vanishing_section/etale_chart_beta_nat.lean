module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_alpha_inv_nat
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Naturality of the pointwise inverse isomorphisms of a chart morphism. -/
@[blueprint "etale_chart_beta_nat"]
theorem etaleChartBetaNat {X : SchPseudofunctor.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {V W : AlgebraicSpaceEtaleObject X P} (f : V ⟶ W)
    {ψ : W.V ⟶ V.V}
    (h1 : ∀ (T : Scheme.{u}ᵒᵖ) (x : W.V.obj.obj T),
      f.φ.hom.app T (ψ.hom.app T x) = x)
    (β : ∀ (T : Scheme.{u}ᵒᵖ) (x : W.V.obj.obj T),
      (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (ψ.hom.app T x))))
    (hβ : ∀ (T : Scheme.{u}ᵒᵖ) (x : W.V.obj.obj T),
      (β T x).hom = eqToHom (congrArg
        (fun a ↦ (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk a)))
        (h1 T x).symm) ≫ (f.α T (ψ.hom.app T x)).inv)
    {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : W.V.obj.obj T) :
    (W.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
        (X.map u.toLoc).toFunctor.map (β T x).hom =
      (β T' (W.V.obj.map u x)).hom ≫
        (V.v.app ⟨T'⟩).toFunctor.map
          (⟨by exact NatTrans.naturality_apply ψ.hom u x⟩ :
            (ULift.up (Discrete.mk (ψ.hom.app T'
                (W.V.obj.map u x)))) ⟶
              (ULift.up (Discrete.mk (V.V.obj.map u
                (ψ.hom.app T x))))) ≫
        (V.v.naturality u.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (ψ.hom.app T x))) := by
  -- a morphism of discrete objects is the `eqToHom` of the underlying equality
  have fiber_eq : ∀ {α : Type u} {a b : α}
      (p : ULift.up.{u + 1, u} (Discrete.mk a) ⟶ ULift.up.{u + 1, u} (Discrete.mk b))
      (h : a = b),
      p = eqToHom (congrArg (ULift.up.{u + 1, u}) (congrArg Discrete.mk h)) := by
    intro α a b p h
    subst b
    rw [eqToHom_refl]
    exact Discrete.hom_eq (X := Discrete.mk a) (Y := Discrete.mk a)
  -- inverse isomorphisms transport along an equality of chart points
  have hInvTr {S : Scheme.{u}ᵒᵖ} {a b : V.V.obj.obj S} (h : a = b) :
      (f.α S a).inv =
        eqToHom (congrArg
            (fun z ↦ (W.v.app ⟨S⟩).toFunctor.obj
              (ULift.up (Discrete.mk (f.φ.hom.app S z)))) h) ≫
          (f.α S b).inv ≫
          eqToHom (congrArg
            (fun z ↦ (V.v.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk z))) h.symm) := by
    subst b
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hψnat : ψ.hom.app T' (W.V.obj.map u x) = V.V.obj.map u (ψ.hom.app T x) :=
    NatTrans.naturality_apply ψ.hom u x
  have hφnat : f.φ.hom.app T' (V.V.obj.map u (ψ.hom.app T x)) =
      W.V.obj.map u (f.φ.hom.app T (ψ.hom.app T x)) :=
    NatTrans.naturality_apply f.φ.hom u (ψ.hom.app T x)
  have hx : f.φ.hom.app T (ψ.hom.app T x) = x := h1 T x
  have hInv := etaleChartAlphaInvNat f u (ψ.hom.app T x)
  -- unfold both pointwise inverses
  rw [hβ T x, hβ T' (W.V.obj.map u x)]
  simp only [Functor.map_comp, Category.assoc]
  -- slide `W.v`-naturality from `x` onto `f.φ (ψ x)`
  rw [NatTrans.congr (W.v.naturality u.toLoc).hom.toNatTrans
    (congrArg (fun a ↦ ULift.up.{u + 1, u} (Discrete.mk a)) hx.symm)]
  simp only [Category.assoc]
  erw [eqToHom_map, eqToHom_map]
  -- the two transports along `x = f.φ (ψ x)` are inverse `eqToHom`s
  have hmid :
      (eqToHom <| congrArg (W.v.app ⟨T⟩ ≫ X.map u.toLoc).toFunctor.obj <|
          (congrArg (fun a : W.V.obj.obj T ↦ ULift.up.{u + 1, u} (Discrete.mk a)) hx.symm).symm) ≫
        (X.map u.toLoc).toFunctor.map
          (eqToHom <| congrArg
            (fun a ↦ (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk a))) (h1 T x).symm) =
      𝟙 _ := by
    erw [eqToHom_map]
    simp
  slice_lhs 3 4 => rw [hmid]
  simp only [Category.id_comp]
  -- inverse naturality at `ψ x`
  rw [hInv]
  -- move `α.inv` from `ψ (W.map u x)` onto `V.map u (ψ x)`
  rw [hInvTr hψnat]
  simp only [Category.assoc]
  -- both discrete legs are `eqToHom`s
  have hψtr : (V.v.app ⟨T'⟩).toFunctor.map
      (⟨NatTrans.naturality_apply ψ.hom u x⟩ :
        (ULift.up (Discrete.mk (ψ.hom.app T' (W.V.obj.map u x)))) ⟶
          (ULift.up (Discrete.mk (V.V.obj.map u (ψ.hom.app T x))))) =
      (V.v.app ⟨T'⟩).toFunctor.map
        (eqToHom (congrArg (ULift.up.{u + 1, u}) (congrArg Discrete.mk hψnat))) :=
    congrArg _ (fiber_eq _ hψnat)
  have hφtr : (W.v.app ⟨T'⟩).toFunctor.map
      (⟨(NatTrans.naturality_apply f.φ.hom u (ψ.hom.app T x)).symm⟩ :
        (ULift.up (Discrete.mk (W.V.obj.map u (f.φ.hom.app T (ψ.hom.app T x))))) ⟶
          (ULift.up (Discrete.mk (f.φ.hom.app T' (V.V.obj.map u (ψ.hom.app T x)))))) =
      (W.v.app ⟨T'⟩).toFunctor.map
        (eqToHom (congrArg (ULift.up.{u + 1, u}) (congrArg Discrete.mk hφnat.symm))) :=
    congrArg _ (fiber_eq _ hφnat.symm)
  rw [hψtr, hφtr]
  erw [eqToHom_map, eqToHom_map]
  erw [eqToHom_trans_assoc]
  erw [eqToHom_trans_assoc]
  erw [eqToHom_trans_assoc]
  erw [eqToHom_refl, Category.id_comp]
  exact congrArg
    (fun e => e ≫ (f.α T' (V.V.obj.map u (ψ.hom.app T x))).inv ≫
      (V.v.naturality u.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk (ψ.hom.app T x))))
    (congrArg eqToHom (proof_irrel _ _))

end HodgeAtoms.Stack
