module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The inverses of the pointwise isomorphisms of a chart morphism are natural. -/
@[blueprint "etale_chart_alpha_inv_nat"]
theorem etaleChartAlphaInvNat {X : SchPseudofunctor.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {V W : AlgebraicSpaceEtaleObject X P} (f : V ⟶ W)
    {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : V.V.obj.obj T) :
    (W.v.naturality u.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk (f.φ.hom.app T x))) ≫
      (X.map u.toLoc).toFunctor.map (f.α T x).inv =
    (W.v.app ⟨T'⟩).toFunctor.map
        (⟨(NatTrans.naturality_apply f.φ.hom u x).symm⟩ :
          (ULift.up (Discrete.mk (W.V.obj.map u (f.φ.hom.app T x)))) ⟶
            (ULift.up (Discrete.mk (f.φ.hom.app T'
              (V.V.obj.map u x))))) ≫
      (f.α T' (V.V.obj.map u x)).inv ≫
      (V.v.naturality u.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk x)) := by
  have hX : (X.map u.toLoc).toFunctor.map (f.α T x).hom ≫
      (X.map u.toLoc).toFunctor.map (f.α T x).inv = 𝟙 _ := by
    erw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
  have hd : (W.v.app ⟨T'⟩).toFunctor.map
        (⟨(NatTrans.naturality_apply f.φ.hom u x).symm⟩ :
          (ULift.up (Discrete.mk (W.V.obj.map u (f.φ.hom.app T x)))) ⟶
            (ULift.up (Discrete.mk (f.φ.hom.app T'
              (V.V.obj.map u x))))) ≫
      (W.v.app ⟨T'⟩).toFunctor.map
        (⟨NatTrans.naturality_apply f.φ.hom u x⟩ :
          (ULift.up (Discrete.mk (f.φ.hom.app T'
            (V.V.obj.map u x)))) ⟶
            (ULift.up (Discrete.mk (W.V.obj.map u
              (f.φ.hom.app T x))))) = 𝟙 _ := by
    erw [← CategoryTheory.Functor.map_comp]
    exact CategoryTheory.Functor.map_id _ _
  have N := f.α_naturality u x
  calc
    _ = (W.v.app ⟨T'⟩).toFunctor.map
          (⟨(NatTrans.naturality_apply f.φ.hom u x).symm⟩ :
            (ULift.up (Discrete.mk (W.V.obj.map u (f.φ.hom.app T x)))) ⟶
              (ULift.up (Discrete.mk (f.φ.hom.app T'
                (V.V.obj.map u x))))) ≫
        (f.α T' (V.V.obj.map u x)).inv ≫
        (f.α T' (V.V.obj.map u x)).hom ≫
        (W.v.app ⟨T'⟩).toFunctor.map
          (⟨NatTrans.naturality_apply f.φ.hom u x⟩ :
            (ULift.up (Discrete.mk (f.φ.hom.app T'
              (V.V.obj.map u x)))) ⟶
              (ULift.up (Discrete.mk (W.V.obj.map u
                (f.φ.hom.app T x))))) ≫
        (W.v.naturality u.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (f.φ.hom.app T x))) ≫
        (X.map u.toLoc).toFunctor.map (f.α T x).inv := by
      rw [Iso.inv_hom_id_assoc, reassoc_of% hd]
      rfl
    _ = _ := by
      refine congrArg (fun r => _ ≫ _ ≫ r) ?_
      have e := congrArg (· ≫ (X.map u.toLoc).toFunctor.map
        (f.α T x).inv) N
      dsimp only at e
      erw [Category.assoc, hX, Category.comp_id] at e
      refine Eq.trans ?_ e.symm
      erw [Category.assoc, Category.assoc]
      rfl

end HodgeAtoms.Stack
