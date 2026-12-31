module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w


/-- Pullback of the final transport isomorphism in
`def.stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback` along `v`:
conjugating the pullback along `v` of the transport along the equality of the two composites
with `ce` by the composition comparisons of `𝒴` and the associativity transport gives the
corresponding transports for the composed cover maps. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback_eq"]
theorem atlasDescentEq_pullback {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (pobj : ∀ ⦃T : Scheme.{u}⦄,
      𝒳.X.toSchPseudofunctor.obj (.mk (op T)) →
      𝒴.X.toSchPseudofunctor.obj (.mk (op T)))
    (cov : ∀ ⦃T : Scheme.{u}⦄,
      𝒳.X.toSchPseudofunctor.obj (.mk (op T)) → Scheme.{u})
    (ce : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      cov x ⟶ T)
    {T : Scheme.{u}} {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
    {W₀ W : Scheme.{u}} (v : W ⟶ W₀)
    (π₁ : W₀ ⟶ cov x₁) (π₂ : W₀ ⟶ cov x₂) (hW₀ : π₁ ≫ ce x₁ = π₂ ≫ ce x₂)
    {gf : W ⟶ T} (hgf₁ : v ≫ (π₁ ≫ ce x₁) = gf) (hgf₂ : v ≫ (π₁ ≫ ce x₁) = gf) :
    eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂))
          (Category.assoc v π₂ (ce x₂))) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (π₂ ≫ ce x₂).op.toLoc v.op.toLoc
          (v ≫ (π₂ ≫ ce x₂)).op.toLoc rfl).hom.toNatTrans.app (pobj x₂) ≫
        (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          (eqToHom (congrArg (fun q : W₀ ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW₀.symm)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (π₁ ≫ ce x₁).op.toLoc v.op.toLoc
          gf.op.toLoc (congrArg Quiver.Hom.toLoc (congrArg Opposite.op hgf₁))).inv.toNatTrans.app (pobj x₂) =
      eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂))
          (by rw [Category.assoc, Category.assoc, hW₀] : (v ≫ π₁) ≫ ce x₁ = (v ≫ π₂) ≫ ce x₂).symm) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂))
          ((Category.assoc v π₁ (ce x₁)).trans hgf₂)) := by
  have hA : (π₂ ≫ ce x₂).op.toLoc = (π₁ ≫ ce x₁).op.toLoc :=
    congrArg Quiver.Hom.toLoc (congrArg Opposite.op hW₀.symm)
  have hV : v ≫ (π₂ ≫ ce x₂) = v ≫ (π₁ ≫ ce x₁) := congrArg (v ≫ ·) hW₀.symm
  have hmap₂ : (𝒴.X.toSchPseudofunctor.map₂ (eqToHom hA)).toNatTrans.app (pobj x₂) =
      eqToHom (congrArg (fun q : W₀ ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW₀.symm) := by
    rw [PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
  have hmap₂w : (𝒴.X.toSchPseudofunctor.map₂ (Bicategory.whiskerRight (eqToHom hA) v.op.toLoc)).toNatTrans.app
        (pobj x₂) =
      eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hV) := by
    have hw : Bicategory.whiskerRight (eqToHom hA) v.op.toLoc =
        eqToHom (congrArg (· ≫ v.op.toLoc) hA) := Subsingleton.elim _ _
    rw [hw, PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
    rfl
  have hnat := Pseudofunctor.map₂_whisker_right_app 𝒴.X.toSchPseudofunctor (eqToHom hA) v.op.toLoc (pobj x₂)
  rw [hmap₂, hmap₂w] at hnat
  have hT1 : (𝒴.X.toSchPseudofunctor.mapComp' (π₁ ≫ ce x₁).op.toLoc v.op.toLoc gf.op.toLoc
        (congrArg Quiver.Hom.toLoc (congrArg Opposite.op hgf₁))).inv.toNatTrans.app
        (pobj x₂) =
      (𝒴.X.toSchPseudofunctor.mapComp (π₁ ≫ ce x₁).op.toLoc v.op.toLoc).inv.toNatTrans.app (pobj x₂) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hgf₁) := by
    simp only [Pseudofunctor.mapComp', Iso.trans_inv, Cat.Hom₂.comp_app,
      PrelaxFunctor.map₂Iso_inv, eqToIso.inv, PrelaxFunctor.map₂_eqToHom,
      Cat.eqToHom_app]
  have hT2 : (𝒴.X.toSchPseudofunctor.mapComp' (π₂ ≫ ce x₂).op.toLoc v.op.toLoc
        (v ≫ (π₂ ≫ ce x₂)).op.toLoc rfl).hom.toNatTrans.app (pobj x₂) =
      (𝒴.X.toSchPseudofunctor.mapComp (π₂ ≫ ce x₂).op.toLoc v.op.toLoc).hom.toNatTrans.app
        (pobj x₂) :=
    congrArg (fun e => e.hom.toNatTrans.app (pobj x₂))
      (Pseudofunctor.mapComp'_eq_mapComp 𝒴.X.toSchPseudofunctor (π₂ ≫ ce x₂).op.toLoc
        v.op.toLoc)
  rw [hT2, hT1]
  trans (eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) (Category.assoc v π₂ (ce x₂))) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hV) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hgf₁))
  · conv_lhs =>
      rw [← Category.assoc
        ((𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          (eqToHom (congrArg (fun q : W₀ ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW₀.symm)))
        ((𝒴.X.toSchPseudofunctor.mapComp (π₁ ≫ ce x₁).op.toLoc v.op.toLoc).inv.toNatTrans.app
          (pobj x₂))
        (eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hgf₁))]
      erw [← Category.assoc
        ((𝒴.X.toSchPseudofunctor.mapComp (π₂ ≫ ce x₂).op.toLoc v.op.toLoc).hom.toNatTrans.app
          (pobj x₂))
        (((𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          (eqToHom (congrArg (fun q : W₀ ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW₀.symm))) ≫
          ((𝒴.X.toSchPseudofunctor.mapComp (π₁ ≫ ce x₁).op.toLoc v.op.toLoc).inv.toNatTrans.app
            (pobj x₂)))
        (eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hgf₁))]
      erw [← hnat]
    rfl
  · simp only [eqToHom_trans]

end HodgeAtoms.Stack.StacksBridge
