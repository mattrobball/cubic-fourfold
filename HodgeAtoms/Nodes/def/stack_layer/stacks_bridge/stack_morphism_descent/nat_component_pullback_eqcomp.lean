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


/-- Pullback of the final two factors in
`def.stack_layer.stacks_bridge.stack_morphism_descent.nat_component_pullback` along `v`:
conjugating the pullback along `v` of the transport along the equality of the two composites
with `a` and with `ce x`, followed by the composition comparison of `𝒴` for `a`, by the
composition comparisons of `𝒴` and the associativity transport gives the transport and the
composition comparison for the composed cover maps, followed by the transport back along `gf`.
Step of `def.stack_layer.stacks_bridge.stack_morphism_descent.nat_component_pullback`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.nat_component_pullback_eqcomp"]
theorem atlasDescentNatEqComp_pullback {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (pobj : ∀ ⦃T : Scheme.{u}⦄,
      𝒳.X.toSchPseudofunctor.obj (.mk (op T)) →
      𝒴.X.toSchPseudofunctor.obj (.mk (op T)))
    (cov : ∀ ⦃T : Scheme.{u}⦄,
      𝒳.X.toSchPseudofunctor.obj (.mk (op T)) → Scheme.{u})
    (ce : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      cov x ⟶ T)
    {T' T : Scheme.{u}} (a : T' ⟶ T)
    (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)))
    {W₀ W : Scheme.{u}} (v : W ⟶ W₀)
    (π₁ : W₀ ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
    (π₂ : W₀ ⟶ cov x)
    (hW₀ : (π₁ ≫ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) ≫ a =
      π₂ ≫ ce x)
    {gf : W ⟶ T'} (hgf₁ : v ≫ (π₁ ≫ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) = gf)
    (hgf₂ : v ≫ (π₁ ≫ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) = gf) :
    eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x))
          (Category.assoc v π₂ (ce x))) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (π₂ ≫ ce x).op.toLoc v.op.toLoc
          (v ≫ (π₂ ≫ ce x)).op.toLoc rfl).hom.toNatTrans.app (pobj x) ≫
        (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          (eqToHom (congrArg (fun q : W₀ ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW₀.symm)) ≫
        (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.mapComp'
            a.op.toLoc
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
              a).op.toLoc rfl).hom.toNatTrans.app (pobj x)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp'
          (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
          v.op.toLoc gf.op.toLoc
          (congrArg Quiver.Hom.toLoc (congrArg Opposite.op hgf₁))).inv.toNatTrans.app
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) =
      eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x))
          ((show ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a =
              (v ≫ π₂) ≫ ce x from by
            simp only [Category.assoc]
            rw [← Category.assoc π₁
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a, hW₀]).symm)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp'
          a.op.toLoc
          ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
          (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
            a).op.toLoc rfl).hom.toNatTrans.app (pobj x) ≫
      eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)))
        ((Category.assoc v π₁
          (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).trans hgf₂)) := by
  have hA : (π₂ ≫ ce x).op.toLoc =
      a.op.toLoc ≫ (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc :=
    congrArg Quiver.Hom.toLoc (congrArg Opposite.op hW₀.symm)
  have hmap₂ : (𝒴.X.toSchPseudofunctor.map₂ (eqToHom hA)).toNatTrans.app (pobj x) =
      eqToHom (congrArg (fun q : W₀ ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW₀.symm) := by
    rw [PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
    rfl
  have hV : v ≫ (π₂ ≫ ce x) =
      v ≫ ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a) :=
    congrArg (v ≫ ·) hW₀.symm
  have hmap₂w : (𝒴.X.toSchPseudofunctor.map₂
        (Bicategory.whiskerRight (eqToHom hA) v.op.toLoc)).toNatTrans.app (pobj x) =
      eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hV) := by
    have hw : Bicategory.whiskerRight (eqToHom hA) v.op.toLoc =
        eqToHom (congrArg (· ≫ v.op.toLoc) hA) := Subsingleton.elim _ _
    rw [hw, PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
    rfl
  have hnatR := Pseudofunctor.map₂_whisker_right_app 𝒴.X.toSchPseudofunctor
    (eqToHom hA) v.op.toLoc (pobj x)
  rw [hmap₂, hmap₂w] at hnatR
  have hθ : ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc =
      (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc ≫ v.op.toLoc :=
    congrArg Quiver.Hom.toLoc (congrArg Opposite.op
      (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))))
  have hmap₂θ : (𝒴.X.toSchPseudofunctor.map₂ (eqToHom hθ)).toNatTrans.app
        ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) =
      eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)))
        (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)))) := by
    rw [PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
    rfl
  have hmap₂αθ : (𝒴.X.toSchPseudofunctor.map₂
        (Bicategory.whiskerLeft a.op.toLoc (eqToHom hθ))).toNatTrans.app (pobj x) =
      eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x))
        (congrArg (· ≫ a)
          (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))))) := by
    have hw : Bicategory.whiskerLeft a.op.toLoc (eqToHom hθ) =
        eqToHom (congrArg (a.op.toLoc ≫ ·) hθ) := Subsingleton.elim _ _
    rw [hw, PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
    rfl
  have hnatL := Pseudofunctor.map₂_whisker_left_app 𝒴.X.toSchPseudofunctor
    a.op.toLoc (eqToHom hθ) (pobj x)
  rw [hmap₂θ, hmap₂αθ] at hnatL
  have hassocL : (𝒴.X.toSchPseudofunctor.mapComp
        (a.op.toLoc ≫ (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)
        v.op.toLoc).hom.toNatTrans.app (pobj x) ≫
      (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
        ((𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
          (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).hom.toNatTrans.app
          (pobj x)) =
    eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x))
      (Category.assoc v (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a).symm) ≫
      (𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
        ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc ≫ v.op.toLoc)).hom.toNatTrans.app (pobj x) ≫
      (𝒴.X.toSchPseudofunctor.mapComp
        (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
        v.op.toLoc).hom.toNatTrans.app
        ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) := by
    have h := 𝒴.X.toSchPseudofunctor.mapComp_assoc_left_hom_app a.op.toLoc
      (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
      v.op.toLoc (pobj x)
    simpa [Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom] using h
  have hTδν : (𝒴.X.toSchPseudofunctor.mapComp' (π₂ ≫ ce x).op.toLoc v.op.toLoc
        (v ≫ (π₂ ≫ ce x)).op.toLoc rfl).hom.toNatTrans.app (pobj x) =
      (𝒴.X.toSchPseudofunctor.mapComp (π₂ ≫ ce x).op.toLoc v.op.toLoc).hom.toNatTrans.app
        (pobj x) :=
    congrArg (fun e => e.hom.toNatTrans.app (pobj x))
      (Pseudofunctor.mapComp'_eq_mapComp 𝒴.X.toSchPseudofunctor (π₂ ≫ ce x).op.toLoc
        v.op.toLoc)
  have hTαδ₁ : (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc
        (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
        ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc
        rfl).hom.toNatTrans.app (pobj x) =
      (𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
        (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).hom.toNatTrans.app
        (pobj x) :=
    congrArg (fun e => e.hom.toNatTrans.app (pobj x))
      (Pseudofunctor.mapComp'_eq_mapComp 𝒴.X.toSchPseudofunctor a.op.toLoc
        (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)
  have hTαθ : (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc
        ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
        (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc
        rfl).hom.toNatTrans.app (pobj x) =
      (𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
        ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).hom.toNatTrans.app
        (pobj x) :=
    congrArg (fun e => e.hom.toNatTrans.app (pobj x))
      (Pseudofunctor.mapComp'_eq_mapComp 𝒴.X.toSchPseudofunctor a.op.toLoc
        ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)
  have hTinv : (𝒴.X.toSchPseudofunctor.mapComp'
        (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
        v.op.toLoc gf.op.toLoc
        (congrArg Quiver.Hom.toLoc (congrArg Opposite.op hgf₁))).inv.toNatTrans.app
        ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) =
      (𝒴.X.toSchPseudofunctor.mapComp
        (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
        v.op.toLoc).inv.toNatTrans.app
        ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) ≫
        eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hgf₁) := by
    simp only [Pseudofunctor.mapComp', Iso.trans_inv, Cat.Hom₂.comp_app,
      PrelaxFunctor.map₂Iso_inv, eqToIso.inv, PrelaxFunctor.map₂_eqToHom,
      Cat.eqToHom_app]
  have hr : eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hV) ≫
        (𝒴.X.toSchPseudofunctor.mapComp
          (a.op.toLoc ≫ (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)
          v.op.toLoc).hom.toNatTrans.app (pobj x) ≫
        (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).hom.toNatTrans.app
            (pobj x)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp
          (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
          v.op.toLoc).inv.toNatTrans.app
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) ≫
        eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hgf₁) =
      (𝒴.X.toSchPseudofunctor.mapComp (π₂ ≫ ce x).op.toLoc v.op.toLoc).hom.toNatTrans.app
          (pobj x) ≫
        (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          (eqToHom (congrArg (fun q : W₀ ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW₀.symm)) ≫
        (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).hom.toNatTrans.app
            (pobj x)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp
          (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
          v.op.toLoc).inv.toNatTrans.app
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) ≫
        eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hgf₁) := by
    have h := congrArg (· ≫ ((𝒴.X.toSchPseudofunctor.mapComp
          (a.op.toLoc ≫ (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)
          v.op.toLoc).hom.toNatTrans.app (pobj x) ≫
        (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).hom.toNatTrans.app
            (pobj x)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp
          (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
          v.op.toLoc).inv.toNatTrans.app
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) ≫
        eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hgf₁))) hnatR
    simpa [Category.assoc] using h
  have ha : (𝒴.X.toSchPseudofunctor.mapComp
        (a.op.toLoc ≫ (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc)
        v.op.toLoc).hom.toNatTrans.app (pobj x) ≫
      (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
        ((𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
          (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).hom.toNatTrans.app
          (pobj x)) ≫
      (𝒴.X.toSchPseudofunctor.mapComp
        (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
        v.op.toLoc).inv.toNatTrans.app
        ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) ≫
      eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hgf₁) =
    eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x))
      (Category.assoc v (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a).symm) ≫
      (𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
        ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc ≫ v.op.toLoc)).hom.toNatTrans.app (pobj x) ≫
      (𝒴.X.toSchPseudofunctor.mapComp
        (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
        v.op.toLoc).hom.toNatTrans.app
        ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) ≫
      (𝒴.X.toSchPseudofunctor.mapComp
        (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
        v.op.toLoc).inv.toNatTrans.app
        ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) ≫
      eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hgf₁) := by
    have h := congrArg (· ≫ ((𝒴.X.toSchPseudofunctor.mapComp
          (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
          v.op.toLoc).inv.toNatTrans.app
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) ≫
        eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hgf₁))) hassocL
    simpa [Category.assoc] using h
  have hc : eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x))
      (Category.assoc v (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a).symm) ≫
      (𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
        ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc ≫ v.op.toLoc)).hom.toNatTrans.app (pobj x) ≫
      (𝒴.X.toSchPseudofunctor.mapComp
        (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
        v.op.toLoc).hom.toNatTrans.app
        ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) ≫
      (𝒴.X.toSchPseudofunctor.mapComp
        (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
        v.op.toLoc).inv.toNatTrans.app
        ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) ≫
      eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hgf₁) =
    eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x))
      (Category.assoc v (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a).symm) ≫
      (𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
        ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc ≫ v.op.toLoc)).hom.toNatTrans.app (pobj x) ≫
      eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hgf₁) := by
    simp
  have hl : eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x))
        (congrArg (· ≫ a)
          (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))))) ≫
      (𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
        ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc ≫ v.op.toLoc)).hom.toNatTrans.app (pobj x) ≫
      eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hgf₁) =
    (𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
        ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).hom.toNatTrans.app (pobj x) ≫
      eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)))
        (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)))) ≫
      eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hgf₁) := by
    have h := congrArg (· ≫ ((𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
          ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc ≫ v.op.toLoc)).hom.toNatTrans.app (pobj x) ≫
        eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hgf₁))) hnatL
    simpa [Category.assoc] using h
  have hθγeq : eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)))
        ((Category.assoc v π₁
          (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).trans hgf₂)) =
      eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)))
        (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)))) ≫
      eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hgf₁) := by
    simp only [eqToHom_trans]
  rw [hTδν, hTαδ₁, hTαθ, hTinv]
  trans (eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x))
          ((show ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a =
              (v ≫ π₂) ≫ ce x from by
            simp only [Category.assoc]
            rw [← Category.assoc π₁
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a, hW₀]).symm)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
          ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc ≫ v.op.toLoc)).hom.toNatTrans.app (pobj x) ≫
        eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hgf₁))
  · erw [← hr, ha, hc]
    erw [eqToHom_trans_assoc, eqToHom_trans_assoc]
    rfl
  · rw [hθγeq]
    erw [← hl]
    erw [eqToHom_trans_assoc]
    rfl

end HodgeAtoms.Stack.StacksBridge
