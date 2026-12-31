module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.CategoryTheory.Sites.Over.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Composition of the three atlas comparison isomorphisms for the two-step pullback
`b` after `a` equals the comparison isomorphism for the composite. The first step uses the
pseudofunctor composition constraint from the pullback of `x` along `b ≫ a` to its pullback
along `b` of its pullback along `a`. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.nat_comp`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.nat_comp_kt"]
theorem atlasDescentNatCompKt {S : Scheme.{u}} {𝒳 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    {T'' T' T W : Scheme.{u}} {b : T'' ⟶ T'} {a : T' ⟶ T}
    {x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
    {V1 Vba Vxa Vx : Scheme.{u}} {e1 : V1 ⟶ T''} {eba : Vba ⟶ T''} {exa : Vxa ⟶ T'}
    {ex : Vx ⟶ T} {s1 : V1 ⟶ A.U} {sba : Vba ⟶ A.U} {sxa : Vxa ⟶ A.U} {sx : Vx ⟶ A.U}
    (ε1 : (A.map.app (.mk (op V1))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V1 ⟶ A.U)) from ⟨⟨s1⟩⟩) ≅
      (𝒳.X.toSchPseudofunctor.map e1.op.toLoc).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map (b ≫ a).op.toLoc).toFunctor.obj x))
    (εba : (A.map.app (.mk (op Vba))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Vba ⟶ A.U)) from ⟨⟨sba⟩⟩) ≅
      (𝒳.X.toSchPseudofunctor.map eba.op.toLoc).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)))
    (εxa : (A.map.app (.mk (op Vxa))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Vxa ⟶ A.U)) from ⟨⟨sxa⟩⟩) ≅
      (𝒳.X.toSchPseudofunctor.map exa.op.toLoc).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
    (εx : (A.map.app (.mk (op Vx))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Vx ⟶ A.U)) from ⟨⟨sx⟩⟩) ≅
      (𝒳.X.toSchPseudofunctor.map ex.op.toLoc).toFunctor.obj x)
    (π1 : W ⟶ V1) (πba : W ⟶ Vba) (πxa : W ⟶ Vxa) (πx : W ⟶ Vx)
    (h0 : π1 ≫ e1 = πba ≫ eba)
    (h1 : (πba ≫ eba) ≫ b = πxa ≫ exa)
    (h2 : (πxa ≫ exa) ≫ a = πx ≫ ex)
    (htot : (π1 ≫ e1) ≫ (b ≫ a) = πx ≫ ex) :
    atlasCompareIso A ε1 εx π1 πx
      (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          e1.op.toLoc π1.op.toLoc (π1 ≫ e1).op.toLoc rfl)).app
        ((𝒳.X.toSchPseudofunctor.map (b ≫ a).op.toLoc).toFunctor.obj x)).symm ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (b ≫ a).op.toLoc (π1 ≫ e1).op.toLoc
            ((π1 ≫ e1) ≫ (b ≫ a)).op.toLoc rfl)).app x).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) htot) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            ex.op.toLoc πx.op.toLoc (πx ≫ ex).op.toLoc rfl)).app x)) =
    atlasCompareIso A ε1 εba π1 πba
      (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          e1.op.toLoc π1.op.toLoc (π1 ≫ e1).op.toLoc rfl)).app
        ((𝒳.X.toSchPseudofunctor.map (b ≫ a).op.toLoc).toFunctor.obj x)).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T'' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map (b ≫ a).op.toLoc).toFunctor.obj x)) h0) ≪≫
        (𝒳.X.toSchPseudofunctor.map (πba ≫ eba).op.toLoc).toFunctor.mapIso
          (@asIso _ _ _ _ ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc
            b.op.toLoc).hom.toNatTrans.app x) (IsGroupoid.all_isIso _)) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            eba.op.toLoc πba.op.toLoc (πba ≫ eba).op.toLoc rfl)).app
          ((𝒳.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)))) ≪≫
    atlasCompareIso A εba εxa πba πxa
      (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          eba.op.toLoc πba.op.toLoc (πba ≫ eba).op.toLoc rfl)).app
        ((𝒳.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            b.op.toLoc (πba ≫ eba).op.toLoc
            ((πba ≫ eba) ≫ b).op.toLoc rfl)).app
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) h1) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            exa.op.toLoc πxa.op.toLoc (πxa ≫ exa).op.toLoc rfl)).app
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) ≪≫
    atlasCompareIso A εxa εx πxa πx
      (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          exa.op.toLoc πxa.op.toLoc (πxa ≫ exa).op.toLoc rfl)).app
        ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            a.op.toLoc (πxa ≫ exa).op.toLoc
            ((πxa ≫ exa) ≫ a).op.toLoc rfl)).app x).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h2) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            ex.op.toLoc πx.op.toLoc (πx ≫ ex).op.toLoc rfl)).app x)) := by
  have eqToHom_self : ∀ {V : Scheme.{u}}
      {Y : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (h : Y = Y), eqToHom h = 𝟙 Y := by
    intro V Y h; cases h; rfl
  have htransMap : ∀ {T' : Scheme.{u}} {s₁ s₂ : W ⟶ T'} (h : s₁ = s₂)
      {z₁ z₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T'))} (m : z₁ ⟶ z₂),
      eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj z₁) h) ≫
        (𝒳.X.toSchPseudofunctor.map s₂.op.toLoc).toFunctor.map m =
      (𝒳.X.toSchPseudofunctor.map s₁.op.toLoc).toFunctor.map m ≫
        eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj z₂) h) := by
    intro T' s₁ s₂ h z₁ z₂ m; cases h; simp only [eqToHom_self, Category.id_comp, Category.comp_id]
  have hmctransInv : ∀ {S₁ S₂ : Scheme.{u}} {f : S₂ ⟶ S₁} {g₁ g₂ : W ⟶ S₂}
      (h : g₁ = g₂) (z : 𝒳.X.toSchPseudofunctor.obj (.mk (op S₁))),
      (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc g₁.op.toLoc (g₁ ≫ f).op.toLoc
          rfl).inv.toNatTrans.app z ≫
        eqToHom (congrArg (fun r : W ⟶ S₁ =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z) (congrArg (· ≫ f) h)) =
      eqToHom (congrArg (fun r : W ⟶ S₂ =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) h) ≫
        (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc g₂.op.toLoc (g₂ ≫ f).op.toLoc
          rfl).inv.toNatTrans.app z := by
    intro S₁ S₂ f g₁ g₂ h z; cases h; simp
  have hassoc : (𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc (b.op.toLoc ≫ (π1 ≫ e1).op.toLoc)).hom.toNatTrans.app x ≫
          (𝒳.X.toSchPseudofunctor.mapComp b.op.toLoc (π1 ≫ e1).op.toLoc).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) =
        eqToHom (congrArg (fun r : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x)
          (Category.assoc (π1 ≫ e1) b a)) ≫
          (𝒳.X.toSchPseudofunctor.mapComp (a.op.toLoc ≫ b.op.toLoc) (π1 ≫ e1).op.toLoc).hom.toNatTrans.app x ≫
          (𝒳.X.toSchPseudofunctor.map (π1 ≫ e1).op.toLoc).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) := by
    have h := 𝒳.X.toSchPseudofunctor.mapComp_assoc_right_hom_app a.op.toLoc b.op.toLoc (π1 ≫ e1).op.toLoc x
    simpa [Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom] using h
  have hqb : (π1 ≫ e1) ≫ b = πxa ≫ exa := (congrArg (· ≫ b) h0).trans h1
  have htot2 : ((π1 ≫ e1) ≫ b) ≫ a = πx ≫ ex := (congrArg (· ≫ a) hqb).trans h2
  have hP6 : (𝒳.X.toSchPseudofunctor.map (π1 ≫ e1).op.toLoc).toFunctor.map
        ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) ≫
      (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ e1).op.toLoc
        ((π1 ≫ e1) ≫ b).op.toLoc rfl).inv.toNatTrans.app
        ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫
      (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc
        (((π1 ≫ e1) ≫ b) ≫ a).op.toLoc rfl).inv.toNatTrans.app x =
    (𝒳.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ e1).op.toLoc
      ((π1 ≫ e1) ≫ (b ≫ a)).op.toLoc rfl).inv.toNatTrans.app x ≫
      eqToHom (congrArg (fun r : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x)
          (Category.assoc (π1 ≫ e1) b a).symm) := by
    have c5h : (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc rfl).hom.toNatTrans.app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) =
        (𝒳.X.toSchPseudofunctor.mapComp b.op.toLoc (π1 ≫ e1).op.toLoc).hom.toNatTrans.app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) :=
      congrArg (fun e => e.hom.toNatTrans.app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
        (Pseudofunctor.mapComp'_eq_mapComp 𝒳.X.toSchPseudofunctor b.op.toLoc (π1 ≫ e1).op.toLoc)
    have c7h : (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc (((π1 ≫ e1) ≫ b) ≫ a).op.toLoc rfl).hom.toNatTrans.app x =
        (𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc (b.op.toLoc ≫ (π1 ≫ e1).op.toLoc)).hom.toNatTrans.app x :=
      congrArg (fun e => e.hom.toNatTrans.app x)
        (Pseudofunctor.mapComp'_eq_mapComp 𝒳.X.toSchPseudofunctor a.op.toLoc (((π1 ≫ e1) ≫ b).op.toLoc))
    have c2h : (𝒳.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ (b ≫ a)).op.toLoc rfl).hom.toNatTrans.app x =
        (𝒳.X.toSchPseudofunctor.mapComp (a.op.toLoc ≫ b.op.toLoc) (π1 ≫ e1).op.toLoc).hom.toNatTrans.app x :=
      congrArg (fun e => e.hom.toNatTrans.app x)
        (Pseudofunctor.mapComp'_eq_mapComp 𝒳.X.toSchPseudofunctor (b ≫ a).op.toLoc (π1 ≫ e1).op.toLoc)
    have hassoc' : (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc (((π1 ≫ e1) ≫ b) ≫ a).op.toLoc rfl).hom.toNatTrans.app x ≫ (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc rfl).hom.toNatTrans.app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) =
        eqToHom (congrArg (fun r : W ⟶ T => (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) (Category.assoc (π1 ≫ e1) b a)) ≫ (𝒳.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ (b ≫ a)).op.toLoc rfl).hom.toNatTrans.app x ≫ (𝒳.X.toSchPseudofunctor.map (π1 ≫ e1).op.toLoc).toFunctor.map ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) := by
      rw [c5h, c7h, c2h]; exact hassoc
    have hP : (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc (((π1 ≫ e1) ≫ b) ≫ a).op.toLoc rfl).hom.toNatTrans.app x ≫ (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc (((π1 ≫ e1) ≫ b) ≫ a).op.toLoc rfl).inv.toNatTrans.app x = 𝟙 _ := by
      rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id]
      rfl
    have hQ : (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc rfl).hom.toNatTrans.app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫ (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc rfl).inv.toNatTrans.app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) = 𝟙 _ := by
      rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id]
      rfl
    have hRinv : (𝒳.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ (b ≫ a)).op.toLoc rfl).inv.toNatTrans.app x ≫ (𝒳.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ (b ≫ a)).op.toLoc rfl).hom.toNatTrans.app x = 𝟙 _ := by
      rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
      rfl
    have hEinv : eqToHom (congrArg (fun r : W ⟶ T => (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) (Category.assoc (π1 ≫ e1) b a).symm) ≫ eqToHom (congrArg (fun r : W ⟶ T => (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) (Category.assoc (π1 ≫ e1) b a)) = 𝟙 _ := by
      rw [eqToHom_trans]; exact eqToHom_self _
    have hEinvA : ∀ {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
        (g : (𝒳.X.toSchPseudofunctor.map ((π1 ≫ e1) ≫ (b ≫ a)).op.toLoc).toFunctor.obj x ⟶ Z),
        eqToHom (congrArg (fun r : W ⟶ T => (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) (Category.assoc (π1 ≫ e1) b a).symm) ≫ eqToHom (congrArg (fun r : W ⟶ T => (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) (Category.assoc (π1 ≫ e1) b a)) ≫ g = g := by
      intro Z g; simp only [← Category.assoc, hEinv, Category.id_comp]
    have hRinvA : ∀ {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
        (g : ((𝒳.X.toSchPseudofunctor.map (b ≫ a).op.toLoc) ≫
            (𝒳.X.toSchPseudofunctor.map (π1 ≫ e1).op.toLoc)).toFunctor.obj x ⟶ Z),
        (𝒳.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ (b ≫ a)).op.toLoc rfl).inv.toNatTrans.app x ≫ (𝒳.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ (b ≫ a)).op.toLoc rfl).hom.toNatTrans.app x ≫ g = g := by
      intro Z g; simp only [← Category.assoc, hRinv, Category.id_comp]
    have hQA : ∀ {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
        (g : (𝒳.X.toSchPseudofunctor.map ((π1 ≫ e1) ≫ b).op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ Z),
        (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc rfl).hom.toNatTrans.app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫ (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc rfl).inv.toNatTrans.app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫ g = g := by
      intro Z g; simp only [← Category.assoc, hQ, Category.id_comp]
    have key : (𝒳.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ (b ≫ a)).op.toLoc rfl).inv.toNatTrans.app x ≫ eqToHom (congrArg (fun r : W ⟶ T => (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) (Category.assoc (π1 ≫ e1) b a).symm) ≫ (eqToHom (congrArg (fun r : W ⟶ T => (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) (Category.assoc (π1 ≫ e1) b a)) ≫ (𝒳.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ (b ≫ a)).op.toLoc rfl).hom.toNatTrans.app x ≫ (𝒳.X.toSchPseudofunctor.map (π1 ≫ e1).op.toLoc).toFunctor.map ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) ≫ (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc rfl).inv.toNatTrans.app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫ (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc (((π1 ≫ e1) ≫ b) ≫ a).op.toLoc rfl).inv.toNatTrans.app x) =
        (𝒳.X.toSchPseudofunctor.map (π1 ≫ e1).op.toLoc).toFunctor.map ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) ≫ (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ e1).op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc rfl).inv.toNatTrans.app ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫ (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc (((π1 ≫ e1) ≫ b) ≫ a).op.toLoc rfl).inv.toNatTrans.app x := by
      simp only [hEinvA, hRinvA]; rfl
    rw [← key, reassoc_of% hassoc'.symm]
    simp only [hQA, hP, Category.comp_id]
    rfl
  have hP1 : eqToHom (congrArg (fun q : W ⟶ T'' =>
        (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map (b ≫ a).op.toLoc).toFunctor.obj x)) h0) ≫
      (𝒳.X.toSchPseudofunctor.map (πba ≫ eba).op.toLoc).toFunctor.map
        ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) =
    (𝒳.X.toSchPseudofunctor.map (π1 ≫ e1).op.toLoc).toFunctor.map
        ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) ≫
      eqToHom (congrArg (fun q : W ⟶ T'' =>
        (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) h0) :=
    htransMap h0 _
  have hP1A : ∀ {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
      (g : (𝒳.X.toSchPseudofunctor.map (πba ≫ eba).op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ⟶ Z),
      eqToHom (congrArg (fun q : W ⟶ T'' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map (b ≫ a).op.toLoc).toFunctor.obj x)) h0) ≫
        (𝒳.X.toSchPseudofunctor.map (πba ≫ eba).op.toLoc).toFunctor.map
          ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) ≫ g =
      (𝒳.X.toSchPseudofunctor.map (π1 ≫ e1).op.toLoc).toFunctor.map
          ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) ≫
        eqToHom (congrArg (fun q : W ⟶ T'' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
              ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) h0) ≫ g := by
    intro Z g; rw [reassoc_of% hP1]; exact Category.assoc _ _ _
  have hP2 : eqToHom (congrArg (fun q : W ⟶ T'' =>
        (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) h0) ≫
      (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (πba ≫ eba).op.toLoc
        ((πba ≫ eba) ≫ b).op.toLoc rfl).inv.toNatTrans.app
        ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) =
    (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ e1).op.toLoc
        ((π1 ≫ e1) ≫ b).op.toLoc rfl).inv.toNatTrans.app
        ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫
      eqToHom (congrArg (fun r : W ⟶ T' =>
        (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (congrArg (· ≫ b) h0)) :=
    (hmctransInv h0 _).symm
  have hP2A : ∀ {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
      (g : (𝒳.X.toSchPseudofunctor.map ((πba ≫ eba) ≫ b).op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ Z),
      eqToHom (congrArg (fun q : W ⟶ T'' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
              ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) h0) ≫
        (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (πba ≫ eba).op.toLoc
          ((πba ≫ eba) ≫ b).op.toLoc rfl).inv.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫ g =
      (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ e1).op.toLoc
          ((π1 ≫ e1) ≫ b).op.toLoc rfl).inv.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫
        eqToHom (congrArg (fun r : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
          (congrArg (· ≫ b) h0)) ≫ g := by
    intro Z g; rw [reassoc_of% hP2]
  have hP3 : eqToHom (congrArg (fun r : W ⟶ T' =>
        (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (congrArg (· ≫ b) h0)) ≫
      eqToHom (congrArg (fun r : W ⟶ T' =>
        (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) h1) =
    eqToHom (congrArg (fun r : W ⟶ T' =>
      (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) hqb) :=
    eqToHom_trans _ _
  have hP3A : ∀ {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
      (g : (𝒳.X.toSchPseudofunctor.map (πxa ≫ exa).op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ Z),
      eqToHom (congrArg (fun r : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (congrArg (· ≫ b) h0)) ≫
        eqToHom (congrArg (fun r : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) h1) ≫ g =
      eqToHom (congrArg (fun r : W ⟶ T' =>
        (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) hqb) ≫ g := by
    intro Z g; rw [reassoc_of% hP3]
  have hP4 : eqToHom (congrArg (fun r : W ⟶ T' =>
        (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) hqb) ≫
      (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc (πxa ≫ exa).op.toLoc
        ((πxa ≫ exa) ≫ a).op.toLoc rfl).inv.toNatTrans.app x =
    (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc
        (((π1 ≫ e1) ≫ b) ≫ a).op.toLoc rfl).inv.toNatTrans.app x ≫
      eqToHom (congrArg (fun r : W ⟶ T =>
        (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) (congrArg (· ≫ a) hqb)) :=
    (hmctransInv hqb x).symm
  have hP4A : ∀ {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
      (g : (𝒳.X.toSchPseudofunctor.map ((πxa ≫ exa) ≫ a).op.toLoc).toFunctor.obj x ⟶ Z),
      eqToHom (congrArg (fun r : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) hqb) ≫
        (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc (πxa ≫ exa).op.toLoc
          ((πxa ≫ exa) ≫ a).op.toLoc rfl).inv.toNatTrans.app x ≫ g =
      (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc
          (((π1 ≫ e1) ≫ b) ≫ a).op.toLoc rfl).inv.toNatTrans.app x ≫
        eqToHom (congrArg (fun r : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x)
          (congrArg (· ≫ a) hqb)) ≫ g := by
    intro Z g; rw [reassoc_of% hP4]
  have hP5 : eqToHom (congrArg (fun r : W ⟶ T =>
        (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) (congrArg (· ≫ a) hqb)) ≫
      eqToHom (congrArg (fun r : W ⟶ T =>
        (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) h2) =
    eqToHom (congrArg (fun r : W ⟶ T =>
      (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) htot2) :=
    eqToHom_trans _ _
  have hP6A : ∀ {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
      (g : (𝒳.X.toSchPseudofunctor.map (((π1 ≫ e1) ≫ b) ≫ a).op.toLoc).toFunctor.obj x ⟶ Z),
      (𝒳.X.toSchPseudofunctor.map (π1 ≫ e1).op.toLoc).toFunctor.map
          ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) ≫
        (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ e1).op.toLoc
          ((π1 ≫ e1) ≫ b).op.toLoc rfl).inv.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫
        (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc ((π1 ≫ e1) ≫ b).op.toLoc
          (((π1 ≫ e1) ≫ b) ≫ a).op.toLoc rfl).inv.toNatTrans.app x ≫ g =
      (𝒳.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ e1).op.toLoc
          ((π1 ≫ e1) ≫ (b ≫ a)).op.toLoc rfl).inv.toNatTrans.app x ≫
        eqToHom (congrArg (fun r : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x)
          (Category.assoc (π1 ≫ e1) b a).symm) ≫ g := by
    intro Z g; rw [reassoc_of% hP6]; exact Category.assoc _ _ _
  have hP7 : eqToHom (congrArg (fun r : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x)
          (Category.assoc (π1 ≫ e1) b a).symm) ≫
      eqToHom (congrArg (fun r : W ⟶ T =>
        (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) htot2) =
    eqToHom (congrArg (fun q : W ⟶ T =>
      (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) htot) :=
    eqToHom_trans _ _
  have hcore : eqToHom (congrArg (fun q : W ⟶ T'' =>
        (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map (b ≫ a).op.toLoc).toFunctor.obj x)) h0) ≫
      (𝒳.X.toSchPseudofunctor.map (πba ≫ eba).op.toLoc).toFunctor.map
        ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) ≫
      (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (πba ≫ eba).op.toLoc
        ((πba ≫ eba) ≫ b).op.toLoc rfl).inv.toNatTrans.app
        ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫
      eqToHom (congrArg (fun q : W ⟶ T' =>
        (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) h1) ≫
      (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc (πxa ≫ exa).op.toLoc
        ((πxa ≫ exa) ≫ a).op.toLoc rfl).inv.toNatTrans.app x ≫
      eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h2) =
    (𝒳.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ e1).op.toLoc
        ((π1 ≫ e1) ≫ (b ≫ a)).op.toLoc rfl).inv.toNatTrans.app x ≫
      eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) htot) := by
    rw [hP1A, hP2A, hP3A, hP4A, hP5, hP6A, hP7]
  have hcoreA : ∀ {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
      (g : (𝒳.X.toSchPseudofunctor.map (πx ≫ ex).op.toLoc).toFunctor.obj x ⟶ Z),
      eqToHom (congrArg (fun q : W ⟶ T'' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map (b ≫ a).op.toLoc).toFunctor.obj x)) h0) ≫
        (𝒳.X.toSchPseudofunctor.map (πba ≫ eba).op.toLoc).toFunctor.map
          ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) ≫
        (𝒳.X.toSchPseudofunctor.mapComp' b.op.toLoc (πba ≫ eba).op.toLoc
          ((πba ≫ eba) ≫ b).op.toLoc rfl).inv.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫
        eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) h1) ≫
        (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc (πxa ≫ exa).op.toLoc
          ((πxa ≫ exa) ≫ a).op.toLoc rfl).inv.toNatTrans.app x ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h2) ≫ g =
      (𝒳.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ e1).op.toLoc
          ((π1 ≫ e1) ≫ (b ≫ a)).op.toLoc rfl).inv.toNatTrans.app x ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) htot) ≫ g := by
    intro Z g; rw [reassoc_of% hcore]
  have hcancelInv : ∀ {V : Scheme.{u}} {Y₁ Y₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))}
      (i : Y₁ ≅ Y₂) {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (g : Y₂ ⟶ Z),
      i.inv ≫ i.hom ≫ g = g := by
    intro V Y₁ Y₂ i Z g; rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hcancelHom : ∀ {V : Scheme.{u}} {Y₁ Y₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))}
      (i : Y₁ ≅ Y₂) {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (g : Y₁ ⟶ Z),
      i.hom ≫ i.inv ≫ g = g := by
    intro V Y₁ Y₂ i Z g; rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hcancelMap : ∀ {S₁ S₂ : Scheme.{u}}
      (G : (𝒳.X.toSchPseudofunctor.obj (.mk (op S₁))) ⥤
        (𝒳.X.toSchPseudofunctor.obj (.mk (op S₂))))
      {Y₁ Y₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op S₁))} (i : Y₁ ≅ Y₂)
      {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op S₂))} (g : G.obj Y₂ ⟶ Z),
      G.map i.inv ≫ G.map i.hom ≫ g = g := by
    intro S₁ S₂ G Y₁ Y₂ i Z g
    rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  apply Iso.ext
  simp only [atlasCompareIso_eq, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    Functor.mapIso_hom, Category.assoc, hcancelInv, hcancelHom, hcancelMap]
  erw [hcoreA]
  rfl

end HodgeAtoms.Stack.StacksBridge
