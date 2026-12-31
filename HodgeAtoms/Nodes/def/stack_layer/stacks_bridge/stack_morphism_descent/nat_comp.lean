module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.nat_comp_kt
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso.api
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.CategoryTheory.Sites.Over.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w


/-- Composition coherence for the naturality components of atlas descent. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.trans_data`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.nat_comp"]
theorem atlasDescentNatComp {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b))
    (hθnat : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a).hom ≫
        ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (θ e).hom) =
      (θ ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a ≪≫
        ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app b).symm)).hom ≫
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app b).hom)
    (hθcoc : ∀ {T : Scheme.{u}}
      {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b)
      (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅
        (A.map.app (.mk (op T))).toFunctor.obj c),
      θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂)
    (pobj : ∀ ⦃T : Scheme.{u}⦄,
      𝒳.X.toSchPseudofunctor.obj (.mk (op T)) →
      𝒴.X.toSchPseudofunctor.obj (.mk (op T)))
    (cov : ∀ ⦃T : Scheme.{u}⦄,
      𝒳.X.toSchPseudofunctor.obj (.mk (op T)) → Scheme.{u})
    (ce : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      cov x ⟶ T)
    (cs : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      cov x ⟶ A.U)
    (cε : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      (A.map.app (.mk (op (cov x)))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩) ≅
        (𝒳.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj x)
    (cα : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      (𝒴.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj (pobj x) ≅
        (ψ.app (.mk (op (cov x)))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))
    (hdata : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      Etale (ce x) ∧ Surjective (ce x) ∧ 𝒴.str (pobj x) = 𝒳.str x ∧
      ∀ {W : Scheme.{u}} (f₁ f₂ : W ⟶ cov x) (h : f₁ ≫ ce x = f₂ ≫ ce x),
        atlasBetaHom A ψ (ce x) (cα x).hom f₁ ≫
            (θ (atlasLiftIso A (ce x) (cε x) f₁ f₂ h)).hom =
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h) ≫
            atlasBetaHom A ψ (ce x) (cα x).hom f₂)
    (pmap : ∀ ⦃T : Scheme.{u}⦄
      {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))},
      (x₁ ⟶ x₂) → (pobj x₁ ⟶ pobj x₂))
    (hpmap : ∀ ⦃T : Scheme.{u}⦄ {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
      (φ : x₁ ⟶ x₂) {W : Scheme.{u}} (π₁ : W ⟶ cov x₁) (π₂ : W ⟶ cov x₂)
      (hW : π₁ ≫ ce x₁ = π₂ ≫ ce x₂),
      (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.map (pmap φ) =
        atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁ ≫
          (θ (atlasCompareIso A (cε x₁) (cε x₂) π₁ π₂
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
              eqToIso (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW) ≪≫
              (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
                (asIso φ) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm))
    (ζ : ∀ ⦃T' T : Scheme.{u}⦄ (a : T' ⟶ T)
        (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
        pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶
          (𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))
    (hζ : ∀ ⦃T' T : Scheme.{u}⦄ (a : T' ⟶ T)
        (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)))
        {W : Scheme.{u}}
        (π₁ : W ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
        (π₂ : W ⟶ cov x)
        (hW : (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a =
          π₂ ≫ ce x),
        (𝒴.X.toSchPseudofunctor.map
          (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
            (ζ a x) =
                    atlasBetaHom A ψ
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
              (cα ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom π₁ ≫
            (θ (atlasCompareIso A
              (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁ π₂
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  π₁.op.toLoc
                  (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  rfl)).app
                    ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  a.op.toLoc
                  (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                    a).op.toLoc rfl)).app x).symm ≪≫
                eqToIso (congrArg (fun q : W ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
            (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
                (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW.symm) ≫
            (𝒴.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl).hom.toNatTrans.app (pobj x))
    (hid : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      pmap (𝟙 x) = 𝟙 (pobj x))
    (hcomp : ∀ ⦃T : Scheme.{u}⦄ {x₁ x₂ x₃ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
      (φ : x₁ ⟶ x₂) (ψ : x₂ ⟶ x₃), pmap (φ ≫ ψ) = pmap φ ≫ pmap ψ)
    :
    ∀ ⦃T'' T' T : Scheme.{u}⦄ (b : T'' ⟶ T') (a : T' ⟶ T)
        (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      ζ (b ≫ a) x ≫
          (𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app (pobj x) =
        pmap ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) ≫
          ζ b ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫
          (𝒴.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.map (ζ a x) := by
  intro T'' T' T b a x
  set xa := (𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x with hxa
  set xba := (𝒳.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj xa with hxba
  set x1 := (𝒳.X.toSchPseudofunctor.map (b ≫ a).op.toLoc).toFunctor.obj x with hx1
  haveI : Etale (ce x1) := (hdata x1).1
  haveI : Surjective (ce x1) := (hdata x1).2.1
  haveI : Etale (ce xba) := (hdata xba).1
  haveI : Surjective (ce xba) := (hdata xba).2.1
  haveI : Etale (ce xa) := (hdata xa).1
  haveI : Surjective (ce xa) := (hdata xa).2.1
  haveI : Etale (ce x) := (hdata x).1
  haveI : Surjective (ce x) := (hdata x).2.1
  set W0 : Scheme.{u} := Limits.pullback (ce x1) (ce xba) with hW0
  set p1 : W0 ⟶ cov x1 := Limits.pullback.fst (ce x1) (ce xba) with hp1
  set pba0 : W0 ⟶ cov xba := Limits.pullback.snd (ce x1) (ce xba) with hpba0
  have h0' : p1 ≫ ce x1 = pba0 ≫ ce xba := Limits.pullback.condition
  set W1 : Scheme.{u} := Limits.pullback ((pba0 ≫ ce xba) ≫ b) (ce xa) with hW1
  set pw1 : W1 ⟶ W0 := Limits.pullback.fst ((pba0 ≫ ce xba) ≫ b) (ce xa) with hpw1
  set pxa1 : W1 ⟶ cov xa := Limits.pullback.snd ((pba0 ≫ ce xba) ≫ b) (ce xa) with hpxa1
  have h1' : pw1 ≫ ((pba0 ≫ ce xba) ≫ b) = pxa1 ≫ ce xa := Limits.pullback.condition
  set W : Scheme.{u} := Limits.pullback ((pxa1 ≫ ce xa) ≫ a) (ce x) with hW
  set pw : W ⟶ W1 := Limits.pullback.fst ((pxa1 ≫ ce xa) ≫ a) (ce x) with hpw
  set px : W ⟶ cov x := Limits.pullback.snd ((pxa1 ≫ ce xa) ≫ a) (ce x) with hpx
  have h2' : pw ≫ ((pxa1 ≫ ce xa) ≫ a) = px ≫ ce x := Limits.pullback.condition
  set π1 : W ⟶ cov x1 := pw ≫ pw1 ≫ p1 with hπ1
  set πba : W ⟶ cov xba := pw ≫ pw1 ≫ pba0 with hπba
  set πxa : W ⟶ cov xa := pw ≫ pxa1 with hπxa
  set πx : W ⟶ cov x := px with hπx
  set q : W ⟶ T'' := π1 ≫ ce x1 with hq
  have h0 : π1 ≫ ce x1 = πba ≫ ce xba := by
    rw [hπ1, hπba]
    simp only [Category.assoc, h0']
  have h1 : (πba ≫ ce xba) ≫ b = πxa ≫ ce xa := by
    calc (πba ≫ ce xba) ≫ b = pw ≫ pw1 ≫ ((pba0 ≫ ce xba) ≫ b) := by
          rw [hπba]
          simp only [Category.assoc]
      _ = pw ≫ pxa1 ≫ ce xa := by rw [h1']
      _ = πxa ≫ ce xa := by
          rw [hπxa]
          simp only [Category.assoc]
  have h2 : (πxa ≫ ce xa) ≫ a = πx ≫ ce x := by
    calc (πxa ≫ ce xa) ≫ a = pw ≫ ((pxa1 ≫ ce xa) ≫ a) := by
          rw [hπxa]
          simp only [Category.assoc]
      _ = px ≫ ce x := h2'
      _ = πx ≫ ce x := rfl
  have htot : (π1 ≫ ce x1) ≫ (b ≫ a) = πx ≫ ce x := by
    calc (π1 ≫ ce x1) ≫ (b ≫ a) = ((πba ≫ ce xba) ≫ b) ≫ a := by
          rw [h0]
          exact (Category.assoc (πba ≫ ce xba) b a).symm
      _ = (πxa ≫ ce xa) ≫ a := by rw [h1]
      _ = πx ≫ ce x := h2
  haveI : Etale π1 := by
    rw [hπ1]
    infer_instance
  haveI : Surjective π1 := by
    rw [hπ1]
    infer_instance
  haveI : Etale q := by
    rw [hq]
    infer_instance
  haveI : Surjective q := by
    rw [hq]
    infer_instance
  clear_value q π1 πba πxa πx
  subst hq
  have hqb : (π1 ≫ ce x1) ≫ b = πxa ≫ ce xa := by
    rw [h0]
    exact h1
  have hfold1 : (𝒳.X.toSchPseudofunctor.map (a.op.toLoc ≫ b.op.toLoc)).toFunctor.obj x =
      x1 := rfl
  have hfoldba : ((𝒳.X.toSchPseudofunctor.map a.op.toLoc) ≫
      (𝒳.X.toSchPseudofunctor.map b.op.toLoc)).toFunctor.obj x = xba := rfl
  have htrans : ∀ {S' : Scheme.{u}} {r₁ r₂ : W ⟶ S'} (h : r₁ = r₂)
      {y₁ y₂ : 𝒴.X.toSchPseudofunctor.obj (.mk (op S'))} (φ : y₁ ⟶ y₂),
      (𝒴.X.toSchPseudofunctor.map r₁.op.toLoc).toFunctor.map φ =
        eqToHom (congrArg (fun r : W ⟶ S' =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj y₁) h) ≫
          (𝒴.X.toSchPseudofunctor.map r₂.op.toLoc).toFunctor.map φ ≫
          eqToHom (congrArg (fun r : W ⟶ S' =>
            (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj y₂) h.symm) := by
    intro S' r₁ r₂ h y₁ y₂ φ
    cases h
    simp
  have eqToHom_selfY : ∀ {V : Scheme.{u}}
      {Y : 𝒴.X.toSchPseudofunctor.obj (.mk (op V))} (h : Y = Y), eqToHom h = 𝟙 Y := by
    intro V Y h
    cases h
    rfl
  have eqToHom_selfX : ∀ {V : Scheme.{u}}
      {Y : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (h : Y = Y), eqToHom h = 𝟙 Y := by
    intro V Y h
    cases h
    rfl
  have htransX : ∀ {S' : Scheme.{u}} {r₁ r₂ : W ⟶ S'} (h : r₁ = r₂)
      {y₁ y₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op S'))} (φ : y₁ ⟶ y₂),
      (𝒳.X.toSchPseudofunctor.map r₁.op.toLoc).toFunctor.map φ =
        eqToHom (congrArg (fun r : W ⟶ S' =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj y₁) h) ≫
          (𝒳.X.toSchPseudofunctor.map r₂.op.toLoc).toFunctor.map φ ≫
          eqToHom (congrArg (fun r : W ⟶ S' =>
            (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj y₂) h.symm) := by
    intro S' r₁ r₂ h y₁ y₂ φ
    cases h
    simp [eqToHom_selfX]
  have hYinvhom : ∀ {T₁ T₂ : Scheme.{u}} (e : T₂ ⟶ T₁) (f : W ⟶ T₂)
      (z : 𝒴.X.toSchPseudofunctor.obj (.mk (op T₁))),
      (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
        rfl).inv.toNatTrans.app z ≫
        (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).hom.toNatTrans.app z = 𝟙 _ := by
    intro T₁ T₂ e f z
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
    rfl
  have hYhominv : ∀ {T₁ T₂ : Scheme.{u}} (e : T₂ ⟶ T₁) (f : W ⟶ T₂)
      (z : 𝒴.X.toSchPseudofunctor.obj (.mk (op T₁))),
      (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
        rfl).hom.toNatTrans.app z ≫
        (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).inv.toNatTrans.app z = 𝟙 _ := by
    intro T₁ T₂ e f z
    rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id]
    rfl
  have hXinvhom : ∀ {T₁ T₂ : Scheme.{u}} (e : T₂ ⟶ T₁) (f : W ⟶ T₂)
      (z : 𝒳.X.toSchPseudofunctor.obj (.mk (op T₁))),
      (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
        rfl).inv.toNatTrans.app z ≫
        (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).hom.toNatTrans.app z = 𝟙 _ := by
    intro T₁ T₂ e f z
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
    rfl
  have hXhominv : ∀ {T₁ T₂ : Scheme.{u}} (e : T₂ ⟶ T₁) (f : W ⟶ T₂)
      (z : 𝒳.X.toSchPseudofunctor.obj (.mk (op T₁))),
      (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
        rfl).hom.toNatTrans.app z ≫
        (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).inv.toNatTrans.app z = 𝟙 _ := by
    intro T₁ T₂ e f z
    rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id]
    rfl
  have hYinvhomA : ∀ {T₁ T₂ : Scheme.{u}} (e : T₂ ⟶ T₁) (f : W ⟶ T₂)
      (z : 𝒴.X.toSchPseudofunctor.obj (.mk (op T₁)))
      {Y : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))}
      (h : ((𝒴.X.toSchPseudofunctor.map e.op.toLoc) ≫
        (𝒴.X.toSchPseudofunctor.map f.op.toLoc)).toFunctor.obj z ⟶ Y),
      (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
        rfl).inv.toNatTrans.app z ≫
        (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).hom.toNatTrans.app z ≫ h = h := by
    intro T₁ T₂ e f z Y h
    rw [← Category.assoc, hYinvhom, Category.id_comp]
  have hYhominvA : ∀ {T₁ T₂ : Scheme.{u}} (e : T₂ ⟶ T₁) (f : W ⟶ T₂)
      (z : 𝒴.X.toSchPseudofunctor.obj (.mk (op T₁)))
      {Y : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))}
      (h : (𝒴.X.toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj z ⟶ Y),
      (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
        rfl).hom.toNatTrans.app z ≫
        (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).inv.toNatTrans.app z ≫ h = h := by
    intro T₁ T₂ e f z Y h
    rw [← Category.assoc, hYhominv, Category.id_comp]
  have hmctransY : ∀ {S₁ S₂ : Scheme.{u}} {f : S₂ ⟶ S₁} {g₁ g₂ : W ⟶ S₂}
      (h : g₁ = g₂) (z : 𝒴.X.toSchPseudofunctor.obj (.mk (op S₁))),
      eqToHom (congrArg (fun r : W ⟶ S₁ =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z)
        (congrArg (· ≫ f) h)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc g₂.op.toLoc (g₂ ≫ f).op.toLoc
          rfl).hom.toNatTrans.app z =
      (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc g₁.op.toLoc (g₁ ≫ f).op.toLoc
        rfl).hom.toNatTrans.app z ≫
        eqToHom (congrArg (fun r : W ⟶ S₂ =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) h) := by
    intro S₁ S₂ f g₁ g₂ h z
    cases h
    show eqToHom (rfl : (𝒴.X.toSchPseudofunctor.map (g₁ ≫ f).op.toLoc).toFunctor.obj z =
        (𝒴.X.toSchPseudofunctor.map (g₁ ≫ f).op.toLoc).toFunctor.obj z) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc g₁.op.toLoc (g₁ ≫ f).op.toLoc
          rfl).hom.toNatTrans.app z =
      (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc g₁.op.toLoc (g₁ ≫ f).op.toLoc
        rfl).hom.toNatTrans.app z ≫
        eqToHom (rfl : (𝒴.X.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z) =
          (𝒴.X.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z))
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hmctransX : ∀ {S₁ S₂ : Scheme.{u}} {f : S₂ ⟶ S₁} {g₁ g₂ : W ⟶ S₂}
      (h : g₁ = g₂) (z : 𝒳.X.toSchPseudofunctor.obj (.mk (op S₁))),
      eqToHom (congrArg (fun r : W ⟶ S₁ =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z)
        (congrArg (· ≫ f) h)) ≫
        (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc g₂.op.toLoc (g₂ ≫ f).op.toLoc
          rfl).hom.toNatTrans.app z =
      (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc g₁.op.toLoc (g₁ ≫ f).op.toLoc
        rfl).hom.toNatTrans.app z ≫
        eqToHom (congrArg (fun r : W ⟶ S₂ =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) h) := by
    intro S₁ S₂ f g₁ g₂ h z
    cases h
    show eqToHom (rfl : (𝒳.X.toSchPseudofunctor.map (g₁ ≫ f).op.toLoc).toFunctor.obj z =
        (𝒳.X.toSchPseudofunctor.map (g₁ ≫ f).op.toLoc).toFunctor.obj z) ≫
        (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc g₁.op.toLoc (g₁ ≫ f).op.toLoc
          rfl).hom.toNatTrans.app z =
      (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc g₁.op.toLoc (g₁ ≫ f).op.toLoc
        rfl).hom.toNatTrans.app z ≫
        eqToHom (rfl : (𝒳.X.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z) =
          (𝒳.X.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z))
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hmctransInvY : ∀ {S₁ S₂ : Scheme.{u}} {f : S₂ ⟶ S₁} {g₁ g₂ : W ⟶ S₂}
      (h : g₁ = g₂) (z : 𝒴.X.toSchPseudofunctor.obj (.mk (op S₁))),
      (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc g₁.op.toLoc (g₁ ≫ f).op.toLoc
        rfl).inv.toNatTrans.app z ≫
        eqToHom (congrArg (fun r : W ⟶ S₁ =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z)
        (congrArg (· ≫ f) h)) =
      eqToHom (congrArg (fun r : W ⟶ S₂ =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) h) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc g₂.op.toLoc (g₂ ≫ f).op.toLoc
          rfl).inv.toNatTrans.app z := by
    intro S₁ S₂ f g₁ g₂ h z
    cases h
    simp
  have hmctransInvX : ∀ {S₁ S₂ : Scheme.{u}} {f : S₂ ⟶ S₁} {g₁ g₂ : W ⟶ S₂}
      (h : g₁ = g₂) (z : 𝒳.X.toSchPseudofunctor.obj (.mk (op S₁))),
      (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc g₁.op.toLoc (g₁ ≫ f).op.toLoc
        rfl).inv.toNatTrans.app z ≫
        eqToHom (congrArg (fun r : W ⟶ S₁ =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z)
        (congrArg (· ≫ f) h)) =
      eqToHom (congrArg (fun r : W ⟶ S₂ =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) h) ≫
        (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc g₂.op.toLoc (g₂ ≫ f).op.toLoc
          rfl).inv.toNatTrans.app z := by
    intro S₁ S₂ f g₁ g₂ h z
    cases h
    simp
  have hinj : ∀ {y₁ y₂ : 𝒴.X.toSchPseudofunctor.obj (.mk (op T''))} {m₁ m₂ : y₁ ⟶ y₂},
      (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.map m₁ =
        (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.map m₂ → m₁ = m₂ := by
    intro y₁ y₂ m₁ m₂ hm
    haveI : 𝒴.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := 𝒴.X.isStack
    have hP : Presieve.IsSheaf (Scheme.fppfTopology.over T'')
        (𝒴.X.toSchPseudofunctor.presheafHom y₁ y₂) :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (Pseudofunctor.IsPrestack.isSheaf Scheme.fppfTopology y₁ y₂)
    have hcov : Sieve.ofArrows (fun _ : PUnit.{1} => W) (fun _ => π1 ≫ ce x1) ∈
        Scheme.fppfTopology T'' := by
      simpa [Sieve.ofArrows, Presieve.ofArrows_pUnit] using
        Precoverage.generate_mem_toGrothendieck
          (Scheme.Hom.singleton_mem_fppfPrecoverage (π1 ≫ ce x1))
    let g₀ : Over.mk (π1 ≫ ce x1) ⟶ Over.mk (𝟙 T'') :=
      Over.homMk (π1 ≫ ce x1) (Category.comp_id _)
    have hsh : Presieve.IsSheafFor
        (𝒴.X.toSchPseudofunctor.presheafHom y₁ y₂)
        (Presieve.ofArrows (fun _ : PUnit.{1} => Over.mk (π1 ≫ ce x1)) (fun _ => g₀)) :=
      hP.isSheafFor_ofArrows_over _ hcov
    have hsep : Presieve.IsSeparatedFor
        (𝒴.X.toSchPseudofunctor.presheafHom y₁ y₂) (Presieve.singleton g₀) := by
      simpa [Presieve.ofArrows_pUnit] using hsh.isSeparatedFor
    have hinjF : Function.Injective
        ((𝒴.X.toSchPseudofunctor.presheafHom y₁ y₂).map g₀.op) :=
      Presieve.isSeparatedFor_singleton.mp hsep
    apply (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv).injective
    apply hinjF
    rw [Pseudofunctor.presheafHom_map_presheafHomObjHomEquiv,
      Pseudofunctor.presheafHom_map_presheafHomObjHomEquiv]
    exact hm
  have hpull : (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.map
        (ζ (b ≫ a) x ≫
          (𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app
            (pobj x)) =
      (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.map
        (pmap
          ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) ≫
            ζ b ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫
            (𝒴.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.map (ζ a x)) := by
    have hζtot := hζ (b ≫ a) x π1 πx htot
    have hζb := hζ b xa πba πxa h1
    have hζa := hζ a x πxa πx h2
    have hζbq : (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.map
          (ζ b xa) =
        eqToHom (congrArg (fun r : W ⟶ T'' =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj xba)) h0) ≫
          (𝒴.X.toSchPseudofunctor.map (πba ≫ ce xba).op.toLoc).toFunctor.map (ζ b xa) ≫
          eqToHom (congrArg (fun r : W ⟶ T'' =>
            (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
              ((𝒴.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj (pobj xa))) h0.symm) :=
      htrans h0 _
    have hζaq : (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.map (ζ a x)) =
        (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ ce x1).op.toLoc
          ((π1 ≫ ce x1) ≫ b).op.toLoc rfl).inv.toNatTrans.app (pobj xa) ≫
        eqToHom (congrArg (fun r : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj xa)) hqb) ≫
          (𝒴.X.toSchPseudofunctor.map (πxa ≫ ce xa).op.toLoc).toFunctor.map (ζ a x) ≫
          eqToHom (congrArg (fun r : W ⟶ T' =>
            (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
              ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hqb.symm) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ ce x1).op.toLoc
          ((π1 ≫ ce x1) ≫ b).op.toLoc rfl).hom.toNatTrans.app
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) := by
      have hnat := (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ ce x1).op.toLoc
        ((π1 ≫ ce x1) ≫ b).op.toLoc rfl).hom.toNatTrans.naturality (ζ a x)
      calc (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.map
            ((𝒴.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.map (ζ a x))
          = (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ ce x1).op.toLoc
              ((π1 ≫ ce x1) ≫ b).op.toLoc rfl).inv.toNatTrans.app (pobj xa) ≫
            (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ ce x1).op.toLoc
              ((π1 ≫ ce x1) ≫ b).op.toLoc rfl).hom.toNatTrans.app (pobj xa) ≫
            ((𝒴.X.toSchPseudofunctor.map b.op.toLoc) ≫
              (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc)).toFunctor.map
              (ζ a x) := by
            simp [← Category.assoc, hYinvhom]
        _ = (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ ce x1).op.toLoc
              ((π1 ≫ ce x1) ≫ b).op.toLoc rfl).inv.toNatTrans.app (pobj xa) ≫
            ((𝒴.X.toSchPseudofunctor.map ((π1 ≫ ce x1) ≫ b).op.toLoc).toFunctor.map
              (ζ a x) ≫
              (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ ce x1).op.toLoc
                ((π1 ≫ ce x1) ≫ b).op.toLoc rfl).hom.toNatTrans.app
                ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) := by
            rw [← hnat]
        _ = (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ ce x1).op.toLoc
              ((π1 ≫ ce x1) ≫ b).op.toLoc rfl).inv.toNatTrans.app (pobj xa) ≫
            eqToHom (congrArg (fun r : W ⟶ T' =>
              (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj xa)) hqb) ≫
              (𝒴.X.toSchPseudofunctor.map (πxa ≫ ce xa).op.toLoc).toFunctor.map
                (ζ a x) ≫
              eqToHom (congrArg (fun r : W ⟶ T' =>
                (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
                  ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)))
                hqb.symm) ≫
            (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ ce x1).op.toLoc
              ((π1 ≫ ce x1) ≫ b).op.toLoc rfl).hom.toNatTrans.app
              ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) := by
            rw [htrans hqb (ζ a x)]
            simp only [Category.assoc]
    have hpmapφ := hpmap
      ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x)
      π1 πba h0
    have hassocY : (𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc
          (b.op.toLoc ≫ (π1 ≫ ce x1).op.toLoc)).hom.toNatTrans.app (pobj x) ≫
        (𝒴.X.toSchPseudofunctor.mapComp b.op.toLoc (π1 ≫ ce x1).op.toLoc).hom.toNatTrans.app
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) =
      eqToHom (congrArg (fun r : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj x))
        (Category.assoc (π1 ≫ ce x1) b a)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp (a.op.toLoc ≫ b.op.toLoc)
          (π1 ≫ ce x1).op.toLoc).hom.toNatTrans.app (pobj x) ≫
        (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app
            (pobj x)) := by
      have h := 𝒴.X.toSchPseudofunctor.mapComp_assoc_right_hom_app a.op.toLoc
        b.op.toLoc (π1 ≫ ce x1).op.toLoc (pobj x)
      simpa [Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom] using h
    have hassocX : (𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc
          (b.op.toLoc ≫ (π1 ≫ ce x1).op.toLoc)).hom.toNatTrans.app x ≫
        (𝒳.X.toSchPseudofunctor.mapComp b.op.toLoc (π1 ≫ ce x1).op.toLoc).hom.toNatTrans.app
          xa =
      eqToHom (congrArg (fun r : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x)
        (Category.assoc (π1 ≫ ce x1) b a)) ≫
        (𝒳.X.toSchPseudofunctor.mapComp (a.op.toLoc ≫ b.op.toLoc)
          (π1 ≫ ce x1).op.toLoc).hom.toNatTrans.app x ≫
        (𝒳.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.map
          ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) := by
      have h := 𝒳.X.toSchPseudofunctor.mapComp_assoc_right_hom_app a.op.toLoc
        b.op.toLoc (π1 ≫ ce x1).op.toLoc x
      simpa [← hxa, Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom] using h
    have hζtot' : (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.map
          (ζ (b ≫ a) x) =
        atlasBetaHom A ψ (ce x1) (cα x1).hom π1 ≫
          (θ (atlasCompareIso A (cε x1) (cε x) π1 πx
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl)).app x1).symm ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (b ≫ a).op.toLoc (π1 ≫ ce x1).op.toLoc
                  ((π1 ≫ ce x1) ≫ (b ≫ a)).op.toLoc rfl)).app x).symm ≪≫
              eqToIso (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) htot) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc πx.op.toLoc (πx ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
          (((Cat.Hom.toNatIso (ψ.naturality πx.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map πx.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc πx.op.toLoc
              (πx ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) htot.symm) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ ce x1).op.toLoc
            ((π1 ≫ ce x1) ≫ (b ≫ a)).op.toLoc rfl).hom.toNatTrans.app (pobj x) := hζtot
    have hpmapφ' : (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.map
          (pmap ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x)) =
        atlasBetaHom A ψ (ce x1) (cα x1).hom π1 ≫
          (θ (atlasCompareIso A (cε x1) (cε xba) π1 πba
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl)).app x1).symm ≪≫
              eqToIso (congrArg (fun q : W ⟶ T'' =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x1) h0) ≪≫
              (𝒳.X.toSchPseudofunctor.map (πba ≫ ce xba).op.toLoc).toFunctor.mapIso
                (@asIso _ _ _ _ ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc
                  b.op.toLoc).hom.toNatTrans.app x) (IsGroupoid.all_isIso _)) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl)).app xba)))).hom ≫
          (((Cat.Hom.toNatIso (ψ.naturality πba.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov xba ⟶ A.U)) from ⟨⟨cs xba⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map πba.op.toLoc).toFunctor.map (cα xba).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce xba).op.toLoc πba.op.toLoc
              (πba ≫ ce xba).op.toLoc rfl).inv.toNatTrans.app (pobj xba)) ≫
          eqToHom (congrArg (fun q : W ⟶ T'' =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xba)) h0.symm) := hpmapφ
    have hζb' : (𝒴.X.toSchPseudofunctor.map (πba ≫ ce xba).op.toLoc).toFunctor.map
          (ζ b xa) =
        atlasBetaHom A ψ (ce xba) (cα xba).hom πba ≫
          (θ (atlasCompareIso A (cε xba) (cε xa) πba πxa
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl)).app xba).symm ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  b.op.toLoc (πba ≫ ce xba).op.toLoc
                  ((πba ≫ ce xba) ≫ b).op.toLoc rfl)).app xa).symm ≪≫
              eqToIso (congrArg (fun q : W ⟶ T' =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj xa) h1) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce xa).op.toLoc πxa.op.toLoc (πxa ≫ ce xa).op.toLoc rfl)).app xa)))).hom ≫
          (((Cat.Hom.toNatIso (ψ.naturality πxa.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov xa ⟶ A.U)) from ⟨⟨cs xa⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map πxa.op.toLoc).toFunctor.map (cα xa).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce xa).op.toLoc πxa.op.toLoc
              (πxa ≫ ce xa).op.toLoc rfl).inv.toNatTrans.app (pobj xa)) ≫
          eqToHom (congrArg (fun q : W ⟶ T' =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xa)) h1.symm) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (πba ≫ ce xba).op.toLoc
            ((πba ≫ ce xba) ≫ b).op.toLoc rfl).hom.toNatTrans.app (pobj xa) := hζb
    have hζa' : (𝒴.X.toSchPseudofunctor.map (πxa ≫ ce xa).op.toLoc).toFunctor.map
          (ζ a x) =
        atlasBetaHom A ψ (ce xa) (cα xa).hom πxa ≫
          (θ (atlasCompareIso A (cε xa) (cε x) πxa πx
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce xa).op.toLoc πxa.op.toLoc (πxa ≫ ce xa).op.toLoc rfl)).app xa).symm ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  a.op.toLoc (πxa ≫ ce xa).op.toLoc
                  ((πxa ≫ ce xa) ≫ a).op.toLoc rfl)).app x).symm ≪≫
              eqToIso (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h2) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc πx.op.toLoc (πx ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
          (((Cat.Hom.toNatIso (ψ.naturality πx.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map πx.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc πx.op.toLoc
              (πx ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h2.symm) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc (πxa ≫ ce xa).op.toLoc
            ((πxa ≫ ce xa) ≫ a).op.toLoc rfl).hom.toNatTrans.app (pobj x) := hζa
    rw [Functor.map_comp ((𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor)
      (ζ (b ≫ a) x)
      ((𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app (pobj x))]
    simp only [Functor.map_comp]
    rw [hζtot', hpmapφ', hζbq, hζaq, hζb', hζa']
    try simp (config := { zeta := false, zetaDelta := false }) only
      [← hxa, ← hxba, ← hx1, hfold1, hfoldba]
    have hseg1 : (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (πba ≫ ce xba).op.toLoc
          ((πba ≫ ce xba) ≫ b).op.toLoc rfl).hom.toNatTrans.app (pobj xa) ≫
        eqToHom (congrArg (fun r : W ⟶ T'' =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj (pobj xa))) h0.symm) =
      eqToHom (congrArg (fun r : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj xa))
        (congrArg (· ≫ b) h0.symm)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ ce x1).op.toLoc
          ((π1 ≫ ce x1) ≫ b).op.toLoc rfl).hom.toNatTrans.app (pobj xa) :=
      (hmctransY h0.symm (pobj xa)).symm
    have hseg2 : (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc (πxa ≫ ce xa).op.toLoc
          ((πxa ≫ ce xa) ≫ a).op.toLoc rfl).hom.toNatTrans.app (pobj x) ≫
        eqToHom (congrArg (fun r : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hqb.symm) =
      eqToHom (congrArg (fun r : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj x))
        (congrArg (· ≫ a) hqb.symm)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc ((π1 ≫ ce x1) ≫ b).op.toLoc
          (((π1 ≫ ce x1) ≫ b) ≫ a).op.toLoc rfl).hom.toNatTrans.app (pobj x) :=
      (hmctransY hqb.symm (pobj x)).symm
    have hassocrat' : (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc
          ((π1 ≫ ce x1) ≫ b).op.toLoc (((π1 ≫ ce x1) ≫ b) ≫ a).op.toLoc
          rfl).hom.toNatTrans.app (pobj x) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ ce x1).op.toLoc
          ((π1 ≫ ce x1) ≫ b).op.toLoc rfl).hom.toNatTrans.app
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) =
      eqToHom (congrArg (fun r : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj x))
        (Category.assoc (π1 ≫ ce x1) b a)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ ce x1).op.toLoc
          ((π1 ≫ ce x1) ≫ (b ≫ a)).op.toLoc rfl).hom.toNatTrans.app (pobj x) ≫
        (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app
            (pobj x)) := by
      erw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp,
        Pseudofunctor.mapComp'_eq_mapComp]
      exact hassocY
    have hseg1A : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))}
        (h : (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.obj
          ((𝒴.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj (pobj xa)) ⟶ Z),
        (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (πba ≫ ce xba).op.toLoc
          ((πba ≫ ce xba) ≫ b).op.toLoc rfl).hom.toNatTrans.app (pobj xa) ≫
          eqToHom (congrArg (fun r : W ⟶ T'' =>
            (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
              ((𝒴.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj (pobj xa))) h0.symm) ≫
          h =
        eqToHom (congrArg (fun r : W ⟶ T' =>
            (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj xa))
          (congrArg (· ≫ b) h0.symm)) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ ce x1).op.toLoc
            ((π1 ≫ ce x1) ≫ b).op.toLoc rfl).hom.toNatTrans.app (pobj xa) ≫ h := by
      intro Z h
      simp only [← Category.assoc, hseg1]
    have hseg2A : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))}
        (h : ((𝒴.X.toSchPseudofunctor.map a.op.toLoc) ≫
            (𝒴.X.toSchPseudofunctor.map ((π1 ≫ ce x1) ≫ b).op.toLoc)).toFunctor.obj
          (pobj x) ⟶ Z),
        (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc (πxa ≫ ce xa).op.toLoc
            ((πxa ≫ ce xa) ≫ a).op.toLoc rfl).hom.toNatTrans.app (pobj x) ≫
          eqToHom (congrArg (fun r : W ⟶ T' =>
            (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
              ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) hqb.symm) ≫
          h =
        eqToHom (congrArg (fun r : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj x))
          (congrArg (· ≫ a) hqb.symm)) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc ((π1 ≫ ce x1) ≫ b).op.toLoc
            (((π1 ≫ ce x1) ≫ b) ≫ a).op.toLoc rfl).hom.toNatTrans.app (pobj x) ≫ h := by
      intro Z h
      simp only [← Category.assoc, hseg2]
    have hassocratA : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))}
        (h : (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.obj
          ((𝒴.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) ⟶ Z),
        (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc ((π1 ≫ ce x1) ≫ b).op.toLoc
            (((π1 ≫ ce x1) ≫ b) ≫ a).op.toLoc rfl).hom.toNatTrans.app (pobj x) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ ce x1).op.toLoc
            ((π1 ≫ ce x1) ≫ b).op.toLoc rfl).hom.toNatTrans.app
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)) ≫ h =
        eqToHom (congrArg (fun r : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj x))
          (Category.assoc (π1 ≫ ce x1) b a)) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ ce x1).op.toLoc
            ((π1 ≫ ce x1) ≫ (b ≫ a)).op.toLoc rfl).hom.toNatTrans.app (pobj x) ≫
          (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.map
            ((𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app
              (pobj x)) ≫ h := by
      intro Z h
      simp only [← Category.assoc, hassocrat']
    have hseg1full : ((Cat.Hom.toNatIso (ψ.naturality πba.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov xba ⟶ A.U)) from ⟨⟨cs xba⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map πba.op.toLoc).toFunctor.map (cα xba).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce xba).op.toLoc πba.op.toLoc
          (πba ≫ ce xba).op.toLoc rfl).inv.toNatTrans.app (pobj xba) ≫
        eqToHom (congrArg (fun q : W ⟶ T'' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xba)) h0.symm) ≫
        eqToHom (congrArg (fun q : W ⟶ T'' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xba)) h0) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce xba).op.toLoc πba.op.toLoc
          (πba ≫ ce xba).op.toLoc rfl).hom.toNatTrans.app (pobj xba) ≫
        (𝒴.X.toSchPseudofunctor.map πba.op.toLoc).toFunctor.map (cα xba).hom ≫
        ((Cat.Hom.toNatIso (ψ.naturality πba.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov xba ⟶ A.U)) from ⟨⟨cs xba⟩⟩)).inv = 𝟙 _ := by
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_selfY, hYinvhomA,
        ← Functor.map_comp_assoc, Iso.inv_hom_id, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Iso.hom_inv_id_assoc, Category.id_comp, Category.comp_id]
    have hseg1full' : ((Cat.Hom.toNatIso (ψ.naturality πba.op.toLoc)).app ⟨⟨cs xba⟩⟩).hom ≫
        (𝒴.X.toSchPseudofunctor.map πba.op.toLoc).toFunctor.map (cα xba).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce xba).op.toLoc πba.op.toLoc
          (πba ≫ ce xba).op.toLoc rfl).inv.toNatTrans.app (pobj xba) ≫
        eqToHom (congrArg (fun q : W ⟶ T'' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xba)) h0.symm) ≫
        eqToHom (congrArg (fun q : W ⟶ T'' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xba)) h0) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce xba).op.toLoc πba.op.toLoc
          (πba ≫ ce xba).op.toLoc rfl).hom.toNatTrans.app (pobj xba) ≫
        (𝒴.X.toSchPseudofunctor.map πba.op.toLoc).toFunctor.map (cα xba).hom ≫
        ((Cat.Hom.toNatIso (ψ.naturality πba.op.toLoc)).app ⟨⟨cs xba⟩⟩).inv = 𝟙 _ :=
      hseg1full
    have hseg1fullA : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))}
        (h : ((schemeStack A.U).toSchPseudofunctor.map πba.op.toLoc ≫
            ψ.app (.mk (op W))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov xba ⟶ A.U)) from ⟨⟨cs xba⟩⟩) ⟶ Z),
        ((Cat.Hom.toNatIso (ψ.naturality πba.op.toLoc)).app ⟨⟨cs xba⟩⟩).hom ≫
          (𝒴.X.toSchPseudofunctor.map πba.op.toLoc).toFunctor.map (cα xba).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce xba).op.toLoc πba.op.toLoc
            (πba ≫ ce xba).op.toLoc rfl).inv.toNatTrans.app (pobj xba) ≫
          eqToHom (congrArg (fun q : W ⟶ T'' =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xba)) h0.symm) ≫
          eqToHom (congrArg (fun q : W ⟶ T'' =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xba)) h0) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce xba).op.toLoc πba.op.toLoc
            (πba ≫ ce xba).op.toLoc rfl).hom.toNatTrans.app (pobj xba) ≫
          (𝒴.X.toSchPseudofunctor.map πba.op.toLoc).toFunctor.map (cα xba).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality πba.op.toLoc)).app ⟨⟨cs xba⟩⟩).inv ≫ h = h := by
      intro Z h
      have h1 := congrArg (· ≫ h) hseg1full'
      simp only [Category.assoc] at h1 ⊢
      rw [h1, Category.id_comp]
    have hseg2full : ((Cat.Hom.toNatIso (ψ.naturality πxa.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov xa ⟶ A.U)) from ⟨⟨cs xa⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map πxa.op.toLoc).toFunctor.map (cα xa).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce xa).op.toLoc πxa.op.toLoc
          (πxa ≫ ce xa).op.toLoc rfl).inv.toNatTrans.app (pobj xa) ≫
        eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xa)) h1.symm) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (πba ≫ ce xba).op.toLoc
          ((πba ≫ ce xba) ≫ b).op.toLoc rfl).hom.toNatTrans.app (pobj xa) ≫
        eqToHom (congrArg (fun r : W ⟶ T'' =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj (pobj xa))) h0.symm) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' b.op.toLoc (π1 ≫ ce x1).op.toLoc
          ((π1 ≫ ce x1) ≫ b).op.toLoc rfl).inv.toNatTrans.app (pobj xa) ≫
        eqToHom (congrArg (fun r : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj xa)) hqb) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce xa).op.toLoc πxa.op.toLoc
          (πxa ≫ ce xa).op.toLoc rfl).hom.toNatTrans.app (pobj xa) ≫
        (𝒴.X.toSchPseudofunctor.map πxa.op.toLoc).toFunctor.map (cα xa).hom ≫
        ((Cat.Hom.toNatIso (ψ.naturality πxa.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov xa ⟶ A.U)) from ⟨⟨cs xa⟩⟩)).inv = 𝟙 _ := by
      simp only [Category.assoc, hseg1A, hYhominvA, eqToHom_trans_assoc, eqToHom_selfY,
        hYinvhomA, ← Functor.map_comp_assoc, Iso.inv_hom_id, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Iso.hom_inv_id_assoc, Category.id_comp, Category.comp_id]
    have hbeta : ∀ {T V' W' : Scheme.{u}} (e : V' ⟶ T)
        {y : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))} {s : V' ⟶ A.U}
        (αhom : (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj y ⟶
          (ψ.app (.mk (op V'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V' ⟶ A.U)) from ⟨⟨s⟩⟩))
        (f : W' ⟶ V'),
        atlasBetaHom A ψ e αhom f =
          (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
              rfl).hom.toNatTrans.app y ≫
            (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map αhom ≫
            ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (V' ⟶ A.U)) from ⟨⟨s⟩⟩)).inv := by
      intro T V' W' e y s αhom f
      exact atlasBetaHom_eq A ψ e αhom f
    simp (config := { zeta := false, zetaDelta := false }) only [Category.assoc, hbeta]
    simp only [hseg1full, hseg2full]
    simp (config := { zeta := false, zetaDelta := false }) only [Category.assoc,
      hbeta, hseg1A, hseg2A, hassocratA, hassocrat', hseg1, hseg2, hseg1full, hseg2full,
      hfoldba, hfold1, ← hxa, ← hxba, ← hx1,
      eqToHom_trans, eqToHom_trans_assoc, eqToHom_selfY,
      hYinvhomA, hYhominvA, ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
    try erw [hbeta]
    refine Eq.trans (b := (𝒴.X.toSchPseudofunctor.mapComp' (ce x1).op.toLoc π1.op.toLoc
          (π1 ≫ ce x1).op.toLoc rfl).hom.toNatTrans.app (pobj x1) ≫
        (𝒴.X.toSchPseudofunctor.map π1.op.toLoc).toFunctor.map (cα x1).hom ≫
        ((Cat.Hom.toNatIso (ψ.naturality π1.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x1 ⟶ A.U)) from ⟨⟨cs x1⟩⟩)).inv ≫
      (θ (atlasCompareIso A (cε x1) (cε xba) π1 πba
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl)).app x1).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T'' =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x1) h0) ≪≫
          (𝒳.X.toSchPseudofunctor.map (πba ≫ ce xba).op.toLoc).toFunctor.mapIso
            (@asIso _ _ _ _ ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc
              b.op.toLoc).hom.toNatTrans.app x) (IsGroupoid.all_isIso _)) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl)).app xba)))).hom ≫
      (θ (atlasCompareIso A (cε xba) (cε xa) πba πxa
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl)).app xba).symm ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              b.op.toLoc (πba ≫ ce xba).op.toLoc
              ((πba ≫ ce xba) ≫ b).op.toLoc rfl)).app xa).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T' =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj xa) h1) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce xa).op.toLoc πxa.op.toLoc (πxa ≫ ce xa).op.toLoc rfl)).app xa)))).hom ≫
      (θ (atlasCompareIso A (cε xa) (cε x) πxa πx
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce xa).op.toLoc πxa.op.toLoc (πxa ≫ ce xa).op.toLoc rfl)).app xa).symm ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              a.op.toLoc (πxa ≫ ce xa).op.toLoc
              ((πxa ≫ ce xa) ≫ a).op.toLoc rfl)).app x).symm ≪≫
          eqToIso (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h2) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc πx.op.toLoc (πx ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
      ((Cat.Hom.toNatIso (ψ.naturality πx.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map πx.op.toLoc).toFunctor.map (cα x).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc πx.op.toLoc
          (πx ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x) ≫
      eqToHom (congrArg (fun q : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) htot.symm) ≫
      (𝒴.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ ce x1).op.toLoc
        ((π1 ≫ ce x1) ≫ (b ≫ a)).op.toLoc rfl).hom.toNatTrans.app (pobj x) ≫
      (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.map
        ((𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app (pobj x))) ?_ ?_
    · have hK := atlasDescentNatCompKt A (cε x1) (cε xba) (cε xa) (cε x)
        π1 πba πxa πx h0 h1 h2 htot
      have hth : ∀ {Y₁ Y₂ Y₃ Y₄ : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))}
          (α : Y₁ ≅ Y₂) (β : Y₂ ≅ Y₃) (f : Y₃ ⟶ Y₄),
          α.hom ≫ β.hom ≫ f = (α ≪≫ β).hom ≫ f := by
        intro Y₁ Y₂ Y₃ Y₄ α β f
        rw [Iso.trans_hom, Category.assoc]
      conv_rhs => rw [hth, hth, ← hθcoc, ← hθcoc, Iso.trans_assoc]
      rw [hK]
      try rfl
    · exact ((congrArg (fun s => (𝒴.X.toSchPseudofunctor.mapComp' (ce x1).op.toLoc π1.op.toLoc
          (π1 ≫ ce x1).op.toLoc rfl).hom.toNatTrans.app (pobj x1) ≫
        (𝒴.X.toSchPseudofunctor.map π1.op.toLoc).toFunctor.map (cα x1).hom ≫
        ((Cat.Hom.toNatIso (ψ.naturality π1.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x1 ⟶ A.U)) from ⟨⟨cs x1⟩⟩)).inv ≫
        (θ (atlasCompareIso A (cε x1) (cε xba) π1 πba
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl)).app x1).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T'' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x1) h0) ≪≫
            (𝒳.X.toSchPseudofunctor.map (πba ≫ ce xba).op.toLoc).toFunctor.mapIso
              (@asIso _ _ _ _ ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc
                b.op.toLoc).hom.toNatTrans.app x) (IsGroupoid.all_isIso _)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl)).app xba)))).hom ≫ s)
        (hseg1fullA ((θ (atlasCompareIso A (cε xba) (cε xa) πba πxa
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl)).app xba).symm ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  b.op.toLoc (πba ≫ ce xba).op.toLoc
                  ((πba ≫ ce xba) ≫ b).op.toLoc rfl)).app xa).symm ≪≫
              eqToIso (congrArg (fun q : W ⟶ T' =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj xa) h1) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce xa).op.toLoc πxa.op.toLoc (πxa ≫ ce xa).op.toLoc rfl)).app xa)))).hom ≫
          (θ (atlasCompareIso A (cε xa) (cε x) πxa πx
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce xa).op.toLoc πxa.op.toLoc (πxa ≫ ce xa).op.toLoc rfl)).app xa).symm ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  a.op.toLoc (πxa ≫ ce xa).op.toLoc
                  ((πxa ≫ ce xa) ≫ a).op.toLoc rfl)).app x).symm ≪≫
              eqToIso (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h2) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc πx.op.toLoc (πx ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality πx.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map πx.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc πx.op.toLoc
              (πx ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) htot.symm) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (b ≫ a).op.toLoc (π1 ≫ ce x1).op.toLoc
            ((π1 ≫ ce x1) ≫ (b ≫ a)).op.toLoc rfl).hom.toNatTrans.app (pobj x) ≫
          (𝒴.X.toSchPseudofunctor.map (π1 ≫ ce x1).op.toLoc).toFunctor.map
            ((𝒴.X.toSchPseudofunctor.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app (pobj x))))).symm.trans
    ((congrArg (fun s => (𝒴.X.toSchPseudofunctor.mapComp' (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl).hom.toNatTrans.app (pobj x1) ≫ (𝒴.X.toSchPseudofunctor.map π1.op.toLoc).toFunctor.map (cα x1).hom ≫ ((Cat.Hom.toNatIso (ψ.naturality π1.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov x1 ⟶ A.U)) from ⟨⟨cs x1⟩⟩)).inv ≫ (θ (atlasCompareIso A (cε x1) (cε xba) π1 πba
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl)).app x1).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T'' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x1) h0) ≪≫
            (𝒳.X.toSchPseudofunctor.map (πba ≫ ce xba).op.toLoc).toFunctor.mapIso
              (@asIso _ _ _ _ ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc
                b.op.toLoc).hom.toNatTrans.app x) (IsGroupoid.all_isIso _)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl)).app xba)))).hom ≫ ((Cat.Hom.toNatIso (ψ.naturality πba.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov xba ⟶ A.U)) from ⟨⟨cs xba⟩⟩)).hom ≫ (𝒴.X.toSchPseudofunctor.map πba.op.toLoc).toFunctor.map (cα xba).inv ≫ s) (Category.assoc ((𝒴.X.toSchPseudofunctor.mapComp' (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl).inv.toNatTrans.app (pobj xba)) (eqToHom (congrArg (fun q : W ⟶ T'' => (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xba)) h0.symm)) _).symm).trans
    ((congrArg (fun s => (𝒴.X.toSchPseudofunctor.mapComp' (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl).hom.toNatTrans.app (pobj x1) ≫ (𝒴.X.toSchPseudofunctor.map π1.op.toLoc).toFunctor.map (cα x1).hom ≫ ((Cat.Hom.toNatIso (ψ.naturality π1.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov x1 ⟶ A.U)) from ⟨⟨cs x1⟩⟩)).inv ≫ (θ (atlasCompareIso A (cε x1) (cε xba) π1 πba
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl)).app x1).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T'' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x1) h0) ≪≫
            (𝒳.X.toSchPseudofunctor.map (πba ≫ ce xba).op.toLoc).toFunctor.mapIso
              (@asIso _ _ _ _ ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc
                b.op.toLoc).hom.toNatTrans.app x) (IsGroupoid.all_isIso _)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl)).app xba)))).hom ≫ ((Cat.Hom.toNatIso (ψ.naturality πba.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov xba ⟶ A.U)) from ⟨⟨cs xba⟩⟩)).hom ≫ s) (Category.assoc ((𝒴.X.toSchPseudofunctor.map πba.op.toLoc).toFunctor.map (cα xba).inv) ((𝒴.X.toSchPseudofunctor.mapComp' (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl).inv.toNatTrans.app (pobj xba) ≫ eqToHom (congrArg (fun q : W ⟶ T'' => (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xba)) h0.symm)) _).symm).trans
    ((congrArg (fun s => (𝒴.X.toSchPseudofunctor.mapComp' (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl).hom.toNatTrans.app (pobj x1) ≫ (𝒴.X.toSchPseudofunctor.map π1.op.toLoc).toFunctor.map (cα x1).hom ≫ ((Cat.Hom.toNatIso (ψ.naturality π1.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov x1 ⟶ A.U)) from ⟨⟨cs x1⟩⟩)).inv ≫ (θ (atlasCompareIso A (cε x1) (cε xba) π1 πba
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl)).app x1).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T'' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x1) h0) ≪≫
            (𝒳.X.toSchPseudofunctor.map (πba ≫ ce xba).op.toLoc).toFunctor.mapIso
              (@asIso _ _ _ _ ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc
                b.op.toLoc).hom.toNatTrans.app x) (IsGroupoid.all_isIso _)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl)).app xba)))).hom ≫ s) (Category.assoc (((Cat.Hom.toNatIso (ψ.naturality πba.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov xba ⟶ A.U)) from ⟨⟨cs xba⟩⟩)).hom) ((𝒴.X.toSchPseudofunctor.map πba.op.toLoc).toFunctor.map (cα xba).inv ≫ (𝒴.X.toSchPseudofunctor.mapComp' (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl).inv.toNatTrans.app (pobj xba) ≫ eqToHom (congrArg (fun q : W ⟶ T'' => (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xba)) h0.symm)) _).symm).trans
    ((congrArg (fun s => (𝒴.X.toSchPseudofunctor.mapComp' (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl).hom.toNatTrans.app (pobj x1) ≫ (𝒴.X.toSchPseudofunctor.map π1.op.toLoc).toFunctor.map (cα x1).hom ≫ ((Cat.Hom.toNatIso (ψ.naturality π1.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov x1 ⟶ A.U)) from ⟨⟨cs x1⟩⟩)).inv ≫ s) (Category.assoc ((θ (atlasCompareIso A (cε x1) (cε xba) π1 πba
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl)).app x1).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T'' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x1) h0) ≪≫
            (𝒳.X.toSchPseudofunctor.map (πba ≫ ce xba).op.toLoc).toFunctor.mapIso
              (@asIso _ _ _ _ ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc
                b.op.toLoc).hom.toNatTrans.app x) (IsGroupoid.all_isIso _)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl)).app xba)))).hom) (((Cat.Hom.toNatIso (ψ.naturality πba.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov xba ⟶ A.U)) from ⟨⟨cs xba⟩⟩)).hom ≫ (𝒴.X.toSchPseudofunctor.map πba.op.toLoc).toFunctor.map (cα xba).inv ≫ (𝒴.X.toSchPseudofunctor.mapComp' (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl).inv.toNatTrans.app (pobj xba) ≫ eqToHom (congrArg (fun q : W ⟶ T'' => (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xba)) h0.symm)) _).symm).trans
    ((congrArg (fun s => (𝒴.X.toSchPseudofunctor.mapComp' (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl).hom.toNatTrans.app (pobj x1) ≫ (𝒴.X.toSchPseudofunctor.map π1.op.toLoc).toFunctor.map (cα x1).hom ≫ s) (Category.assoc (((Cat.Hom.toNatIso (ψ.naturality π1.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov x1 ⟶ A.U)) from ⟨⟨cs x1⟩⟩)).inv) ((θ (atlasCompareIso A (cε x1) (cε xba) π1 πba
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl)).app x1).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T'' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x1) h0) ≪≫
            (𝒳.X.toSchPseudofunctor.map (πba ≫ ce xba).op.toLoc).toFunctor.mapIso
              (@asIso _ _ _ _ ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc
                b.op.toLoc).hom.toNatTrans.app x) (IsGroupoid.all_isIso _)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl)).app xba)))).hom ≫ ((Cat.Hom.toNatIso (ψ.naturality πba.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov xba ⟶ A.U)) from ⟨⟨cs xba⟩⟩)).hom ≫ (𝒴.X.toSchPseudofunctor.map πba.op.toLoc).toFunctor.map (cα xba).inv ≫ (𝒴.X.toSchPseudofunctor.mapComp' (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl).inv.toNatTrans.app (pobj xba) ≫ eqToHom (congrArg (fun q : W ⟶ T'' => (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xba)) h0.symm)) _).symm).trans
    ((congrArg (fun s => (𝒴.X.toSchPseudofunctor.mapComp' (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl).hom.toNatTrans.app (pobj x1) ≫ s) (Category.assoc ((𝒴.X.toSchPseudofunctor.map π1.op.toLoc).toFunctor.map (cα x1).hom) (((Cat.Hom.toNatIso (ψ.naturality π1.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov x1 ⟶ A.U)) from ⟨⟨cs x1⟩⟩)).inv ≫ (θ (atlasCompareIso A (cε x1) (cε xba) π1 πba
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl)).app x1).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T'' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x1) h0) ≪≫
            (𝒳.X.toSchPseudofunctor.map (πba ≫ ce xba).op.toLoc).toFunctor.mapIso
              (@asIso _ _ _ _ ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc
                b.op.toLoc).hom.toNatTrans.app x) (IsGroupoid.all_isIso _)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl)).app xba)))).hom ≫ ((Cat.Hom.toNatIso (ψ.naturality πba.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov xba ⟶ A.U)) from ⟨⟨cs xba⟩⟩)).hom ≫ (𝒴.X.toSchPseudofunctor.map πba.op.toLoc).toFunctor.map (cα xba).inv ≫ (𝒴.X.toSchPseudofunctor.mapComp' (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl).inv.toNatTrans.app (pobj xba) ≫ eqToHom (congrArg (fun q : W ⟶ T'' => (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xba)) h0.symm)) _).symm).trans
    (Category.assoc ((𝒴.X.toSchPseudofunctor.mapComp' (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl).hom.toNatTrans.app (pobj x1)) ((𝒴.X.toSchPseudofunctor.map π1.op.toLoc).toFunctor.map (cα x1).hom ≫ ((Cat.Hom.toNatIso (ψ.naturality π1.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov x1 ⟶ A.U)) from ⟨⟨cs x1⟩⟩)).inv ≫ (θ (atlasCompareIso A (cε x1) (cε xba) π1 πba
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x1).op.toLoc π1.op.toLoc (π1 ≫ ce x1).op.toLoc rfl)).app x1).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T'' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x1) h0) ≪≫
            (𝒳.X.toSchPseudofunctor.map (πba ≫ ce xba).op.toLoc).toFunctor.mapIso
              (@asIso _ _ _ _ ((𝒳.X.toSchPseudofunctor.mapComp a.op.toLoc
                b.op.toLoc).hom.toNatTrans.app x) (IsGroupoid.all_isIso _)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl)).app xba)))).hom ≫ ((Cat.Hom.toNatIso (ψ.naturality πba.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov xba ⟶ A.U)) from ⟨⟨cs xba⟩⟩)).hom ≫ (𝒴.X.toSchPseudofunctor.map πba.op.toLoc).toFunctor.map (cα xba).inv ≫ (𝒴.X.toSchPseudofunctor.mapComp' (ce xba).op.toLoc πba.op.toLoc (πba ≫ ce xba).op.toLoc rfl).inv.toNatTrans.app (pobj xba) ≫ eqToHom (congrArg (fun q : W ⟶ T'' => (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj xba)) h0.symm)) _).symm)))))))
  exact hinj hpull

end HodgeAtoms.Stack.StacksBridge
