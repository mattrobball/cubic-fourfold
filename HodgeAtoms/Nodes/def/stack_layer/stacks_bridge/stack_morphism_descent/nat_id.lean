module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsSubcategorySheaf

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w



/-- Identity coherence for the naturality components of atlas descent. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.trans_data`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.nat_id"]
theorem atlasDescentNatId {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
    ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      ζ (𝟙 T) x ≫
        (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x) =
      pmap ((𝒳.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app x) := by
  intro T x
  let W : Scheme.{u} := Limits.pullback (ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (ce x)
  let π₁ : W ⟶ cov ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x) := Limits.pullback.fst (ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (ce x)
  let π₂ : W ⟶ cov x := Limits.pullback.snd (ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (ce x)
  have hW : π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x) = π₂ ≫ ce x := Limits.pullback.condition
  have hWζ : (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) ≫ 𝟙 T = π₂ ≫ ce x := by simpa using hW
  haveI : Etale (ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) := (hdata ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).1
  haveI : Surjective (ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) := (hdata ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).2.1
  haveI : Etale (ce x) := (hdata x).1
  haveI : Surjective (ce x) := (hdata x).2.1
  have h1 : (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map (ζ (𝟙 T) x) = _ :=
    hζ (𝟙 T) x π₁ π₂ hWζ
  have h2 : (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
        (pmap ((𝒳.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app x)) = _ :=
    @hpmap T ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x) x ((𝒳.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app x) W π₁ π₂ hW
  have key : (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map (ζ (𝟙 T) x) ≫
        (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x))
      = (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
        (pmap ((𝒳.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app x)) := by
    rw [h1, h2]
    simp only [Category.assoc]
    have hqid : (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) ≫ 𝟙 T = π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x) := rfl
    have hcomm : ∀ {q q' : W ⟶ T} (h : q = q') (φ : ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x) ⟶ x),
        (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map φ ≫
            eqToHom (congrArg (fun r : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) h)
          = eqToHom (congrArg (fun r : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) h) ≫
            (𝒳.X.toSchPseudofunctor.map q'.op.toLoc).toFunctor.map φ := by
      intro q q' h φ
      cases h
      rw [show eqToHom (congrArg (fun r : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) rfl) = 𝟙 _ from
            eqToHom_refl _ _,
        show eqToHom (congrArg (fun r : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
                ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) rfl) = 𝟙 _ from
            eqToHom_refl _ _,
        Category.comp_id, Category.id_comp]
    have hinv : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (𝟙 T).op.toLoc
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) ≫ 𝟙 T).op.toLoc rfl)).app x).inv
        = (𝒳.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
          ((𝒳.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app x) :=
      Pseudofunctor.mapComp'_id_comp_inv_app 𝒳.X.toSchPseudofunctor (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc x
    have hmid0 : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (𝟙 T).op.toLoc
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) ≫ 𝟙 T).op.toLoc rfl)).app x).inv ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hWζ)
        = eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) hW) ≫
          (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x).op.toLoc).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app x) := by
      rw [hinv]
      exact hcomm ((Category.comp_id (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x))).trans hWζ) _
    have hmid : ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (𝟙 T).op.toLoc
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) ≫ 𝟙 T).op.toLoc rfl)).app x).inv ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hWζ) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
            (π₂ ≫ ce x).op.toLoc rfl)).app x).hom
        = eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) hW) ≫
          (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x).op.toLoc).toFunctor.map
            ((𝒳.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app x) ≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
            (π₂ ≫ ce x).op.toLoc rfl)).app x).hom := by
      rw [← Category.assoc, hmid0, Category.assoc]
    have hmapId : (𝒴.X.toSchPseudofunctor.mapId' (𝟙 T).op.toLoc
          (Quiver.Hom.id_toLoc (op T))).hom.toNatTrans.app (pobj x)
        = (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x) :=
      congrArg (fun α => α.hom.toNatTrans.app (pobj x))
        (Pseudofunctor.mapId'_eq_mapId 𝒴.X.toSchPseudofunctor (LocallyDiscrete.mk (op T)))
    have hlu := Pseudofunctor.mapComp'_hom_app_comp_map_mapId'_hom_app
      𝒴.X.toSchPseudofunctor (𝟙 T).op.toLoc (Quiver.Hom.id_toLoc (op T))
      (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc (by simp) (pobj x)
    rw [hmapId] at hlu
    have h1' : (𝒴.X.toSchPseudofunctor.mapComp' (𝟙 T).op.toLoc
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) ≫ 𝟙 T).op.toLoc rfl).hom.toNatTrans.app (pobj x) ≫
        (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)) = 𝟙 _ := hlu
    have htail : eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hWζ.symm) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (𝟙 T).op.toLoc
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) ≫ 𝟙 T).op.toLoc rfl).hom.toNatTrans.app (pobj x) ≫
          (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
            ((𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x))
        = eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW.symm) := by
      refine Eq.trans (congrArg (fun m => _ ≫ m) h1') ?_
      exact (Category.comp_id _).trans rfl
    rw [htail]
    congr 1
    congr 1
    congr 1
    congr 1
    congr 1
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Functor.mapIso_hom]
    rw [hmid]
    congr 1
  haveI : 𝒴.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := 𝒴.X.isStack
  have hP : Presieve.IsSheaf (Scheme.fppfTopology.over T)
      (𝒴.X.toSchPseudofunctor.presheafHom (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x)) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (Pseudofunctor.IsPrestack.isSheaf Scheme.fppfTopology (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x))
  have hcov : Sieve.ofArrows (fun _ : PUnit.{1} => W) (fun _ => π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) ∈
      Scheme.fppfTopology T := by
    haveI : Etale (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) := inferInstance
    haveI : Surjective (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) := inferInstance
    simpa [Sieve.ofArrows, Presieve.ofArrows_pUnit] using
      Precoverage.generate_mem_toGrothendieck
        (Scheme.Hom.singleton_mem_fppfPrecoverage (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)))
  let g₀ : Over.mk (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) ⟶ Over.mk (𝟙 T) :=
    Over.homMk (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (Category.comp_id _)
  have hsh : Presieve.IsSheafFor (𝒴.X.toSchPseudofunctor.presheafHom (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x))
      (Presieve.ofArrows (fun _ : PUnit.{1} => Over.mk (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x))) (fun _ => g₀)) :=
    hP.isSheafFor_ofArrows_over _ (by exact hcov)
  have hmapcomp : (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
        (ζ (𝟙 T) x ≫ (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x))
      = (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map (ζ (𝟙 T) x) ≫
        (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)) :=
    (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map_comp _ _
  have hloc : (ConcreteCategory.hom
        ((𝒴.X.toSchPseudofunctor.presheafHom (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x)).map g₀.op))
        (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv
          (ζ (𝟙 T) x ≫ (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)))
      = (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map (ζ (𝟙 T) x) ≫
        (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)) := by
    rw [Pseudofunctor.presheafHom_map_presheafHomObjHomEquiv]
    exact hmapcomp
  obtain ⟨t, ht, huniq⟩ := Stacks.AlgebraicGeometry.ExtendingFunctors.existsUnique_section_of_isSheafFor_ofArrows
    (fun _ : PUnit.{1} => Over.mk (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x))) (fun _ => g₀) hsh
    (fun _ => (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map (ζ (𝟙 T) x) ≫
      (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
        ((𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)))
    (by
      intro j j' A a b _hab
      have keya : (ConcreteCategory.hom
            ((𝒴.X.toSchPseudofunctor.presheafHom (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x)).map a.op))
            ((𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map (ζ (𝟙 T) x) ≫
              (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
                ((𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)))
          = (𝒴.X.toSchPseudofunctor.map A.hom.op.toLoc).toFunctor.map
            (ζ (𝟙 T) x ≫ (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)) := by
        calc (ConcreteCategory.hom
              ((𝒴.X.toSchPseudofunctor.presheafHom (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x)).map a.op))
              ((𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map (ζ (𝟙 T) x) ≫
                (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
                  ((𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)))
            = (ConcreteCategory.hom
                ((𝒴.X.toSchPseudofunctor.presheafHom (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x)).map a.op))
                ((ConcreteCategory.hom
                  ((𝒴.X.toSchPseudofunctor.presheafHom (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x)).map g₀.op))
                  (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv
                    (ζ (𝟙 T) x ≫
                      (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)))) :=
              congrArg _ hloc.symm
          _ = (ConcreteCategory.hom
                ((𝒴.X.toSchPseudofunctor.presheafHom (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x)).map (a ≫ g₀).op))
                (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv
                  (ζ (𝟙 T) x ≫
                    (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x))) := by
              simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
          _ = (𝒴.X.toSchPseudofunctor.map A.hom.op.toLoc).toFunctor.map
                (ζ (𝟙 T) x ≫
                  (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)) :=
              Pseudofunctor.presheafHom_map_presheafHomObjHomEquiv _ _ _
      have keyb : (ConcreteCategory.hom
            ((𝒴.X.toSchPseudofunctor.presheafHom (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x)).map b.op))
            ((𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map (ζ (𝟙 T) x) ≫
              (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
                ((𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)))
          = (𝒴.X.toSchPseudofunctor.map A.hom.op.toLoc).toFunctor.map
            (ζ (𝟙 T) x ≫ (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)) := by
        calc (ConcreteCategory.hom
              ((𝒴.X.toSchPseudofunctor.presheafHom (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x)).map b.op))
              ((𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map (ζ (𝟙 T) x) ≫
                (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
                  ((𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)))
            = (ConcreteCategory.hom
                ((𝒴.X.toSchPseudofunctor.presheafHom (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x)).map b.op))
                ((ConcreteCategory.hom
                  ((𝒴.X.toSchPseudofunctor.presheafHom (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x)).map g₀.op))
                  (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv
                    (ζ (𝟙 T) x ≫
                      (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)))) :=
              congrArg _ hloc.symm
          _ = (ConcreteCategory.hom
                ((𝒴.X.toSchPseudofunctor.presheafHom (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x)).map (b ≫ g₀).op))
                (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv
                  (ζ (𝟙 T) x ≫
                    (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x))) := by
              simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
          _ = (𝒴.X.toSchPseudofunctor.map A.hom.op.toLoc).toFunctor.map
                (ζ (𝟙 T) x ≫
                  (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)) :=
              Pseudofunctor.presheafHom_map_presheafHomObjHomEquiv _ _ _
      exact keya.trans keyb.symm)
  have ht1 : ∀ j : PUnit.{1}, (ConcreteCategory.hom
        ((𝒴.X.toSchPseudofunctor.presheafHom (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x)).map g₀.op))
        (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv
          (ζ (𝟙 T) x ≫ (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)))
      = (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map (ζ (𝟙 T) x) ≫
        (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)) := fun _ => hloc
  have ht2 : ∀ j : PUnit.{1}, (ConcreteCategory.hom
        ((𝒴.X.toSchPseudofunctor.presheafHom (pobj ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)) (pobj x)).map g₀.op))
        (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv
          (pmap ((𝒳.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app x)))
      = (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map (ζ (𝟙 T) x) ≫
        (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app (pobj x)) := by
    intro j
    rw [Pseudofunctor.presheafHom_map_presheafHomObjHomEquiv]
    exact key.symm
  have e1 := huniq _ ht1
  have e2 := huniq _ ht2
  exact 𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv.injective (e1.trans e2.symm)

end HodgeAtoms.Stack.StacksBridge
