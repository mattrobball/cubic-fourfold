module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w


/-- Pullback of the first pulled-back descent identification in
`def.stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback` along `v`:
conjugating the pullback of `atlasBetaHom ... π₁` by the composition comparison of `𝒴` and
by the `ψ`-naturality component along `v` (followed by the transport identifying the two
atlas points over `W`) gives the transport of `atlasBetaHom ... (v ≫ π₁)` along `gf`. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback_beta"]
theorem atlasDescentBeta_pullback {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (pobj : ∀ ⦃T : Scheme.{u}⦄,
      𝒳.X.toSchPseudofunctor.obj (.mk (op T)) →
      𝒴.X.toSchPseudofunctor.obj (.mk (op T)))
    (cov : ∀ ⦃T : Scheme.{u}⦄,
      𝒳.X.toSchPseudofunctor.obj (.mk (op T)) → Scheme.{u})
    (ce : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      cov x ⟶ T)
    (cs : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      cov x ⟶ A.U)
    (cα : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      (𝒴.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj (pobj x) ≅
        (ψ.app (.mk (op (cov x)))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))
    {T : Scheme.{u}} {x₁ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
    {W₀ W : Scheme.{u}} (v : W ⟶ W₀) (π₁ : W₀ ⟶ cov x₁)
    {gf : W ⟶ T} (hgf₁ : v ≫ (π₁ ≫ ce x₁) = gf)
    (ptEq : ((schemeStack A.U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) =
      ((schemeStack A.U).toSchPseudofunctor.map (v ≫ π₁).op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) :
    (𝒴.X.toSchPseudofunctor.mapComp' (π₁ ≫ ce x₁).op.toLoc v.op.toLoc
          gf.op.toLoc (congrArg Quiver.Hom.toLoc (congrArg Opposite.op hgf₁))).hom.toNatTrans.app (pobj x₁) ≫
        (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          (atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁) ≫
        ((Cat.Hom.toNatIso (ψ.naturality v.op.toLoc)).app
          (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩))).inv ≫
        eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq) =
      eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₁))
        (hgf₁.symm.trans (Category.assoc v π₁ (ce x₁)).symm)) ≫
        atlasBetaHom A ψ (ce x₁) (cα x₁).hom (v ≫ π₁) := by
  have h02 : (ce x₁).op.toLoc ≫ π₁.op.toLoc = (π₁ ≫ ce x₁).op.toLoc := rfl
  have h13 : π₁.op.toLoc ≫ v.op.toLoc = (v ≫ π₁).op.toLoc := rfl
  have hf13 : (ce x₁).op.toLoc ≫ (v ≫ π₁).op.toLoc = ((v ≫ π₁) ≫ ce x₁).op.toLoc := rfl
  have hf02 : (π₁ ≫ ce x₁).op.toLoc ≫ v.op.toLoc = ((v ≫ π₁) ≫ ce x₁).op.toLoc := by
    rw [← Quiver.Hom.comp_toLoc, ← op_comp, Category.assoc]
  have hgfB : (π₁ ≫ ce x₁).op.toLoc ≫ v.op.toLoc = gf.op.toLoc := by
    rw [← Quiver.Hom.comp_toLoc, ← op_comp, hgf₁]
  have h013 : (𝒴.X.toSchPseudofunctor.mapComp' (ce x₁).op.toLoc (v ≫ π₁).op.toLoc
        ((v ≫ π₁) ≫ ce x₁).op.toLoc hf13).hom.toNatTrans.app (pobj x₁) =
      (𝒴.X.toSchPseudofunctor.mapComp' (π₁ ≫ ce x₁).op.toLoc v.op.toLoc
        ((v ≫ π₁) ≫ ce x₁).op.toLoc hf02).hom.toNatTrans.app (pobj x₁) ≫
        (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.mapComp' (ce x₁).op.toLoc π₁.op.toLoc
            (π₁ ≫ ce x₁).op.toLoc h02).hom.toNatTrans.app (pobj x₁)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc (v ≫ π₁).op.toLoc
          h13).inv.toNatTrans.app
          ((𝒴.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj (pobj x₁)) := by
    exact Pseudofunctor.mapComp'₀₁₃_hom_app 𝒴.X.toSchPseudofunctor
      (ce x₁).op.toLoc π₁.op.toLoc v.op.toLoc (π₁ ≫ ce x₁).op.toLoc (v ≫ π₁).op.toLoc
      ((v ≫ π₁) ≫ ce x₁).op.toLoc h02 h13 hf13 (pobj x₁)
  have hhead : (𝒴.X.toSchPseudofunctor.mapComp' (π₁ ≫ ce x₁).op.toLoc v.op.toLoc
        gf.op.toLoc hgfB).hom.toNatTrans.app (pobj x₁) =
      eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₁))
        (hgf₁.symm.trans (Category.assoc v π₁ (ce x₁)).symm)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (π₁ ≫ ce x₁).op.toLoc v.op.toLoc
          ((v ≫ π₁) ≫ ce x₁).op.toLoc hf02).hom.toNatTrans.app (pobj x₁) := by
    have e1 := congrArg (fun t => t.toNatTrans.app (pobj x₁))
      (Stacks.CategoryTheory.Pseudofunctor.mapComp'_hom_eq 𝒴.X.toSchPseudofunctor (π₁ ≫ ce x₁).op.toLoc
        v.op.toLoc gf.op.toLoc hgfB)
    have e2 := congrArg (fun t => t.toNatTrans.app (pobj x₁))
      (Stacks.CategoryTheory.Pseudofunctor.mapComp'_hom_eq 𝒴.X.toSchPseudofunctor (π₁ ≫ ce x₁).op.toLoc
        v.op.toLoc ((v ≫ π₁) ≫ ce x₁).op.toLoc hf02)
    simp only [Cat.Hom₂.comp_app, Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app] at e1 e2
    rw [e1, e2]
    simp only [← Category.assoc, eqToHom_trans]
  have hnA : (𝒴.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc (v ≫ π₁).op.toLoc
        h13).inv.toNatTrans.app
        ((𝒴.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj (pobj x₁)) ≫
        (𝒴.X.toSchPseudofunctor.map (v ≫ π₁).op.toLoc).toFunctor.map (cα x₁).hom =
      (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
        ((𝒴.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map (cα x₁).hom) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc (v ≫ π₁).op.toLoc
          h13).inv.toNatTrans.app
          ((ψ.app (.mk (op (cov x₁)))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) := by
    have hnat := Pseudofunctor.mapComp'_hom_naturality 𝒴.X.toSchPseudofunctor
      π₁.op.toLoc v.op.toLoc (v ≫ π₁).op.toLoc h13 (cα x₁).hom
    rw [← cancel_epi ((𝒴.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
      (v ≫ π₁).op.toLoc h13).hom.toNatTrans.app
      ((𝒴.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj (pobj x₁)))]
    simp only [← Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp]
    rw [← hnat, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app,
      Category.comp_id]
  have hinv : ∀ {A₁ A₂ : Scheme.{u}} (f : A₁ ⟶ A₂)
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op A₂))),
      ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a).inv =
        (ψ.naturality f.op.toLoc).inv.toNatTrans.app a := fun f a => rfl
  have hψ : (ψ.naturality (v ≫ π₁).op.toLoc).inv.toNatTrans.app
        (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩) =
      (𝒴.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc (v ≫ π₁).op.toLoc
        h13).hom.toNatTrans.app
        ((ψ.app (.mk (op (cov x₁)))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) ≫
        (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          ((ψ.naturality π₁.op.toLoc).inv.toNatTrans.app
            (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) ≫
        (ψ.naturality v.op.toLoc).inv.toNatTrans.app
          (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) ≫
        (ψ.app (.mk (op W))).toFunctor.map
          (((schemeStack A.U).toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
            (v ≫ π₁).op.toLoc h13).inv.toNatTrans.app
            (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) := by
    exact Pseudofunctor.StrongTrans.naturality_comp'_inv_app ψ π₁.op.toLoc v.op.toLoc
      (v ≫ π₁).op.toLoc h13
      (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)
  have hdisc : (ψ.app (.mk (op W))).toFunctor.map
        (((schemeStack A.U).toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
          (v ≫ π₁).op.toLoc h13).inv.toNatTrans.app
          (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) =
      eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq) := by
    have key : ∀ {X Y : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op W))}
        (h : X = Y) (φ : X ⟶ Y),
        (ψ.app (.mk (op W))).toFunctor.map φ =
          eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) h) := by
      intro X Y h φ
      cases h
      have hφ : φ = eqToHom (rfl : X = X) := rfl
      rw [hφ]
      simp
    exact key ptEq _
  have hψtail : (𝒴.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
        (v ≫ π₁).op.toLoc h13).inv.toNatTrans.app
        ((ψ.app (.mk (op (cov x₁)))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) ≫
        ((Cat.Hom.toNatIso (ψ.naturality (v ≫ π₁).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)).inv =
      (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (ψ.naturality π₁.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)).inv) ≫
        (ψ.naturality v.op.toLoc).inv.toNatTrans.app
          (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) ≫
        eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq) := by
    show (𝒴.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc
        (v ≫ π₁).op.toLoc h13).inv.toNatTrans.app
        ((ψ.app (.mk (op (cov x₁)))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) ≫
        (ψ.naturality (v ≫ π₁).op.toLoc).inv.toNatTrans.app
          (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩) =
      (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
        ((ψ.naturality π₁.op.toLoc).inv.toNatTrans.app
          (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) ≫
        (ψ.naturality v.op.toLoc).inv.toNatTrans.app
          (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) ≫
        eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq)
    rw [hψ]
    simp only [Cat.Hom.inv_hom_id_toNatTrans_app_assoc, hdisc]
  have hnA' : (𝒴.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc (v ≫ π₁).op.toLoc
        h13).inv.toNatTrans.app
        ((𝒴.X.toSchPseudofunctor.map (ce x₁).op.toLoc).toFunctor.obj (pobj x₁)) ≫
        (𝒴.X.toSchPseudofunctor.map (v ≫ π₁).op.toLoc).toFunctor.map (cα x₁).hom ≫
        ((Cat.Hom.toNatIso (ψ.naturality (v ≫ π₁).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)).inv =
      (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
        ((𝒴.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map (cα x₁).hom) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' π₁.op.toLoc v.op.toLoc (v ≫ π₁).op.toLoc
          h13).inv.toNatTrans.app
          ((ψ.app (.mk (op (cov x₁)))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)) ≫
        ((Cat.Hom.toNatIso (ψ.naturality (v ≫ π₁).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x₁ ⟶ A.U)) from ⟨⟨cs x₁⟩⟩)).inv := by
    rw [← Category.assoc, ← Category.assoc, hnA]
  simp only [atlasBetaHom_eq, hinv, Functor.map_comp, Category.assoc]
  rw [hhead, h013]
  simp only [Category.assoc]
  rw [hnA', hψtail]

end HodgeAtoms.Stack.StacksBridge
