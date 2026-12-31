module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback_beta
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w


/-- Pullback of the inverse pulled-back descent identification in
`def.stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback` along `v`: the inverse
transport along `ptEq` (from the `ψ`-value at the atlas point pulled back along `v ≫ π₂` to the
one pulled back along `v` then `π₂`), the `ψ`-naturality component along `v` in the hom direction,
the pullback along `v` of the inverse identification for `π₂` (the inverse, at `cα x₂`, of the
pulled-back descent identification `atlasBetaHom ... π₂` of
`def.stack_layer.stacks_bridge.stack_morphism_descent.beta_hom`), the inverse composition
comparison of `𝒴`, and the reverse transport along the associativity of `v`, `π₂` and `ce x₂`
(from the pullback along `v ≫ (π₂ ≫ ce x₂)` to the one along `(v ≫ π₂) ≫ ce x₂`) give the
inverse identification for `v ≫ π₂`. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback_inv"]
theorem atlasDescentInv_pullback {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
    {T : Scheme.{u}} {x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
    {W₀ W : Scheme.{u}} (v : W ⟶ W₀) (π₂ : W₀ ⟶ cov x₂)
    (ptEq : ((schemeStack A.U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)) =
      ((schemeStack A.U).toSchPseudofunctor.map (v ≫ π₂).op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)) :
    eqToHom (congrArg (fun a => (ψ.app (.mk (op W))).toFunctor.obj a) ptEq).symm ≫
        ((Cat.Hom.toNatIso (ψ.naturality v.op.toLoc)).app
          (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩))).hom ≫
        (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
          (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (π₂ ≫ ce x₂).op.toLoc v.op.toLoc
          (v ≫ (π₂ ≫ ce x₂)).op.toLoc rfl).inv.toNatTrans.app (pobj x₂) ≫
        eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂))
          (Category.assoc v π₂ (ce x₂)).symm) =
      (((Cat.Hom.toNatIso (ψ.naturality (v ≫ π₂).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map (v ≫ π₂).op.toLoc).toFunctor.map (cα x₂).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc (v ≫ π₂).op.toLoc
            ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) := by
  have hb2r : atlasBetaHom A ψ (ce x₂) (cα x₂).hom (v ≫ π₂) ≫
        (((Cat.Hom.toNatIso (ψ.naturality (v ≫ π₂).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map (v ≫ π₂).op.toLoc).toFunctor.map (cα x₂).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc (v ≫ π₂).op.toLoc
            ((v ≫ π₂) ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) = 𝟙 _ := by
    simp [atlasBetaHom_eq]
  have hb1l : (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
            (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
        atlasBetaHom A ψ (ce x₂) (cα x₂).hom π₂ = 𝟙 _ := by
    simp [atlasBetaHom_eq]
  have key : ∀ {a b : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))} (x : a ⟶ b)
      (f : b ⟶ a) (y : a ⟶ b), x ≫ f = 𝟙 a → f ≫ y = 𝟙 b → x = y := by
    intro a b x f y hxf hfy
    calc x = x ≫ 𝟙 b := (Category.comp_id x).symm
      _ = x ≫ (f ≫ y) := by rw [hfy]
      _ = (x ≫ f) ≫ y := (Category.assoc x f y).symm
      _ = 𝟙 a ≫ y := by rw [hxf]
      _ = y := Category.id_comp y
  have HB := atlasDescentBeta_pullback A ψ pobj cov ce cs cα v π₂
    (gf := v ≫ (π₂ ≫ ce x₂)) rfl ptEq
  have eqToHom_self : ∀ {W : Scheme.{u}}
      {Y : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))} (h : Y = Y), eqToHom h = 𝟙 Y := by
    intro W Y h
    cases h
    rfl
  refine key _ (atlasBetaHom A ψ (ce x₂) (cα x₂).hom (v ≫ π₂)) _ ?_ hb2r
  simp only [Category.assoc]
  rw [← HB]
  simp only [Cat.Hom.inv_hom_id_toNatTrans_app_assoc,
    ← Functor.map_comp_assoc, hb1l]
  rw [CategoryTheory.Functor.map_id
    ((𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor)
    (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc ≫ ψ.app (.mk (op W₀))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩))]
  have hfin : ∀ {a b c : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))} (e : a ⟶ b)
      (h : b ⟶ c) (i : c ⟶ b) (e' : b ⟶ a), h ≫ i = 𝟙 b → e ≫ e' = 𝟙 a →
      e ≫ h ≫ 𝟙 c ≫ i ≫ e' = 𝟙 a := by
    intro a b c e h i e' hhi hea
    calc e ≫ h ≫ 𝟙 c ≫ i ≫ e' = e ≫ (h ≫ i) ≫ e' := by
          simp only [Category.id_comp, Category.assoc]
      _ = e ≫ 𝟙 b ≫ e' := by rw [hhi]
      _ = e ≫ e' := by simp only [Category.id_comp]
      _ = 𝟙 a := hea
  refine hfin _ _ _ _ ?_ ?_
  · exact Iso.hom_inv_id _
  · rw [eqToHom_trans]
    exact eqToHom_self _

end HodgeAtoms.Stack.StacksBridge
