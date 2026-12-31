module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback_beta
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.map_data_pullback_inv
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.nat_component_pullback_theta
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.nat_component_pullback_eqcomp

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Pullback stability of the composite defining the naturality component in
`def.stack_layer.stacks_bridge.stack_morphism_descent.nat_component`: pulling the composite
back along `v` (with the two cover maps composed with `v`) gives the same composite for the
composed cover maps, up to the transports along the factorisations through `T'`. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.nat_component`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.nat_component_pullback"]
theorem atlasDescentNatComponent_pullback {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
    {T' T : Scheme.{u}} (a : T' ⟶ T)
        (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)))
        {W₀ W : Scheme.{u}} (v : W ⟶ W₀)
        (π₁ : W₀ ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (π₂ : W₀ ⟶ cov x)
        (hW₀ : (π₁ ≫ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) ≫ a = π₂ ≫ ce x)
        {gf : W ⟶ T'} (hgf₁ : v ≫ (π₁ ≫ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) = gf)
        (hgf₂ : v ≫ (π₁ ≫ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))) = gf) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (                    atlasBetaHom A ψ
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
                eqToIso (congrArg (fun q : W₀ ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW₀) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
            (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
                (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
            eqToHom (congrArg (fun q : W₀ ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW₀.symm) ≫
            (𝒴.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl).hom.toNatTrans.app (pobj x))
        v gf gf hgf₁ hgf₂ =
      eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)))
        (hgf₁.symm.trans (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm)) ≫
      (                    atlasBetaHom A ψ
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
              (cα ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom (v ≫ π₁) ≫
            (θ (atlasCompareIso A
              (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) (v ≫ π₁) (v ≫ π₂)
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  (v ≫ π₁).op.toLoc
                  ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  rfl)).app
                    ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  a.op.toLoc
                  ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                  (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                    a).op.toLoc rfl)).app x).symm ≪≫
                eqToIso (congrArg (fun q : W ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
                (show ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a =
                    (v ≫ π₂) ≫ ce x from by
                  simp only [Category.assoc]
                  rw [← Category.assoc π₁
                    (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a, hW₀])) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
            (((Cat.Hom.toNatIso (ψ.naturality (v ≫ π₂).op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map (v ≫ π₂).op.toLoc).toFunctor.map (cα x).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc (v ≫ π₂).op.toLoc
                ((v ≫ π₂) ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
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
                a).op.toLoc rfl).hom.toNatTrans.app (pobj x)) ≫
      eqToHom (congrArg (fun q : W ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)))
        ((Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).trans hgf₂)) := by
  have eqToHom_self : ∀ {W : Scheme.{u}}
      {Y : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))} (h : Y = Y), eqToHom h = 𝟙 Y := by
    intro W Y h
    cases h
    rfl
  have ptEq₁ : ((schemeStack A.U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
          (show ULift.{u + 1}
            (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U))
            from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩)) =
      ((schemeStack A.U).toSchPseudofunctor.map (v ≫ π₁).op.toLoc).toFunctor.obj
        (show ULift.{u + 1}
          (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U))
          from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩) := by
    exact ULift.ext (Discrete.ext
      (Category.assoc v π₁
        (cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm)
  have ptEq₂ : ((schemeStack A.U).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) =
      ((schemeStack A.U).toSchPseudofunctor.map (v ≫ π₂).op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩) := by
    exact ULift.ext (Discrete.ext (Category.assoc v π₂ (cs x)).symm)
  have hB := atlasDescentBeta_pullback A ψ pobj cov ce cs cα v π₁ hgf₁ ptEq₁
  have hΘ := atlasDescentNatTheta_pullback A ψ θ hθnat hθcoc cov ce cs cε a x v π₁ π₂ hW₀
    ptEq₁ ptEq₂
  have hI := atlasDescentInv_pullback A ψ pobj cov ce cs cα v π₂ ptEq₂
  have hEC := atlasDescentNatEqComp_pullback pobj cov ce a x v π₁ π₂ hW₀ hgf₁ hgf₂
  calc Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (atlasBetaHom A ψ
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
                eqToIso (congrArg (fun q : W₀ ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW₀) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
            (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
                (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
            eqToHom (congrArg (fun q : W₀ ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW₀.symm) ≫
            (𝒴.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl).hom.toNatTrans.app (pobj x))
          v gf gf hgf₁ hgf₂ =
        ((𝒴.X.toSchPseudofunctor.mapComp'
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            v.op.toLoc gf.op.toLoc
            (congrArg Quiver.Hom.toLoc (congrArg Opposite.op hgf₁))).hom.toNatTrans.app
          (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
          (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (atlasBetaHom A ψ
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
              (cα ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom π₁) ≫
          ((Cat.Hom.toNatIso (ψ.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
              (show ULift.{u + 1}
                (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U))
                from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))).inv ≫
          eqToHom (congrArg (fun a_ => (ψ.app (.mk (op W))).toFunctor.obj a_) ptEq₁)) ≫
        (eqToHom (congrArg (fun a_ => (ψ.app (.mk (op W))).toFunctor.obj a_) ptEq₁).symm ≫
          ((Cat.Hom.toNatIso (ψ.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₁.op.toLoc).toFunctor.obj
              (show ULift.{u + 1}
                (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U))
                from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩))).hom ≫
          (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            ((θ (atlasCompareIso A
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
                eqToIso (congrArg (fun q : W₀ ⟶ T =>
                  (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW₀) ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x)))).hom) ≫
          ((Cat.Hom.toNatIso (ψ.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).inv ≫
          eqToHom (congrArg (fun a_ => (ψ.app (.mk (op W))).toFunctor.obj a_) ptEq₂)) ≫
        (eqToHom (congrArg (fun a_ => (ψ.app (.mk (op W))).toFunctor.obj a_) ptEq₂).symm ≫
          ((Cat.Hom.toNatIso (ψ.naturality v.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map π₂.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).hom ≫
          (𝒴.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
              (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
                (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (π₂ ≫ ce x).op.toLoc v.op.toLoc
            (v ≫ (π₂ ≫ ce x)).op.toLoc rfl).inv.toNatTrans.app (pobj x) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x))
            (Category.assoc v π₂ (ce x)).symm)) ≫
        (eqToHom (congrArg (fun q : W ⟶ T =>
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
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x))) := by
        simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, Functor.map_comp, Category.assoc,
          eqToHom_trans_assoc, eqToHom_self, Iso.inv_hom_id_assoc,
          Cat.Hom.inv_hom_id_toNatTrans_app_assoc, Category.id_comp]
    _ = eqToHom (congrArg (fun q : W ⟶ T' =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)))
          (hgf₁.symm.trans (Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm)) ≫
        (atlasBetaHom A ψ
                (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
                (cα ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom (v ≫ π₁) ≫
              (θ (atlasCompareIso A
                (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) (v ≫ π₁) (v ≫ π₂)
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                    (v ≫ π₁).op.toLoc
                    ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                    rfl)).app
                      ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    a.op.toLoc
                    ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                    (((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                      a).op.toLoc rfl)).app x).symm ≪≫
                  eqToIso (congrArg (fun q : W ⟶ T =>
                    (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
                  (show ((v ≫ π₁) ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a =
                      (v ≫ π₂) ≫ ce x from by
                    simp only [Category.assoc]
                    rw [← Category.assoc π₁
                      (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) a, hW₀])) ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x).op.toLoc (v ≫ π₂).op.toLoc ((v ≫ π₂) ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
              (((Cat.Hom.toNatIso (ψ.naturality (v ≫ π₂).op.toLoc)).app
                  (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
                (𝒴.X.toSchPseudofunctor.map (v ≫ π₂).op.toLoc).toFunctor.map (cα x).inv ≫
                (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc (v ≫ π₂).op.toLoc
                  ((v ≫ π₂) ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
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
                  a).op.toLoc rfl).hom.toNatTrans.app (pobj x)) ≫
        eqToHom (congrArg (fun q : W ⟶ T' =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj x)))
          ((Category.assoc v π₁ (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).trans hgf₂)) := by
        rw [hB, hΘ, hI, hEC]
        simp only [Category.assoc]

end HodgeAtoms.Stack.StacksBridge
