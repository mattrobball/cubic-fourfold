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
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w


/-- Naturality in the point of the naturality components of atlas descent: the component at
a pullback point composed with `pmap` of a pulled-back morphism equals the pullback of
`pmap` composed with the component. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.trans_data`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.nat_naturality"]
theorem atlasDescentNatNaturality {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
    ∀ ⦃T' T : Scheme.{u}⦄ (a : T' ⟶ T)
        {x y : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))} (φ : x ⟶ y),
      pmap ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φ) ≫ ζ a y =
        ζ a x ≫ (𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map (pmap φ) := by
  intro T' T a x y φ
  classical
  have eqToHom_self : ∀ {W : Scheme.{u}}
      {Y : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))} (h : Y = Y), eqToHom h = 𝟙 Y := by
    intro W Y h
    cases h
    rfl
  have eqToIso_self : ∀ {W : Scheme.{u}}
      {Y : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))} (h : Y = Y),
      eqToIso h = Iso.refl Y := by
    intro W Y h
    cases h
    rfl
  -- transport of a morphism along an equality of scheme morphisms
  have htransY : ∀ {U T'' : Scheme.{u}} {s₁ s₂ : U ⟶ T''} (h : s₁ = s₂)
      {Z₁ Z₂ : 𝒴.X.toSchPseudofunctor.obj (.mk (op T''))} (m : Z₁ ⟶ Z₂),
      (𝒴.X.toSchPseudofunctor.map s₁.op.toLoc).toFunctor.map m =
        eqToHom (congrArg (fun q : U ⟶ T'' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj Z₁) h) ≫
        (𝒴.X.toSchPseudofunctor.map s₂.op.toLoc).toFunctor.map m ≫
        eqToHom (congrArg (fun q : U ⟶ T'' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj Z₂) h.symm) := by
    intro U T'' s₁ s₂ h Z₁ Z₂ m
    cases h
    simp only [eqToHom_self, Category.id_comp, Category.comp_id]
  -- cancellation of `mapComp'` components at an object, for `𝒴`
  have hmcinvY : ∀ {T₁ V U : Scheme.{u}} (e : V ⟶ T₁) (f : U ⟶ V)
      (z : 𝒴.X.toSchPseudofunctor.obj (.mk (op T₁))),
      (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).inv.toNatTrans.app z ≫
        (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).hom.toNatTrans.app z = 𝟙 _ := by
    intro T₁ V U e f z
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
    rfl
  have hmchomY : ∀ {T₁ V U : Scheme.{u}} (e : V ⟶ T₁) (f : U ⟶ V)
      (z : 𝒴.X.toSchPseudofunctor.obj (.mk (op T₁))),
      (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).hom.toNatTrans.app z ≫
        (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).inv.toNatTrans.app z = 𝟙 _ := by
    intro T₁ V U e f z
    rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id]
    rfl
  have hmcinvYa : ∀ {T₁ V U : Scheme.{u}} (e : V ⟶ T₁) (f : U ⟶ V)
      (z : 𝒴.X.toSchPseudofunctor.obj (.mk (op T₁)))
      {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op U))}
      (g : (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        ((𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj z) ⟶ Z),
      (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).inv.toNatTrans.app z ≫
        (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).hom.toNatTrans.app z ≫ g = g := by
    intro T₁ V U e f z Z g
    rw [← Category.assoc, hmcinvY, Category.id_comp]
  have hmchomYa : ∀ {T₁ V U : Scheme.{u}} (e : V ⟶ T₁) (f : U ⟶ V)
      (z : 𝒴.X.toSchPseudofunctor.obj (.mk (op T₁)))
      {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op U))}
      (g : (𝒴.X.toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj z ⟶ Z),
      (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).hom.toNatTrans.app z ≫
        (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).inv.toNatTrans.app z ≫ g = g := by
    intro T₁ V U e f z Z g
    rw [← Category.assoc, hmchomY, Category.id_comp]
  have hmcinvX : ∀ {T₁ V U : Scheme.{u}} (e : V ⟶ T₁) (f : U ⟶ V)
      (z : 𝒳.X.toSchPseudofunctor.obj (.mk (op T₁))),
      (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).inv.toNatTrans.app z ≫
        (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).hom.toNatTrans.app z = 𝟙 _ := by
    intro T₁ V U e f z
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
    rfl
  have hmchomX : ∀ {T₁ V U : Scheme.{u}} (e : V ⟶ T₁) (f : U ⟶ V)
      (z : 𝒳.X.toSchPseudofunctor.obj (.mk (op T₁))),
      (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).hom.toNatTrans.app z ≫
        (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          rfl).inv.toNatTrans.app z = 𝟙 _ := by
    intro T₁ V U e f z
    rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id]
    rfl
  have hIsoSymmTransA : ∀ {V : Scheme.{u}}
      {X Y Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (i : X ≅ Y) (j : Y ≅ Z),
      i.symm ≪≫ i ≪≫ j = j := by
    intro V X Y Z i j
    simp [← Iso.trans_assoc]
  have hIsoTransSymmA : ∀ {V : Scheme.{u}}
      {X Y Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (i : X ≅ Y) (j : X ≅ Z),
      i ≪≫ i.symm ≪≫ j = j := by
    intro V X Y Z i j
    simp [← Iso.trans_assoc]
  have eqToIsoTransA : ∀ {V : Scheme.{u}}
      {Y₁ Y₂ Y₃ : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (h₁ : Y₁ = Y₂) (h₂ : Y₂ = Y₃)
      {Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (i : Y₃ ≅ Z),
      eqToIso h₁ ≪≫ eqToIso h₂ ≪≫ i = eqToIso (h₁.trans h₂) ≪≫ i := by
    intro V Y₁ Y₂ Y₃ h₁ h₂ Z i
    rw [← Iso.trans_assoc, eqToIso_trans]
  -- pulling a morphism back along `a` and then along `s` is the pullback along `s ≫ a`,
  -- conjugated by the `mapComp'` components
  have hmapcompY : ∀ {U : Scheme.{u}} (s : U ⟶ T')
      {Z₁ Z₂ : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))} (m : Z₁ ⟶ Z₂),
      (𝒴.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map m) =
        (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
            rfl).inv.toNatTrans.app Z₁ ≫
          (𝒴.X.toSchPseudofunctor.map (s ≫ a).op.toLoc).toFunctor.map m ≫
          (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
            rfl).hom.toNatTrans.app Z₂ := by
    intro U s Z₁ Z₂ m
    have hnat : (𝒴.X.toSchPseudofunctor.map (s ≫ a).op.toLoc).toFunctor.map m ≫
          (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
            rfl).hom.toNatTrans.app Z₂ =
        (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
            rfl).hom.toNatTrans.app Z₁ ≫
          (𝒴.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.map
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map m) :=
      (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc
        (s ≫ a).op.toLoc rfl).hom.toNatTrans.naturality m
    calc (𝒴.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.map
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map m)
        = (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
              rfl).inv.toNatTrans.app Z₁ ≫
            ((𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
                rfl).hom.toNatTrans.app Z₁ ≫
              (𝒴.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.map
                ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map m)) := by
          rw [← Category.assoc, hmcinvY, Category.id_comp]
      _ = (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
              rfl).inv.toNatTrans.app Z₁ ≫
            ((𝒴.X.toSchPseudofunctor.map (s ≫ a).op.toLoc).toFunctor.map m ≫
              (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
                rfl).hom.toNatTrans.app Z₂) := by
          rw [← hnat]
      _ = (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
              rfl).inv.toNatTrans.app Z₁ ≫
            (𝒴.X.toSchPseudofunctor.map (s ≫ a).op.toLoc).toFunctor.map m ≫
            (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
              rfl).hom.toNatTrans.app Z₂ := rfl
  -- the common refinement `W` of the four covers
  let W₀x : Scheme.{u} := Limits.pullback
    (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ≫ a) (ce x)
  let π₁x : W₀x ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) :=
    Limits.pullback.fst _ _
  let π₂x : W₀x ⟶ cov x := Limits.pullback.snd _ _
  have hWx : (π₁x ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a =
      π₂x ≫ ce x := by
    rw [Category.assoc]
    exact Limits.pullback.condition
  let W₀y : Scheme.{u} := Limits.pullback
    (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y) ≫ a) (ce y)
  let π₁y : W₀y ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y) :=
    Limits.pullback.fst _ _
  let π₂y : W₀y ⟶ cov y := Limits.pullback.snd _ _
  have hWy : (π₁y ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ≫ a =
      π₂y ≫ ce y := by
    rw [Category.assoc]
    exact Limits.pullback.condition
  let W : Scheme.{u} := Limits.pullback
    (π₁x ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
    (π₁y ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y))
  let px : W ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) :=
    Limits.pullback.fst _ _ ≫ π₁x
  let qx : W ⟶ cov x := Limits.pullback.fst _ _ ≫ π₂x
  let py : W ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y) :=
    Limits.pullback.snd _ _ ≫ π₁y
  let qy : W ⟶ cov y := Limits.pullback.snd _ _ ≫ π₂y
  have hpx : px = Limits.pullback.fst _ _ ≫ π₁x := rfl
  have hqx : qx = Limits.pullback.fst _ _ ≫ π₂x := rfl
  have hpy : py = Limits.pullback.snd _ _ ≫ π₁y := rfl
  have hqy : qy = Limits.pullback.snd _ _ ≫ π₂y := rfl
  have hWφ' : px ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) =
      py ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y) := by
    rw [hpx, hpy, Category.assoc, Category.assoc]
    exact Limits.pullback.condition
  have hWxW : (px ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a =
      qx ≫ ce x := by
    calc (px ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a
        = Limits.pullback.fst _ _ ≫
            ((π₁x ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a) := by
          simp only [hpx, Category.assoc]
      _ = Limits.pullback.fst _ _ ≫ (π₂x ≫ ce x) := by rw [hWx]
      _ = qx ≫ ce x := by simp only [hqx, Category.assoc]
  have hWyW : (py ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ≫ a =
      qy ≫ ce y := by
    calc (py ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ≫ a
        = Limits.pullback.snd _ _ ≫
            ((π₁y ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ≫ a) := by
          simp only [hpy, Category.assoc]
      _ = Limits.pullback.snd _ _ ≫ (π₂y ≫ ce y) := by rw [hWy]
      _ = qy ≫ ce y := by simp only [hqy, Category.assoc]
  haveI : Etale (ce x) := (hdata x).1
  haveI : Surjective (ce x) := (hdata x).2.1
  haveI : Etale (ce y) := (hdata y).1
  haveI : Surjective (ce y) := (hdata y).2.1
  haveI : Etale (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) := (hdata _).1
  haveI : Surjective (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) :=
    (hdata _).2.1
  haveI : Etale (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) := (hdata _).1
  haveI : Surjective (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) :=
    (hdata _).2.1
  haveI : Etale (px ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) :=
    inferInstance
  haveI : Surjective (px ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) :=
    inferInstance
  have hS : Sieve.generate
        (Presieve.singleton (px ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)))
      ∈ Scheme.fppfTopology T' :=
    Precoverage.generate_mem_toGrothendieck
      (Scheme.Hom.singleton_mem_fppfPrecoverage _)
  -- the computation after pullback along any map factoring through `px ≫ ce _`
  have key : ∀ ⦃U : Scheme.{u}⦄ (c : U ⟶ T') (v : U ⟶ W)
      (hv : v ≫ (px ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) = c),
      (𝒴.X.toSchPseudofunctor.map c.op.toLoc).toFunctor.map
          (pmap ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φ) ≫ ζ a y) =
        (𝒴.X.toSchPseudofunctor.map c.op.toLoc).toFunctor.map
          (ζ a x ≫ (𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map (pmap φ)) := by
    intro U c v hv
    let ρ₁ : U ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) := v ≫ px
    let ρ₂ : U ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y) := v ≫ py
    let ρx : U ⟶ cov x := v ≫ qx
    let ρy : U ⟶ cov y := v ≫ qy
    have hρ₁ : ρ₁ = v ≫ px := rfl
    have hρ₂ : ρ₂ = v ≫ py := rfl
    have hρx' : ρx = v ≫ qx := rfl
    have hρy' : ρy = v ≫ qy := rfl
    have hc : c = ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) := by
      rw [hρ₁, Category.assoc]
      exact hv.symm
    have hρ : ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) =
        ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y) := by
      simp only [hρ₁, hρ₂, Category.assoc, hWφ']
    have hρx : (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a =
        ρx ≫ ce x := by
      calc (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a
          = v ≫ ((px ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a) := by
            simp only [hρ₁, Category.assoc]
        _ = v ≫ (qx ≫ ce x) := by rw [hWxW]
        _ = ρx ≫ ce x := by simp only [hρx', Category.assoc]
    have hρy : (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ≫ a =
        ρy ≫ ce y := by
      calc (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ≫ a
          = v ≫ ((py ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ≫ a) := by
            simp only [hρ₂, Category.assoc]
        _ = v ≫ (qy ≫ ce y) := by rw [hWyW]
        _ = ρy ≫ ce y := by simp only [hρy', Category.assoc]
    have hρxy : ρx ≫ ce x = ρy ≫ ce y :=
      hρx.symm.trans ((congrArg (· ≫ a) hρ).trans hρy)
    have h1 := hpmap ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φ) ρ₁ ρ₂ hρ
    have h2 := hζ a y ρ₂ ρy hρy
    have h3 := hζ a x ρ₁ ρx hρx
    have h4 := hpmap φ ρx ρy hρxy
    have ht2 : (𝒴.X.toSchPseudofunctor.map
          (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
          (ζ a y) =
        eqToHom (congrArg (fun q : U ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y))) hρ) ≫
        (𝒴.X.toSchPseudofunctor.map
          (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc).toFunctor.map
            (ζ a y) ≫
        eqToHom (congrArg (fun q : U ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj y))) hρ.symm) :=
      htransY hρ _
    have htφ : (𝒴.X.toSchPseudofunctor.map
          (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map (pmap φ)) =
        (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc
            (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            ((ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc
            rfl).inv.toNatTrans.app (pobj x) ≫
        eqToHom (congrArg (fun q : U ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hρx) ≫
        (𝒴.X.toSchPseudofunctor.map (ρx ≫ ce x).op.toLoc).toFunctor.map (pmap φ) ≫
        eqToHom (congrArg (fun q : U ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj y)) hρx.symm) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc
            (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            ((ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc
            rfl).hom.toNatTrans.app (pobj y) := by
      rw [hmapcompY, htransY hρx]
      simp only [Category.assoc]
    have htail : eqToHom (congrArg (fun q : U ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj y)) hρy.symm) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc
              (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              ((ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ≫ a).op.toLoc
              rfl).hom.toNatTrans.app (pobj y) ≫
        eqToHom (congrArg (fun q : U ⟶ T' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj y))) hρ.symm) =
      eqToHom (congrArg (fun q : U ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj y))
          (hρxy.symm.trans hρx.symm)) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc
            (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            ((ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a).op.toLoc
            rfl).hom.toNatTrans.app (pobj y) := by
      have hmc' : ∀ {s₁ s₂ : U ⟶ T'} (h : s₁ = s₂)
          (z : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))),
          (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc s₂.op.toLoc (s₂ ≫ a).op.toLoc
              rfl).hom.toNatTrans.app z ≫
            eqToHom (congrArg (fun q : U ⟶ T' =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj z)) h.symm) =
          eqToHom (congrArg (fun q : U ⟶ T' =>
              (𝒴.X.toSchPseudofunctor.map (q ≫ a).op.toLoc).toFunctor.obj z) h.symm) ≫
            (𝒴.X.toSchPseudofunctor.mapComp' a.op.toLoc s₁.op.toLoc (s₁ ≫ a).op.toLoc
              rfl).hom.toNatTrans.app z := by
        intro s₁ s₂ h z
        cases h
        simp only [eqToHom_self, Category.id_comp, Category.comp_id]
      rw [hmc' hρ]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    -- transport of `eqToIso`/`mapIso`/`mapComp'` along equalities of scheme morphisms in `𝒳`
    have htransXIso : ∀ {T'' : Scheme.{u}} {s₁ s₂ : U ⟶ T''} (h : s₁ = s₂)
        {Z₁ Z₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T''))} (ι₀ : Z₁ ≅ Z₂),
        eqToIso (congrArg (fun q : U ⟶ T'' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj Z₁) h) ≪≫
          (𝒳.X.toSchPseudofunctor.map s₂.op.toLoc).toFunctor.mapIso ι₀ =
        (𝒳.X.toSchPseudofunctor.map s₁.op.toLoc).toFunctor.mapIso ι₀ ≪≫
          eqToIso (congrArg (fun q : U ⟶ T'' =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj Z₂) h) := by
      intro T'' s₁ s₂ h Z₁ Z₂ ι₀
      cases h
      simp only [eqToIso_self, Iso.refl_trans, Iso.trans_refl]
    have htransXIsoa : ∀ {T'' : Scheme.{u}} {s₁ s₂ : U ⟶ T''} (h : s₁ = s₂)
        {Z₁ Z₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T''))} (ι₀ : Z₁ ≅ Z₂)
        {W : 𝒳.X.toSchPseudofunctor.obj (.mk (op U))}
        (ι : (𝒳.X.toSchPseudofunctor.map s₂.op.toLoc).toFunctor.obj Z₂ ≅ W),
        eqToIso (congrArg (fun q : U ⟶ T'' =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj Z₁) h) ≪≫
          ((𝒳.X.toSchPseudofunctor.map s₂.op.toLoc).toFunctor.mapIso ι₀ ≪≫ ι) =
        (𝒳.X.toSchPseudofunctor.map s₁.op.toLoc).toFunctor.mapIso ι₀ ≪≫
          eqToIso (congrArg (fun q : U ⟶ T'' =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj Z₂) h) ≪≫ ι := by
      intro T'' s₁ s₂ h Z₁ Z₂ ι₀ W ι
      rw [← Iso.trans_assoc, htransXIso h, Iso.trans_assoc]
    have htransXIsoa' : ∀ {T'' : Scheme.{u}} {s₁ s₂ : U ⟶ T''} (h : s₁ = s₂)
        {Z₁ Z₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T''))} (ι₀ : Z₁ ≅ Z₂)
        {W : 𝒳.X.toSchPseudofunctor.obj (.mk (op U))}
        (ι : (𝒳.X.toSchPseudofunctor.map s₂.op.toLoc).toFunctor.obj Z₂ ≅ W),
        (𝒳.X.toSchPseudofunctor.map s₁.op.toLoc).toFunctor.mapIso ι₀ ≪≫
          (eqToIso (congrArg (fun q : U ⟶ T'' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj Z₂) h) ≪≫ ι) =
        eqToIso (congrArg (fun q : U ⟶ T'' =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj Z₁) h) ≪≫
          (𝒳.X.toSchPseudofunctor.map s₂.op.toLoc).toFunctor.mapIso ι₀ ≪≫ ι := by
      intro T'' s₁ s₂ h Z₁ Z₂ ι₀ W ι
      rw [← Iso.trans_assoc, ← htransXIso h, Iso.trans_assoc]
    have hmcSymmTrans : ∀ {s₁ s₂ : U ⟶ T'} (h : s₁ = s₂)
        (Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
        eqToIso (congrArg (fun q : U ⟶ T' =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
              ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj Z)) h) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s₂.op.toLoc
            (s₂ ≫ a).op.toLoc rfl)).app Z).symm =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s₁.op.toLoc
            (s₁ ≫ a).op.toLoc rfl)).app Z).symm ≪≫
          eqToIso (congrArg (fun q : U ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj Z) (congrArg (· ≫ a) h)) := by
      intro s₁ s₂ h Z
      cases h
      simp only [eqToIso_self, Iso.refl_trans, Iso.trans_refl]
    have hmcSymmTransa : ∀ {s₁ s₂ : U ⟶ T'} (h : s₁ = s₂)
        (Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)))
        {W : 𝒳.X.toSchPseudofunctor.obj (.mk (op U))}
        (ι : (𝒳.X.toSchPseudofunctor.map (s₂ ≫ a).op.toLoc).toFunctor.obj Z ≅ W),
        eqToIso (congrArg (fun q : U ⟶ T' =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
              ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj Z)) h) ≪≫
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s₂.op.toLoc
            (s₂ ≫ a).op.toLoc rfl)).app Z).symm ≪≫ ι) =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s₁.op.toLoc
            (s₁ ≫ a).op.toLoc rfl)).app Z).symm ≪≫
          eqToIso (congrArg (fun q : U ⟶ T =>
            (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj Z) (congrArg (· ≫ a) h)) ≪≫
          ι := by
      intro s₁ s₂ h Z W ι
      rw [← Iso.trans_assoc, hmcSymmTrans h, Iso.trans_assoc]
    -- naturality of the `mapComp'` components of `𝒳` at `φ`
    have hN1 : ∀ (s : U ⟶ T'),
        (𝒳.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.mapIso
            (asIso ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φ)) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc
            (s ≫ a).op.toLoc rfl)).app y).symm =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc
            (s ≫ a).op.toLoc rfl)).app x).symm ≪≫
          (𝒳.X.toSchPseudofunctor.map (s ≫ a).op.toLoc).toFunctor.mapIso (asIso φ) := by
      intro s
      have hnat : (𝒳.X.toSchPseudofunctor.map (s ≫ a).op.toLoc).toFunctor.map φ ≫
            (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
              rfl).hom.toNatTrans.app y =
          (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
              rfl).hom.toNatTrans.app x ≫
            (𝒳.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.map
              ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φ) :=
        (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc
          (s ≫ a).op.toLoc rfl).hom.toNatTrans.naturality φ
      have hhom : (𝒳.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.map
              ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φ) ≫
            (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
              rfl).inv.toNatTrans.app y =
          (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
              rfl).inv.toNatTrans.app x ≫
            (𝒳.X.toSchPseudofunctor.map (s ≫ a).op.toLoc).toFunctor.map φ := by
        calc (𝒳.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.map
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φ) ≫
              (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
                rfl).inv.toNatTrans.app y
            = (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
                  rfl).inv.toNatTrans.app x ≫
                ((𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
                    rfl).hom.toNatTrans.app x ≫
                  (𝒳.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.map
                    ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φ)) ≫
                (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
                  rfl).inv.toNatTrans.app y := by
              simp only [← Category.assoc, hmcinvX, Category.id_comp]
          _ = (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
                  rfl).inv.toNatTrans.app x ≫
                ((𝒳.X.toSchPseudofunctor.map (s ≫ a).op.toLoc).toFunctor.map φ ≫
                  (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
                    rfl).hom.toNatTrans.app y) ≫
                (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
                  rfl).inv.toNatTrans.app y := by
              rw [← hnat]
          _ = (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc (s ≫ a).op.toLoc
                  rfl).inv.toNatTrans.app x ≫
                (𝒳.X.toSchPseudofunctor.map (s ≫ a).op.toLoc).toFunctor.map φ := by
              simp only [Category.assoc, hmchomX, Category.comp_id]
      apply Iso.ext
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
      exact hhom
    have hN1a : ∀ (s : U ⟶ T')
        {W : 𝒳.X.toSchPseudofunctor.obj (.mk (op U))}
        (ι : (𝒳.X.toSchPseudofunctor.map (s ≫ a).op.toLoc).toFunctor.obj y ≅ W),
        (𝒳.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.mapIso
            (asIso ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φ)) ≪≫
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc
            (s ≫ a).op.toLoc rfl)).app y).symm ≪≫ ι) =
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' a.op.toLoc s.op.toLoc
            (s ≫ a).op.toLoc rfl)).app x).symm ≪≫
          (𝒳.X.toSchPseudofunctor.map (s ≫ a).op.toLoc).toFunctor.mapIso (asIso φ) ≪≫ ι := by
      intro s W ι
      rw [← Iso.trans_assoc, hN1 s, Iso.trans_assoc]
    -- the `θ`-comparison isos of the two routes agree
    have hκ : atlasCompareIso A
          (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
          (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ρ₁ ρ₂
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ρ₁.op.toLoc
              (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
            eqToIso (congrArg (fun q : U ⟶ T' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) hρ) ≪≫
            (𝒳.X.toSchPseudofunctor.map
              (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc).toFunctor.mapIso
              (asIso ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φ)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              ρ₂.op.toLoc
              (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y))) ≪≫
        atlasCompareIso A
          (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) (cε y) ρ₂ ρy
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              ρ₂.op.toLoc
              (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              ((ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ≫
                a).op.toLoc rfl)).app y).symm ≪≫
            eqToIso (congrArg (fun q : U ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj y) hρy) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce y).op.toLoc ρy.op.toLoc (ρy ≫ ce y).op.toLoc rfl)).app y)) =
        atlasCompareIso A
          (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) ρ₁ ρx
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ρ₁.op.toLoc
              (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl)).app x).symm ≪≫
            eqToIso (congrArg (fun q : U ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hρx) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc ρx.op.toLoc (ρx ≫ ce x).op.toLoc rfl)).app x)) ≪≫
        atlasCompareIso A (cε x) (cε y) ρx ρy
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc ρx.op.toLoc (ρx ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
            eqToIso (congrArg (fun q : U ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hρxy) ≪≫
            (𝒳.X.toSchPseudofunctor.map (ρy ≫ ce y).op.toLoc).toFunctor.mapIso
              (asIso φ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce y).op.toLoc ρy.op.toLoc (ρy ≫ ce y).op.toLoc rfl)).app y)) := by
      have hκ' : (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ρ₁.op.toLoc
              (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
            eqToIso (congrArg (fun q : U ⟶ T' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) hρ) ≪≫
            (𝒳.X.toSchPseudofunctor.map
              (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc).toFunctor.mapIso
              (asIso ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φ)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              ρ₂.op.toLoc
              (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y))) ≪≫ (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              ρ₂.op.toLoc
              (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              ((ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ≫
                a).op.toLoc rfl)).app y).symm ≪≫
            eqToIso (congrArg (fun q : U ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj y) hρy) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce y).op.toLoc ρy.op.toLoc (ρy ≫ ce y).op.toLoc rfl)).app y)) = (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ρ₁.op.toLoc
              (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl)).app x).symm ≪≫
            eqToIso (congrArg (fun q : U ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hρx) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc ρx.op.toLoc (ρx ≫ ce x).op.toLoc rfl)).app x)) ≪≫ (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc ρx.op.toLoc (ρx ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
            eqToIso (congrArg (fun q : U ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hρxy) ≪≫
            (𝒳.X.toSchPseudofunctor.map (ρy ≫ ce y).op.toLoc).toFunctor.mapIso
              (asIso φ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce y).op.toLoc ρy.op.toLoc (ρy ≫ ce y).op.toLoc rfl)).app y)) := by
        calc (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ρ₁.op.toLoc
              (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
            eqToIso (congrArg (fun q : U ⟶ T' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) hρ) ≪≫
            (𝒳.X.toSchPseudofunctor.map
              (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc).toFunctor.mapIso
              (asIso ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φ)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              ρ₂.op.toLoc
              (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y))) ≪≫ (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              ρ₂.op.toLoc
              (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
              ((ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ≫
                a).op.toLoc rfl)).app y).symm ≪≫
            eqToIso (congrArg (fun q : U ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj y) hρy) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce y).op.toLoc ρy.op.toLoc (ρy ≫ ce y).op.toLoc rfl)).app y))
            = ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ρ₁.op.toLoc
              (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl)).app x).symm ≪≫
            eqToIso (congrArg (fun q : U ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hρx) ≪≫
            eqToIso (congrArg (fun q : U ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hρxy) ≪≫
            (𝒳.X.toSchPseudofunctor.map (ρy ≫ ce y).op.toLoc).toFunctor.mapIso
              (asIso φ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce y).op.toLoc ρy.op.toLoc (ρy ≫ ce y).op.toLoc rfl)).app y) := by
              simp only [Iso.trans_assoc, hIsoTransSymmA]
              rw [hN1a, hmcSymmTransa hρ, htransXIsoa (congrArg (· ≫ a) hρ) (asIso φ)]
              simp only [eqToIsoTransA]
              rw [htransXIsoa' ((congrArg (· ≫ a) hρ).trans hρy) (asIso φ)]
          _ = (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ρ₁.op.toLoc
              (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl)).app x).symm ≪≫
            eqToIso (congrArg (fun q : U ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hρx) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc ρx.op.toLoc (ρx ≫ ce x).op.toLoc rfl)).app x)) ≪≫ (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc ρx.op.toLoc (ρx ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
            eqToIso (congrArg (fun q : U ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hρxy) ≪≫
            (𝒳.X.toSchPseudofunctor.map (ρy ≫ ce y).op.toLoc).toFunctor.mapIso
              (asIso φ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce y).op.toLoc ρy.op.toLoc (ρy ≫ ce y).op.toLoc rfl)).app y)) := by
              simp only [Iso.trans_assoc, hIsoTransSymmA]
      calc atlasCompareIso A
                  (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
                  (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ρ₁ ρ₂
                  (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                      (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                      ρ₁.op.toLoc
                      (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                      rfl)).app
                        ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
                    eqToIso (congrArg (fun q : U ⟶ T' =>
                      (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                        ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) hρ) ≪≫
                    (𝒳.X.toSchPseudofunctor.map
                      (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc).toFunctor.mapIso
                      (asIso ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φ)) ≪≫
                    ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                      (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
                      ρ₂.op.toLoc
                      (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
                      rfl)).app
                        ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y))) ≪≫ atlasCompareIso A
                  (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) (cε y) ρ₂ ρy
                  (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                      (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
                      ρ₂.op.toLoc
                      (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
                      rfl)).app
                        ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).symm ≪≫
                    ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                      a.op.toLoc
                      (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
                      ((ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ≫
                        a).op.toLoc rfl)).app y).symm ≪≫
                    eqToIso (congrArg (fun q : U ⟶ T =>
                      (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj y) hρy) ≪≫
                    ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                      (ce y).op.toLoc ρy.op.toLoc (ρy ≫ ce y).op.toLoc rfl)).app y))
                  = ((Cat.Hom.toNatIso (A.map.naturality ρ₁.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) ⟶ A.U)) from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)⟩⟩)) ≪≫ (𝒳.X.toSchPseudofunctor.map ρ₁.op.toLoc).toFunctor.mapIso (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≪≫ ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                      (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                      ρ₁.op.toLoc
                      (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                      rfl)).app
                        ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
                    eqToIso (congrArg (fun q : U ⟶ T' =>
                      (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                        ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) hρ) ≪≫
                    (𝒳.X.toSchPseudofunctor.map
                      (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc).toFunctor.mapIso
                      (asIso ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map φ)) ≪≫
                    ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                      (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
                      ρ₂.op.toLoc
                      (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
                      rfl)).app
                        ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y))) ≪≫ (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                      (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
                      ρ₂.op.toLoc
                      (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
                      rfl)).app
                        ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).symm ≪≫
                    ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                      a.op.toLoc
                      (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
                      ((ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ≫
                        a).op.toLoc rfl)).app y).symm ≪≫
                    eqToIso (congrArg (fun q : U ⟶ T =>
                      (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj y) hρy) ≪≫
                    ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                      (ce y).op.toLoc ρy.op.toLoc (ρy ≫ ce y).op.toLoc rfl)).app y))) ≪≫ (𝒳.X.toSchPseudofunctor.map ρy.op.toLoc).toFunctor.mapIso (cε y).symm ≪≫ ((Cat.Hom.toNatIso (A.map.naturality ρy.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov y ⟶ A.U)) from ⟨⟨cs y⟩⟩)).symm := by
                    rw [atlasCompareIso_eq, atlasCompareIso_eq]
                    simp only [Iso.trans_assoc, hIsoSymmTransA, Functor.mapIso_symm]
        _ = atlasCompareIso A
          (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) ρ₁ ρx
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ρ₁.op.toLoc
              (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              rfl)).app
                ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              a.op.toLoc
              (ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
              ((ρ₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                a).op.toLoc rfl)).app x).symm ≪≫
            eqToIso (congrArg (fun q : U ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hρx) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc ρx.op.toLoc (ρx ≫ ce x).op.toLoc rfl)).app x)) ≪≫ atlasCompareIso A (cε x) (cε y) ρx ρy
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x).op.toLoc ρx.op.toLoc (ρx ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
            eqToIso (congrArg (fun q : U ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hρxy) ≪≫
            (𝒳.X.toSchPseudofunctor.map (ρy ≫ ce y).op.toLoc).toFunctor.mapIso
              (asIso φ) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce y).op.toLoc ρy.op.toLoc (ρy ≫ ce y).op.toLoc rfl)).app y)) := by
            rw [hκ', atlasCompareIso_eq, atlasCompareIso_eq]
            simp only [Iso.trans_assoc, hIsoSymmTransA, Functor.mapIso_symm]
    -- the middle of the left route cancels: the tail of `h1` followed by `β` at `ay`
    have hMy : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op U))}
        (g : (ψ.app (.mk (op U))).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map ρ₂.op.toLoc).toFunctor.obj
            (show ULift.{u + 1}
              (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y) ⟶ A.U))
              from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)⟩⟩)) ⟶ Z),
        ((Cat.Hom.toNatIso (ψ.naturality ρ₂.op.toLoc)).app
            (show ULift.{u + 1}
              (Discrete (cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y) ⟶ A.U))
              from ⟨⟨cs ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map ρ₂.op.toLoc).toFunctor.map
            (cα ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp'
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
            ρ₂.op.toLoc
            (ρ₂ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).op.toLoc
            rfl).inv.toNatTrans.app
              (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)) ≫
          atlasBetaHom A ψ
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y))
            (cα ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y)).hom ρ₂ ≫ g = g := by
      intro Z g
      rw [atlasBetaHom_eq]
      simp only [Category.assoc, hmcinvYa, ← Functor.map_comp_assoc, Iso.inv_hom_id,
        Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    -- the middle of the right route cancels: the tail of `h3` followed by `β` at `x`
    have hMx : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op U))}
        (g : (ψ.app (.mk (op U))).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map ρx.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ⟶ Z),
        ((Cat.Hom.toNatIso (ψ.naturality ρx.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map ρx.op.toLoc).toFunctor.map (cα x).inv ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc ρx.op.toLoc
            (ρx ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x) ≫
          atlasBetaHom A ψ (ce x) (cα x).hom ρx ≫ g = g := by
      intro Z g
      rw [atlasBetaHom_eq]
      simp only [Category.assoc, hmcinvYa, ← Functor.map_comp_assoc, Iso.inv_hom_id,
        Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rw [hc, Functor.map_comp, Functor.map_comp, h1, ht2, h2, h3, htφ, h4]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
      eqToHom_self, Category.id_comp, Category.comp_id]
    simp only [hmchomYa, hMy, hMx, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
      eqToHom_self, Category.id_comp, Category.comp_id]
    rw [htail]
    congr 1
    have hθgen : ∀ {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op U))}
        (e₁ : (A.map.app (.mk (op U))).toFunctor.obj a ≅
          (A.map.app (.mk (op U))).toFunctor.obj b)
        (e₂ : (A.map.app (.mk (op U))).toFunctor.obj b ≅
          (A.map.app (.mk (op U))).toFunctor.obj c)
        {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op U))}
        (g : (ψ.app (.mk (op U))).toFunctor.obj c ⟶ Z),
        (θ e₁).hom ≫ (θ e₂).hom ≫ g = (θ (e₁ ≪≫ e₂)).hom ≫ g := by
      intro a b c e₁ e₂ Z g
      rw [← Category.assoc, ← Iso.trans_hom, ← hθcoc]
    rw [hθgen, hθgen, hκ]
  -- reflect along the covering sieve of `px ≫ ce _`
  refine 𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv.injective ?_
  haveI : 𝒴.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := 𝒴.X.isStack
  have hsh : Presieve.IsSheaf (Scheme.fppfTopology.over T')
      (𝒴.X.toSchPseudofunctor.presheafHom
        (pobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
        ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj (pobj y))) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (Pseudofunctor.IsPrestack.isSheaf Scheme.fppfTopology _ _)
  have hS' := Scheme.fppfTopology.overEquiv_symm_mem_over (Over.mk (𝟙 T')) _ hS
  refine (hsh _ hS').isSeparatedFor.ext fun Y g hg => ?_
  obtain ⟨Y, c, rfl⟩ := Over.mk_surjective Y
  obtain rfl : g = Over.homMk c := by ext; simpa using Over.w g
  have hc : (Sieve.generate
      (Presieve.singleton (px ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)))) c :=
    (Sieve.overEquiv_symm_iff (Y := Over.mk (𝟙 T')) _
      (Over.homMk c : Over.mk c ⟶ Over.mk (𝟙 T'))).1 hg
  obtain ⟨Z, v, g₀, hg₀, hvg⟩ := hc
  cases hg₀
  rw [Pseudofunctor.presheafHom_map_presheafHomObjHomEquiv,
    Pseudofunctor.presheafHom_map_presheafHomObjHomEquiv]
  exact key c v hvg

end HodgeAtoms.Stack.StacksBridge
