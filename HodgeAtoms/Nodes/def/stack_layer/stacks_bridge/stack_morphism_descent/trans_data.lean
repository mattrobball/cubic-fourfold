module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.pmap_laws
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.nat_component
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.nat_naturality
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.nat_id
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.nat_comp

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w


/-- Assembling the descended 1-morphism: given the object and morphism descent data, a strong
transformation `pLeft : 𝒳 ⟶ 𝒴` agreeing with `pobj` on objects and with `pmap` on morphisms,
whose naturality isomorphisms pull back to the composite of the pulled-back descent
identifications, `θ` of the comparison isomorphism, and the inverse pulled-back
identification. Step of `def.stack_layer.stacks_bridge.stack_morphism_descent`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.trans_data"]
theorem exists_atlasDescentTrans {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm)) :
    ∃ pLeft : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor,
      ∃ hobj : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
        (pLeft.app (.mk (op T))).toFunctor.obj x = pobj x,
      (∀ ⦃T : Scheme.{u}⦄ {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
        (φ : x₁ ⟶ x₂),
        eqToHom (hobj x₁) ≫ pmap φ =
          (pLeft.app (.mk (op T))).toFunctor.map φ ≫ eqToHom (hobj x₂)) ∧
      ∀ ⦃T' T : Scheme.{u}⦄ (a : T' ⟶ T)
        (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)))
        {W : Scheme.{u}}
        (π₁ : W ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
        (π₂ : W ⟶ cov x)
        (hW : (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a =
          π₂ ≫ ce x),
        eqToHom (congrArg (fun z =>
            (𝒴.X.toSchPseudofunctor.map
              (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj z)
            (hobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm ≫
          (𝒴.X.toSchPseudofunctor.map
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
            ((pLeft.naturality a.op.toLoc).hom.toNatTrans.app x) ≫
          eqToHom (congrArg (fun z =>
            (𝒴.X.toSchPseudofunctor.map
              (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj
              ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj z)) (hobj x)) =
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
                a).op.toLoc rfl).hom.toNatTrans.app (pobj x) := by
  obtain ⟨hid, hcomp⟩ :=
    exists_atlasDescentPmapLaws A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata pmap hpmap
  obtain ⟨ζ, hζ⟩ :=
    exists_atlasDescentNatComponent A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata
  have hnatx := atlasDescentNatNaturality A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata pmap hpmap
    ζ hζ hid hcomp
  have hnatid := atlasDescentNatId A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata pmap hpmap
    ζ hζ hid hcomp
  have hnatcomp := atlasDescentNatComp A ψ θ hθnat hθcoc pobj cov ce cs cε cα hdata pmap hpmap
    ζ hζ hid hcomp
  let F : ∀ T : Scheme.{u},
      𝒳.X.toSchPseudofunctor.obj (.mk (op T)) ⥤ 𝒴.X.toSchPseudofunctor.obj (.mk (op T)) :=
    fun T =>
      { obj := fun x => pobj x
        map := fun φ => pmap φ
        map_id := fun x => hid x
        map_comp := fun φ ψ => hcomp φ ψ }
  refine ⟨{ app := fun c => (F c.as.unop).toCatHom
            naturality := fun {a b} f =>
              Cat.Hom.isoMk (NatIso.ofComponents (fun x => by
                show pobj ((𝒳.X.toSchPseudofunctor.map f.as.unop.op.toLoc).toFunctor.obj x) ≅
                  (𝒴.X.toSchPseudofunctor.map f.as.unop.op.toLoc).toFunctor.obj (pobj x)
                exact asIso (ζ f.as.unop x)) (by
                intro x y φ
                change pmap ((𝒳.X.toSchPseudofunctor.map f.as.unop.op.toLoc).toFunctor.map φ) ≫
                    ζ f.as.unop y =
                  ζ f.as.unop x ≫
                    (𝒴.X.toSchPseudofunctor.map f.as.unop.op.toLoc).toFunctor.map (pmap φ)
                exact hnatx f.as.unop φ))
            naturality_naturality := by
              intro a b f g η
              obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
              obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
              simp
            naturality_id := by
              intro a
              apply Cat.Hom₂.ext
              ext x
              simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
                Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, eqToHom_refl, Category.comp_id]
              change ζ (𝟙 a.as.unop) x ≫
                  (𝒴.X.toSchPseudofunctor.mapId a).hom.toNatTrans.app (pobj x) =
                pmap ((𝒳.X.toSchPseudofunctor.mapId a).hom.toNatTrans.app x)
              exact hnatid x
            naturality_comp := by
              intro a b c f g
              apply Cat.Hom₂.ext
              ext x
              simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
                Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl, Category.comp_id,
                Category.id_comp]
              change ζ (g.as.unop ≫ f.as.unop) x ≫
                  (𝒴.X.toSchPseudofunctor.mapComp f.as.unop.op.toLoc
                    g.as.unop.op.toLoc).hom.toNatTrans.app (pobj x) =
                pmap ((𝒳.X.toSchPseudofunctor.mapComp f.as.unop.op.toLoc
                    g.as.unop.op.toLoc).hom.toNatTrans.app x) ≫
                  ζ g.as.unop ((𝒳.X.toSchPseudofunctor.map
                    f.as.unop.op.toLoc).toFunctor.obj x) ≫
                  (𝒴.X.toSchPseudofunctor.map g.as.unop.op.toLoc).toFunctor.map (ζ f.as.unop x)
              exact hnatcomp g.as.unop f.as.unop x }, fun x y => by rfl, ?_, ?_⟩
  · intro T x₁ x₂ φ
    show eqToHom rfl ≫ pmap φ = pmap φ ≫ eqToHom rfl
    simp
  · intro T' T a x W π₁ π₂ hW
    show eqToHom rfl ≫
        (𝒴.X.toSchPseudofunctor.map
          (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
            (ζ a x) ≫ eqToHom rfl = _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hζ a x π₁ π₂ hW

end HodgeAtoms.Stack.StacksBridge
