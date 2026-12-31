module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.atlas_iso.compare_pullback
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.atlas_iso.lift_overlap
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.site_equivalence_is_stack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w


/-- Atlas components of the descended morphism: given the object descent data, a family
`αfam` of isomorphisms from the descended objects at atlas points to the values of `ψ`,
whose pullbacks to the chosen covers are given by the pulled-back descent identification,
`θ` of the comparison isomorphism, and a point-transport term. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.atlas_iso"]
theorem exists_atlasDescentAtlasIso {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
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
            atlasBetaHom A ψ (ce x) (cα x).hom f₂) :
    ∃ αfam : ∀ ⦃T : Scheme.{u}⦄ (s : T ⟶ A.U),
        pobj ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) ⟶
          (ψ.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩),
      (∀ ⦃T : Scheme.{u}⦄ (s : T ⟶ A.U), IsIso (αfam s)) ∧
      ∀ ⦃T W : Scheme.{u}⦄ (s : T ⟶ A.U)
        (f : W ⟶ cov ((A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))),
        (𝒴.X.toSchPseudofunctor.map
            (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.map
            (αfam s) =
          atlasBetaHom A ψ
              (ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
              (cα ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).hom f ≫
            (θ (atlasCompareIso A
              (cε ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
              ((Cat.Hom.toNatIso (A.map.naturality
                  (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
              f (𝟙 W)
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce ((A.map.app (.mk (op T))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
                  f.op.toLoc
                  (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
                  rfl)).app
                    ((A.map.app (.mk (op T))).toFunctor.obj
                      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                  ((𝒳.X.toSchPseudofunctor.map
                    (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                    ((A.map.app (.mk (op T))).toFunctor.obj
                      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm))).hom ≫
            eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
              (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                  (((schemeStack A.U).toSchPseudofunctor.map
                    (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
                (((schemeStack A.U).toSchPseudofunctor.map
                  (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
                HodgeAtoms.Stack.pt_injective (Category.id_comp
                  ((f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫ s)))) ≫
            ((Cat.Hom.toNatIso (ψ.naturality
                (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom := by
  -- `θ` fixes identity isomorphisms (cocycle), hence `eqToIso` of points.
  have hθrefl : ∀ {T : Scheme.{u}}
      {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      θ (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a)) =
        Iso.refl ((ψ.app (.mk (op T))).toFunctor.obj a) := by
    intro T a
    have h := hθcoc (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a))
      (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a))
    simp only [Iso.refl_trans] at h
    apply Iso.ext
    have hhom : (θ (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a))).hom ≫
        (θ (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a))).hom =
        (θ (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a))).hom ≫ 𝟙 _ := by
      rw [Category.comp_id]
      exact (congrArg Iso.hom h).symm
    have hcancel := (cancel_epi
      ((θ (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a))).hom)).1 hhom
    simpa using hcancel
  have hθeq : ∀ {T : Scheme.{u}}
      {p q : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))} (h : p = q),
      θ (eqToIso (congrArg ((A.map.app (.mk (op T))).toFunctor.obj) h)) =
        eqToIso (congrArg ((ψ.app (.mk (op T))).toFunctor.obj) h) := by
    intro T p q h
    subst h
    simpa using hθrefl (a := p)
  -- The family at atlas points, built one point at a time.
  have key : ∀ {T : Scheme.{u}} (s : T ⟶ A.U),
      ∃ α : pobj ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) ⟶
          (ψ.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩),
        IsIso α ∧ ∀ {W : Scheme.{u}}
          (f : W ⟶ cov ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))),
          (𝒴.X.toSchPseudofunctor.map
              (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.map
              α =
            atlasBetaHom A ψ
                (ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
                (cα ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).hom f ≫
              (θ (atlasCompareIso A
                (cε ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
                ((Cat.Hom.toNatIso (A.map.naturality
                    (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
                f (𝟙 W)
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce ((A.map.app (.mk (op T))).toFunctor.obj
                      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
                    f.op.toLoc
                    (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
                    rfl)).app
                      ((A.map.app (.mk (op T))).toFunctor.obj
                        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                    ((𝒳.X.toSchPseudofunctor.map
                      (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                      ((A.map.app (.mk (op T))).toFunctor.obj
                        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm))).hom ≫
              eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
                (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
                  (((schemeStack A.U).toSchPseudofunctor.map
                    (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
                  HodgeAtoms.Stack.pt_injective (Category.id_comp
                    ((f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫ s)))) ≫
              ((Cat.Hom.toNatIso (ψ.naturality
                  (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom := by
    intro T s
    set x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)) :=
      (A.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) with hx
    set V : Scheme.{u} := cov x with hV
    set e : V ⟶ T := ce x with he_def
    haveI : Etale e := (hdata x).1
    haveI : Surjective e := (hdata x).2.1
    haveI : (𝒴.X.toSchPseudofunctor).IsPrestack Scheme.fppfTopology :=
      𝒴.X.isStack.toIsPrestack
    -- The local morphism over the cover `e`.
    set pts : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)) :=
      show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩ with hptsdef
    set compare_e : (A.map.app (.mk (op V))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs x⟩⟩) ≅
        (A.map.app (.mk (op V))).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj pts) :=
      atlasCompareIso A (cε x)
        ((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app pts) (𝟙 V) (𝟙 V)
        (Iso.refl _) with hcompare_e
    set β : (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj (pobj x) ⟶
        (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
          ((ψ.app (.mk (op T))).toFunctor.obj pts) :=
      (cα x).hom ≫ (θ compare_e).hom ≫
        ((Cat.Hom.toNatIso (ψ.naturality e.op.toLoc)).app pts).hom with hβdef
    have hβiso : IsIso β := inferInstance
    -- Pullback of `β` along `f` is the stated right-hand side.
    have hpull : ∀ {W : Scheme.{u}} (f : W ⟶ V),
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom β f (f ≫ e) (f ≫ e) rfl rfl =
          atlasBetaHom A ψ (ce x) (cα x).hom f ≫
            (θ (atlasCompareIso A (cε x)
              ((Cat.Hom.toNatIso (A.map.naturality (f ≫ ce x).op.toLoc)).app pts)
              f (𝟙 W)
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc f.op.toLoc (f ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                  ((𝒳.X.toSchPseudofunctor.map (f ≫ ce x).op.toLoc).toFunctor.obj x)).symm))).hom ≫
            eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
              (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                  (((schemeStack A.U).toSchPseudofunctor.map
                    (f ≫ ce x).op.toLoc).toFunctor.obj pts) =
                (((schemeStack A.U).toSchPseudofunctor.map
                  (f ≫ ce x).op.toLoc).toFunctor.obj pts) from
                HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ ce x) ≫ s)))) ≫
            ((Cat.Hom.toNatIso (ψ.naturality (f ≫ ce x).op.toLoc)).app pts).hom := by
      intro W f
      have hιeq : ((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj pts =
          ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj pts) :=
        HodgeAtoms.Stack.pt_injective (Category.assoc f e s)
      have hcase : Pseudofunctor.LocallyDiscreteOpToCat.pullHom β f (f ≫ e) (f ≫ e) rfl rfl =
          atlasBetaHom A ψ e (cα x).hom f ≫
            ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (θ compare_e).hom ≫
            (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((Cat.Hom.toNatIso (ψ.naturality e.op.toLoc)).app pts).hom ≫
            (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
              rfl).inv.toNatTrans.app ((ψ.app (.mk (op T))).toFunctor.obj pts) := by
        rw [hβdef]
        simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, atlasBetaHom_eq,
          Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
      have hψcomp := Pseudofunctor.StrongTrans.naturality_comp_hom_app ψ
        e.op.toLoc f.op.toLoc pts
      have hmid : ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj pts)).hom ≫
          (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((Cat.Hom.toNatIso (ψ.naturality e.op.toLoc)).app pts).hom ≫
          (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
            rfl).inv.toNatTrans.app ((ψ.app (.mk (op T))).toFunctor.obj pts) =
          (eqToIso (congrArg ((ψ.app (.mk (op W))).toFunctor.obj) hιeq)).inv ≫
            ((Cat.Hom.toNatIso (ψ.naturality (f ≫ e).op.toLoc)).app pts).hom := by
        have hι : (eqToIso (congrArg ((ψ.app (.mk (op W))).toFunctor.obj) hιeq)).hom =
            (ψ.app (.mk (op W))).toFunctor.map
              (((schemeStack A.U).toSchPseudofunctor.mapComp e.op.toLoc
                f.op.toLoc).hom.toNatTrans.app pts) := by
          have hEq : eqToHom hιeq =
              ((schemeStack A.U).toSchPseudofunctor.mapComp e.op.toLoc
                f.op.toLoc).hom.toNatTrans.app pts :=
CategoryTheory.Discrete.hom_eq
          show eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj) hιeq) = _
          rw [← eqToHom_map, hEq]
          · exact congrArg _ CategoryTheory.Discrete.hom_eq
          · exact hιeq
        have h2 := congrArg (fun t =>
            (eqToIso (congrArg ((ψ.app (.mk (op W))).toFunctor.obj) hιeq)).inv ≫ t) hψcomp
        simp only [← hι, Iso.inv_hom_id_assoc] at h2
        simpa [Pseudofunctor.mapComp'_eq_mapComp] using h2.symm
      have hC1 : (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≪≫
            (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso compare_e ≪≫
            ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj pts)).symm) ≪≫
          eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) hιeq.symm) =
          (atlasCompareIso A (cε x)
            ((Cat.Hom.toNatIso (A.map.naturality (f ≫ ce x).op.toLoc)).app pts)
            f (𝟙 W)
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x).op.toLoc f.op.toLoc (f ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                ((𝒳.X.toSchPseudofunctor.map (f ≫ ce x).op.toLoc).toFunctor.obj x)).symm)) ≪≫
          eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
            (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                (((schemeStack A.U).toSchPseudofunctor.map
                  (f ≫ ce x).op.toLoc).toFunctor.obj pts) =
              (((schemeStack A.U).toSchPseudofunctor.map
                (f ≫ ce x).op.toLoc).toFunctor.obj pts) from
              HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ ce x) ≫ s)))) := by
        exact atlasComparePullback A cov ce cs cε s f
      have hmid2 : (θ (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≪≫
            (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso compare_e ≪≫
            ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj pts)).symm)).hom ≫
          (eqToIso (congrArg ((ψ.app (.mk (op W))).toFunctor.obj) hιeq)).inv =
          (θ (atlasCompareIso A (cε x)
            ((Cat.Hom.toNatIso (A.map.naturality (f ≫ ce x).op.toLoc)).app pts)
            f (𝟙 W)
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x).op.toLoc f.op.toLoc (f ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                ((𝒳.X.toSchPseudofunctor.map (f ≫ ce x).op.toLoc).toFunctor.obj x)).symm))).hom ≫
          eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
            (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                (((schemeStack A.U).toSchPseudofunctor.map
                  (f ≫ ce x).op.toLoc).toFunctor.obj pts) =
              (((schemeStack A.U).toSchPseudofunctor.map
                (f ≫ ce x).op.toLoc).toFunctor.obj pts) from
              HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ ce x) ≫ s)))) := by
        have e1 : (eqToIso (congrArg ((ψ.app (.mk (op W))).toFunctor.obj) hιeq)).inv =
            (θ (eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
              hιeq.symm))).hom := by
          rw [hθeq]
          simp only [eqToIso.inv, eqToIso.hom]
          exact hιeq.symm
        rw [e1, ← Iso.trans_hom, ← hθcoc, hC1, hθcoc, hθeq, Iso.trans_hom, eqToIso.hom]
        exact HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ ce x) ≫ s))
      have hmid3 : (θ (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≪≫
            (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso compare_e ≪≫
            ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
              (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj pts)).symm)).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
            (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj pts)).hom ≫
          (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((Cat.Hom.toNatIso (ψ.naturality e.op.toLoc)).app pts).hom ≫
          (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
            rfl).inv.toNatTrans.app ((ψ.app (.mk (op T))).toFunctor.obj pts) =
          (θ (atlasCompareIso A (cε x)
            ((Cat.Hom.toNatIso (A.map.naturality (f ≫ ce x).op.toLoc)).app pts)
            f (𝟙 W)
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x).op.toLoc f.op.toLoc (f ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                ((𝒳.X.toSchPseudofunctor.map (f ≫ ce x).op.toLoc).toFunctor.obj x)).symm))).hom ≫
          eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
            (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                (((schemeStack A.U).toSchPseudofunctor.map
                  (f ≫ ce x).op.toLoc).toFunctor.obj pts) =
              (((schemeStack A.U).toSchPseudofunctor.map
                (f ≫ ce x).op.toLoc).toFunctor.obj pts) from
              HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ ce x) ≫ s)))) ≫
          ((Cat.Hom.toNatIso (ψ.naturality (f ≫ e).op.toLoc)).app pts).hom := by
        calc (θ (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≪≫
              (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso compare_e ≪≫
              ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj pts)).symm)).hom ≫
            ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
              (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj pts)).hom ≫
            (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((Cat.Hom.toNatIso (ψ.naturality e.op.toLoc)).app pts).hom ≫
            (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
              rfl).inv.toNatTrans.app ((ψ.app (.mk (op T))).toFunctor.obj pts)
          = (θ (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≪≫
              (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso compare_e ≪≫
              ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj pts)).symm)).hom ≫
              ((eqToIso (congrArg ((ψ.app (.mk (op W))).toFunctor.obj) hιeq)).inv ≫
                ((Cat.Hom.toNatIso (ψ.naturality (f ≫ e).op.toLoc)).app pts).hom) :=
            congrArg _ hmid
          _ = ((θ (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≪≫
              (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso compare_e ≪≫
              ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj pts)).symm)).hom ≫
              (eqToIso (congrArg ((ψ.app (.mk (op W))).toFunctor.obj) hιeq)).inv) ≫
              ((Cat.Hom.toNatIso (ψ.naturality (f ≫ e).op.toLoc)).app pts).hom :=
            (Category.assoc _ _ _).symm
          _ = ((θ (atlasCompareIso A (cε x)
                ((Cat.Hom.toNatIso (A.map.naturality (f ≫ ce x).op.toLoc)).app pts)
                f (𝟙 W)
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x).op.toLoc f.op.toLoc (f ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                    ((𝒳.X.toSchPseudofunctor.map (f ≫ ce x).op.toLoc).toFunctor.obj x)).symm))).hom ≫
              eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
                (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f ≫ ce x).op.toLoc).toFunctor.obj pts) =
                  (((schemeStack A.U).toSchPseudofunctor.map
                    (f ≫ ce x).op.toLoc).toFunctor.obj pts) from
                  HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ ce x) ≫ s))))) ≫
              ((Cat.Hom.toNatIso (ψ.naturality (f ≫ e).op.toLoc)).app pts).hom :=
            congrArg (fun t => t ≫
              ((Cat.Hom.toNatIso (ψ.naturality (f ≫ e).op.toLoc)).app pts).hom) hmid2
          _ = (θ (atlasCompareIso A (cε x)
                ((Cat.Hom.toNatIso (A.map.naturality (f ≫ ce x).op.toLoc)).app pts)
                f (𝟙 W)
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x).op.toLoc f.op.toLoc (f ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                    ((𝒳.X.toSchPseudofunctor.map (f ≫ ce x).op.toLoc).toFunctor.obj x)).symm))).hom ≫
              eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
                (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f ≫ ce x).op.toLoc).toFunctor.obj pts) =
                  (((schemeStack A.U).toSchPseudofunctor.map
                    (f ≫ ce x).op.toLoc).toFunctor.obj pts) from
                  HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ ce x) ≫ s)))) ≫
              ((Cat.Hom.toNatIso (ψ.naturality (f ≫ e).op.toLoc)).app pts).hom :=
            Category.assoc _ _ _
      rw [hcase, reassoc_of% hθnat f compare_e]
      exact congrArg _ hmid3
    -- Naturality components of `ψ` transport along an equality of base-change maps.
    have hψnat_trans : ∀ {W : Scheme.{u}} {a₁ a₂ : W ⟶ T} (h : a₁ = a₂),
        ((Cat.Hom.toNatIso (ψ.naturality a₁.op.toLoc)).app pts).hom ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((ψ.app (.mk (op T))).toFunctor.obj pts)) h) =
          eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
            (show ((schemeStack A.U).toSchPseudofunctor.map a₁.op.toLoc).toFunctor.obj pts =
              ((schemeStack A.U).toSchPseudofunctor.map a₂.op.toLoc).toFunctor.obj pts from
              HodgeAtoms.Stack.pt_injective (congrArg (· ≫ s) h))) ≫
            ((Cat.Hom.toNatIso (ψ.naturality a₂.op.toLoc)).app pts).hom := by
      intro W a₁ a₂ h
      subst h
      simp
    -- Two pullbacks of `β` to a common scheme agree, transported by `eqToHom`.
    have hover : ∀ {W : Scheme.{u}} (f₁ f₂ : W ⟶ V) (h : f₁ ≫ e = f₂ ≫ e),
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom β f₁ (f₁ ≫ e) (f₁ ≫ e) rfl rfl ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((ψ.app (.mk (op T))).toFunctor.obj pts)) h) =
          eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h) ≫
            Pseudofunctor.LocallyDiscreteOpToCat.pullHom β f₂ (f₂ ≫ e) (f₂ ≫ e) rfl rfl := by
      intro W f₁ f₂ h
      have hC2 : atlasLiftIso A e (cε x) f₁ f₂ h ≪≫
            (atlasCompareIso A (cε x)
              ((Cat.Hom.toNatIso (A.map.naturality (f₂ ≫ ce x).op.toLoc)).app pts)
              f₂ (𝟙 W)
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc f₂.op.toLoc (f₂ ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                  ((𝒳.X.toSchPseudofunctor.map (f₂ ≫ ce x).op.toLoc).toFunctor.obj x)).symm)) ≪≫
            eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
              (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                  (((schemeStack A.U).toSchPseudofunctor.map
                    (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts) =
                (((schemeStack A.U).toSchPseudofunctor.map
                  (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts) from
                HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₂ ≫ ce x) ≫ s)))) =
          (atlasCompareIso A (cε x)
            ((Cat.Hom.toNatIso (A.map.naturality (f₁ ≫ ce x).op.toLoc)).app pts)
            f₁ (𝟙 W)
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x).op.toLoc f₁.op.toLoc (f₁ ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                ((𝒳.X.toSchPseudofunctor.map (f₁ ≫ ce x).op.toLoc).toFunctor.obj x)).symm)) ≪≫
          eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
            (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                (((schemeStack A.U).toSchPseudofunctor.map
                  (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) =
              (((schemeStack A.U).toSchPseudofunctor.map
                (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) from
              HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₁ ≫ ce x) ≫ s)))) ≪≫
          eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
            (show ((schemeStack A.U).toSchPseudofunctor.map (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts =
              ((schemeStack A.U).toSchPseudofunctor.map (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts from
              HodgeAtoms.Stack.pt_injective (congrArg (· ≫ s) h))) := by
        exact atlasLiftOverlap A cov ce cs cε s f₁ f₂ h
      have hmid : (θ (atlasLiftIso A e (cε x) f₁ f₂ h)).hom ≫
            (θ (atlasCompareIso A (cε x)
              ((Cat.Hom.toNatIso (A.map.naturality (f₂ ≫ ce x).op.toLoc)).app pts)
              f₂ (𝟙 W)
              (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                  (ce x).op.toLoc f₂.op.toLoc (f₂ ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
                ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                  ((𝒳.X.toSchPseudofunctor.map (f₂ ≫ ce x).op.toLoc).toFunctor.obj x)).symm))).hom ≫
            eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
              (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                  (((schemeStack A.U).toSchPseudofunctor.map
                    (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts) =
                (((schemeStack A.U).toSchPseudofunctor.map
                  (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts) from
                HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₂ ≫ ce x) ≫ s)))) ≫
            ((Cat.Hom.toNatIso (ψ.naturality (f₂ ≫ ce x).op.toLoc)).app pts).hom =
          (θ (atlasCompareIso A (cε x)
            ((Cat.Hom.toNatIso (A.map.naturality (f₁ ≫ ce x).op.toLoc)).app pts)
            f₁ (𝟙 W)
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x).op.toLoc f₁.op.toLoc (f₁ ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                ((𝒳.X.toSchPseudofunctor.map (f₁ ≫ ce x).op.toLoc).toFunctor.obj x)).symm))).hom ≫
            eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
              (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                  (((schemeStack A.U).toSchPseudofunctor.map
                    (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) =
                (((schemeStack A.U).toSchPseudofunctor.map
                  (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) from
                HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₁ ≫ ce x) ≫ s)))) ≫
            ((Cat.Hom.toNatIso (ψ.naturality (f₁ ≫ ce x).op.toLoc)).app pts).hom ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((ψ.app (.mk (op T))).toFunctor.obj pts)) h) := by
        have e4 : (θ ((atlasCompareIso A (cε x)
                ((Cat.Hom.toNatIso (A.map.naturality (f₁ ≫ ce x).op.toLoc)).app pts)
                f₁ (𝟙 W)
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x).op.toLoc f₁.op.toLoc (f₁ ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                    ((𝒳.X.toSchPseudofunctor.map (f₁ ≫ ce x).op.toLoc).toFunctor.obj x)).symm)) ≪≫
                eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
                  (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                      (((schemeStack A.U).toSchPseudofunctor.map
                        (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) =
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) from
                    HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₁ ≫ ce x) ≫ s)))) ≪≫
                eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
                  (show ((schemeStack A.U).toSchPseudofunctor.map (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts =
                    ((schemeStack A.U).toSchPseudofunctor.map (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts from
                    HodgeAtoms.Stack.pt_injective (congrArg (· ≫ s) h))))).hom =
          (θ (atlasCompareIso A (cε x)
                ((Cat.Hom.toNatIso (A.map.naturality (f₁ ≫ ce x).op.toLoc)).app pts)
                f₁ (𝟙 W)
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x).op.toLoc f₁.op.toLoc (f₁ ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                    ((𝒳.X.toSchPseudofunctor.map (f₁ ≫ ce x).op.toLoc).toFunctor.obj x)).symm))).hom ≫ eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
                (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) =
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) from
                    HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₁ ≫ ce x) ≫ s)))) ≫ eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
                  (show ((schemeStack A.U).toSchPseudofunctor.map (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts =
                    ((schemeStack A.U).toSchPseudofunctor.map (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts from
                    HodgeAtoms.Stack.pt_injective (congrArg (· ≫ s) h))) := by
          rw [hθcoc, hθcoc, hθeq, hθeq]
          simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
          · exact HodgeAtoms.Stack.pt_injective (congrArg (· ≫ s) h)
          · exact HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₁ ≫ ce x) ≫ s))
        calc (θ (atlasLiftIso A e (cε x) f₁ f₂ h)).hom ≫
              (θ (atlasCompareIso A (cε x)
                ((Cat.Hom.toNatIso (A.map.naturality (f₂ ≫ ce x).op.toLoc)).app pts)
                f₂ (𝟙 W)
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x).op.toLoc f₂.op.toLoc (f₂ ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                    ((𝒳.X.toSchPseudofunctor.map (f₂ ≫ ce x).op.toLoc).toFunctor.obj x)).symm))).hom ≫
              eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
                (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts) =
                  (((schemeStack A.U).toSchPseudofunctor.map
                    (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts) from
                  HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₂ ≫ ce x) ≫ s)))) ≫
              ((Cat.Hom.toNatIso (ψ.naturality (f₂ ≫ ce x).op.toLoc)).app pts).hom
            = (θ ((atlasLiftIso A e (cε x) f₁ f₂ h) ≪≫
                (atlasCompareIso A (cε x)
                  ((Cat.Hom.toNatIso (A.map.naturality (f₂ ≫ ce x).op.toLoc)).app pts)
                  f₂ (𝟙 W)
                  (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                      (ce x).op.toLoc f₂.op.toLoc (f₂ ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
                    ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                      ((𝒳.X.toSchPseudofunctor.map (f₂ ≫ ce x).op.toLoc).toFunctor.obj x)).symm)))).hom ≫
              eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
                (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts) =
                  (((schemeStack A.U).toSchPseudofunctor.map
                    (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts) from
                  HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₂ ≫ ce x) ≫ s)))) ≫
              ((Cat.Hom.toNatIso (ψ.naturality (f₂ ≫ ce x).op.toLoc)).app pts).hom := by
              simp only [hθcoc, Iso.trans_hom, Category.assoc]
          _ = (θ ((atlasLiftIso A e (cε x) f₁ f₂ h) ≪≫
                (atlasCompareIso A (cε x)
                  ((Cat.Hom.toNatIso (A.map.naturality (f₂ ≫ ce x).op.toLoc)).app pts)
                  f₂ (𝟙 W)
                  (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                      (ce x).op.toLoc f₂.op.toLoc (f₂ ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
                    ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                      ((𝒳.X.toSchPseudofunctor.map (f₂ ≫ ce x).op.toLoc).toFunctor.obj x)).symm)) ≪≫
                eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
                  (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                      (((schemeStack A.U).toSchPseudofunctor.map
                        (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts) =
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts) from
                    HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₂ ≫ ce x) ≫ s)))))).hom ≫
              ((Cat.Hom.toNatIso (ψ.naturality (f₂ ≫ ce x).op.toLoc)).app pts).hom := by
              simp only [hθcoc, Iso.trans_hom, Category.assoc]
              rw [hθeq]
              simp only [eqToIso.hom]
              exact HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₂ ≫ ce x) ≫ s))
          _ = (θ ((atlasCompareIso A (cε x)
                ((Cat.Hom.toNatIso (A.map.naturality (f₁ ≫ ce x).op.toLoc)).app pts)
                f₁ (𝟙 W)
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x).op.toLoc f₁.op.toLoc (f₁ ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                    ((𝒳.X.toSchPseudofunctor.map (f₁ ≫ ce x).op.toLoc).toFunctor.obj x)).symm)) ≪≫
                eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
                  (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                      (((schemeStack A.U).toSchPseudofunctor.map
                        (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) =
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) from
                    HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₁ ≫ ce x) ≫ s)))) ≪≫
                eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
                  (show ((schemeStack A.U).toSchPseudofunctor.map (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts =
                    ((schemeStack A.U).toSchPseudofunctor.map (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts from
                    HodgeAtoms.Stack.pt_injective (congrArg (· ≫ s) h))))).hom ≫
              ((Cat.Hom.toNatIso (ψ.naturality (f₂ ≫ ce x).op.toLoc)).app pts).hom :=
            congrArg (fun t => t.hom ≫
              ((Cat.Hom.toNatIso (ψ.naturality (f₂ ≫ ce x).op.toLoc)).app pts).hom)
              (congrArg θ hC2)
          _ = (θ (atlasCompareIso A (cε x)
                ((Cat.Hom.toNatIso (A.map.naturality (f₁ ≫ ce x).op.toLoc)).app pts)
                f₁ (𝟙 W)
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x).op.toLoc f₁.op.toLoc (f₁ ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                    ((𝒳.X.toSchPseudofunctor.map (f₁ ≫ ce x).op.toLoc).toFunctor.obj x)).symm))).hom ≫
              eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
                (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) =
                  (((schemeStack A.U).toSchPseudofunctor.map
                    (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) from
                  HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₁ ≫ ce x) ≫ s)))) ≫
              ((Cat.Hom.toNatIso (ψ.naturality (f₁ ≫ ce x).op.toLoc)).app pts).hom ≫
              eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                  ((ψ.app (.mk (op T))).toFunctor.obj pts)) h) := by
              calc (θ ((atlasCompareIso A (cε x)
                ((Cat.Hom.toNatIso (A.map.naturality (f₁ ≫ ce x).op.toLoc)).app pts)
                f₁ (𝟙 W)
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x).op.toLoc f₁.op.toLoc (f₁ ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                    ((𝒳.X.toSchPseudofunctor.map (f₁ ≫ ce x).op.toLoc).toFunctor.obj x)).symm)) ≪≫
                eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
                  (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                      (((schemeStack A.U).toSchPseudofunctor.map
                        (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) =
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) from
                    HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₁ ≫ ce x) ≫ s)))) ≪≫
                eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
                  (show ((schemeStack A.U).toSchPseudofunctor.map (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts =
                    ((schemeStack A.U).toSchPseudofunctor.map (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts from
                    HodgeAtoms.Stack.pt_injective (congrArg (· ≫ s) h))))).hom ≫ ((Cat.Hom.toNatIso (ψ.naturality (f₂ ≫ ce x).op.toLoc)).app pts).hom
                  = ((θ (atlasCompareIso A (cε x)
                ((Cat.Hom.toNatIso (A.map.naturality (f₁ ≫ ce x).op.toLoc)).app pts)
                f₁ (𝟙 W)
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x).op.toLoc f₁.op.toLoc (f₁ ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                    ((𝒳.X.toSchPseudofunctor.map (f₁ ≫ ce x).op.toLoc).toFunctor.obj x)).symm))).hom ≫ eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
                (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) =
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) from
                    HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₁ ≫ ce x) ≫ s)))) ≫ eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
                  (show ((schemeStack A.U).toSchPseudofunctor.map (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts =
                    ((schemeStack A.U).toSchPseudofunctor.map (f₂ ≫ ce x).op.toLoc).toFunctor.obj pts from
                    HodgeAtoms.Stack.pt_injective (congrArg (· ≫ s) h)))) ≫ ((Cat.Hom.toNatIso (ψ.naturality (f₂ ≫ ce x).op.toLoc)).app pts).hom :=
                    congrArg (fun t => t ≫
                      ((Cat.Hom.toNatIso (ψ.naturality (f₂ ≫ ce x).op.toLoc)).app pts).hom) e4
                _ = (θ (atlasCompareIso A (cε x)
                ((Cat.Hom.toNatIso (A.map.naturality (f₁ ≫ ce x).op.toLoc)).app pts)
                f₁ (𝟙 W)
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce x).op.toLoc f₁.op.toLoc (f₁ ≫ ce x).op.toLoc rfl)).app x).symm ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                    ((𝒳.X.toSchPseudofunctor.map (f₁ ≫ ce x).op.toLoc).toFunctor.obj x)).symm))).hom ≫ eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
                (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) =
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f₁ ≫ ce x).op.toLoc).toFunctor.obj pts) from
                    HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₁ ≫ ce x) ≫ s)))) ≫ ((Cat.Hom.toNatIso (ψ.naturality (f₁ ≫ ce x).op.toLoc)).app pts).hom ≫ eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                  ((ψ.app (.mk (op T))).toFunctor.obj pts)) h) := by
                    rw [Category.assoc, Category.assoc,
                      ← hψnat_trans (a₁ := f₁ ≫ ce x) (a₂ := f₂ ≫ ce x) h]
      rw [hpull f₁, hpull f₂]
      simp only [Category.assoc]
      rw [← hmid, reassoc_of% (hdata x).2.2.2 f₁ f₂ h]
    -- The covering sieve generated by `e`, and a chosen factorisation of each arrow.
    let R : Sieve T := Sieve.generate (Presieve.singleton e)
    have hR : R ∈ Scheme.fppfTopology T := by
      have hmem : Presieve.singleton e ∈ Scheme.fppfPrecoverage T :=
        AlgebraicGeometry.Scheme.Hom.singleton_mem_fppfPrecoverage e
      exact Precoverage.generate_mem_toGrothendieck hmem
    have hfact : ∀ {W : Scheme.{u}} {a : W ⟶ T}, R a → ∃ f : W ⟶ V, f ≫ e = a := by
      intro W a ha
      obtain ⟨Y, f, g, hg, hf⟩ := ha
      cases hg
      exact ⟨f, hf⟩
    let ffac : ∀ {W : Scheme.{u}} (a : W ⟶ T), R a → (W ⟶ V) :=
      fun a ha => Classical.choose (hfact ha)
    have hfac : ∀ {W : Scheme.{u}} (a : W ⟶ T) (ha : R a), ffac a ha ≫ e = a :=
      fun a ha => Classical.choose_spec (hfact ha)
    have heR : R e := ⟨V, 𝟙 V, e, Presieve.singleton_self e, Category.id_comp e⟩
    -- Descent of a local morphism satisfying the overlap equation.
    have descentOf : ∀ {M N : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))}
        (β' : (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj M ⟶
          (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj N),
        (∀ {W : Scheme.{u}} (f₁ f₂ : W ⟶ V) (h : f₁ ≫ e = f₂ ≫ e),
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' f₁ (f₁ ≫ e) (f₁ ≫ e) rfl rfl ≫
              eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj N) h) =
            eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj M) h) ≫
              Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' f₂ (f₂ ≫ e) (f₂ ≫ e) rfl rfl) →
        ∃ α' : M ⟶ N,
          (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map α' = β' ∧
          ∀ {W : Scheme.{u}} (a : W ⟶ T) (ha : R a),
            (𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map α' =
              Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' (ffac a ha) a a
                (hfac a ha) (hfac a ha) := by
      intro M N β' hβ'
      have hgf : ∀ {W : Scheme.{u}} (f : W ⟶ V) {a a' : W ⟶ T} (h : a = a')
          (pf : f ≫ e = a) (pf' : f ≫ e = a'),
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' f a a pf pf ≫
              eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj N) h) =
            eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj M) h) ≫
              Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' f a' a' pf' pf' := by
        intro W f a a' h pf pf'
        subst h
        simp
      have hcomp : ∀ {W : Scheme.{u}} (f₁ f₂ : W ⟶ V) (g : W ⟶ T)
          (pf₁ : f₁ ≫ e = g) (pf₂ : f₂ ≫ e = g) (hh : f₁ ≫ e = f₂ ≫ e),
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' f₁ g g pf₁ pf₁ =
            Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' f₂ g g pf₂ pf₂ := by
        intro W f₁ f₂ g pf₁ pf₂ hh
        have h1 := hgf f₁ pf₁.symm pf₁ rfl
        have h2 := hgf f₂ pf₂.symm pf₂ rfl
        have eCod : eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj N) pf₁.symm) ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj N) hh) =
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj N) pf₂.symm) := by
          rw [eqToHom_trans]
        have eDom : eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj M) pf₁.symm) ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj M) hh) =
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj M) pf₂.symm) := by
          rw [eqToHom_trans]
        apply (cancel_mono (eqToHom (congrArg (fun q : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj N) pf₂.symm))).1
        calc Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' f₁ g g pf₁ pf₁ ≫
              eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj N) pf₂.symm)
            = Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' f₁ g g pf₁ pf₁ ≫
                (eqToHom (congrArg (fun q : W ⟶ T =>
                    (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj N) pf₁.symm) ≫
                  eqToHom (congrArg (fun q : W ⟶ T =>
                    (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj N) hh)) := by
              rw [eCod]
          _ = eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj M) pf₁.symm) ≫
                (Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' f₁ (f₁ ≫ e) (f₁ ≫ e) rfl rfl ≫
                  eqToHom (congrArg (fun q : W ⟶ T =>
                    (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj N) hh)) := by
              rw [← Category.assoc, h1, Category.assoc]
          _ = eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj M) pf₁.symm) ≫
                (eqToHom (congrArg (fun q : W ⟶ T =>
                    (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj M) hh) ≫
                  Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' f₂ (f₂ ≫ e) (f₂ ≫ e)
                    rfl rfl) := by
              rw [hβ' f₁ f₂ hh]
          _ = eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj M) pf₂.symm) ≫
                Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' f₂ (f₂ ≫ e) (f₂ ≫ e)
                  rfl rfl := by
              rw [← Category.assoc, eDom]
          _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' f₂ g g pf₂ pf₂ ≫
                eqToHom (congrArg (fun q : W ⟶ T =>
                  (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj N) pf₂.symm) :=
              h2.symm
      let m : ∀ ⦃W : Scheme.{u}⦄ (a : W ⟶ T), R a →
          ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj M ⟶
            (𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj N) :=
        fun ⦃W⦄ a ha => Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' (ffac a ha) a a
          (hfac a ha) (hfac a ha)
      have hm : ∀ ⦃W : Scheme.{u}⦄ (a : W ⟶ T) (ha : R a) ⦃W' : Scheme.{u}⦄
          (h : W' ⟶ W) (a' : W' ⟶ T) (ha' : R a') (e_eq : h ≫ a = a'),
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom (m a ha) h a' a' e_eq e_eq =
            m a' ha' := by
        intro W a ha W' h a' ha' e_eq
        show Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            (Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' (ffac a ha) a a
              (hfac a ha) (hfac a ha)) h a' a' e_eq e_eq =
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' (ffac a' ha') a' a'
            (hfac a' ha') (hfac a' ha')
        rw [Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom]
        exact hcomp (h ≫ ffac a ha) (ffac a' ha') a' _ (hfac a' ha')
          ((by rw [Category.assoc, hfac a ha, e_eq] :
            (h ≫ ffac a ha) ≫ e = a').trans (hfac a' ha').symm)
      obtain ⟨α', hα'⟩ := Pseudofunctor.IsPrestack.exists_map_eq hR m hm
      refine ⟨α', ?_, fun a ha => hα' a ha⟩
      rw [hα' e heR]
      show Pseudofunctor.LocallyDiscreteOpToCat.pullHom β' (ffac e heR) e e
          (hfac e heR) (hfac e heR) = β'
      rw [hcomp (ffac e heR) (𝟙 V) e (hfac e heR) (Category.id_comp e) (by
        rw [hfac e heR, Category.id_comp])]
      exact Pseudofunctor.LocallyDiscreteOpToCat.pullHom_id β'
    obtain ⟨α, hαβ, hαm⟩ := descentOf β hover
    haveI : IsIso β := hβiso
    let γ : (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
          ((ψ.app (.mk (op T))).toFunctor.obj pts) ⟶
        (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj (pobj x) := (asIso β).inv
    have hβγ : β ≫ γ = 𝟙 _ := by simp [γ]
    have hγβ : γ ≫ β = 𝟙 _ := by simp [γ]
    have hpullid : ∀ {M : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))} {W : Scheme.{u}}
        (f : W ⟶ V),
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            (𝟙 ((𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj M))
            f (f ≫ e) (f ≫ e) rfl rfl = 𝟙 _ := by
      intro M W f
      simp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, ← Cat.Hom₂.comp_app]
    -- The overlap equation for the inverse local morphism `γ`.
    have hoverγ : ∀ {W : Scheme.{u}} (f₁ f₂ : W ⟶ V) (h : f₁ ≫ e = f₂ ≫ e),
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f₁ (f₁ ≫ e) (f₁ ≫ e) rfl rfl ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h) =
          eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((ψ.app (.mk (op T))).toFunctor.obj pts)) h) ≫
            Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f₂ (f₂ ≫ e) (f₂ ≫ e) rfl rfl := by
      intro W f₁ f₂ h
      have hB : ∀ f : W ⟶ V,
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom β f (f ≫ e) (f ≫ e) rfl rfl ≫
              Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f (f ≫ e) (f ≫ e) rfl rfl =
            𝟙 _ := by
        intro f
        rw [← Pseudofunctor.pullHom_comp, hβγ]
        exact hpullid f
      have hG : ∀ f : W ⟶ V,
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f (f ≫ e) (f ≫ e) rfl rfl ≫
              Pseudofunctor.LocallyDiscreteOpToCat.pullHom β f (f ≫ e) (f ≫ e) rfl rfl =
            𝟙 _ := by
        intro f
        rw [← Pseudofunctor.pullHom_comp, hγβ]
        exact hpullid f
      have hov := hover f₁ f₂ h
      have hcalc : eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
              ((ψ.app (.mk (op T))).toFunctor.obj pts)) h) ≫
            Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f₂ (f₂ ≫ e) (f₂ ≫ e) rfl rfl =
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f₁ (f₁ ≫ e) (f₁ ≫ e) rfl rfl ≫
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h) := by
        calc eqToHom (congrArg (fun q : W ⟶ T =>
                (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                  ((ψ.app (.mk (op T))).toFunctor.obj pts)) h) ≫
              Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f₂ (f₂ ≫ e) (f₂ ≫ e) rfl rfl
            = (Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f₁ (f₁ ≫ e) (f₁ ≫ e) rfl rfl ≫
                Pseudofunctor.LocallyDiscreteOpToCat.pullHom β f₁ (f₁ ≫ e) (f₁ ≫ e) rfl rfl) ≫
                eqToHom (congrArg (fun q : W ⟶ T =>
                  (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                    ((ψ.app (.mk (op T))).toFunctor.obj pts)) h) ≫
                Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f₂ (f₂ ≫ e) (f₂ ≫ e) rfl rfl := by
              rw [hG f₁, Category.id_comp]
          _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f₁ (f₁ ≫ e) (f₁ ≫ e) rfl rfl ≫
                Pseudofunctor.LocallyDiscreteOpToCat.pullHom β f₁ (f₁ ≫ e) (f₁ ≫ e) rfl rfl ≫
                eqToHom (congrArg (fun q : W ⟶ T =>
                  (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                    ((ψ.app (.mk (op T))).toFunctor.obj pts)) h) ≫
                Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f₂ (f₂ ≫ e) (f₂ ≫ e) rfl rfl := by
              rw [Category.assoc]
          _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f₁ (f₁ ≫ e) (f₁ ≫ e) rfl rfl ≫
                eqToHom (congrArg (fun q : W ⟶ T =>
                  (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h) ≫
                Pseudofunctor.LocallyDiscreteOpToCat.pullHom β f₂ (f₂ ≫ e) (f₂ ≫ e) rfl rfl ≫
                Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f₂ (f₂ ≫ e) (f₂ ≫ e) rfl rfl := by
              rw [← Category.assoc
                  (Pseudofunctor.LocallyDiscreteOpToCat.pullHom β f₁ (f₁ ≫ e) (f₁ ≫ e) rfl rfl)
                  (eqToHom (congrArg (fun q : W ⟶ T =>
                    (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                      ((ψ.app (.mk (op T))).toFunctor.obj pts)) h))
                  (Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f₂ (f₂ ≫ e) (f₂ ≫ e) rfl rfl),
                hov, Category.assoc
                  (eqToHom (congrArg (fun q : W ⟶ T =>
                    (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h))
                  (Pseudofunctor.LocallyDiscreteOpToCat.pullHom β f₂ (f₂ ≫ e) (f₂ ≫ e) rfl rfl)
                  (Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f₂ (f₂ ≫ e) (f₂ ≫ e) rfl rfl)]
          _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom γ f₁ (f₁ ≫ e) (f₁ ≫ e) rfl rfl ≫
                eqToHom (congrArg (fun q : W ⟶ T =>
                  (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h) := by
              rw [hB f₂, Category.comp_id]
      exact hcalc.symm
    obtain ⟨αinv, hαinvγ, hαinvm⟩ := descentOf γ hoverγ
    have hext : (𝒴.X.toSchPseudofunctor).IsPrestackFor R.arrows :=
      𝒴.X.toSchPseudofunctor.isPrestackFor' R hR
    have hcompid : α ≫ αinv = 𝟙 _ := by
      apply hext.hom_ext
      intro W a ha
      rw [Functor.map_comp, hαm a ha, hαinvm a ha,
        ← Pseudofunctor.pullHom_comp, hβγ]
      simp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, ← Cat.Hom₂.comp_app]
    have hcompid2 : αinv ≫ α = 𝟙 _ := by
      apply hext.hom_ext
      intro W a ha
      rw [Functor.map_comp, hαinvm a ha, hαm a ha,
        ← Pseudofunctor.pullHom_comp, hγβ]
      simp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, ← Cat.Hom₂.comp_app]
    have hαiso : IsIso α := ⟨⟨αinv, hcompid, hcompid2⟩⟩
    refine ⟨α, hαiso, ?_⟩
    intro W f
    have hmap : (𝒴.X.toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.map α =
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          ((𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map α)
          f (f ≫ e) (f ≫ e) rfl rfl :=
      (HodgeAtoms.Stack.pullHom_map_eq α e f (f ≫ e) rfl).symm
    rw [hmap, hαβ]
    exact hpull f
  exact ⟨fun T s => Classical.choose (key s),
    fun T s => (Classical.choose_spec (key s)).1,
    fun T W s f => (Classical.choose_spec (key s)).2 f⟩

end HodgeAtoms.Stack.StacksBridge
