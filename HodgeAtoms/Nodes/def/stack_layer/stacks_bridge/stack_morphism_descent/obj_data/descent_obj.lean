module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso.api
import StacksFrontier.CategoryTheory.Sites.Descent.StrongTransDescentData
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_pullback
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

set_option backward.isDefEq.respectTransparency false in
/-- Descent object from atlas lift data: given, for every object `x` of `𝒳`, an étale
surjective cover `ce x` with a lift `cs x` to the atlas scheme and a lift isomorphism
`cε x`, there is an object `pobj x` of `𝒴` over the same base scheme and structure map
as `x`, together with a descent identification `cα x`, such that the two pullbacks of
`cα x` to a common scheme are related by `θ` of the lift comparison. This is the
effective-descent step (the stack condition for `𝒴` along the étale cover `ce x`, with
descent datum from `θ`). Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.obj_data`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.obj_data.descent_obj"]
theorem exists_atlasDescentObjData_ofLift {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      𝒴.str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ 𝒳.atlasStr A)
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
    (hce : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      Etale (ce x) ∧ Surjective (ce x)) :
    ∃ (pobj : ∀ ⦃T : Scheme.{u}⦄,
        𝒳.X.toSchPseudofunctor.obj (.mk (op T)) →
        𝒴.X.toSchPseudofunctor.obj (.mk (op T)))
      (cα : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
        (𝒴.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj (pobj x) ≅
          (ψ.app (.mk (op (cov x)))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)),
      ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
        𝒴.str (pobj x) = 𝒳.str x ∧
        ∀ {W : Scheme.{u}} (f₁ f₂ : W ⟶ cov x) (h : f₁ ≫ ce x = f₂ ≫ ce x),
          atlasBetaHom A ψ (ce x) (cα x).hom f₁ ≫
              (θ (atlasLiftIso A (ce x) (cε x) f₁ f₂ h)).hom =
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h) ≫
              atlasBetaHom A ψ (ce x) (cα x).hom f₂ := by
  classical
  -- `θ` sends a reflexive isomorphism to a reflexive isomorphism: it is idempotent
  -- by the cocycle condition at `𝟙 ≪≫ 𝟙 = 𝟙`, and an idempotent iso-hom is `𝟙`.
  have hθid : ∀ {T : Scheme.{u}}
      {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      θ (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a)) =
        Iso.refl ((ψ.app (.mk (op T))).toFunctor.obj a) := by
    intro T a
    have h := hθcoc (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a))
      (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a))
    rw [Iso.refl_trans] at h
    apply Iso.ext
    have hh := congrArg Iso.hom h
    simp only [Iso.trans_hom] at hh
    haveI : IsIso (θ (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a))).hom :=
      Iso.isIso_hom _
    have hcan : (θ (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a))).hom ≫
        (θ (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a))).hom =
        (θ (Iso.refl ((A.map.app (.mk (op T))).toFunctor.obj a))).hom ≫ 𝟙 _ := by
      rw [Category.comp_id]
      exact hh.symm
    exact (cancel_epi _).mp hcan
  -- Per object `x`: the descended object and descent identification exist.
  have hex : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      ∃ (p : 𝒴.X.toSchPseudofunctor.obj (.mk (op T)))
        (cα : (𝒴.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj p ≅
          (ψ.app (.mk (op (cov x)))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)),
        𝒴.str p = 𝒳.str x ∧
        ∀ {W : Scheme.{u}} (f₁ f₂ : W ⟶ cov x) (h : f₁ ≫ ce x = f₂ ≫ ce x),
          atlasBetaHom A ψ (ce x) cα.hom f₁ ≫
              (θ (atlasLiftIso A (ce x) (cε x) f₁ f₂ h)).hom =
            eqToHom (congrArg (fun q : W ⟶ T =>
              (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj p) h) ≫
              atlasBetaHom A ψ (ce x) cα.hom f₂ := by
    intro T x
    haveI : Etale (ce x) := (hce x).1
    haveI : Surjective (ce x) := (hce x).2
    haveI : 𝒴.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := 𝒴.X.isStack
    -- The lift comparison is reflexive and cocyclic.
    have hlift_self : ∀ {W : Scheme.{u}} (f : W ⟶ cov x) (h : f ≫ ce x = f ≫ ce x),
        atlasLiftIso A (ce x) (cε x) f f h = Iso.refl _ := by
      intro W f h
      have eqToIso_self : ∀ {W : Scheme.{u}}
          {a : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))} (p : a = a),
          eqToIso p = Iso.refl a := by
        intro W a p
        cases p
        rfl
      rw [atlasLiftIso_eq, atlasCompareIso_eq]
      erw [eqToIso_self]
      simp
    have hlift_comp : ∀ {W : Scheme.{u}} (f₁ f₂ f₃ : W ⟶ cov x)
        (h₁₂ : f₁ ≫ ce x = f₂ ≫ ce x) (h₂₃ : f₂ ≫ ce x = f₃ ≫ ce x),
        atlasLiftIso A (ce x) (cε x) f₁ f₂ h₁₂ ≪≫
          atlasLiftIso A (ce x) (cε x) f₂ f₃ h₂₃ =
        atlasLiftIso A (ce x) (cε x) f₁ f₃ (h₁₂.trans h₂₃) := by
      intro W f₁ f₂ f₃ h₁₂ h₂₃
      apply Iso.ext
      simp [atlasLiftIso_eq, atlasCompareIso_eq, Category.assoc]
    -- The descent datum of `ψ(cs x)` along `ce x`, with transitions from `θ`.
    let D : 𝒴.X.toSchPseudofunctor.DescentData (fun _ : PUnit.{1} => ce x) := {
      obj := fun _ => (ψ.app (.mk (op (cov x)))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)
      hom := fun {W} q {i₁ i₂} f₁ f₂ hf₁ hf₂ =>
        ((Cat.Hom.toNatIso (ψ.naturality f₁.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv ≫
        (θ (atlasLiftIso A (ce x) (cε x) f₁ f₂ (hf₁.trans hf₂.symm))).hom ≫
        ((Cat.Hom.toNatIso (ψ.naturality f₂.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom
      pullHom_hom := by
        intro W' W g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
        have hθnat' : (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
            (θ (atlasLiftIso A (ce x) (cε x) f₁ f₂ (hf₁.trans hf₂.symm))).hom =
            ((Cat.Hom.toNatIso (ψ.naturality g.op.toLoc)).app
              (((schemeStack A.U).toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).inv ≫
            (θ ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
                (((schemeStack A.U).toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≪≫
              (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso
                (atlasLiftIso A (ce x) (cε x) f₁ f₂ (hf₁.trans hf₂.symm)) ≪≫
              ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
                (((schemeStack A.U).toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).symm)).hom ≫
            ((Cat.Hom.toNatIso (ψ.naturality g.op.toLoc)).app
              (((schemeStack A.U).toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).hom := by
          rw [Iso.eq_inv_comp]
          exact hθnat g (atlasLiftIso A (ce x) (cε x) f₁ f₂ (hf₁.trans hf₂.symm))
        -- `θ` on a morphism coming from the discrete atlas fibre is the `ψ`-image.
        have hθmap : ∀ {W' : Scheme.{u}}
            {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op W'))} (e : a ⟶ b),
            θ ((A.map.app (.mk (op W'))).toFunctor.mapIso (asIso e)) =
              (ψ.app (.mk (op W'))).toFunctor.mapIso (asIso e) := by
          intro W' a b e
          haveI : CategoryTheory.IsDiscrete
              (↑((schemeStack A.U).toSchPseudofunctor.obj (.mk (op W')))) := by
            rw [HodgeAtoms.Stack.schemeStack_toSchPseudofunctor]
            infer_instance
          obtain rfl : a = b := IsDiscrete.eq_of_hom e
          have he : e = 𝟙 a := by
            obtain ⟨e'⟩ := e
            cases e'
            rfl
          rw [he]
          have e1 : (A.map.app (.mk (op W'))).toFunctor.mapIso (asIso (𝟙 a)) =
              Iso.refl _ := by
            apply Iso.ext
            simp
          have e2 : (ψ.app (.mk (op W'))).toFunctor.mapIso (asIso (𝟙 a)) =
              Iso.refl _ := by
            apply Iso.ext
            simp
          rw [e1, e2]
          exact hθid
        -- Transport of the lift comparison along `g`, at the `𝒳` level.
        have hXiso : (A.map.app (.mk (op W'))).toFunctor.mapIso
              (asIso (((schemeStack A.U).toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
                gf₁.op.toLoc (by rw [← hgf₁]; exact rfl)).hom.toNatTrans.app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))) ≪≫
            ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
                (((schemeStack A.U).toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≪≫
              (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso
                (atlasLiftIso A (ce x) (cε x) f₁ f₂ (hf₁.trans hf₂.symm)) ≪≫
              ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
                (((schemeStack A.U).toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).symm) =
          atlasLiftIso A (ce x) (cε x) gf₁ gf₂
              ((by rw [← hgf₁, Category.assoc, hf₁, hq] : gf₁ ≫ ce x = q').trans
                (by rw [← hgf₂, Category.assoc, hf₂, hq] : gf₂ ≫ ce x = q').symm) ≪≫
            (A.map.app (.mk (op W'))).toFunctor.mapIso
              (asIso (((schemeStack A.U).toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc
                gf₂.op.toLoc (by rw [← hgf₂]; exact rfl)).hom.toNatTrans.app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))) := by
          exact atlasLiftIso_pullback A (ce x) (cε x) g f₁ f₂ (hf₁.trans hf₂.symm) gf₁ gf₂ hgf₁ hgf₂
        -- The middle `θ` identity.
        have hmid : (θ ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
                (((schemeStack A.U).toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≪≫
              (𝒳.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso
                (atlasLiftIso A (ce x) (cε x) f₁ f₂ (hf₁.trans hf₂.symm)) ≪≫
              ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app
                (((schemeStack A.U).toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).symm)).hom =
            (ψ.app (.mk (op W'))).toFunctor.map
              (((schemeStack A.U).toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
                gf₁.op.toLoc (by rw [← hgf₁]; exact rfl)).inv.toNatTrans.app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≫
            (θ (atlasLiftIso A (ce x) (cε x) gf₁ gf₂
              ((by rw [← hgf₁, Category.assoc, hf₁, hq] : gf₁ ≫ ce x = q').trans
                (by rw [← hgf₂, Category.assoc, hf₂, hq] : gf₂ ≫ ce x = q').symm))).hom ≫
            (ψ.app (.mk (op W'))).toFunctor.map
              (((schemeStack A.U).toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc
                gf₂.op.toLoc (by rw [← hgf₂]; exact rfl)).hom.toNatTrans.app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) := by
          have h := congrArg θ hXiso
          rw [hθcoc, hθcoc, hθmap, hθmap] at h
          have hh := congrArg Iso.hom h
          simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom] at hh
          rw [← hh, ← Category.assoc, ← Functor.map_comp]
          simp only [← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app,
            Functor.map_id, Category.id_comp]
          simp
        show Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            (((Cat.Hom.toNatIso (ψ.naturality f₁.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv ≫
            (θ (atlasLiftIso A (ce x) (cε x) f₁ f₂ (hf₁.trans hf₂.symm))).hom ≫
            ((Cat.Hom.toNatIso (ψ.naturality f₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom)
            g gf₁ gf₂ hgf₁ hgf₂ =
          ((Cat.Hom.toNatIso (ψ.naturality gf₁.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv ≫
          (θ (atlasLiftIso A (ce x) (cε x) gf₁ gf₂
            ((by rw [← hgf₁, Category.assoc, hf₁, hq] : gf₁ ≫ ce x = q').trans
              (by rw [← hgf₂, Category.assoc, hf₂, hq] : gf₂ ≫ ce x = q').symm))).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality gf₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom
        simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, Functor.map_comp,
          Category.assoc, hθnat']
        have hψnat1 : ((Cat.Hom.toNatIso (ψ.naturality gf₁.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv =
            (𝒴.X.toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc
              (by rw [← hgf₁]; exact rfl)).hom.toNatTrans.app
              ((ψ.app (.mk (op (cov x)))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≫
            (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
              (((Cat.Hom.toNatIso (ψ.naturality f₁.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv) ≫
            ((Cat.Hom.toNatIso (ψ.naturality g.op.toLoc)).app
              (((schemeStack A.U).toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).inv ≫
            (ψ.app (.mk (op W'))).toFunctor.map
              (((schemeStack A.U).toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
                gf₁.op.toLoc (by rw [← hgf₁]; exact rfl)).inv.toNatTrans.app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) :=
          Pseudofunctor.StrongTrans.naturality_comp'_inv_app ψ f₁.op.toLoc g.op.toLoc
            gf₁.op.toLoc (by rw [← hgf₁]; exact rfl)
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)
        have hψnat2 : ((Cat.Hom.toNatIso (ψ.naturality gf₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom =
            (ψ.app (.mk (op W'))).toFunctor.map
              (((schemeStack A.U).toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc
                gf₂.op.toLoc (by rw [← hgf₂]; exact rfl)).hom.toNatTrans.app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≫
            ((Cat.Hom.toNatIso (ψ.naturality g.op.toLoc)).app
              (((schemeStack A.U).toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))).hom ≫
            (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
              (((Cat.Hom.toNatIso (ψ.naturality f₂.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom) ≫
            (𝒴.X.toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc
              (by rw [← hgf₂]; exact rfl)).inv.toNatTrans.app
              ((ψ.app (.mk (op (cov x)))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) :=
          Pseudofunctor.StrongTrans.naturality_comp'_hom_app ψ f₂.op.toLoc g.op.toLoc
            gf₂.op.toLoc (by rw [← hgf₂]; exact rfl)
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)
        rw [hψnat1, hψnat2, hmid]
        simp only [Category.assoc]
      hom_self := by
        intro W q i g hg
        show ((Cat.Hom.toNatIso (ψ.naturality g.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv ≫
          (θ (atlasLiftIso A (ce x) (cε x) g g (hg.trans hg.symm))).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality g.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom = 𝟙 _
        rw [hlift_self, hθid]
        erw [Iso.refl_hom, Category.id_comp]
        exact Iso.inv_hom_id _
      hom_comp := by
        intro W q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃
        show (((Cat.Hom.toNatIso (ψ.naturality f₁.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv ≫
          (θ (atlasLiftIso A (ce x) (cε x) f₁ f₂ (hf₁.trans hf₂.symm))).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality f₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom) ≫
          (((Cat.Hom.toNatIso (ψ.naturality f₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv ≫
          (θ (atlasLiftIso A (ce x) (cε x) f₂ f₃ (hf₂.trans hf₃.symm))).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality f₃.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom) =
          ((Cat.Hom.toNatIso (ψ.naturality f₁.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv ≫
          (θ (atlasLiftIso A (ce x) (cε x) f₁ f₃ (hf₁.trans hf₃.symm))).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality f₃.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom
        rw [← hlift_comp f₁ f₂ f₃ (hf₁.trans hf₂.symm) (hf₂.trans hf₃.symm),
          hθcoc]
        simp [Category.assoc]
    }
    have hDhom : ∀ {W : Scheme.{u}} (q : W ⟶ T) (f₁ f₂ : W ⟶ cov x)
        (hf₁ : f₁ ≫ ce x = q) (hf₂ : f₂ ≫ ce x = q),
        D.hom (i₁ := PUnit.unit) (i₂ := PUnit.unit) q f₁ f₂ hf₁ hf₂ =
          ((Cat.Hom.toNatIso (ψ.naturality f₁.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv ≫
          (θ (atlasLiftIso A (ce x) (cε x) f₁ f₂ (hf₁.trans hf₂.symm))).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality f₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom :=
      fun {W} _ _ _ _ _ => rfl
    -- Effective descent: `𝒴` is an fppf stack and `ce x` is an fppf cover.
    have hcov : Sieve.ofArrows (fun _ : PUnit.{1} => cov x) (fun _ => ce x) ∈
        Scheme.fppfTopology T := by
      simpa [Sieve.ofArrows, Presieve.ofArrows_pUnit] using
        Precoverage.generate_mem_toGrothendieck
          (Scheme.Hom.singleton_mem_fppfPrecoverage (ce x))
    haveI hequiv := 𝒴.X.toSchPseudofunctor.isEquivalence_toDescentData
      (fun _ : PUnit.{1} => ce x) hcov
    obtain ⟨p, ⟨hp⟩⟩ := Functor.EssSurj.mem_essImage
      (𝒴.X.toSchPseudofunctor.toDescentData (fun _ : PUnit.{1} => ce x)) D
    let cα : (𝒴.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj p ≅
        (ψ.app (.mk (op (cov x)))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩) := {
      hom := hp.hom.hom PUnit.unit
      inv := hp.inv.hom PUnit.unit
      hom_inv_id := by
        have h := congrArg (fun φ => φ.hom PUnit.unit) hp.hom_inv_id
        simp only [Pseudofunctor.DescentData.comp_hom, Pseudofunctor.DescentData.id_hom] at h
        exact h
      inv_hom_id := by
        have h := congrArg (fun φ => φ.hom PUnit.unit) hp.inv_hom_id
        simp only [Pseudofunctor.DescentData.comp_hom, Pseudofunctor.DescentData.id_hom] at h
        exact h }
    refine ⟨p, cα, ?_, ?_⟩
    · -- Structure maps: cancel the epimorphic (flat surjective) cover `ce x`.
      haveI : Flat (ce x) := inferInstance
      haveI : Epi (ce x) := AlgebraicGeometry.Flat.epi_of_flat_of_surjective (ce x)
      apply (cancel_epi (ce x)).mp
      calc ce x ≫ 𝒴.str p
          = 𝒴.str ((𝒴.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj p) :=
            (str_pullback 𝒴 (ce x) p).symm
        _ = 𝒴.str ((ψ.app (.mk (op (cov x)))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) :=
            str_eq_of_hom 𝒴 cα.hom
        _ = cs x ≫ 𝒳.atlasStr A := hψstr (cov x) (cs x)
        _ = 𝒳.str ((A.map.app (.mk (op (cov x)))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) :=
            (str_atlasMap 𝒳 A (cov x) (cs x)).symm
        _ = 𝒳.str ((𝒳.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj x) :=
            str_eq_of_hom 𝒳 (cε x).hom
        _ = ce x ≫ 𝒳.str x := str_pullback 𝒳 (ce x) x
    · -- Compatibility: the descent-datum Hom condition for `hp.hom`.
      intro W f₁ f₂ h
      have hcomm := hp.hom.comm_assoc (i₁ := PUnit.unit) (i₂ := PUnit.unit) (f₁ ≫ ce x) f₁ f₂ rfl h.symm
        (((Cat.Hom.toNatIso (ψ.naturality f₂.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv)
      rw [hDhom] at hcomm
      have hcomm' : (𝒴.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map (hp.hom.hom PUnit.unit) ≫
            ((Cat.Hom.toNatIso (ψ.naturality f₁.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv ≫
            (θ (atlasLiftIso A (ce x) (cε x) f₁ f₂ h)).hom ≫
            ((Cat.Hom.toNatIso (ψ.naturality f₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality f₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv =
        ((𝒴.X.toSchPseudofunctor.toDescentData (fun _ : PUnit.{1} => ce x)).obj p).hom
          (i₁ := PUnit.unit) (i₂ := PUnit.unit) (f₁ ≫ ce x) f₁ f₂ rfl h.symm ≫
          (𝒴.X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map (hp.hom.hom PUnit.unit) ≫
          ((Cat.Hom.toNatIso (ψ.naturality f₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv := by
        simp only [Category.assoc] at hcomm
        exact hcomm
      have hofObj : ((𝒴.X.toSchPseudofunctor.toDescentData
            (fun _ : PUnit.{1} => ce x)).obj p).hom
          (i₁ := PUnit.unit) (i₂ := PUnit.unit) (f₁ ≫ ce x) f₁ f₂ rfl h.symm =
        (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc f₁.op.toLoc
            (f₁ ≫ ce x).op.toLoc).inv.toNatTrans.app p ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc f₂.op.toLoc
            (f₁ ≫ ce x).op.toLoc).hom.toNatTrans.app p := by
        rfl
      rw [hofObj] at hcomm'
      have hmc : ∀ {W : Scheme.{u}} (f : W ⟶ cov x) {q q' : W ⟶ T}
          (hq : f ≫ ce x = q) (hq' : f ≫ ce x = q'),
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc f.op.toLoc q.op.toLoc
            (by rw [← hq]; exact rfl)).hom.toNatTrans.app p =
          eqToHom (congrArg (fun qq : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map qq.op.toLoc).toFunctor.obj p) (hq.symm.trans hq')) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc f.op.toLoc q'.op.toLoc
            (by rw [← hq']; exact rfl)).hom.toNatTrans.app p := by
        intro W f q q' hq hq'
        subst hq
        subst hq'
        have eqToHom_self : ∀ {a : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))} (p : a = a),
            eqToHom p = 𝟙 a := by
          intro a p
          cases p
          rfl
        erw [eqToHom_self, Category.id_comp] <;> rfl
      have hcαhom : cα.hom = hp.hom.hom PUnit.unit := rfl
      rw [hcαhom]
      erw [atlasBetaHom_eq, atlasBetaHom_eq]
      simp only [Category.assoc]
      erw [show (θ (atlasLiftIso A (ce x) (cε x) f₁ f₂ h)).hom =
          (θ (atlasLiftIso A (ce x) (cε x) f₁ f₂ h)).hom ≫
            ((Cat.Hom.toNatIso (ψ.naturality f₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            ((Cat.Hom.toNatIso (ψ.naturality f₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).inv from by
        erw [Iso.hom_inv_id, Category.comp_id]]
      erw [hcomm']
      simp only [Category.assoc]
      simp only [← Cat.Hom₂.comp_app_assoc, Iso.hom_inv_id_assoc, Cat.Hom₂.id_app,
        Category.id_comp]
      erw [hmc f₂ h.symm rfl]
      simp only [Category.assoc]
  choose pobj cα hp using hex
  exact ⟨pobj, cα, fun {T} x => hp x⟩

end HodgeAtoms.Stack.StacksBridge
