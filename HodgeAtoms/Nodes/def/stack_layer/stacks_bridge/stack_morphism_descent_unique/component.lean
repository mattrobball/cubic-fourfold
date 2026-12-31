module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent_unique.candidate
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent_unique.pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent_unique.indep
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data.atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.modification_faithful
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api
import TauCeti.CategoryTheory.Sites.Over.Basic
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsSubcategorySheaf
import StacksFrontier.CategoryTheory.Sites.Descent.StrongTransDescentData

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

set_option backward.isDefEq.respectTransparency false in
/-- The glued component isomorphism: for every object `x` of `𝒳` there is an isomorphism
from `p x` to `q x` in `𝒴`, characterised at every étale surjective atlas lift by the
candidate isomorphism. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent_unique`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent_unique.component"]
theorem exists_atlasCandidateComponent {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (h𝒴 : IsAlgebraicStack 𝒴.X)
    (p q : StackOver.Hom 𝒳 𝒴)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (ηp : Pseudofunctor.StrongTrans.Modification
      (A.map.vcomp (p.left : 𝒳.X.toSchPseudofunctor.StrongTrans
        𝒴.X.toSchPseudofunctor)) ψ)
    (ηq : Pseudofunctor.StrongTrans.Modification
      (A.map.vcomp (q.left : 𝒳.X.toSchPseudofunctor.StrongTrans
        𝒴.X.toSchPseudofunctor)) ψ)
    (hηp : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηp.app (.mk (op T))).toNatTrans.app a))
    (hηq : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηq.app (.mk (op T))).toNatTrans.app a))
    (θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b))
    (hηpθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((p.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (ηp.app (.mk (op T))).toNatTrans.app b =
      (ηp.app (.mk (op T))).toNatTrans.app a ≫ (θ e).hom)
    (hηqθ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((q.left.app (.mk (op T))).toFunctor.mapIso e).hom ≫
        (ηq.app (.mk (op T))).toNatTrans.app b =
      (ηq.app (.mk (op T))).toNatTrans.app a ≫ (θ e).hom) :
    ∃ φ : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
        (p.left.app (.mk (op T))).toFunctor.obj x ⟶
          (q.left.app (.mk (op T))).toFunctor.obj x,
      (∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
        IsIso (φ x)) ∧
      ∀ ⦃T V : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)))
        (e : V ⟶ T),
        ∀ {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V))}
          (ε : (A.map.app (.mk (op V))).toFunctor.obj a ≅
            (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x),
        (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map (φ x) =
          (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).hom := by
  classical
  -- Pullback of the candidate isomorphism to a pulled-back lift, as an iso equality.
  have hpullcandIso : ∀ {T V W : Scheme.{u}}
      (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))) (e : V ⟶ T)
      {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V))}
      (ε : (A.map.app (.mk (op V))).toFunctor.obj a ≅
        (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)
      (f : W ⟶ V) {g : W ⟶ T} (hf : f ≫ e = g),
      ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e f g hf
          ((p.left.app (.mk (op T))).toFunctor.obj x)) ≪≫
        (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso
          (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε) ≪≫
        (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e f g hf
          ((q.left.app (.mk (op T))).toFunctor.obj x))).symm =
      atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq g
        (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a) ≪≫
          (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso ε ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
            g.op.toLoc (congrArg (fun h : W ⟶ T => h.op.toLoc) hf))).app x).symm) := by
    intro T V W x e a ε f g hf
    subst hf
    have hpIso : ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e f (f ≫ e) rfl
          ((p.left.app (.mk (op T))).toFunctor.obj x)) ≪≫
        (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso
          (atlasBetaIso A ψ p.left ηp hηp e ε) =
      atlasBetaIso A ψ p.left ηp hηp (f ≫ e)
          (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a) ≪≫
            (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso ε ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
              (f ≫ e).op.toLoc (by rfl))).app x).symm) ≪≫
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a) :=
      Iso.ext (atlasBetaIso_pullback_hom A ψ p.left ηp hηp e f ε)
    have hqIso : ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e f (f ≫ e) rfl
          ((q.left.app (.mk (op T))).toFunctor.obj x)) ≪≫
        (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso
          (atlasBetaIso A ψ q.left ηq hηq e ε) =
      atlasBetaIso A ψ q.left ηq hηq (f ≫ e)
          (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a) ≪≫
            (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso ε ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
              (f ≫ e).op.toLoc (by rfl))).app x).symm) ≪≫
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a) :=
      Iso.ext (atlasBetaIso_pullback_hom A ψ q.left ηq hηq e f ε)
    have h1 : (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso
          (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε) =
        (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso
            (atlasBetaIso A ψ p.left ηp hηp e ε) ≪≫
          ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso
            (atlasBetaIso A ψ q.left ηq hηq e ε)).symm := by
      apply Iso.ext
      simp [atlasCandidateIso_hom, Iso.trans_hom, Iso.symm_hom]
    have hsymm : ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso
          (atlasBetaIso A ψ q.left ηq hηq e ε)).symm ≪≫
        (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e f (f ≫ e) rfl
          ((q.left.app (.mk (op T))).toFunctor.obj x))).symm =
      (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e f (f ≫ e) rfl
          ((q.left.app (.mk (op T))).toFunctor.obj x)) ≪≫
        (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso
          (atlasBetaIso A ψ q.left ηq hηq e ε)).symm := by
      apply Iso.ext
      simp [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
    rw [h1]
    simp only [Iso.trans_assoc]
    rw [← Iso.trans_assoc, hpIso, hsymm, hqIso]
    apply Iso.ext
    simp only [atlasCandidateIso_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      Iso.symm_inv]
    simp [Category.assoc]
  -- Hom form of the pullback formula.
  have hpullcand : ∀ {T V W : Scheme.{u}}
      (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))) (e : V ⟶ T)
      {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V))}
      (ε : (A.map.app (.mk (op V))).toFunctor.obj a ≅
        (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)
      (f : W ⟶ V) {g : W ⟶ T} (hf : f ≫ e = g),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).hom f g g hf hf =
        (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq g
          (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a) ≪≫
            (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso ε ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
              g.op.toLoc (congrArg (fun h : W ⟶ T => h.op.toLoc) hf))).app x).symm)).hom := by
    intro T V W x e a ε f g hf
    calc Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).hom f g g hf hf
        = (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e f g hf
              ((p.left.app (.mk (op T))).toFunctor.obj x)) ≪≫
            (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso
              (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε) ≪≫
            (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e f g hf
              ((q.left.app (.mk (op T))).toFunctor.obj x))).symm).hom := by
          rw [Stacks.CategoryTheory.Pseudofunctor.pullHom_eq_mapCompIsoApp]
          simp [Iso.trans_hom, Iso.symm_hom]
      _ = (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq g
            (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a) ≪≫
              (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso ε ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
                g.op.toLoc (congrArg (fun h : W ⟶ T => h.op.toLoc) hf))).app x).symm)).hom :=
          congrArg Iso.hom (hpullcandIso x e ε f hf)
  -- Inverse hom form of the pullback formula.
  have hpullcandInv : ∀ {T V W : Scheme.{u}}
      (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))) (e : V ⟶ T)
      {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V))}
      (ε : (A.map.app (.mk (op V))).toFunctor.obj a ≅
        (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)
      (f : W ⟶ V) {g : W ⟶ T} (hf : f ≫ e = g),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).inv f g g hf hf =
        (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq g
          (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a) ≪≫
            (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso ε ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
              g.op.toLoc (congrArg (fun h : W ⟶ T => h.op.toLoc) hf))).app x).symm)).inv := by
    intro T V W x e a ε f g hf
    calc Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).inv f g g hf hf
        = (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e f g hf
              ((q.left.app (.mk (op T))).toFunctor.obj x)) ≪≫
            (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso
              (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).symm ≪≫
            (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e f g hf
              ((p.left.app (.mk (op T))).toFunctor.obj x))).symm).hom := by
          rw [Stacks.CategoryTheory.Pseudofunctor.pullHom_eq_mapCompIsoApp]
          simp [Iso.trans_hom, Iso.symm_hom]
      _ = (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq g
            (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a) ≪≫
              (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso ε ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
                g.op.toLoc (congrArg (fun h : W ⟶ T => h.op.toLoc) hf))).app x).symm)).inv := by
          have h := congrArg Iso.inv (hpullcandIso x e ε f hf)
          simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv] at h
          simpa [Iso.trans_hom, Iso.symm_hom] using h
  -- Choose atlas lifts for every object.
  have hex : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      ∃ (cov : Scheme.{u}) (e : cov ⟶ T) (s : cov ⟶ A.U)
        (ε : (A.map.app (.mk (op cov))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov ⟶ A.U)) from ⟨⟨s⟩⟩) ≅
          (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x),
        Etale e ∧ Surjective e :=
    fun {T} x => atlasLift_exists A x
  choose cov ce cs cε hce using hex
  -- Relation between pulled-back lift isomorphisms at two maps to the chosen cover.
  have hrel : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)))
      {W : Scheme.{u}} (f₁ f₂ : W ⟶ cov x) {g : W ⟶ T}
      (hf₁ : f₁ ≫ ce x = g) (hf₂ : f₂ ≫ ce x = g),
      (((Cat.Hom.toNatIso (A.map.naturality f₁.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≪≫
        (𝒳.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.mapIso (cε x) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc f₁.op.toLoc
          g.op.toLoc (congrArg (fun h : W ⟶ T => h.op.toLoc) hf₁))).app x).symm) =
      atlasCompareIso A (cε x) (cε x) f₁ f₂
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc f₁.op.toLoc
            g.op.toLoc (congrArg (fun h : W ⟶ T => h.op.toLoc) hf₁))).app x).symm ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc f₂.op.toLoc
            g.op.toLoc (congrArg (fun h : W ⟶ T => h.op.toLoc) hf₂))).app x)) ≪≫
        (((Cat.Hom.toNatIso (A.map.naturality f₂.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≪≫
          (𝒳.X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.mapIso (cε x) ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc f₂.op.toLoc
            g.op.toLoc (congrArg (fun h : W ⟶ T => h.op.toLoc) hf₂))).app x).symm) := by
    intro T x W f₁ f₂ g hf₁ hf₂
    rw [atlasCompareIso_eq]
    simp [Iso.trans_assoc]
  -- The component at one object, glued over its chosen cover.
  have hexφ : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      ∃ φx : (p.left.app (.mk (op T))).toFunctor.obj x ⟶
          (q.left.app (.mk (op T))).toFunctor.obj x,
        IsIso φx ∧
        ∀ {V : Scheme.{u}} (e : V ⟶ T)
          {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V))}
          (ε : (A.map.app (.mk (op V))).toFunctor.obj a ≅
            (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x),
          (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map φx =
            (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).hom := by
    intro T x
    haveI : Etale (ce x) := (hce x).1
    haveI : Surjective (ce x) := (hce x).2
    haveI : 𝒴.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := 𝒴.X.isStack
    set κiso : (𝒴.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj
          ((p.left.app (.mk (op T))).toFunctor.obj x) ≅
        (𝒴.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj
          ((q.left.app (.mk (op T))).toFunctor.obj x) :=
      atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq (ce x) (cε x) with hκdef
    have hP : Presieve.IsSheaf (Scheme.fppfTopology.over T)
        (𝒴.X.toSchPseudofunctor.presheafHom ((p.left.app (.mk (op T))).toFunctor.obj x)
          ((q.left.app (.mk (op T))).toFunctor.obj x)) :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (Pseudofunctor.IsPrestack.isSheaf Scheme.fppfTopology _ _)
    have hPinv : Presieve.IsSheaf (Scheme.fppfTopology.over T)
        (𝒴.X.toSchPseudofunctor.presheafHom ((q.left.app (.mk (op T))).toFunctor.obj x)
          ((p.left.app (.mk (op T))).toFunctor.obj x)) :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (Pseudofunctor.IsPrestack.isSheaf Scheme.fppfTopology _ _)
    have hcov : Sieve.ofArrows (fun _ : PUnit.{1} => cov x) (fun _ => ce x) ∈
        Scheme.fppfTopology T := by
      simpa [Sieve.ofArrows, Presieve.ofArrows_pUnit] using
        Precoverage.generate_mem_toGrothendieck
          (Scheme.Hom.singleton_mem_fppfPrecoverage (ce x))
    let g₀ : Over.mk (ce x) ⟶ Over.mk (𝟙 T) := Over.homMk (ce x) (Category.comp_id _)
    have hsh : Presieve.IsSheafFor
        (𝒴.X.toSchPseudofunctor.presheafHom ((p.left.app (.mk (op T))).toFunctor.obj x)
          ((q.left.app (.mk (op T))).toFunctor.obj x))
        (Presieve.ofArrows (fun _ : PUnit.{1} => Over.mk (ce x)) (fun _ => g₀)) :=
      hP.isSheafFor_ofArrows_over _ (by exact hcov)
    have hshInv : Presieve.IsSheafFor
        (𝒴.X.toSchPseudofunctor.presheafHom ((q.left.app (.mk (op T))).toFunctor.obj x)
          ((p.left.app (.mk (op T))).toFunctor.obj x))
        (Presieve.ofArrows (fun _ : PUnit.{1} => Over.mk (ce x)) (fun _ => g₀)) :=
      hPinv.isSheafFor_ofArrows_over _ (by exact hcov)
    have hcompat : ∀ (_j _j' : PUnit.{1}) (A' : Over T)
        (a b : A' ⟶ Over.mk (ce x)), a ≫ g₀ = b ≫ g₀ →
        (𝒴.X.toSchPseudofunctor.presheafHom ((p.left.app (.mk (op T))).toFunctor.obj x)
          ((q.left.app (.mk (op T))).toFunctor.obj x)).map a.op κiso.hom =
        (𝒴.X.toSchPseudofunctor.presheafHom ((p.left.app (.mk (op T))).toFunctor.obj x)
          ((q.left.app (.mk (op T))).toFunctor.obj x)).map b.op κiso.hom := by
      intro _ _ A' a b _
      have ha : a.left ≫ ce x = A'.hom := a.w
      have hb : b.left ≫ ce x = A'.hom := b.w
      refine (hpullcand x (ce x) (cε x) a.left ha).trans ?_
      refine (congrArg Iso.hom (atlasCandidateIso_indep A ψ p.left q.left ηp ηq hηp hηq θ
        hηpθ hηqθ A'.hom _ _ _ (hrel x a.left b.left ha hb)).symm).trans ?_
      exact (hpullcand x (ce x) (cε x) b.left hb).symm
    have hcompatInv : ∀ (_j _j' : PUnit.{1}) (A' : Over T)
        (a b : A' ⟶ Over.mk (ce x)), a ≫ g₀ = b ≫ g₀ →
        (𝒴.X.toSchPseudofunctor.presheafHom ((q.left.app (.mk (op T))).toFunctor.obj x)
          ((p.left.app (.mk (op T))).toFunctor.obj x)).map a.op κiso.inv =
        (𝒴.X.toSchPseudofunctor.presheafHom ((q.left.app (.mk (op T))).toFunctor.obj x)
          ((p.left.app (.mk (op T))).toFunctor.obj x)).map b.op κiso.inv := by
      intro _ _ A' a b _
      have ha : a.left ≫ ce x = A'.hom := a.w
      have hb : b.left ≫ ce x = A'.hom := b.w
      refine (hpullcandInv x (ce x) (cε x) a.left ha).trans ?_
      refine (congrArg Iso.inv (atlasCandidateIso_indep A ψ p.left q.left ηp ηq hηp hηq θ
        hηpθ hηqθ A'.hom _ _ _ (hrel x a.left b.left ha hb)).symm).trans ?_
      exact (hpullcandInv x (ce x) (cε x) b.left hb).symm
    obtain ⟨t, ht, -⟩ :=
      Stacks.AlgebraicGeometry.ExtendingFunctors.existsUnique_section_of_isSheafFor_ofArrows
        (fun _ : PUnit.{1} => Over.mk (ce x)) (fun _ => g₀) hsh (fun _ => κiso.hom) hcompat
    obtain ⟨tinv, htinv, -⟩ :=
      Stacks.AlgebraicGeometry.ExtendingFunctors.existsUnique_section_of_isSheafFor_ofArrows
        (fun _ : PUnit.{1} => Over.mk (ce x)) (fun _ => g₀) hshInv (fun _ => κiso.inv)
        hcompatInv
    have ht_pull : Pseudofunctor.LocallyDiscreteOpToCat.pullHom t (ce x) (ce x) (ce x)
        (Category.comp_id _) (Category.comp_id _) = κiso.hom := ht PUnit.unit
    have htinv_pull : Pseudofunctor.LocallyDiscreteOpToCat.pullHom tinv (ce x) (ce x) (ce x)
        (Category.comp_id _) (Category.comp_id _) = κiso.inv := htinv PUnit.unit
    have hconv : ∀ {W : Scheme.{u}} (g : W ⟶ T)
        {z₁ : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))}
        {z₂ : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))}
        (m : z₁ ⟶ z₂),
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv m) g g g
            (Category.comp_id g) (Category.comp_id g) =
          (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map m := by
      intro W g z₁ z₂ m
      have hcong : 𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv m =
          ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).symm.app z₁).inv ≫ m ≫
            ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op T)))).symm.app z₂).hom :=
        Iso.homCongr_apply _ _ _
      simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom,
        Pseudofunctor.mapComp'_id_comp_hom_app, Pseudofunctor.mapComp'_id_comp_inv_app]
      rw [hcong]
      simp [Pseudofunctor.mapComp'_id_comp_hom_app, Pseudofunctor.mapComp'_id_comp_inv_app]
      have e1 : (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).inv.toNatTrans.app z₁ ≫
          (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app z₁ = 𝟙 _ := by
        rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
        rfl
      have e2 : (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).inv.toNatTrans.app z₂ ≫
          (𝒴.X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app z₂ = 𝟙 _ := by
        rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
        rfl
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      rw [← Category.assoc, e1, congrArg (fun z => m ≫ z) e2]
      exact (Category.id_comp _).trans (Category.comp_id m)
    set φx := 𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv.symm t with hφxdef
    set ψx := 𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv.symm tinv with hψxdef
    have hφpull : (𝒴.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.map φx =
        κiso.hom := by
      have h1 := hconv (ce x) φx
      simp only [hφxdef, Equiv.apply_symm_apply] at h1
      rw [ht_pull] at h1
      exact h1.symm
    have hψpull : (𝒴.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.map ψx =
        κiso.inv := by
      have h1 := hconv (ce x) ψx
      simp only [hψxdef, Equiv.apply_symm_apply] at h1
      rw [htinv_pull] at h1
      exact h1.symm
    have hφψ : φx ≫ ψx = 𝟙 _ := by
      apply eq_of_pullback_map_eq_of_etale_surjective (ce x) (hce x).1 (hce x).2
      simp only [Functor.map_comp, hφpull, hψpull, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id]
    have hψφ : ψx ≫ φx = 𝟙 _ := by
      apply eq_of_pullback_map_eq_of_etale_surjective (ce x) (hce x).1 (hce x).2
      simp only [Functor.map_comp, hφpull, hψpull, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id]
    have hφiso : IsIso φx := ⟨⟨ψx, hφψ, hψφ⟩⟩
    have hchar : ∀ {V : Scheme.{u}} (e : V ⟶ T)
        {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V))}
        (ε : (A.map.app (.mk (op V))).toFunctor.obj a ≅
          (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x),
        (𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map φx =
          (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).hom := by
      intro V e a ε
      obtain ⟨⟨s⟩⟩ := a
      set π₁ := Limits.pullback.fst e (ce x) with hπ₁def
      set π₂ := Limits.pullback.snd e (ce x) with hπ₂def
      have hfste : π₁ ≫ e = π₂ ≫ ce x := Limits.pullback.condition
      set εfst := ((Cat.Hom.toNatIso (A.map.naturality π₁.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)) ≪≫
        (𝒳.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.mapIso ε ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc π₁.op.toLoc
          (π₁ ≫ e).op.toLoc (by rfl))).app x).symm with hεfstdef
      set εsnd := ((Cat.Hom.toNatIso (A.map.naturality π₂.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)) ≪≫
        (𝒳.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.mapIso (cε x) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
          (π₁ ≫ e).op.toLoc
          (congrArg (fun h : Limits.pullback e (ce x) ⟶ T => h.op.toLoc) hfste.symm))).app x).symm
        with hεsnddef
      set eθ := atlasCompareIso A (cε x) ε π₂ π₁
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
            (π₁ ≫ e).op.toLoc
            (congrArg (fun h : Limits.pullback e (ce x) ⟶ T => h.op.toLoc) hfste.symm))).app x).symm ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc π₁.op.toLoc
            (π₁ ≫ e).op.toLoc (by rfl))).app x)) with heθdef
      have hε : εsnd = eθ ≪≫ εfst := by
        simp only [hεsnddef, hεfstdef, heθdef]
        rw [atlasCompareIso_eq]
        simp [Iso.trans_assoc]
      have hindep : atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq (π₁ ≫ e) εfst =
          atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq (π₁ ≫ e) εsnd :=
        atlasCandidateIso_indep A ψ p.left q.left ηp ηq hηp hηq θ hηpθ hηqθ (π₁ ≫ e) eθ
          εsnd εfst hε
      have hleft_eq : (𝒴.X.toSchPseudofunctor.map (π₁ ≫ e).op.toLoc).toFunctor.map φx =
          ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
            ((p.left.app (.mk (op T))).toFunctor.obj x)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map
              ((𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map φx) ≫
            ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
              ((q.left.app (.mk (op T))).toFunctor.obj x)).inv := by
        calc (𝒴.X.toSchPseudofunctor.map (π₁ ≫ e).op.toLoc).toFunctor.map φx
            = Pseudofunctor.LocallyDiscreteOpToCat.pullHom
                (𝒴.X.toSchPseudofunctor.presheafHomObjHomEquiv φx) (π₁ ≫ e) (π₁ ≫ e)
                (π₁ ≫ e) (Category.comp_id _) (Category.comp_id _) :=
              (hconv (π₁ ≫ e) φx).symm
          _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom
                ((𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map φx) π₁ (π₁ ≫ e)
                (π₁ ≫ e) rfl rfl := by
              rw [← hconv e φx]
              simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom]
          _ = ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
                ((p.left.app (.mk (op T))).toFunctor.obj x)).hom ≫
              (𝒴.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map
                ((𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map φx) ≫
              ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
                ((q.left.app (.mk (op T))).toFunctor.obj x)).inv := by
              rw [Stacks.CategoryTheory.Pseudofunctor.pullHom_eq_mapCompIsoApp]
      have hmid2 : (𝒴.X.toSchPseudofunctor.map (π₁ ≫ e).op.toLoc).toFunctor.map φx =
          (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq (π₁ ≫ e) εsnd).hom := by
        calc (𝒴.X.toSchPseudofunctor.map (π₁ ≫ e).op.toLoc).toFunctor.map φx
            = Pseudofunctor.LocallyDiscreteOpToCat.pullHom t (π₁ ≫ e) (π₁ ≫ e)
                (π₁ ≫ e) (Category.comp_id _) (Category.comp_id _) := by
              rw [← hconv (π₁ ≫ e) φx]
              simp only [hφxdef, Equiv.apply_symm_apply]
          _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom t (π₂ ≫ ce x) (π₁ ≫ e)
                (π₁ ≫ e) ((Category.comp_id _).trans hfste.symm)
                ((Category.comp_id _).trans hfste.symm) := by
              simp only [hfste]
          _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom κiso.hom π₂ (π₁ ≫ e)
                (π₁ ≫ e) hfste.symm hfste.symm := by
              rw [← ht_pull]
              simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom]
          _ = (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq (π₁ ≫ e) εsnd).hom :=
              hpullcand x (ce x) (cε x) π₂ hfste.symm
      have hright_eq : (𝒴.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map
            (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).hom =
          ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
            ((p.left.app (.mk (op T))).toFunctor.obj x)).inv ≫
            (𝒴.X.toSchPseudofunctor.map (π₁ ≫ e).op.toLoc).toFunctor.map φx ≫
            ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
              ((q.left.app (.mk (op T))).toFunctor.obj x)).hom := by
        have h1 : ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
              ((p.left.app (.mk (op T))).toFunctor.obj x)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map
              (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).hom ≫
            ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
              ((q.left.app (.mk (op T))).toFunctor.obj x)).inv =
            (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq (π₁ ≫ e) εfst).hom := by
          rw [← hpullcand x e ε π₁ rfl, Stacks.CategoryTheory.Pseudofunctor.pullHom_eq_mapCompIsoApp]
        calc (𝒴.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map
              (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).hom
            = ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
                ((p.left.app (.mk (op T))).toFunctor.obj x)).inv ≫
              (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
                  ((p.left.app (.mk (op T))).toFunctor.obj x)).hom ≫
                (𝒴.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map
                  (atlasCandidateIso A ψ p.left q.left ηp ηq hηp hηq e ε).hom ≫
                ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
                  ((q.left.app (.mk (op T))).toFunctor.obj x)).inv) ≫
              ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
                ((q.left.app (.mk (op T))).toFunctor.obj x)).hom := by
              simp [Category.assoc]
          _ = ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
                ((p.left.app (.mk (op T))).toFunctor.obj x)).inv ≫
              (𝒴.X.toSchPseudofunctor.map (π₁ ≫ e).op.toLoc).toFunctor.map φx ≫
              ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
                ((q.left.app (.mk (op T))).toFunctor.obj x)).hom := by
              rw [h1, congrArg Iso.hom hindep, ← hmid2]
      have hleft_eq' : (𝒴.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map
            ((𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map φx) =
          ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
            ((p.left.app (.mk (op T))).toFunctor.obj x)).inv ≫
            (𝒴.X.toSchPseudofunctor.map (π₁ ≫ e).op.toLoc).toFunctor.map φx ≫
            ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
              ((q.left.app (.mk (op T))).toFunctor.obj x)).hom := by
        calc (𝒴.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map
              ((𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map φx)
            = ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
                ((p.left.app (.mk (op T))).toFunctor.obj x)).inv ≫
              (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
                  ((p.left.app (.mk (op T))).toFunctor.obj x)).hom ≫
                (𝒴.X.toSchPseudofunctor.map π₁.op.toLoc).toFunctor.map
                  ((𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map φx) ≫
                ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
                  ((q.left.app (.mk (op T))).toFunctor.obj x)).inv) ≫
              ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
                ((q.left.app (.mk (op T))).toFunctor.obj x)).hom := by
              simp [Category.assoc]
          _ = ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
                ((p.left.app (.mk (op T))).toFunctor.obj x)).inv ≫
              (𝒴.X.toSchPseudofunctor.map (π₁ ≫ e).op.toLoc).toFunctor.map φx ≫
              ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp 𝒴.X.toSchPseudofunctor) e π₁ (π₁ ≫ e) rfl
                ((q.left.app (.mk (op T))).toFunctor.obj x)).hom := by
              rw [← hleft_eq]
      apply eq_of_pullback_map_eq_of_etale_surjective π₁ inferInstance inferInstance
      rw [hleft_eq', hright_eq]
    exact ⟨φx, hφiso, hchar⟩
  choose φ hφiso hφchar using hexφ
  exact ⟨φ, hφiso, fun {T V} x e {a} ε => hφchar x e ε⟩

end HodgeAtoms.Stack.StacksBridge
