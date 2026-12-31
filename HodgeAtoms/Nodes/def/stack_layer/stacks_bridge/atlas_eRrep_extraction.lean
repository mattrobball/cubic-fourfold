module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Extraction of fibre morphisms from morphisms of `ToBigFppfObj` lying over a site morphism:
for `φ : a ⟶ b` over `u : W ⟶ W'`, with `a.base = W` and `b.base = W'`, the extracted morphism
goes from the transport of `a.fiber` to the fibre over `W` to the pullback along `u` of the
transport of `b.fiber`. It is characterised by the Grothendieck-construction specification
below, sends identities to inverse `mapId` components, respects composition, is injective for
fixed endpoints and base data, and its vertical form (followed by the `mapId` hom component)
respects identities and composition. -/
@[blueprint "atlas_eRrep_extraction"]
theorem exists_extractionFamily (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) :
    ∃ ψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
        (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b),
        (toBigFppfProj B S hS 𝒳).IsHomLift u φ →
        ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
          a.fiber ⟶
          (𝒳.X.toSchPseudofunctor.map
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber)),
      (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a : ToBigFppfObj B S hS 𝒳} (ha : a.base = W)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) (𝟙 a)),
        ψ ha ha (𝟙 W) (𝟙 a) hφ =
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).inv.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
              a.fiber)) ∧
      (∀ {W W' W'' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
          (ha : a.base = W) (hb : b.base = W') (hc : c.base = W'') (u : W ⟶ W') (v : W' ⟶ W'')
          (φ : a ⟶ b) (χ : b ⟶ c)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ)
          (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift v χ),
        ψ ha hc (u ≫ v) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance) =
          ψ ha hb u φ hφ ≫
            (𝒳.X.toSchPseudofunctor.map
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.map
              (ψ hb hc v χ hχ) ≫
            (𝒳.X.toSchPseudofunctor.mapComp
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v).op.toLoc
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).inv.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W''.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber)) ∧
      (∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
          (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ),
        (show (⟨W.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
              a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
          ⟨W'.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber⟩ from
          ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u, ψ ha hb u φ hφ⟩) ≫
          (show (⟨W'.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                  W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨b.base.left.obj, b.fiber⟩ from
            ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W'.left.obj ⟶ b.base.left.obj), 𝟙 _⟩) =
          (show (⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨a.base.left.obj, a.fiber⟩ from
            ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
            (show (⟨a.base.left.obj, a.fiber⟩ :
                Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩)) ∧
      (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a : ToBigFppfObj B S hS 𝒳} (ha : a.base = W)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) (𝟙 a)),
        ψ ha ha (𝟙 W) (𝟙 a) hφ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber) =
          𝟙 _) ∧
      (∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
          (ha : a.base = W) (hb : b.base = W) (hc : c.base = W)
          (φ : a ⟶ b) (χ : b ⟶ c)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) φ)
          (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) χ),
        ψ ha hc (𝟙 W) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance) ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber) =
          (ψ ha hb (𝟙 W) φ hφ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber)) ≫
          (ψ hb hc (𝟙 W) χ hχ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
              ((𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber))) ∧
      (∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
          (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ χ : a ⟶ b)
          (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ)
          (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift u χ),
        ψ ha hb u φ hφ = ψ ha hb u χ hχ → φ = χ) := by
  classical
  have hκIso : ∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a : ToBigFppfObj B S hS 𝒳} (ha : a.base = W),
      IsIso ((Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) a.fiber
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj))) :
        (⟨W.left.obj,
          (𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
            a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
          ⟨a.base.left.obj, a.fiber⟩) := by
    intro W a ha
    haveI : Functor.IsStronglyCartesian
        (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj))
        (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) a.fiber
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj))) :=
      Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift _ _
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso
      (Pseudofunctor.CoGrothendieck.forget 𝒳.X.toSchPseudofunctor)
      ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
          W.left.obj ⟶ a.base.left.obj))
      (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) a.fiber
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)))
  have hbase : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
      (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b)
      (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ),
      (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) a.fiber
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)) ≫
        (show (⟨a.base.left.obj, a.fiber⟩ :
            Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
          ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩) ≫
        (@CategoryTheory.inv _ _ _ _
          (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) b.fiber
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W'.left.obj ⟶ b.base.left.obj))) (hκIso hb))).base =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u := by
    intro W W' a b ha hb u φ hφ
    haveI := hκIso hb
    have e1 : ∀ {X : Scheme.{u}} (h : X = X), eqToHom h = 𝟙 X := by
      intro X h
      rw [proof_irrel h rfl, eqToHom_refl]
    have e1C : ∀ {X : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (h : X = X), eqToHom h = 𝟙 X := by
      intro X h
      rw [proof_irrel h rfl, eqToHom_refl]
    have hφs : φ.base.left.hom =
        eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u ≫
        eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) := by
      have hfac := IsHomLift.fac' (toBigFppfProj B S hS 𝒳) u φ
      have hmap := toBigFppfProj_map B S hS 𝒳 φ
      have hφC : φ.base =
          eqToHom (toBigFppfProj_obj B S hS 𝒳 a).symm ≫
            eqToHom (IsHomLift.domain_eq (toBigFppfProj B S hS 𝒳) u φ) ≫ u ≫
            eqToHom (IsHomLift.codomain_eq (toBigFppfProj B S hS 𝒳) u φ).symm ≫
            eqToHom (toBigFppfProj_obj B S hS 𝒳 b) := by
        calc φ.base = (eqToHom (toBigFppfProj_obj B S hS 𝒳 a).symm ≫
              eqToHom (toBigFppfProj_obj B S hS 𝒳 a)) ≫ φ.base ≫
              (eqToHom (toBigFppfProj_obj B S hS 𝒳 b).symm ≫
                eqToHom (toBigFppfProj_obj B S hS 𝒳 b)) := by
              rw [eqToHom_trans, eqToHom_trans]; simp only [e1C, Category.id_comp, Category.comp_id]
          _ = eqToHom (toBigFppfProj_obj B S hS 𝒳 a).symm ≫
              (eqToHom (toBigFppfProj_obj B S hS 𝒳 a) ≫ φ.base ≫
                eqToHom (toBigFppfProj_obj B S hS 𝒳 b).symm) ≫
              eqToHom (toBigFppfProj_obj B S hS 𝒳 b) := by
            simp only [Category.assoc]
          _ = eqToHom (toBigFppfProj_obj B S hS 𝒳 a).symm ≫
              (eqToHom (IsHomLift.domain_eq (toBigFppfProj B S hS 𝒳) u φ) ≫ u ≫
                eqToHom (IsHomLift.codomain_eq (toBigFppfProj B S hS 𝒳) u φ).symm) ≫
              eqToHom (toBigFppfProj_obj B S hS 𝒳 b) := by
            rw [← hmap, hfac]
          _ = eqToHom (toBigFppfProj_obj B S hS 𝒳 a).symm ≫
              eqToHom (IsHomLift.domain_eq (toBigFppfProj B S hS 𝒳) u φ) ≫ u ≫
              eqToHom (IsHomLift.codomain_eq (toBigFppfProj B S hS 𝒳) u φ).symm ≫
              eqToHom (toBigFppfProj_obj B S hS 𝒳 b) := by
            simp only [Category.assoc]
      have eleft : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (h : X = Y),
          eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj h) =
            eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) h) := by
        intro X Y h
        rw [proof_irrel (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj h)
          (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) h)]
      have h := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map hφC
      simp only [Functor.map_comp, eqToHom_map, eleft] at h
      have e1' : eqToHom ((congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
              (toBigFppfProj_obj B S hS 𝒳 a).symm).trans
            (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
              (IsHomLift.domain_eq (toBigFppfProj B S hS 𝒳) u φ))) =
            eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha) :=
        congrArg eqToHom (proof_irrel _ _)
      have e2' : eqToHom ((congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
              (IsHomLift.codomain_eq (toBigFppfProj B S hS 𝒳) u φ).symm).trans
            (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
              (toBigFppfProj_obj B S hS 𝒳 b))) =
            eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :=
        congrArg eqToHom (proof_irrel _ _)
      calc φ.base.left.hom =
            eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
                (toBigFppfProj_obj B S hS 𝒳 a).symm) ≫
              eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
                (IsHomLift.domain_eq (toBigFppfProj B S hS 𝒳) u φ)) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u ≫
              eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
                (IsHomLift.codomain_eq (toBigFppfProj B S hS 𝒳) u φ).symm) ≫
              eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
                (toBigFppfProj_obj B S hS 𝒳 b)) := h
        _ = (eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
                (toBigFppfProj_obj B S hS 𝒳 a).symm) ≫
              eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
                (IsHomLift.domain_eq (toBigFppfProj B S hS 𝒳) u φ))) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u ≫
              (eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
                  (IsHomLift.codomain_eq (toBigFppfProj B S hS 𝒳) u φ).symm) ≫
                eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
                  (toBigFppfProj_obj B S hS 𝒳 b))) := by
            simp only [Category.assoc]
        _ = eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha) ≫
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u ≫
              eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) := by
            rw [eqToHom_trans, eqToHom_trans, e1', e2']
    have hinv : (asIso (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) b.fiber
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)))
          ).inv.base =
        eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb) := by
      have hcomp : (asIso (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) b.fiber
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)))
            ).inv.base ≫
          eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) =
          𝟙 b.base.left.obj :=
        congrArg Pseudofunctor.CoGrothendieck.Hom.base
          (asIso (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) b.fiber
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)))
            ).inv_hom_id
      exact (cancel_mono (eqToHom
        (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm))).mp
        (hcomp.trans ((e1 _).symm.trans (eqToHom_trans _ _).symm))
    show eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) ≫
        φ.base.left.hom ≫
        (asIso (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) b.fiber
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)))
          ).inv.base =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u
    rw [hinv, hφs]
    calc eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) ≫
          (eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
              ha) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u ≫
          eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
            hb.symm)) ≫
          eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb)
        = (eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) ≫
            eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
              ha)) ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u ≫
            (eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj)
                hb.symm) ≫
              eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb)) := by
          simp only [Category.assoc]
      _ = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u := by
          rw [eqToHom_trans, eqToHom_trans]; simp only [e1, Category.id_comp, Category.comp_id]
  let ψ : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
      (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b),
      (toBigFppfProj B S hS 𝒳).IsHomLift u φ →
      ((𝒳.X.toSchPseudofunctor.map
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
          W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
        a.fiber ⟶
        (𝒳.X.toSchPseudofunctor.map
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
          W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
            b.fiber)) :=
    fun {W W' a b} ha hb u φ hφ =>
    (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) a.fiber
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)) ≫
      (show (⟨a.base.left.obj, a.fiber⟩ :
          Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
        ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩) ≫
      (@CategoryTheory.inv _ _ _ _
        (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) b.fiber
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W'.left.obj ⟶ b.base.left.obj))) (hκIso hb))).fiber ≫
      (𝒳.X.toSchPseudofunctor.map₂
        (eqToHom (congrArg (fun s : W.left.obj ⟶ W'.left.obj => s.op.toLoc) (hbase ha hb u φ hφ)))).toNatTrans.app _
  have hCo : ∀ {a b c : ToBigFppfObj B S hS 𝒳} (φ : a ⟶ b) (χ : b ⟶ c),
      (show (⟨a.base.left.obj, a.fiber⟩ :
          Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
        ⟨c.base.left.obj, c.fiber⟩ from ⟨(φ ≫ χ).base.left.hom, (φ ≫ χ).fiber⟩) =
        (show (⟨a.base.left.obj, a.fiber⟩ :
            Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
          ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩) ≫
          (show (⟨b.base.left.obj, b.fiber⟩ :
              Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨c.base.left.obj, c.fiber⟩ from ⟨χ.base.left.hom, χ.fiber⟩) := by
    intro a b c φ χ
    exact Pseudofunctor.CoGrothendieck.Hom.ext _ _
      (congrArg (fun g : a.base ⟶ c.base => g.left.hom)
        (toBigFppfObj_comp_base B S hS φ χ))
      ((toBigFppfObj_comp_fiber B S hS φ χ).trans (Category.comp_id _).symm)
  have spec : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
      (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ : a ⟶ b)
      (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ),
      (show (⟨W.left.obj,
          (𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
            a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
        ⟨W'.left.obj,
          (𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
            b.fiber⟩ from
        ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u, ψ ha hb u φ hφ⟩) ≫
        (show (⟨W'.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
          ⟨b.base.left.obj, b.fiber⟩ from
          ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj), 𝟙 _⟩) =
        (show (⟨W.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
              a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
          ⟨a.base.left.obj, a.fiber⟩ from
          ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
          (show (⟨a.base.left.obj, a.fiber⟩ :
              Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩) := by
    intro W W' a b ha hb u φ hφ
    haveI := hκIso hb
    have hΦ : (show (⟨W.left.obj,
          (𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
            a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
        ⟨W'.left.obj,
          (𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
            W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
            b.fiber⟩ from
        ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u, ψ ha hb u φ hφ⟩) =
        Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) a.fiber
          ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)) ≫
          (show (⟨a.base.left.obj, a.fiber⟩ :
              Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩) ≫
          inv (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) b.fiber
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W'.left.obj ⟶ b.base.left.obj))) := by
      exact Pseudofunctor.CoGrothendieck.Hom.ext _ _
        (hbase ha hb u φ hφ).symm
        (by
          show (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) a.fiber
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)) ≫
            (show (⟨a.base.left.obj, a.fiber⟩ :
                Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩) ≫
            inv (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) b.fiber
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj)))).fiber ≫
          (𝒳.X.toSchPseudofunctor.map₂
            (eqToHom (congrArg (fun s : W.left.obj ⟶ W'.left.obj => s.op.toLoc)
              (hbase ha hb u φ hφ)))).toNatTrans.app _ =
          (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) a.fiber
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)) ≫
            (show (⟨a.base.left.obj, a.fiber⟩ :
                Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩) ≫
            inv (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) b.fiber
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj)))).fiber ≫ eqToHom _
          simp only [PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app])
    calc (show (⟨W.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
              a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
          ⟨W'.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber⟩ from
          ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u, ψ ha hb u φ hφ⟩) ≫
          (show (⟨W'.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                  W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨b.base.left.obj, b.fiber⟩ from
            ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W'.left.obj ⟶ b.base.left.obj), 𝟙 _⟩)
        = (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) a.fiber
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)) ≫
            (show (⟨a.base.left.obj, a.fiber⟩ :
                Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩) ≫
            inv (Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) b.fiber
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj))) ≫
            (show (⟨W'.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                    W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                  b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨b.base.left.obj, b.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj), 𝟙 _⟩)) := by
          rw [hΦ]; simp only [Category.assoc]
      _ = (show (⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨a.base.left.obj, a.fiber⟩ from
            ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
            (show (⟨a.base.left.obj, a.fiber⟩ :
                Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩) := by
          simp [Category.assoc]
  have hid : ∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a : ToBigFppfObj B S hS 𝒳} (ha : a.base = W)
      (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) (𝟙 a)),
      ψ ha ha (𝟙 W) (𝟙 a) hφ =
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).inv.toNatTrans.app
          ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
          W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
            a.fiber) := by
    intro W a ha hφ
    haveI := hκIso ha
    have hIdCo : (show (⟨a.base.left.obj, a.fiber⟩ :
        Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
      ⟨a.base.left.obj, a.fiber⟩ from ⟨(show ToBigFppfHom a a from 𝟙 a).base.left.hom, (show ToBigFppfHom a a from 𝟙 a).fiber⟩) = 𝟙 _ :=
      Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
        ((toBigFppfObj_id_fiber B S hS a).trans (Category.comp_id _).symm)
    have h1 : (show (⟨W.left.obj,
          (𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
            a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
        ⟨W.left.obj,
          (𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
            a.fiber⟩ from
        ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W), ψ ha ha (𝟙 W) (𝟙 a) hφ⟩) = 𝟙 _ := by
      apply (cancel_mono (Pseudofunctor.CoGrothendieck.cartesianLift
        (F := 𝒳.X.toSchPseudofunctor) a.fiber
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
          W.left.obj ⟶ a.base.left.obj)))).mp
      calc (show (⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber⟩ from
            ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W), ψ ha ha (𝟙 W) (𝟙 a) hφ⟩) ≫
            Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) a.fiber
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj))
          = (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ from
              ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W), ψ ha ha (𝟙 W) (𝟙 a) hφ⟩) ≫
              (show (⟨W.left.obj,
                  (𝒳.X.toSchPseudofunctor.map
                    ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                    W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                    a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨a.base.left.obj, a.fiber⟩ from
                ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) := rfl
        _ = (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨a.base.left.obj, a.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
              (show (⟨a.base.left.obj, a.fiber⟩ :
                  Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨a.base.left.obj, a.fiber⟩ from ⟨(show ToBigFppfHom a a from 𝟙 a).base.left.hom, (show ToBigFppfHom a a from 𝟙 a).fiber⟩) :=
            spec ha ha (𝟙 W) (𝟙 a) hφ
        _ = 𝟙 _ ≫ Pseudofunctor.CoGrothendieck.cartesianLift
              (F := 𝒳.X.toSchPseudofunctor) a.fiber
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)) := by
            rw [hIdCo]; simp
    exact eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj h1).2
  have hvertid : ∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a : ToBigFppfObj B S hS 𝒳} (ha : a.base = W)
      (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) (𝟙 a)),
      ψ ha ha (𝟙 W) (𝟙 a) hφ ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
          W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
              a.fiber) =
        𝟙 _ := by
    intro W a ha hφ
    rw [hid ha hφ]
    simp
  have hcomp : ∀ {W W' W'' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
      (ha : a.base = W) (hb : b.base = W') (hc : c.base = W'') (u : W ⟶ W') (v : W' ⟶ W'')
      (φ : a ⟶ b) (χ : b ⟶ c)
      (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ)
      (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift v χ),
      ψ ha hc (u ≫ v) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance) =
        ψ ha hb u φ hφ ≫
          (𝒳.X.toSchPseudofunctor.map
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).toFunctor.map
            (ψ hb hc v χ hχ) ≫
          (𝒳.X.toSchPseudofunctor.mapComp
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v).op.toLoc
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).op.toLoc).inv.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
          W''.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
              c.fiber) := by
    intro W W' W'' a b c ha hb hc u v φ χ hφ hχ
    haveI := hκIso hc
    have hspec1 := spec ha hb u φ hφ
    have hspec2 := spec hb hc v χ hχ
    have hspecC := spec ha hc (u ≫ v) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance)
    have hΦ : (show (⟨W.left.obj,
          (𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
            a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
        ⟨W''.left.obj,
          (𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W''.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
            c.fiber⟩ from
        ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (u ≫ v),
          ψ ha hc (u ≫ v) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance)⟩) =
        (show (⟨W.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
              a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
          ⟨W'.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber⟩ from
          ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u, ψ ha hb u φ hφ⟩) ≫
          (show (⟨W'.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨W''.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                W''.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber⟩ from
            ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v, ψ hb hc v χ hχ⟩) := by
      apply (cancel_mono (Pseudofunctor.CoGrothendieck.cartesianLift
        (F := 𝒳.X.toSchPseudofunctor) c.fiber
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
          W''.left.obj ⟶ c.base.left.obj)))).mp
      calc (show (⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨W''.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                W''.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber⟩ from
            ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (u ≫ v),
              ψ ha hc (u ≫ v) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance)⟩) ≫
            Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) c.fiber
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                W''.left.obj ⟶ c.base.left.obj))
          = (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨W''.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                  W''.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                  c.fiber⟩ from
              ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (u ≫ v),
                ψ ha hc (u ≫ v) (φ ≫ χ) (by have := hφ; have := hχ; infer_instance)⟩) ≫
              (show (⟨W''.left.obj,
                  (𝒳.X.toSchPseudofunctor.map
                    ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                    W''.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                    c.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨c.base.left.obj, c.fiber⟩ from
                ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                  W''.left.obj ⟶ c.base.left.obj), 𝟙 _⟩) := rfl
        _ = (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨a.base.left.obj, a.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
              (show (⟨a.base.left.obj, a.fiber⟩ :
                  Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨c.base.left.obj, c.fiber⟩ from ⟨(φ ≫ χ).base.left.hom, (φ ≫ χ).fiber⟩) :=
            hspecC
        _ = (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨a.base.left.obj, a.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
              (show (⟨a.base.left.obj, a.fiber⟩ :
                  Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩) ≫
              (show (⟨b.base.left.obj, b.fiber⟩ :
                  Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨c.base.left.obj, c.fiber⟩ from ⟨χ.base.left.hom, χ.fiber⟩) := by
            rw [hCo φ χ]
        _ = ((show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨W'.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                  W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                  b.fiber⟩ from
              ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u, ψ ha hb u φ hφ⟩) ≫
              (show (⟨W'.left.obj,
                  (𝒳.X.toSchPseudofunctor.map
                    ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                    W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                    b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨W''.left.obj,
                  (𝒳.X.toSchPseudofunctor.map
                    ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                    W''.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                    c.fiber⟩ from
                ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v, ψ hb hc v χ hχ⟩)) ≫
              Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) c.fiber
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                  W''.left.obj ⟶ c.base.left.obj)) := by simp only [← Category.assoc]; rw [← hspec1]; simp only [Category.assoc]; rw [hspec2]
    exact eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj hΦ).2
  have hinj : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b : ToBigFppfObj B S hS 𝒳}
      (ha : a.base = W) (hb : b.base = W') (u : W ⟶ W') (φ χ : a ⟶ b)
      (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift u φ)
      (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift u χ),
      ψ ha hb u φ hφ = ψ ha hb u χ hχ → φ = χ := by
    intro W W' a b ha hb u φ χ hφ hχ hψ
    haveI := hκIso ha
    have hspecφ := spec ha hb u φ hφ
    have hspecχ := spec ha hb u χ hχ
    rw [hψ] at hspecφ
    have hCoEq : (show (⟨a.base.left.obj, a.fiber⟩ :
        Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
      ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩) =
        (show (⟨a.base.left.obj, a.fiber⟩ :
            Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
          ⟨b.base.left.obj, b.fiber⟩ from ⟨χ.base.left.hom, χ.fiber⟩) := by
      apply (cancel_epi (Pseudofunctor.CoGrothendieck.cartesianLift
        (F := 𝒳.X.toSchPseudofunctor) a.fiber
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
          W.left.obj ⟶ a.base.left.obj)))).mp
      calc Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) a.fiber
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)) ≫
            (show (⟨a.base.left.obj, a.fiber⟩ :
                Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩)
          = (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨a.base.left.obj, a.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
              (show (⟨a.base.left.obj, a.fiber⟩ :
                  Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩) := rfl
        _ = (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨W'.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                  W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                  b.fiber⟩ from
              ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u, ψ ha hb u χ hχ⟩) ≫
              (show (⟨W'.left.obj,
                  (𝒳.X.toSchPseudofunctor.map
                    ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                    W'.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                    b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨b.base.left.obj, b.fiber⟩ from
                ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                  W'.left.obj ⟶ b.base.left.obj), 𝟙 _⟩) := hspecφ.symm
        _ = (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨a.base.left.obj, a.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
              (show (⟨a.base.left.obj, a.fiber⟩ :
                  Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨b.base.left.obj, b.fiber⟩ from ⟨χ.base.left.hom, χ.fiber⟩) := hspecχ
        _ = Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) a.fiber
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)) ≫
              (show (⟨a.base.left.obj, a.fiber⟩ :
                  Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨b.base.left.obj, b.fiber⟩ from ⟨χ.base.left.hom, χ.fiber⟩) := rfl
    exact ToBigFppfHom.ext
      (by
        ext
        exact congrArg Pseudofunctor.CoGrothendieck.Hom.base hCoEq)
      (Pseudofunctor.CoGrothendieck.Hom.congr hCoEq)
  have hcompLift : ∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
      (φ : a ⟶ b) (χ : b ⟶ c)
      (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) φ)
      (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) χ),
      (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) (φ ≫ χ) := by
    intro W a b c φ χ hφ hχ
    haveI := hφ
    haveI := hχ
    simpa using (inferInstance : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W ≫ 𝟙 W) (φ ≫ χ))
  have hvertcomp : ∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {a b c : ToBigFppfObj B S hS 𝒳}
      (ha : a.base = W) (hb : b.base = W) (hc : c.base = W)
      (φ : a ⟶ b) (χ : b ⟶ c)
      (hφ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) φ)
      (hχ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) χ),
      ψ ha hc (𝟙 W) (φ ≫ χ) (hcompLift φ χ hφ hχ) ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
          W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
              c.fiber) =
        (ψ ha hb (𝟙 W) φ hφ ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
          W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber)) ≫
        (ψ hb hc (𝟙 W) χ hχ ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
          W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
              c.fiber)) := by
    intro W a b c ha hb hc φ χ hφ hχ
    haveI := hκIso hc
    have hιinj : ∀ {x y : 𝒳.X.toSchPseudofunctor.obj (.mk (op W.left.obj))} (f g : x ⟶ y),
        (Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor W.left.obj).map f =
          (Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor W.left.obj).map g → f = g := by
      intro x y f g h
      have h2 := eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj h).2
      simp only [Pseudofunctor.CoGrothendieck.ι_map_fiber] at h2
      exact (cancel_mono ((𝒳.X.toSchPseudofunctor.mapId
        (.mk (op W.left.obj))).inv.toNatTrans.app y)).mp h2
    have hι : ∀ {a' b' : ToBigFppfObj B S hS 𝒳} (ha' : a'.base = W) (hb' : b'.base = W)
        (φ' : a' ⟶ b') (hφ' : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 W) φ'),
        (Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor W.left.obj).map
            (ψ ha' hb' (𝟙 W) φ' hφ' ≫
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app
                ((𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb'.symm) :
                  W.left.obj ⟶ b'.base.left.obj)).op.toLoc).toFunctor.obj
                  b'.fiber)) =
          (show (⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha'.symm) :
                W.left.obj ⟶ a'.base.left.obj)).op.toLoc).toFunctor.obj
                a'.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb'.symm) :
                W.left.obj ⟶ b'.base.left.obj)).op.toLoc).toFunctor.obj
                b'.fiber⟩ from
            ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W), ψ ha' hb' (𝟙 W) φ' hφ'⟩) := by
      intro a' b' ha' hb' φ' hφ'
      exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
        (by
          have h2 : (ψ ha' hb' (𝟙 W) φ' hφ' ≫
                (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).hom.toNatTrans.app _) ≫
                (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj))).inv.toNatTrans.app _ =
              ψ ha' hb' (𝟙 W) φ' hφ' ≫ eqToHom (rfl :
                (𝒳.X.toSchPseudofunctor.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W)).op.toLoc).toFunctor.obj
                  ((𝒳.X.toSchPseudofunctor.map
                    ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb'.symm) :
                    W.left.obj ⟶ b'.base.left.obj)).op.toLoc).toFunctor.obj
                    b'.fiber) =
                (𝒳.X.toSchPseudofunctor.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W)).op.toLoc).toFunctor.obj
                  ((𝒳.X.toSchPseudofunctor.map
                    ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb'.symm) :
                    W.left.obj ⟶ b'.base.left.obj)).op.toLoc).toFunctor.obj
                    b'.fiber)) := by
            exact (Category.assoc _ _ _).trans
              ((congrArg _ ((Cat.Hom.toNatIso
                  (𝒳.X.toSchPseudofunctor.mapId (.mk (op W.left.obj)))).hom_inv_id_app _)).trans
                ((Category.comp_id _).trans
                  ((Category.comp_id _).symm.trans
                    (congrArg (fun g => ψ ha' hb' (𝟙 W) φ' hφ' ≫ g)
                      (eqToHom_refl _ rfl).symm))))
          exact h2)
    have hΦ : (show (⟨W.left.obj,
          (𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
            W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
            a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
        ⟨W.left.obj,
          (𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
            W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
            c.fiber⟩ from
        ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W),
          ψ ha hc (𝟙 W) (φ ≫ χ) (hcompLift φ χ hφ hχ)⟩) =
        (show (⟨W.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
              W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
              a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
          ⟨W.left.obj,
            (𝒳.X.toSchPseudofunctor.map
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
              W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
              b.fiber⟩ from
          ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W), ψ ha hb (𝟙 W) φ hφ⟩) ≫
          (show (⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber⟩ from
            ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W), ψ hb hc (𝟙 W) χ hχ⟩) := by
      apply (cancel_mono (Pseudofunctor.CoGrothendieck.cartesianLift
        (F := 𝒳.X.toSchPseudofunctor) c.fiber
        ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
          W.left.obj ⟶ c.base.left.obj)))).mp
      calc (show (⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
            ⟨W.left.obj,
              (𝒳.X.toSchPseudofunctor.map
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                c.fiber⟩ from
            ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W),
              ψ ha hc (𝟙 W) (φ ≫ χ) (hcompLift φ χ hφ hχ)⟩) ≫
            Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) c.fiber
              ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                W.left.obj ⟶ c.base.left.obj))
          = (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                  W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                  c.fiber⟩ from
              ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W),
                ψ ha hc (𝟙 W) (φ ≫ χ) (hcompLift φ χ hφ hχ)⟩) ≫
              (show (⟨W.left.obj,
                  (𝒳.X.toSchPseudofunctor.map
                    ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                    W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                    c.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨c.base.left.obj, c.fiber⟩ from
                ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                  W.left.obj ⟶ c.base.left.obj), 𝟙 _⟩) := rfl
        _ = (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨a.base.left.obj, a.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
              (show (⟨a.base.left.obj, a.fiber⟩ :
                  Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨c.base.left.obj, c.fiber⟩ from ⟨(φ ≫ χ).base.left.hom, (φ ≫ χ).fiber⟩) :=
            spec ha hc (𝟙 W) (φ ≫ χ) (hcompLift φ χ hφ hχ)
        _ = (show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨a.base.left.obj, a.fiber⟩ from
              ⟨(eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                W.left.obj ⟶ a.base.left.obj), 𝟙 _⟩) ≫
              (show (⟨a.base.left.obj, a.fiber⟩ :
                  Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨b.base.left.obj, b.fiber⟩ from ⟨φ.base.left.hom, φ.fiber⟩) ≫
              (show (⟨b.base.left.obj, b.fiber⟩ :
                  Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨c.base.left.obj, c.fiber⟩ from ⟨χ.base.left.hom, χ.fiber⟩) := by
            rw [hCo φ χ]
        _ = ((show (⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) ha.symm) :
                  W.left.obj ⟶ a.base.left.obj)).op.toLoc).toFunctor.obj
                  a.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
              ⟨W.left.obj,
                (𝒳.X.toSchPseudofunctor.map
                  ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                  W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                  b.fiber⟩ from
              ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W), ψ ha hb (𝟙 W) φ hφ⟩) ≫
              (show (⟨W.left.obj,
                  (𝒳.X.toSchPseudofunctor.map
                    ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hb.symm) :
                    W.left.obj ⟶ b.base.left.obj)).op.toLoc).toFunctor.obj
                    b.fiber⟩ : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor) ⟶
                ⟨W.left.obj,
                  (𝒳.X.toSchPseudofunctor.map
                    ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                    W.left.obj ⟶ c.base.left.obj)).op.toLoc).toFunctor.obj
                    c.fiber⟩ from
                ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 W), ψ hb hc (𝟙 W) χ hχ⟩)) ≫
              Pseudofunctor.CoGrothendieck.cartesianLift (F := 𝒳.X.toSchPseudofunctor) c.fiber
                ((eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B S hS => U.left.obj) hc.symm) :
                  W.left.obj ⟶ c.base.left.obj)) := by simp only [← Category.assoc]; rw [← spec ha hb (𝟙 W) φ hφ]; simp only [Category.assoc]; rw [spec hb hc (𝟙 W) χ hχ]
    apply hιinj
    rw [hι ha hc (φ ≫ χ) (hcompLift φ χ hφ hχ), hΦ, ← hι ha hb φ hφ, ← hι hb hc χ hχ]
    exact ((Pseudofunctor.CoGrothendieck.ι 𝒳.X.toSchPseudofunctor W.left.obj).map_comp _ _).symm
  exact ⟨ψ, hid, hcomp, spec, hvertid, hvertcomp, hinj⟩

end HodgeAtoms.Stack.StacksBridge
