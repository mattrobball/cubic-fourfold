module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

/-!
# Coherence of descended quotient objects

For a descended quotient object with local isomorphisms to a descent datum, the compatibility square for the isomorphism of descent data holds given the carrier compatibility.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

/-- The compatibility square for a descended object: local isomorphisms to a descent datum commute
with the descent transitions given the carrier compatibility. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_picard.is_stack.effective_descent.coherence_commutation"]
theorem abelianQuotientStack_essSurj_coherenceCommutation
    {S : C} (R : Sieve S) (hR : R ∈ J S)
    (D : (abelianQuotientStack J A B d).DescentData
      (fun f : R.arrows.category => f.obj.hom))
    (M : sliceQuotientObjects J A B d S)
    (e : ∀ (i : R.arrows.category),
      (((abelianQuotientStack J A B d).toDescentData
        (fun f : R.arrows.category => f.obj.hom)).obj M).obj i ≅ D.obj i)
    (comparison : ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
        (J.overMapPullback (Type w) f₁).obj (D.obj i₁).torsor.sheaf ≅
          (J.overMapPullback (Type w) f₂).obj (D.obj i₂).torsor.sheaf)
    (carrierIso : ∀ (f : R.arrows.category),
      (J.overMapPullback (Type w) f.obj.hom).obj M.torsor.sheaf ≅ (D.obj f).torsor.sheaf)
    (hcompat :
      ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
      ((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app M.torsor.sheaf).inv ≫
          (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
          (comparison q f₁ f₂ hf₁ hf₂).hom ≫
          (J.overMapPullback (Type w) f₂).map (carrierIso i₂).inv ≫
          ((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app M.torsor.sheaf).hom =
        ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app M.torsor.sheaf))
    (hcmpHom :
      ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
      (comparison q f₁ f₂ hf₁ hf₂).hom =
        (D.hom q f₁ f₂ hf₁ hf₂).toIso.hom.hom)
    (heHom : ∀ i, (e i).hom.toIso.hom.hom = (carrierIso i).hom)
    {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
    (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
    (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q) :
    ((abelianQuotientStack J A B d).map f₁.op.toLoc).toFunctor.map (e i₁).hom ≫
        D.hom q f₁ f₂ hf₁ hf₂ =
      (((abelianQuotientStack J A B d).toDescentData
          (fun f : R.arrows.category => f.obj.hom)).obj M).hom q f₁ f₂ hf₁ hf₂ ≫
        ((abelianQuotientStack J A B d).map f₂.op.toLoc).toFunctor.map (e i₂).hom := by
  classical
  -- Port of TauCeti `CategoryTheory.Sheaf.torsorPseudofunctor.comm_of_hom_eq`
  -- (Torsor/Stack.lean): on underlying sheaves the square is `hcompat`.
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.hom_ext
  show (J.overMapPullback (Type w) f₁).map (e i₁).hom.toIso.hom.hom ≫
        (D.hom q f₁ f₂ hf₁ hf₂).toIso.hom.hom =
      ((((abelianQuotientStack J A B d).toDescentData
            (fun f : R.arrows.category => f.obj.hom)).obj M).hom q f₁ f₂ hf₁ hf₂).toIso.hom.hom ≫
        (J.overMapPullback (Type w) f₂).map (e i₂).hom.toIso.hom.hom
  rw [heHom i₁, heHom i₂, ← hcmpHom q f₁ f₂ hf₁ hf₂]
  have hdesc : ((((abelianQuotientStack J A B d).toDescentData
            (fun f : R.arrows.category => f.obj.hom)).obj M).hom q f₁ f₂ hf₁ hf₂).toIso.hom.hom =
      (((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app M.torsor.sheaf).hom ≫
        ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app M.torsor.sheaf) ≫
        (((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app M.torsor.sheaf).inv)) := by
    have hh : ∀ {U W₀ V : C} (a : V ⟶ W₀) (b : W₀ ⟶ U) (x : sliceQuotientObjects J A B d U),
        ((QuotientObject.pullbackCompIso J A B d a b).hom.app x).toIso.hom.hom =
          (J.overMapPullbackComp (Type w) a b).inv.app x.torsor.sheaf := fun a b x => rfl
    have hinv : ∀ {U W₀ V : C} (a : V ⟶ W₀) (b : W₀ ⟶ U) (x : sliceQuotientObjects J A B d U),
        ((QuotientObject.pullbackCompIso J A B d a b).inv.app x).toIso.hom.hom =
          (J.overMapPullbackComp (Type w) a b).hom.app x.torsor.sheaf := by
      intro U W₀ V a b x
      have h1 : ((QuotientObject.pullbackCompIso J A B d a b).inv.app x) =
          CategoryTheory.Groupoid.inv (((QuotientObject.pullbackCompIso J A B d a b).hom.app x)) := by
        rw [← NatIso.inv_inv_app, CategoryTheory.Groupoid.inv_eq_inv]
        exact IsIso.inv_inv.symm
      rw [h1]
      have hinvToIso : (CategoryTheory.Groupoid.inv
            (((QuotientObject.pullbackCompIso J A B d a b).hom.app x))).toIso.hom.hom =
          ((((QuotientObject.pullbackCompIso J A B d a b).hom.app x).toIso.inv).hom) := rfl
      rw [hinvToIso]
      ext W p
      have hinj : Function.Injective
          ((((QuotientObject.pullbackCompIso J A B d a b).hom.app x).toIso.hom.hom.hom.app W)) := by
        apply Function.LeftInverse.injective
          (g := ((((QuotientObject.pullbackCompIso J A B d a b).hom.app x).toIso.inv).hom.hom.app W))
        intro y
        exact congrArg (fun φ => φ.hom.hom.app W y)
          (Iso.hom_inv_id (((QuotientObject.pullbackCompIso J A B d a b).hom.app x).toIso))
      apply hinj
      have eL : (((QuotientObject.pullbackCompIso J A B d a b).hom.app x).toIso.hom.hom.hom.app W)
            ((((QuotientObject.pullbackCompIso J A B d a b).hom.app x).toIso.inv).hom.hom.app W p) = p :=
        congrArg (fun φ => φ.hom.hom.app W p)
          (Iso.inv_hom_id (((QuotientObject.pullbackCompIso J A B d a b).hom.app x).toIso))
      have eR : (((QuotientObject.pullbackCompIso J A B d a b).hom.app x).toIso.hom.hom.hom.app W)
            (((J.overMapPullbackComp (Type w) a b).hom.app x.torsor.sheaf).hom.app W p) = p := by
        rw [hh a b x]
        exact congrArg (fun φ => φ.hom.app W p)
          (Iso.hom_inv_id ((J.overMapPullbackComp (Type w) a b).app x.torsor.sheaf))
      exact eL.trans eR.symm
    have heqToHom : ∀ {U : C} {X Y : sliceQuotientObjects J A B d U} (h : X = Y),
        (eqToHom h).toIso.hom.hom = eqToHom (congrArg (fun x => x.torsor.sheaf) h) := by
      intro U X Y h
      subst h
      rfl
    have hcomp_inv1 : (((abelianQuotientStack J A B d).mapComp (i₁.obj.hom.op.toLoc)
          (f₁.op.toLoc)).inv.toNatTrans.app M).toIso.hom.hom =
        ((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app M.torsor.sheaf).hom := by
      rw [show (abelianQuotientStack J A B d).mapComp (i₁.obj.hom.op.toLoc) (f₁.op.toLoc) =
          Cat.Hom.isoMk (QuotientObject.pullbackCompIso J A B d f₁ i₁.obj.hom) from rfl]
      exact hinv f₁ i₁.obj.hom M
    have hcomp_hom2 : (((abelianQuotientStack J A B d).mapComp (i₂.obj.hom.op.toLoc)
          (f₂.op.toLoc)).hom.toNatTrans.app M).toIso.hom.hom =
        (J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).inv.app M.torsor.sheaf := by
      rw [show (abelianQuotientStack J A B d).mapComp (i₂.obj.hom.op.toLoc) (f₂.op.toLoc) =
          Cat.Hom.isoMk (QuotientObject.pullbackCompIso J A B d f₂ i₂.obj.hom) from rfl]
      exact hh f₂ i₂.obj.hom M
    have heqToIsoApp2 : ∀ {S Y : C} {f g : (LocallyDiscrete.mk (op S)) ⟶ (LocallyDiscrete.mk (op Y))}
        (h : f = g) (X : sliceQuotientObjects J A B d S),
        (((abelianQuotientStack J A B d).map₂ (eqToHom h)).toNatTrans.app X) =
          eqToHom (by rw [h]) := by
      intro S Y f g h X
      cases h
      rfl
    have hmap2inv : (((abelianQuotientStack J A B d).map₂Iso
          (eqToIso (show q.op.toLoc = (i₁.obj.hom.op.toLoc ≫ f₁.op.toLoc) from
            congrArg (fun g => g.op.toLoc) hf₁.symm))).inv.toNatTrans.app M).toIso.hom.hom =
        ((J.overMapPullbackCongr (A := Type w) hf₁).hom.app M.torsor.sheaf) := by
      cases hf₁
      simp [GrothendieckTopology.overMapPullbackCongr_eq_eqToIso,
        CategoryTheory.NatTrans.id_app'] <;> exact rfl
    have hmap2hom : (((abelianQuotientStack J A B d).map₂Iso
          (eqToIso (show q.op.toLoc = (i₂.obj.hom.op.toLoc ≫ f₂.op.toLoc) from
            congrArg (fun g => g.op.toLoc) hf₂.symm))).hom.toNatTrans.app M).toIso.hom.hom =
        ((J.overMapPullbackCongr (A := Type w) hf₂).inv.app M.torsor.sheaf) := by
      cases hf₂
      simp [GrothendieckTopology.overMapPullbackCongr_eq_eqToIso,
        CategoryTheory.NatTrans.id_app'] <;> exact rfl
    have hcongr_trans : ((J.overMapPullbackCongr (A := Type w) hf₁).hom.app M.torsor.sheaf) ≫
          (((J.overMapPullbackCongr (A := Type w) hf₂).inv.app M.torsor.sheaf)) =
        ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app M.torsor.sheaf) := by
      simp [GrothendieckTopology.overMapPullbackCongr_eq_eqToIso]
    dsimp only [Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj,
      Pseudofunctor.mapComp']
    show (((abelianQuotientStack J A B d).mapComp (i₁.obj.hom.op.toLoc) (f₁.op.toLoc)).inv.toNatTrans.app M ≫
          ((abelianQuotientStack J A B d).map₂Iso
            (eqToIso (show q.op.toLoc = (i₁.obj.hom.op.toLoc ≫ f₁.op.toLoc) from
              congrArg (fun g => g.op.toLoc) hf₁.symm))).inv.toNatTrans.app M ≫
          ((abelianQuotientStack J A B d).map₂Iso
            (eqToIso (show q.op.toLoc = (i₂.obj.hom.op.toLoc ≫ f₂.op.toLoc) from
              congrArg (fun g => g.op.toLoc) hf₂.symm))).hom.toNatTrans.app M ≫
          ((abelianQuotientStack J A B d).mapComp (i₂.obj.hom.op.toLoc) (f₂.op.toLoc)).hom.toNatTrans.app M).toIso.hom.hom = _
    show (((abelianQuotientStack J A B d).mapComp (i₁.obj.hom.op.toLoc) (f₁.op.toLoc)).inv.toNatTrans.app M).toIso.hom.hom ≫
          (((abelianQuotientStack J A B d).map₂Iso
            (eqToIso (show q.op.toLoc = (i₁.obj.hom.op.toLoc ≫ f₁.op.toLoc) from
              congrArg (fun g => g.op.toLoc) hf₁.symm))).inv.toNatTrans.app M).toIso.hom.hom ≫
          (((abelianQuotientStack J A B d).map₂Iso
            (eqToIso (show q.op.toLoc = (i₂.obj.hom.op.toLoc ≫ f₂.op.toLoc) from
              congrArg (fun g => g.op.toLoc) hf₂.symm))).hom.toNatTrans.app M).toIso.hom.hom ≫
          (((abelianQuotientStack J A B d).mapComp (i₂.obj.hom.op.toLoc) (f₂.op.toLoc)).hom.toNatTrans.app M).toIso.hom.hom = _
    rw [hcomp_inv1, hmap2inv, hmap2hom, hcomp_hom2]
    have hmid : ((J.overMapPullbackCongr (A := Type w) hf₁).hom.app M.torsor.sheaf) ≫
          (((J.overMapPullbackCongr (A := Type w) hf₂).inv.app M.torsor.sheaf) ≫
            (((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app M.torsor.sheaf).inv)) =
        (((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app M.torsor.sheaf) ≫
          (((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app M.torsor.sheaf).inv)) := by
      rw [← Category.assoc, hcongr_trans]
    exact congrArg
      (fun φ => ((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app M.torsor.sheaf).hom ≫ φ) hmid
  rw [hdesc]
  have hc := hcompat q f₁ f₂ hf₁ hf₂
  calc (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
          (comparison q f₁ f₂ hf₁ hf₂).hom
      = (((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app M.torsor.sheaf).hom ≫
          ((((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app M.torsor.sheaf).inv ≫
            (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
            (comparison q f₁ f₂ hf₁ hf₂).hom ≫
            (J.overMapPullback (Type w) f₂).map (carrierIso i₂).inv ≫
            ((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app M.torsor.sheaf).hom) ≫
          (((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app M.torsor.sheaf).inv ≫
            (J.overMapPullback (Type w) f₂).map (carrierIso i₂).hom))) := by
        simp [Category.assoc, ← Functor.map_comp]
  _ = (((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app M.torsor.sheaf).hom ≫
        (((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app M.torsor.sheaf) ≫
        (((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app M.torsor.sheaf).inv ≫
          (J.overMapPullback (Type w) f₂).map (carrierIso i₂).hom))) := by
        rw [hc]

end HodgeAtoms.Stack

