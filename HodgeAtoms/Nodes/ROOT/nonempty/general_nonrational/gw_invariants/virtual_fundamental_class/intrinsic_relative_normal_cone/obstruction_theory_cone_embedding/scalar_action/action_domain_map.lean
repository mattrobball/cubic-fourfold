module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- The morphism of action domains over `X` induced by a morphism of stacks over `X`.
An abbreviation, since it is only the universal lift into the 2-fibre product. -/
abbrev actionDomainMapOfOver {S : Scheme.{0}} {X Z₁ Z₂ : StackInGroupoids.{0}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (φ : Z₁.toSchPseudofunctor ⟶ Z₂.toSchPseudofunctor) (hφ : φ ≫ πZ₂ ≅ πZ₁) :
    Cones.actionDomain X Z₁ πZ₁ πX ⟶ Cones.actionDomain X Z₂ πZ₂ πX :=
  TauCeti.Stack.twoFiberProduct.lift _ _
    (TauCeti.Stack.twoFiberProduct.fst _ πZ₁)
    (TauCeti.Stack.twoFiberProduct.snd _ πZ₁ ≫ φ)
    (TauCeti.Stack.twoFiberProduct.iso _ πZ₁ ≪≫
      ((Bicategory.associator _ φ πZ₂) ≪≫ Bicategory.whiskerLeftIso _ hφ).symm)

/-- A morphism in the action domain is determined by its coordinate on the stack, since the
line coordinate is discrete. -/
private theorem actionDomain_hom_ext {S : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    {πZ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {T : Scheme.{0}} {q q' : (Cones.actionDomain X Z πZ πX).obj ⟨op T⟩} (m m' : q ⟶ q')
    (h : m.snd = m'.snd) : m = m' := by
  apply Limits.CategoricalPullback.hom_ext
  · apply Limits.CategoricalPullback.hom_ext
    · exact Discrete.hom_eq (X := _) (Y := _)
    · apply (cancel_mono q'.iso.hom).mp
      refine m.w.trans ?_
      rw [h]
      exact m'.w.symm
  · exact h

private theorem actionDomainMapOfOver_obj_iso_hom {S : Scheme.{0}}
    {X Z₁ Z₂ : StackInGroupoids.{0}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (φ : Z₁.toSchPseudofunctor ⟶ Z₂.toSchPseudofunctor) (hφ : φ ≫ πZ₂ ≅ πZ₁)
    (T : Scheme.{0}) (q : (Cones.actionDomain X Z₁ πZ₁ πX).obj ⟨op T⟩) :
    (((actionDomainMapOfOver (πX := πX) φ hφ).app ⟨op T⟩).toFunctor.obj q).iso.hom =
      q.iso.hom ≫ (hφ.inv.as.app ⟨op T⟩).toNatTrans.app q.snd := by
  refine (congrArg Iso.hom
    (TauCeti.Stack.twoFiberProduct.liftApp_obj_iso _ _ _ _ _ _ _)).trans ?_
  exact congrArg (q.iso.hom ≫ ·) (Category.comp_id _)

private theorem actionDomainMapOfOver_naturality_snd {S : Scheme.{0}}
    {X Z₁ Z₂ : StackInGroupoids.{0}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (φ : Z₁.toSchPseudofunctor ⟶ Z₂.toSchPseudofunctor) (hφ : φ ≫ πZ₂ ≅ πZ₁)
    {a b : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : a ⟶ b)
    (q : (Cones.actionDomain X Z₁ πZ₁ πX).obj a) :
    ((((actionDomainMapOfOver (πX := πX) φ hφ).naturality f).hom.toNatTrans.app q)).snd =
      (φ.naturality f).hom.toNatTrans.app q.snd := by
  refine (TauCeti.Stack.twoFiberProduct.liftNaturality_hom_app_snd _ _ _ _ _ f q).trans ?_
  refine (Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ f q).trans ?_
  change (φ.app b).toFunctor.map (𝟙 _) ≫ _ = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- Inverse morphisms over `X` induce inverse morphisms of action domains. -/
def actionDomainMapCompIso {S : Scheme.{0}} {X Z₁ Z₂ : StackInGroupoids.{0}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (φ : Z₁.toSchPseudofunctor ⟶ Z₂.toSchPseudofunctor)
    (ψ : Z₂.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor)
    (hφ : φ ≫ πZ₂ ≅ πZ₁) (hψ : ψ ≫ πZ₁ ≅ πZ₂) (η : ψ ≫ φ ≅ 𝟙 Z₂.toSchPseudofunctor)
    (htri : (Bicategory.whiskerLeftIso ψ hφ.symm ≪≫
      (Bicategory.associator ψ φ πZ₂).symm ≪≫ Bicategory.whiskerRightIso η πZ₂ ≪≫
      Bicategory.leftUnitor πZ₂) = hψ) :
    (actionDomainMapOfOver (πX := πX) ψ hψ ≫ actionDomainMapOfOver φ hφ) ≅
      𝟙 (Cones.actionDomain X Z₂ πZ₂ πX) := by
  have hhi : ∀ (a : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : Z₂.toSchPseudofunctor.obj a),
      (η.hom.as.app a).toNatTrans.app w ≫ (η.inv.as.app a).toNatTrans.app w = 𝟙 _ := by
    intro a w
    exact congrArg (fun m => (m.as.app a).toNatTrans.app w) η.hom_inv_id
  have hih : ∀ (a : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : Z₂.toSchPseudofunctor.obj a),
      (η.inv.as.app a).toNatTrans.app w ≫ (η.hom.as.app a).toNatTrans.app w = 𝟙 _ := by
    intro a w
    exact congrArg (fun m => (m.as.app a).toNatTrans.app w) η.inv_hom_id
  have hψinv : ∀ (T : Scheme.{0}) (w : Z₂.toSchPseudofunctor.obj ⟨op T⟩),
      (hψ.inv.as.app ⟨op T⟩).toNatTrans.app w =
        (πZ₂.app ⟨op T⟩).toFunctor.map ((η.inv.as.app ⟨op T⟩).toNatTrans.app w) ≫
          (hφ.hom.as.app ⟨op T⟩).toNatTrans.app ((ψ.app ⟨op T⟩).toFunctor.obj w) := by
    intro T w
    have h := congrArg (fun i => (i.inv.as.app ⟨op T⟩).toNatTrans.app w) htri
    refine h.symm.trans ?_
    exact congrArg (· ≫ _) ((Category.comp_id _).trans (Category.id_comp _))
  have hφhi : ∀ (T : Scheme.{0}) (w : Z₁.toSchPseudofunctor.obj ⟨op T⟩),
      (hφ.hom.as.app ⟨op T⟩).toNatTrans.app w ≫ (hφ.inv.as.app ⟨op T⟩).toNatTrans.app w = 𝟙 _ := by
    intro T w
    exact congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app w) hφ.hom_inv_id
  have h3 : ∀ (T : Scheme.{0}) (z : Z₂.toSchPseudofunctor.obj ⟨op T⟩),
      (hψ.inv.as.app ⟨op T⟩).toNatTrans.app z ≫
        (hφ.inv.as.app ⟨op T⟩).toNatTrans.app ((ψ.app ⟨op T⟩).toFunctor.obj z) ≫
        (πZ₂.app ⟨op T⟩).toFunctor.map ((η.hom.as.app ⟨op T⟩).toNatTrans.app z) = 𝟙 _ := by
    intro T z
    have hqr := hφhi T ((ψ.app ⟨op T⟩).toFunctor.obj z)
    have hpt : (πZ₂.app ⟨op T⟩).toFunctor.map ((η.inv.as.app ⟨op T⟩).toNatTrans.app z) ≫
        (πZ₂.app ⟨op T⟩).toFunctor.map ((η.hom.as.app ⟨op T⟩).toNatTrans.app z) = 𝟙 _ :=
      (((πZ₂.app ⟨op T⟩).toFunctor.map_comp _ _).symm.trans
        (congrArg (πZ₂.app ⟨op T⟩).toFunctor.map (hih ⟨op T⟩ z))).trans
          ((πZ₂.app ⟨op T⟩).toFunctor.map_id _)
    refine (congrArg (· ≫ _) (hψinv T z)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hqr).trans (Category.id_comp _)))).trans hpt)
  refine Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (NatIso.ofComponents
      (fun q => Limits.CategoricalPullback.mkIso (Iso.refl q.fst)
        (⟨(η.hom.as.app a).toNatTrans.app q.snd, (η.inv.as.app a).toNatTrans.app q.snd,
          hhi a q.snd, hih a q.snd⟩ :
          (φ.app a).toFunctor.obj ((ψ.app a).toFunctor.obj q.snd) ≅ q.snd)
        (by
          have h1 := actionDomainMapOfOver_obj_iso_hom (πX := πX) φ hφ a.as.unop
            (((actionDomainMapOfOver (πX := πX) ψ hψ).app a).toFunctor.obj q)
          have h2 := actionDomainMapOfOver_obj_iso_hom (πX := πX) ψ hψ a.as.unop q
          refine (Category.id_comp _).trans (Eq.symm ?_)
          refine (congrArg (· ≫ _) (h1.trans (congrArg (· ≫ _) h2))).trans ?_
          exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
            ((congrArg (q.iso.hom ≫ ·) (h3 a.as.unop q.snd)).trans (Category.comp_id _))))
      )
      (fun {q q'} w => by
        apply actionDomain_hom_ext
        exact (η.hom.as.app a).toNatTrans.naturality w.snd)))
    (fun {a b} f => by
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext q
      apply actionDomain_hom_ext
      have h : (η.hom.as.app b).toNatTrans.app
              ((Z₂.toSchPseudofunctor.map f).toFunctor.obj q.snd) ≫
            ((𝟙 Z₂.toSchPseudofunctor : _ ⟶ _).naturality f).hom.toNatTrans.app q.snd =
          ((ψ ≫ φ).naturality f).hom.toNatTrans.app q.snd ≫
            (Z₂.toSchPseudofunctor.map f).toFunctor.map ((η.hom.as.app a).toNatTrans.app q.snd) :=
        congrArg (fun m => m.toNatTrans.app q.snd) (η.hom.as.naturality f)
      have h2 : ((((actionDomainMapOfOver (πX := πX) ψ hψ ≫
              actionDomainMapOfOver φ hφ).naturality f).hom.toNatTrans.app q)).snd =
          ((ψ ≫ φ).naturality f).hom.toNatTrans.app q.snd := by
        rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
          Pseudofunctor.StrongTrans.comp_naturality_hom_app]
        change (φ.app b).toFunctor.map
              (((actionDomainMapOfOver (πX := πX) ψ hψ).naturality f).hom.toNatTrans.app q).snd ≫
            (((actionDomainMapOfOver (πX := πX) φ hφ).naturality f).hom.toNatTrans.app
              (((actionDomainMapOfOver (πX := πX) ψ hψ).app a).toFunctor.obj q)).snd = _
        erw [actionDomainMapOfOver_naturality_snd ψ hψ f,
          actionDomainMapOfOver_naturality_snd φ hφ f]
        rfl
      change (η.hom.as.app b).toNatTrans.app
            ((Z₂.toSchPseudofunctor.map f).toFunctor.obj q.snd) ≫
          (((𝟙 (Cones.actionDomain X Z₂ πZ₂ πX) : _ ⟶ _).naturality f).hom.toNatTrans.app q).snd =
        (((actionDomainMapOfOver (πX := πX) ψ hψ ≫
              actionDomainMapOfOver φ hφ).naturality f).hom.toNatTrans.app q).snd ≫
          (Z₂.toSchPseudofunctor.map f).toFunctor.map ((η.hom.as.app a).toNatTrans.app q.snd)
      rw [h2]
      exact h)

/-- The coordinate on the line of a scalar section is its scalar. -/
private theorem scalarSectionOnTest_coord {S : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    {πZ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩) :
    ((Cones.scalarSectionOnTest πZ πX T s).obj z).fst.fst.down.as.appTop
      (AffineSpace.coord S PUnit.unit) = s :=
  AffineSpace.homOfVector_appTop_coord
    (((πX.app ⟨op T⟩).toFunctor.obj ((πZ.app ⟨op T⟩).toFunctor.obj z)).down.as)
    (fun _ : PUnit.{1} => s) PUnit.unit

/-- Every object of the action domain is the scalar section of its two coordinates. -/
private def actionDomainSectionIso {S : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    {πZ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (T : Scheme.{0}) (q : (Cones.actionDomain X Z πZ πX).obj ⟨op T⟩) (s : Γ(T, ⊤))
    (hs : q.fst.fst.down.as.appTop (AffineSpace.coord S PUnit.unit) = s) :
    q ≅ (Cones.scalarSectionOnTest πZ πX T s).obj q.snd := by
  let lineIso : q.fst.fst ≅
      ((Cones.scalarSectionOnTest πZ πX T s).obj q.snd).fst.fst := eqToIso (by
    apply ULift.ext
    apply Discrete.ext
    change q.fst.fst.down.as =
      AffineSpace.homOfVector
        (((πX.app ⟨op T⟩).toFunctor.obj ((πZ.app ⟨op T⟩).toFunctor.obj q.snd)).down.as)
        (fun _ : PUnit.{1} => s)
    apply AffineSpace.hom_ext
    · rw [AffineSpace.homOfVector_over]
      have he1 := Discrete.eq_of_hom q.fst.iso.hom
      have he2 := Discrete.eq_of_hom ((πX.app ⟨op T⟩).toFunctor.map q.iso.hom)
      change ((q.fst.fst.down.as ≫ (AffineSpace PUnit.{1} S ↘ S)) =
        ((πX.app ⟨op T⟩).toFunctor.obj q.fst.snd).down.as) at he1
      exact he1.trans he2
    · intro i
      rw [AffineSpace.homOfVector_appTop_coord]
      cases i using PUnit.casesOn
      exact hs)
  let a1Iso : q.fst ≅ ((Cones.scalarSectionOnTest πZ πX T s).obj q.snd).fst :=
    Limits.CategoricalPullback.mkIso lineIso q.iso (by exact Discrete.hom_eq (X := _) (Y := _))
  exact Limits.CategoricalPullback.mkIso a1Iso (Iso.refl _)
    (by
      have hProj : ((TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) πX).app ⟨op T⟩).toFunctor.map
            a1Iso.hom = q.iso.hom := rfl
      have hObj : ((Cones.scalarSectionOnTest πZ πX T s).obj q.snd).iso.hom = 𝟙 _ := rfl
      rw [hProj, hObj]
      exact congrArg (q.iso.hom ≫ ·) ((πZ.app ⟨op T⟩).toFunctor.map_id q.snd).symm)

private theorem actionDomainSectionIso_hom_snd {S : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    {πZ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (T : Scheme.{0}) (q : (Cones.actionDomain X Z πZ πX).obj ⟨op T⟩) (s : Γ(T, ⊤))
    (hs : q.fst.fst.down.as.appTop (AffineSpace.coord S PUnit.unit) = s) :
    (actionDomainSectionIso T q s hs).hom.snd = 𝟙 q.snd := by
  unfold actionDomainSectionIso
  rfl

private theorem actionDomainSectionIso_inv_snd {S : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    {πZ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (T : Scheme.{0}) (q : (Cones.actionDomain X Z πZ πX).obj ⟨op T⟩) (s : Γ(T, ⊤))
    (hs : q.fst.fst.down.as.appTop (AffineSpace.coord S PUnit.unit) = s) :
    (actionDomainSectionIso T q s hs).inv.snd = 𝟙 q.snd := by
  have h : (actionDomainSectionIso T q s hs).hom.snd ≫
      (actionDomainSectionIso T q s hs).inv.snd = 𝟙 q.snd :=
    congrArg (fun m => m.snd) (actionDomainSectionIso T q s hs).hom_inv_id
  rw [actionDomainSectionIso_hom_snd] at h
  exact (Category.id_comp _).symm.trans h

private theorem actionDomainSectionIso_natural {S : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    {πZ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (T : Scheme.{0}) {q q' : (Cones.actionDomain X Z πZ πX).obj ⟨op T⟩} (w : q ⟶ q')
    (s : Γ(T, ⊤))
    (hs : q.fst.fst.down.as.appTop (AffineSpace.coord S PUnit.unit) = s)
    (hs' : q'.fst.fst.down.as.appTop (AffineSpace.coord S PUnit.unit) = s) :
    w ≫ (actionDomainSectionIso T q' s hs').hom =
      (actionDomainSectionIso T q s hs).hom ≫
        (Cones.scalarSectionOnTest πZ πX T s).map w.snd := by
  apply actionDomain_hom_ext
  change w.snd ≫ (actionDomainSectionIso T q' s hs').hom.snd =
    (actionDomainSectionIso T q s hs).hom.snd ≫ w.snd
  rw [actionDomainSectionIso_hom_snd, actionDomainSectionIso_hom_snd]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The induced map of action domains carries scalar sections to scalar sections. -/
def actionDomainMapSectionIso {S : Scheme.{0}} {X Z₁ Z₂ : StackInGroupoids.{0}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (ψ : Z₂.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor) (hψ : ψ ≫ πZ₁ ≅ πZ₂)
    (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : Z₂.toSchPseudofunctor.obj ⟨op T⟩) :
    ((actionDomainMapOfOver (πX := πX) ψ hψ).app ⟨op T⟩).toFunctor.obj
        ((Cones.scalarSectionOnTest πZ₂ πX T s).obj z) ≅
      (Cones.scalarSectionOnTest πZ₁ πX T s).obj ((ψ.app ⟨op T⟩).toFunctor.obj z) :=
  actionDomainSectionIso T
    (((actionDomainMapOfOver (πX := πX) ψ hψ).app ⟨op T⟩).toFunctor.obj
      ((Cones.scalarSectionOnTest πZ₂ πX T s).obj z)) s (scalarSectionOnTest_coord T s z)

/-- The second component of `actionDomainMapSectionIso` is the identity. -/
theorem actionDomainMapSectionIso_hom_snd {S : Scheme.{0}} {X Z₁ Z₂ : StackInGroupoids.{0}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (ψ : Z₂.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor) (hψ : ψ ≫ πZ₁ ≅ πZ₂)
    (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : Z₂.toSchPseudofunctor.obj ⟨op T⟩) :
    ((actionDomainMapSectionIso (πX := πX) ψ hψ T s z).hom).snd =
      𝟙 ((ψ.app ⟨op T⟩).toFunctor.obj z) :=
  actionDomainSectionIso_hom_snd _ _ _ _

/-- The comparison of the two actions at one object, using the scalar `s` of that object. -/
private def actionDomainMapActionApp {S : Scheme.{0}} {X Z₁ Z₂ : StackInGroupoids.{0}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : Cones.PointedContractingA1Action X Z₁ πZ₁ πX}
    {B : Cones.PointedContractingA1Action X Z₂ πZ₂ πX}
    (ψ : Cones.EquivariantMorphism B A) (T : Scheme.{0})
    (q : (Cones.actionDomain X Z₂ πZ₂ πX).obj ⟨op T⟩) (s : Γ(T, ⊤))
    (hs : q.fst.fst.down.as.appTop (AffineSpace.coord S PUnit.unit) = s) :
    (A.action.app ⟨op T⟩).toFunctor.obj
        (((actionDomainMapOfOver (πX := πX) ψ.φ ψ.overX).app ⟨op T⟩).toFunctor.obj q) ≅
      (ψ.φ.app ⟨op T⟩).toFunctor.obj ((B.action.app ⟨op T⟩).toFunctor.obj q) :=
  (A.action.app ⟨op T⟩).toFunctor.mapIso
      (actionDomainSectionIso T
        (((actionDomainMapOfOver (πX := πX) ψ.φ ψ.overX).app ⟨op T⟩).toFunctor.obj q) s hs) ≪≫
    (ψ.actMod T s).symm.app q.snd ≪≫
    (ψ.φ.app ⟨op T⟩).toFunctor.mapIso
      ((B.action.app ⟨op T⟩).toFunctor.mapIso (actionDomainSectionIso T q s hs).symm)

private theorem actionDomainMapActionApp_congr {S : Scheme.{0}} {X Z₁ Z₂ : StackInGroupoids.{0}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : Cones.PointedContractingA1Action X Z₁ πZ₁ πX}
    {B : Cones.PointedContractingA1Action X Z₂ πZ₂ πX}
    (ψ : Cones.EquivariantMorphism B A) (T : Scheme.{0})
    (q : (Cones.actionDomain X Z₂ πZ₂ πX).obj ⟨op T⟩) {s s' : Γ(T, ⊤)} (h : s = s')
    (hs : q.fst.fst.down.as.appTop (AffineSpace.coord S PUnit.unit) = s)
    (hs' : q.fst.fst.down.as.appTop (AffineSpace.coord S PUnit.unit) = s') :
    actionDomainMapActionApp ψ T q s hs = actionDomainMapActionApp ψ T q s' hs' := by
  subst h
  rfl

private theorem actionDomainMapActionApp_natural {S : Scheme.{0}} {X Z₁ Z₂ : StackInGroupoids.{0}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : Cones.PointedContractingA1Action X Z₁ πZ₁ πX}
    {B : Cones.PointedContractingA1Action X Z₂ πZ₂ πX}
    (ψ : Cones.EquivariantMorphism B A) (T : Scheme.{0})
    {q q' : (Cones.actionDomain X Z₂ πZ₂ πX).obj ⟨op T⟩} (w : q ⟶ q') (s : Γ(T, ⊤))
    (hs : q.fst.fst.down.as.appTop (AffineSpace.coord S PUnit.unit) = s)
    (hs' : q'.fst.fst.down.as.appTop (AffineSpace.coord S PUnit.unit) = s) :
    (A.action.app ⟨op T⟩).toFunctor.map
        (((actionDomainMapOfOver (πX := πX) ψ.φ ψ.overX).app ⟨op T⟩).toFunctor.map w) ≫
      (actionDomainMapActionApp ψ T q' s hs').hom =
    (actionDomainMapActionApp ψ T q s hs).hom ≫
      (ψ.φ.app ⟨op T⟩).toFunctor.map ((B.action.app ⟨op T⟩).toFunctor.map w) := by
  have h1 : ((actionDomainMapOfOver (πX := πX) ψ.φ ψ.overX).app ⟨op T⟩).toFunctor.map w ≫
        (actionDomainSectionIso T
          (((actionDomainMapOfOver (πX := πX) ψ.φ ψ.overX).app ⟨op T⟩).toFunctor.obj q') s hs').hom =
      (actionDomainSectionIso T
          (((actionDomainMapOfOver (πX := πX) ψ.φ ψ.overX).app ⟨op T⟩).toFunctor.obj q) s hs).hom ≫
        (Cones.scalarSectionOnTest πZ₁ πX T s).map ((ψ.φ.app ⟨op T⟩).toFunctor.map w.snd) :=
    actionDomainSectionIso_natural T
      (((actionDomainMapOfOver (πX := πX) ψ.φ ψ.overX).app ⟨op T⟩).toFunctor.map w) s hs hs'
  have h3 : (Cones.scalarSectionOnTest πZ₂ πX T s).map w.snd ≫
        (actionDomainSectionIso T q' s hs').inv =
      (actionDomainSectionIso T q s hs).inv ≫ w := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← actionDomainSectionIso_natural T w s hs hs',
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h4 : (A.action.app ⟨op T⟩).toFunctor.map
        ((Cones.scalarSectionOnTest πZ₁ πX T s).map ((ψ.φ.app ⟨op T⟩).toFunctor.map w.snd)) ≫
        (ψ.actMod T s).inv.app q'.snd =
      (ψ.actMod T s).inv.app q.snd ≫
        (ψ.φ.app ⟨op T⟩).toFunctor.map
          ((B.action.app ⟨op T⟩).toFunctor.map
            ((Cones.scalarSectionOnTest πZ₂ πX T s).map w.snd)) :=
    (ψ.actMod T s).inv.naturality w.snd
  have h5 : (ψ.φ.app ⟨op T⟩).toFunctor.map
        ((B.action.app ⟨op T⟩).toFunctor.map
          ((Cones.scalarSectionOnTest πZ₂ πX T s).map w.snd)) ≫
        (ψ.φ.app ⟨op T⟩).toFunctor.map
          ((B.action.app ⟨op T⟩).toFunctor.map (actionDomainSectionIso T q' s hs').inv) =
      (ψ.φ.app ⟨op T⟩).toFunctor.map
          ((B.action.app ⟨op T⟩).toFunctor.map (actionDomainSectionIso T q s hs).inv) ≫
        (ψ.φ.app ⟨op T⟩).toFunctor.map ((B.action.app ⟨op T⟩).toFunctor.map w) := by
    simp only [← Functor.map_comp, h3]
  have h6 := (((A.action.app ⟨op T⟩).toFunctor.map_comp _ _).symm.trans
    (congrArg (A.action.app ⟨op T⟩).toFunctor.map h1)).trans
    ((A.action.app ⟨op T⟩).toFunctor.map_comp _ _)
  change (A.action.app ⟨op T⟩).toFunctor.map
        (((actionDomainMapOfOver (πX := πX) ψ.φ ψ.overX).app ⟨op T⟩).toFunctor.map w) ≫
      (A.action.app ⟨op T⟩).toFunctor.map (actionDomainSectionIso T
          (((actionDomainMapOfOver (πX := πX) ψ.φ ψ.overX).app ⟨op T⟩).toFunctor.obj q') s hs').hom ≫
      (ψ.actMod T s).inv.app q'.snd ≫
      (ψ.φ.app ⟨op T⟩).toFunctor.map
        ((B.action.app ⟨op T⟩).toFunctor.map (actionDomainSectionIso T q' s hs').inv) =
    ((A.action.app ⟨op T⟩).toFunctor.map (actionDomainSectionIso T
          (((actionDomainMapOfOver (πX := πX) ψ.φ ψ.overX).app ⟨op T⟩).toFunctor.obj q) s hs).hom ≫
      (ψ.actMod T s).inv.app q.snd ≫
      (ψ.φ.app ⟨op T⟩).toFunctor.map
        ((B.action.app ⟨op T⟩).toFunctor.map (actionDomainSectionIso T q s hs).inv)) ≫
      (ψ.φ.app ⟨op T⟩).toFunctor.map ((B.action.app ⟨op T⟩).toFunctor.map w)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h6).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h4).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) h5

private theorem actionDomainMapActionApp_restrict {S : Scheme.{0}} {X Z₁ Z₂ : StackInGroupoids.{0}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : Cones.PointedContractingA1Action X Z₁ πZ₁ πX}
    {B : Cones.PointedContractingA1Action X Z₂ πZ₂ πX}
    (ψ : Cones.EquivariantMorphism B A) {T T' : Scheme.{0}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (z : Z₂.toSchPseudofunctor.obj ⟨op T⟩)
    (hs' : (((Cones.actionDomain X Z₂ πZ₂ πX).map f.op.toLoc).toFunctor.obj
        ((Cones.scalarSectionOnTest πZ₂ πX T s).obj z)).fst.fst.down.as.appTop
          (AffineSpace.coord S PUnit.unit) = f.appTop s)
    (hs : ((Cones.scalarSectionOnTest πZ₂ πX T s).obj z).fst.fst.down.as.appTop
        (AffineSpace.coord S PUnit.unit) = s) :
    (actionDomainMapActionApp ψ T'
        (((Cones.actionDomain X Z₂ πZ₂ πX).map f.op.toLoc).toFunctor.obj
          ((Cones.scalarSectionOnTest πZ₂ πX T s).obj z)) (f.appTop s) hs').hom ≫
      (ψ.φ.app ⟨op T'⟩).toFunctor.map ((B.action.naturality f.op.toLoc).hom.toNatTrans.app
        ((Cones.scalarSectionOnTest πZ₂ πX T s).obj z)) ≫
      (ψ.φ.naturality f.op.toLoc).hom.toNatTrans.app
        ((B.action.app ⟨op T⟩).toFunctor.obj ((Cones.scalarSectionOnTest πZ₂ πX T s).obj z)) =
    ((A.action.app ⟨op T'⟩).toFunctor.map
        (((actionDomainMapOfOver (πX := πX) ψ.φ ψ.overX).naturality f.op.toLoc).hom.toNatTrans.app
          ((Cones.scalarSectionOnTest πZ₂ πX T s).obj z)) ≫
      (A.action.naturality f.op.toLoc).hom.toNatTrans.app
        (((actionDomainMapOfOver (πX := πX) ψ.φ ψ.overX).app ⟨op T⟩).toFunctor.obj
          ((Cones.scalarSectionOnTest πZ₂ πX T s).obj z))) ≫
      (Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (actionDomainMapActionApp ψ T ((Cones.scalarSectionOnTest πZ₂ πX T s).obj z) s hs).hom := by
  -- names for the objects and comparisons
  let k := (Cones.scalarSectionOnTest πZ₂ πX T s).obj z
  let z' := (Z₂.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z
  let L := actionDomainMapOfOver (πX := πX) ψ.φ ψ.overX
  let e : (Cones.scalarSectionOnTest πZ₂ πX T' (f.appTop s)).obj z' ≅
      ((Cones.actionDomain X Z₂ πZ₂ πX).map f.op.toLoc).toFunctor.obj k :=
    (B.restrictSection f s).app z
  let e' : (Cones.scalarSectionOnTest πZ₁ πX T' (f.appTop s)).obj
        ((Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          ((ψ.φ.app ⟨op T⟩).toFunctor.obj z)) ≅
      ((Cones.actionDomain X Z₁ πZ₁ πX).map f.op.toLoc).toFunctor.obj
        ((Cones.scalarSectionOnTest πZ₁ πX T s).obj ((ψ.φ.app ⟨op T⟩).toFunctor.obj z)) :=
    (A.restrictSection f s).app ((ψ.φ.app ⟨op T⟩).toFunctor.obj z)
  have he : e.hom.snd = 𝟙 _ := B.coherence.2.2.2.2.2.2.1 f s z
  have he' : e'.hom.snd = 𝟙 _ :=
    A.coherence.2.2.2.2.2.2.1 f s ((ψ.φ.app ⟨op T⟩).toFunctor.obj z)
  have heinv : e.inv.snd = 𝟙 _ := by
    have h : e.hom.snd ≫ e.inv.snd = 𝟙 _ := congrArg (fun m => m.snd) e.hom_inv_id
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ e.inv.snd) he).symm.trans h)
  have he'inv : e'.inv.snd = 𝟙 _ := by
    have h : e'.hom.snd ≫ e'.inv.snd = 𝟙 _ := congrArg (fun m => m.snd) e'.hom_inv_id
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ e'.inv.snd) he').symm.trans h)
  have hsec := scalarSectionOnTest_coord (πZ := πZ₂) (πX := πX) T' (f.appTop s) z'
  -- the component at the restricted section, computed at the section of the restricted data
  have hc : (actionDomainMapActionApp ψ T'
        (((Cones.actionDomain X Z₂ πZ₂ πX).map f.op.toLoc).toFunctor.obj k) (f.appTop s) hs').hom =
      (A.action.app ⟨op T'⟩).toFunctor.map ((L.app ⟨op T'⟩).toFunctor.map e.inv) ≫
        (actionDomainMapActionApp ψ T'
          ((Cones.scalarSectionOnTest πZ₂ πX T' (f.appTop s)).obj z') (f.appTop s) hsec).hom ≫
        (ψ.φ.app ⟨op T'⟩).toFunctor.map ((B.action.app ⟨op T'⟩).toFunctor.map e.hom) := by
    rw [← actionDomainMapActionApp_natural ψ T' e.hom (f.appTop s) hsec hs']
    rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, e.inv_hom_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).symm
  -- the component at a scalar section
  have hsecIso : (actionDomainSectionIso T'
        ((Cones.scalarSectionOnTest πZ₂ πX T' (f.appTop s)).obj z') (f.appTop s) hsec).inv = 𝟙 _ := by
    apply actionDomain_hom_ext
    exact actionDomainSectionIso_inv_snd _ _ _ _
  have hsecIso0 : (actionDomainSectionIso T k s hs).inv = 𝟙 _ := by
    apply actionDomain_hom_ext
    exact actionDomainSectionIso_inv_snd _ _ _ _
  -- the identity in the action domain
  have hdom : (L.app ⟨op T'⟩).toFunctor.map e.inv ≫
        (actionDomainMapSectionIso ψ.φ ψ.overX T' (f.appTop s) z').hom ≫
        (Cones.scalarSectionOnTest πZ₁ πX T' (f.appTop s)).map
          ((ψ.φ.naturality f.op.toLoc).hom.toNatTrans.app z) =
      (L.naturality f.op.toLoc).hom.toNatTrans.app k ≫
        ((Cones.actionDomain X Z₁ πZ₁ πX).map f.op.toLoc).toFunctor.map
          (actionDomainMapSectionIso ψ.φ ψ.overX T s z).hom ≫
        e'.inv := by
    apply actionDomain_hom_ext
    have h1 : ((L.app ⟨op T'⟩).toFunctor.map e.inv).snd = 𝟙 _ :=
      (congrArg (ψ.φ.app ⟨op T'⟩).toFunctor.map heinv).trans
        ((ψ.φ.app ⟨op T'⟩).toFunctor.map_id _)
    have h2 : (((Cones.actionDomain X Z₁ πZ₁ πX).map f.op.toLoc).toFunctor.map
        (actionDomainMapSectionIso (πX := πX) ψ.φ ψ.overX T s z).hom).snd = 𝟙 _ :=
      (congrArg (Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (actionDomainMapSectionIso_hom_snd ψ.φ ψ.overX T s z)).trans
          ((Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.map_id _)
    have h3 : ((L.naturality f.op.toLoc).hom.toNatTrans.app k).snd =
        (ψ.φ.naturality f.op.toLoc).hom.toNatTrans.app z :=
      actionDomainMapOfOver_naturality_snd ψ.φ ψ.overX f.op.toLoc k
    change ((L.app ⟨op T'⟩).toFunctor.map e.inv).snd ≫
        (actionDomainMapSectionIso ψ.φ ψ.overX T' (f.appTop s) z').hom.snd ≫
        (ψ.φ.naturality f.op.toLoc).hom.toNatTrans.app z =
      ((L.naturality f.op.toLoc).hom.toNatTrans.app k).snd ≫
        (((Cones.actionDomain X Z₁ πZ₁ πX).map f.op.toLoc).toFunctor.map
          (actionDomainMapSectionIso ψ.φ ψ.overX T s z).hom).snd ≫
        e'.inv.snd
    rw [h1, h2, h3, he'inv, actionDomainMapSectionIso_hom_snd]
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
  -- assemble
  have hnatA : (A.action.app ⟨op T'⟩).toFunctor.map
        (((Cones.actionDomain X Z₁ πZ₁ πX).map f.op.toLoc).toFunctor.map
          (actionDomainMapSectionIso ψ.φ ψ.overX T s z).hom) ≫
        (A.action.naturality f.op.toLoc).hom.toNatTrans.app
          ((Cones.scalarSectionOnTest πZ₁ πX T s).obj ((ψ.φ.app ⟨op T⟩).toFunctor.obj z)) =
      (A.action.naturality f.op.toLoc).hom.toNatTrans.app ((L.app ⟨op T⟩).toFunctor.obj k) ≫
        (Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((A.action.app ⟨op T⟩).toFunctor.map
            (actionDomainMapSectionIso ψ.φ ψ.overX T s z).hom) :=
    (A.action.naturality f.op.toLoc).hom.toNatTrans.naturality
      (actionDomainMapSectionIso ψ.φ ψ.overX T s z).hom
  have hmod : (ψ.actMod T' (f.appTop s)).inv.app z' ≫
        (ψ.φ.app ⟨op T'⟩).toFunctor.map
          ((B.action.app ⟨op T'⟩).toFunctor.map e.hom ≫
            (B.action.naturality f.op.toLoc).hom.toNatTrans.app k) ≫
        (ψ.φ.naturality f.op.toLoc).hom.toNatTrans.app ((B.action.app ⟨op T⟩).toFunctor.obj k) =
      (A.action.app ⟨op T'⟩).toFunctor.map
          ((Cones.scalarSectionOnTest πZ₁ πX T' (f.appTop s)).map
            ((ψ.φ.naturality f.op.toLoc).hom.toNatTrans.app z)) ≫
        ((A.action.app ⟨op T'⟩).toFunctor.map e'.hom ≫
          (A.action.naturality f.op.toLoc).hom.toNatTrans.app
            ((Cones.scalarSectionOnTest πZ₁ πX T s).obj ((ψ.φ.app ⟨op T⟩).toFunctor.obj z))) ≫
        (Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((ψ.actMod T s).inv.app z) := by
    have h : (ψ.actMod T' (f.appTop s)).hom.app z' ≫
          (A.action.app ⟨op T'⟩).toFunctor.map
            ((Cones.scalarSectionOnTest πZ₁ πX T' (f.appTop s)).map
              ((ψ.φ.naturality f.op.toLoc).hom.toNatTrans.app z)) ≫
          ((A.action.app ⟨op T'⟩).toFunctor.map e'.hom ≫
            (A.action.naturality f.op.toLoc).hom.toNatTrans.app
              ((Cones.scalarSectionOnTest πZ₁ πX T s).obj ((ψ.φ.app ⟨op T⟩).toFunctor.obj z))) =
        (ψ.φ.app ⟨op T'⟩).toFunctor.map
            ((B.action.app ⟨op T'⟩).toFunctor.map e.hom ≫
              (B.action.naturality f.op.toLoc).hom.toNatTrans.app k) ≫
          (ψ.φ.naturality f.op.toLoc).hom.toNatTrans.app ((B.action.app ⟨op T⟩).toFunctor.obj k) ≫
          (Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((ψ.actMod T s).hom.app z) :=
      ψ.actMod_natural f s z
    have hgen : ∀ {C : Type 1} [Category.{0} C] {a b c d : C} (i : a ≅ b) (j : c ≅ d)
        (P : b ⟶ d) (R : a ⟶ c), i.hom ≫ P = R ≫ j.hom → i.inv ≫ R = P ≫ j.inv := by
      intro C _ a b c d i j P R h
      rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact (hgen ((ψ.actMod T' (f.appTop s)).app z')
      ((Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso ((ψ.actMod T s).app z))
      _ _ (h.trans (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _)
  change (actionDomainMapActionApp ψ T'
        (((Cones.actionDomain X Z₂ πZ₂ πX).map f.op.toLoc).toFunctor.obj k) (f.appTop s) hs').hom ≫ _ = _
  rw [hc]
  change ((A.action.app ⟨op T'⟩).toFunctor.map ((L.app ⟨op T'⟩).toFunctor.map e.inv) ≫
      ((A.action.app ⟨op T'⟩).toFunctor.map
          (actionDomainMapSectionIso ψ.φ ψ.overX T' (f.appTop s) z').hom ≫
        (ψ.actMod T' (f.appTop s)).inv.app z' ≫
        (ψ.φ.app ⟨op T'⟩).toFunctor.map ((B.action.app ⟨op T'⟩).toFunctor.map
          (actionDomainSectionIso T'
            ((Cones.scalarSectionOnTest πZ₂ πX T' (f.appTop s)).obj z') (f.appTop s) hsec).inv)) ≫
      (ψ.φ.app ⟨op T'⟩).toFunctor.map ((B.action.app ⟨op T'⟩).toFunctor.map e.hom)) ≫
      (ψ.φ.app ⟨op T'⟩).toFunctor.map ((B.action.naturality f.op.toLoc).hom.toNatTrans.app k) ≫
      (ψ.φ.naturality f.op.toLoc).hom.toNatTrans.app ((B.action.app ⟨op T⟩).toFunctor.obj k) =
    ((A.action.app ⟨op T'⟩).toFunctor.map ((L.naturality f.op.toLoc).hom.toNatTrans.app k) ≫
      (A.action.naturality f.op.toLoc).hom.toNatTrans.app ((L.app ⟨op T⟩).toFunctor.obj k)) ≫
      (Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        ((A.action.app ⟨op T⟩).toFunctor.map
            (actionDomainMapSectionIso ψ.φ ψ.overX T s z).hom ≫
          (ψ.actMod T s).inv.app z ≫
          (ψ.φ.app ⟨op T⟩).toFunctor.map ((B.action.app ⟨op T⟩).toFunctor.map
            (actionDomainSectionIso T k s hs).inv))
  have key : ∀ {C D : Type 1} [Category.{0} C] [Category.{0} D] (R : D ⥤ C)
      {x0 x1 x2 x3 x4 x5 y1 v1 v2 : C} {w0 w1 w2 : D}
      (a : x0 ⟶ x1) (b : x1 ⟶ x2) (c : x2 ⟶ x3) (d : x3 ⟶ x3) (e₁ : x3 ⟶ x4) (f₁ : x4 ⟶ x5)
      (g : x5 ⟶ R.obj w2) (ef : x3 ⟶ x5) (a' : x0 ⟶ y1) (b' : y1 ⟶ R.obj w0)
      (p : w0 ⟶ w1) (q : w1 ⟶ w2) (d₀ : w2 ⟶ w2) (s₁ : x2 ⟶ v1) (t : v1 ⟶ v2)
      (tinv : v2 ⟶ v1) (u : v2 ⟶ R.obj w1) (m : y1 ⟶ v2),
      d = 𝟙 x3 → d₀ = 𝟙 w2 → ef = e₁ ≫ f₁ →
      c ≫ ef ≫ g = s₁ ≫ (t ≫ u) ≫ R.map q →
      a ≫ b ≫ s₁ = a' ≫ m ≫ tinv → tinv ≫ t = 𝟙 v2 → m ≫ u = b' ≫ R.map p →
      (a ≫ (b ≫ c ≫ d) ≫ e₁) ≫ f₁ ≫ g = (a' ≫ b') ≫ R.map (p ≫ q ≫ d₀) := by
    intro C D _ _ R x0 x1 x2 x3 x4 x5 y1 v1 v2 w0 w1 w2 a b c d e₁ f₁ g ef a' b' p q d₀ s₁ t tinv
      u m hd hd₀ hef hmod h7 hid hnat
    subst hd hd₀ hef
    simp only [Category.assoc, Category.id_comp, Category.comp_id, R.map_comp] at hmod ⊢
    rw [hmod, reassoc_of% h7, reassoc_of% hid, reassoc_of% hnat]
  have h7 := ((congrArg (fun m => (A.action.app ⟨op T'⟩).toFunctor.map m) hdom))
  simp only [CategoryTheory.Functor.map_comp] at h7
  refine key (Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ?_ ?_ ((ψ.φ.app ⟨op T'⟩).toFunctor.map_comp _ _) hmod h7 ?_ hnatA
  · exact (congrArg (fun m => (ψ.φ.app ⟨op T'⟩).toFunctor.map
        ((B.action.app ⟨op T'⟩).toFunctor.map m)) hsecIso).trans
      ((congrArg (ψ.φ.app ⟨op T'⟩).toFunctor.map ((B.action.app ⟨op T'⟩).toFunctor.map_id _)).trans
        ((ψ.φ.app ⟨op T'⟩).toFunctor.map_id _))
  · exact (congrArg (fun m => (ψ.φ.app ⟨op T⟩).toFunctor.map
        ((B.action.app ⟨op T⟩).toFunctor.map m)) hsecIso0).trans
      ((congrArg (ψ.φ.app ⟨op T⟩).toFunctor.map ((B.action.app ⟨op T⟩).toFunctor.map_id _)).trans
        ((ψ.φ.app ⟨op T⟩).toFunctor.map_id _))
  · exact ((A.action.app ⟨op T'⟩).toFunctor.map_comp _ _).symm.trans
      ((congrArg (A.action.app ⟨op T'⟩).toFunctor.map e'.inv_hom_id).trans
        ((A.action.app ⟨op T'⟩).toFunctor.map_id _))

/-- An equivariant morphism intertwines the two actions along the map of action domains. -/
def actionDomainMapActionIso {S : Scheme.{0}} {X Z₁ Z₂ : StackInGroupoids.{0}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : Cones.PointedContractingA1Action X Z₁ πZ₁ πX}
    {B : Cones.PointedContractingA1Action X Z₂ πZ₂ πX}
    (ψ : Cones.EquivariantMorphism B A) :
    (actionDomainMapOfOver ψ.φ ψ.overX ≫ A.action) ≅ (B.action ≫ ψ.φ) := by
  refine Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (NatIso.ofComponents
      (fun q => actionDomainMapActionApp ψ a.as.unop q
        (q.fst.fst.down.as.appTop (AffineSpace.coord S PUnit.unit)) rfl)
      (fun {q q'} w => by
        have hs' : q'.fst.fst.down.as.appTop (AffineSpace.coord S PUnit.unit) =
            q.fst.fst.down.as.appTop (AffineSpace.coord S PUnit.unit) :=
          (congrArg (fun u => u.appTop (AffineSpace.coord S PUnit.unit))
            (Discrete.eq_of_hom w.fst.fst)).symm
        rw [actionDomainMapActionApp_congr ψ a.as.unop q' hs' rfl hs']
        exact actionDomainMapActionApp_natural ψ a.as.unop w _ rfl hs')))
    (fun {a b} f => ?_)
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  have hiso : ∀ {C D : Type 1} [Category.{0} C] [Category.{0} D] {F G : C ⥤ D} (α β : F ⟶ G)
      {x y : C} (_ : x ≅ y), α.app y = β.app y → α.app x = β.app x := by
    intro C D _ _ F G α β x y e h
    rw [← NatTrans.naturality_2 α e, ← NatTrans.naturality_2 β e, h]
  refine hiso _ _ (actionDomainSectionIso a.as.unop x _ rfl) ?_
  generalize x.fst.fst.down.as.appTop (AffineSpace.coord S PUnit.unit) = s
  generalize x.snd = z
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  obtain ⟨⟨g⟩⟩ := f
  have hs := scalarSectionOnTest_coord (πZ := πZ₂) (πX := πX) a s z
  have hs' : (((Cones.actionDomain X Z₂ πZ₂ πX).map g.op.toLoc).toFunctor.obj
        ((Cones.scalarSectionOnTest πZ₂ πX a s).obj z)).fst.fst.down.as.appTop
          (AffineSpace.coord S PUnit.unit) = g.appTop s := by
    have h := (Discrete.eq_of_hom ((B.restrictSection g s).hom.app z).fst.fst)
    exact (congrArg (fun u => u.appTop (AffineSpace.coord S PUnit.unit)) h).symm.trans
      (scalarSectionOnTest_coord _ _ _)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  change (actionDomainMapActionApp ψ b
        (((Cones.actionDomain X Z₂ πZ₂ πX).map g.op.toLoc).toFunctor.obj
          ((Cones.scalarSectionOnTest πZ₂ πX a s).obj z)) _ rfl).hom ≫ _ =
    _ ≫ (Z₁.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
      (actionDomainMapActionApp ψ a ((Cones.scalarSectionOnTest πZ₂ πX a s).obj z) _ rfl).hom
  rw [actionDomainMapActionApp_congr ψ b _ hs' rfl hs',
    actionDomainMapActionApp_congr ψ a _ hs rfl hs]
  exact actionDomainMapActionApp_restrict ψ g s z hs' hs

/-- At a scalar section, `actionDomainMapActionIso` is the action comparison of the
equivariant morphism followed by the section comparison. -/
theorem actionDomainMapActionIso_inv_app_scalarSection {S : Scheme.{0}}
    {X Z₁ Z₂ : StackInGroupoids.{0}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : Cones.PointedContractingA1Action X Z₁ πZ₁ πX}
    {B : Cones.PointedContractingA1Action X Z₂ πZ₂ πX}
    (ψ : Cones.EquivariantMorphism B A)
    (T : Scheme.{0}) (s : Γ(T, ⊤)) (w : Z₂.toSchPseudofunctor.obj ⟨op T⟩) :
    ((actionDomainMapActionIso ψ).inv.as.app ⟨op T⟩).toNatTrans.app
        ((Cones.scalarSectionOnTest πZ₂ πX T s).obj w) =
      (ψ.actMod T s).hom.app w ≫
        ((A.action.app ⟨op T⟩).toFunctor).map
          (actionDomainMapSectionIso ψ.φ ψ.overX T s w).inv := by
  have hs := scalarSectionOnTest_coord (πZ := πZ₂) (πX := πX) T s w
  have h1 : (actionDomainSectionIso T ((Cones.scalarSectionOnTest πZ₂ πX T s).obj w) s hs).hom =
      𝟙 _ := by
    apply actionDomain_hom_ext
    exact actionDomainSectionIso_hom_snd _ _ _ _
  change (actionDomainMapActionApp ψ T ((Cones.scalarSectionOnTest πZ₂ πX T s).obj w) _ rfl).inv = _
  rw [actionDomainMapActionApp_congr ψ T _ hs rfl hs]
  change ((ψ.φ.app ⟨op T⟩).toFunctor.map ((B.action.app ⟨op T⟩).toFunctor.map
        (actionDomainSectionIso T ((Cones.scalarSectionOnTest πZ₂ πX T s).obj w) s hs).hom) ≫
      (ψ.actMod T s).hom.app w) ≫
      (A.action.app ⟨op T⟩).toFunctor.map (actionDomainMapSectionIso ψ.φ ψ.overX T s w).inv = _
  have h2 : (ψ.φ.app ⟨op T⟩).toFunctor.map ((B.action.app ⟨op T⟩).toFunctor.map
      (actionDomainSectionIso T ((Cones.scalarSectionOnTest πZ₂ πX T s).obj w) s hs).hom) = 𝟙 _ :=
    (congrArg (fun m => (ψ.φ.app ⟨op T⟩).toFunctor.map
        ((B.action.app ⟨op T⟩).toFunctor.map m)) h1).trans
      ((congrArg (ψ.φ.app ⟨op T⟩).toFunctor.map ((B.action.app ⟨op T⟩).toFunctor.map_id _)).trans
        ((ψ.φ.app ⟨op T⟩).toFunctor.map_id _))
  exact (congrArg (fun m => (m ≫ (ψ.actMod T s).hom.app w) ≫
      (A.action.app ⟨op T⟩).toFunctor.map (actionDomainMapSectionIso ψ.φ ψ.overX T s w).inv) h2).trans
    (congrArg (· ≫ (A.action.app ⟨op T⟩).toFunctor.map
      (actionDomainMapSectionIso ψ.φ ψ.overX T s w).inv) (Category.id_comp _))

end HodgeAtoms
