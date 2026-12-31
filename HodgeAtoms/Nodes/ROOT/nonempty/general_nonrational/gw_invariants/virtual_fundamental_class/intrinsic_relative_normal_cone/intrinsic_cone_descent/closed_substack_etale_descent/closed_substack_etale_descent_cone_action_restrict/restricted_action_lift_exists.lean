module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_restriction_comparison_public.scalarSectionRestrictionIso
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_lift_of_fully_faithful
import StacksFrontier.AlgebraicGeometry.Quot.LinearEquationsRepresentableScheme

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

local notation "fibre(" W ", " T ")" => (W).toSchPseudofunctor.obj ⟨op T⟩

set_option backward.isDefEq.respectTransparency false in
/-- Scalar compatibility on action domains: a map of action domains compatible with both projections (and with the structure morphism of Y) identifies the scalar-section functor on Y (followed by the domain map) with the inclusion of Y into Z followed by the scalar-section functor on Z, for every test scheme and scalar. -/
private noncomputable def scalarCompatIso {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (πG : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ι : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hπG : πG = ι ≫ π)
    (d : actionDomain X Y πG p ⟶ actionDomain X Z π p)
    (hd_fst : d ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) π ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) πG)
    (hd_snd : d ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) π ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) πG ≫ ι)
    (hd_compat : ∀ (T : Scheme.{u}) (w : (actionDomain X Y πG p).obj ⟨op T⟩),
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p).app
          ⟨op T⟩).toFunctor.map ((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app w) ≫ w.iso.hom ≫
        eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj w.snd) hπG) =
      (((d.app ⟨op T⟩).toFunctor.obj w).iso.hom ≫
        (π.app ⟨op T⟩).toFunctor.map ((hd_snd.hom.as.app ⟨op T⟩).toNatTrans.app w))) :
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      scalarSectionOnTest πG p T s ⋙ (d.app ⟨op T⟩).toFunctor ≅
        (ι.app ⟨op T⟩).toFunctor ⋙ scalarSectionOnTest π p T s := by
  intro T s
  have hmap_snd : ∀ {z₁ z₂ : Y.toSchPseudofunctor.obj ⟨op T⟩} (u : z₁ ⟶ z₂),
      ((scalarSectionOnTest πG p T s).map u).snd = u := fun u => rfl
  have hmap_sndZ : ∀ {z₁ z₂ : Z.toSchPseudofunctor.obj ⟨op T⟩} (u : z₁ ⟶ z₂),
      ((scalarSectionOnTest π p T s).map u).snd = u := fun u => rfl
  have hmap_fst_snd : ∀ {z₁ z₂ : Y.toSchPseudofunctor.obj ⟨op T⟩} (u : z₁ ⟶ z₂),
      ((scalarSectionOnTest πG p T s).map u).fst.snd =
        (πG.app ⟨op T⟩).toFunctor.map u := fun u => rfl
  have hmap_fst_sndZ : ∀ {z₁ z₂ : Z.toSchPseudofunctor.obj ⟨op T⟩} (u : z₁ ⟶ z₂),
      ((scalarSectionOnTest π p T s).map u).fst.snd =
        (π.app ⟨op T⟩).toFunctor.map u := fun u => rfl
  have hobj_snd : ∀ z : Y.toSchPseudofunctor.obj ⟨op T⟩,
      ((scalarSectionOnTest πG p T s).obj z).snd = z := fun z => rfl
  have hobj_sndZ : ∀ z : Z.toSchPseudofunctor.obj ⟨op T⟩,
      ((scalarSectionOnTest π p T s).obj z).snd = z := fun z => rfl
  have hiso_hom : ∀ z : Y.toSchPseudofunctor.obj ⟨op T⟩,
      ((scalarSectionOnTest πG p T s).obj z).iso.hom = 𝟙 _ := fun z => rfl
  have hiso_homZ : ∀ z : Z.toSchPseudofunctor.obj ⟨op T⟩,
      ((scalarSectionOnTest π p T s).obj z).iso.hom = 𝟙 _ := fun z => rfl
  have heZ : ∀ {z₁ z₂ : Y.toSchPseudofunctor.obj ⟨op T⟩} (u : z₁ ⟶ z₂),
      eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z₁) hπG) ≫
          (π.app ⟨op T⟩).toFunctor.map ((ι.app ⟨op T⟩).toFunctor.map u) =
        (πG.app ⟨op T⟩).toFunctor.map u ≫
          eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z₂) hπG) := by
    intro z₁ z₂ u
    cases hπG
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  let isoAt : ∀ zG : Y.toSchPseudofunctor.obj ⟨op T⟩,
      ((scalarSectionOnTest πG p T s ⋙ (d.app ⟨op T⟩).toFunctor).obj zG) ≅
        (((ι.app ⟨op T⟩).toFunctor ⋙ scalarSectionOnTest π p T s).obj zG) :=
    fun zG => by
    let w := (scalarSectionOnTest πG p T s).obj zG
    let lineIso : w.fst.fst ≅
        ((scalarSectionOnTest π p T s).obj ((ι.app ⟨op T⟩).toFunctor.obj zG)).fst.fst :=
      eqToIso (by
        apply ULift.ext
        apply Discrete.ext
        change AffineSpace.homOfVector
              (((p.app ⟨op T⟩).toFunctor.obj ((πG.app ⟨op T⟩).toFunctor.obj zG)).down.as)
              (fun _ : PUnit.{u + 1} => s) =
            AffineSpace.homOfVector
              (((p.app ⟨op T⟩).toFunctor.obj
                ((π.app ⟨op T⟩).toFunctor.obj ((ι.app ⟨op T⟩).toFunctor.obj zG))).down.as)
              (fun _ : PUnit.{u + 1} => s)
        exact congrArg (fun t => AffineSpace.homOfVector t (fun _ : PUnit.{u + 1} => s))
          (congrArg (fun x => ((p.app ⟨op T⟩).toFunctor.obj x).down.as)
            (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj zG) hπG)))
    let eZ : w.fst.snd ≅
        ((scalarSectionOnTest π p T s).obj ((ι.app ⟨op T⟩).toFunctor.obj zG)).fst.snd :=
      eqToIso (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj zG) hπG)
    let a1comp : ((d.app ⟨op T⟩).toFunctor.obj w).fst ≅ w.fst :=
      { hom := (hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app w
        inv := (hd_fst.inv.as.app ⟨op T⟩).toNatTrans.app w
        hom_inv_id := by
          have h1 := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app w)
            hd_fst.hom_inv_id
          simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
            Pseudofunctor.StrongTrans.homCategory_id_as_app, Cat.Hom₂.id_app] at h1
          exact h1
        inv_hom_id := by
          have h1 := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app w)
            hd_fst.inv_hom_id
          simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
            Pseudofunctor.StrongTrans.homCategory_id_as_app, Cat.Hom₂.id_app] at h1
          exact h1 }
    let a1Iso : ((d.app ⟨op T⟩).toFunctor.obj w).fst ≅
        ((scalarSectionOnTest π p T s).obj ((ι.app ⟨op T⟩).toFunctor.obj zG)).fst :=
      a1comp ≪≫
        CategoryTheory.Limits.CategoricalPullback.mkIso lineIso eZ
          (Discrete.hom_eq (X := _) (Y := _))
    let sndIso : ((d.app ⟨op T⟩).toFunctor.obj w).snd ≅
        ((scalarSectionOnTest π p T s).obj ((ι.app ⟨op T⟩).toFunctor.obj zG)).snd :=
      { hom := (hd_snd.hom.as.app ⟨op T⟩).toNatTrans.app w
        inv := (hd_snd.inv.as.app ⟨op T⟩).toNatTrans.app w
        hom_inv_id := by
          have h1 := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app w)
            hd_snd.hom_inv_id
          simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
            Pseudofunctor.StrongTrans.homCategory_id_as_app, Cat.Hom₂.id_app] at h1
          exact h1
        inv_hom_id := by
          have h1 := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app w)
            hd_snd.inv_hom_id
          simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
            Pseudofunctor.StrongTrans.homCategory_id_as_app, Cat.Hom₂.id_app] at h1
          exact h1 }
    refine CategoryTheory.Limits.CategoricalPullback.mkIso a1Iso sndIso ?_
    have hαmap : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p).app
          ⟨op T⟩).toFunctor.map a1Iso.hom =
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p).app
          ⟨op T⟩).toFunctor.map ((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app w) ≫
          eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj zG) hπG) := by
      simp only [a1Iso, sndIso, eZ, CategoryTheory.Limits.CategoricalPullback.comp_snd,
        CategoryTheory.Limits.CategoricalPullback.mkIso_hom_snd,
        TauCeti.Stack.twoFiberProduct.snd_app_toFunctor,
        CategoryTheory.Limits.CategoricalPullback.π₂_map]
      rfl
    have hcomp := hd_compat T w
    rw [show w = (scalarSectionOnTest πG p T s).obj zG from rfl] at hcomp
    simp only [hiso_hom, Category.comp_id] at hcomp
    rw [hαmap]
    simp only [Functor.comp_obj, hiso_homZ, Category.comp_id]
    convert hcomp using 1
    · rfl
    · exact (congrArg
        (fun f => ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p).app
            ⟨op T⟩).toFunctor.map ((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app w) ≫ f)
        (Category.id_comp
          (eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj zG) hπG)))).symm
  refine NatIso.ofComponents isoAt (fun {z₁ z₂} u => ?_)
  have hf_nat := (hd_fst.hom.as.app ⟨op T⟩).toNatTrans.naturality
    ((scalarSectionOnTest πG p T s).map u)
  have hs_nat := (hd_snd.hom.as.app ⟨op T⟩).toNatTrans.naturality
    ((scalarSectionOnTest πG p T s).map u)
  have hf2 : ((d.app ⟨op T⟩).toFunctor.map
          ((scalarSectionOnTest πG p T s).map u)).fst.snd ≫
        ((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app
          ((scalarSectionOnTest πG p T s).obj z₂)).snd =
      ((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app
          ((scalarSectionOnTest πG p T s).obj z₁)).snd ≫
        ((scalarSectionOnTest πG p T s).map u).fst.snd :=
    (CategoryTheory.Limits.CategoricalPullback.comp_snd _ _).symm.trans
      ((congrArg (fun ψ => ψ.snd) hf_nat).trans
        (CategoryTheory.Limits.CategoricalPullback.comp_snd _ _))
  have hfst : ∀ zG : Y.toSchPseudofunctor.obj ⟨op T⟩,
      ((isoAt zG).hom.fst).snd =
        ((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app
          ((scalarSectionOnTest πG p T s).obj zG)).snd ≫
          eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj zG) hπG) := by
    intro zG
    simp only [isoAt, CategoryTheory.Limits.CategoricalPullback.mkIso_hom_fst,
      CategoryTheory.Limits.CategoricalPullback.comp_snd, Iso.trans_hom,
      CategoryTheory.Limits.CategoricalPullback.mkIso_hom_snd, CategoryTheory.eqToIso]
    rw [CategoryTheory.Limits.CategoricalPullback.comp_snd]
    simp only [CategoryTheory.Limits.CategoricalPullback.mkIso_hom_snd]
  have hsnd : ∀ zG : Y.toSchPseudofunctor.obj ⟨op T⟩,
      ((isoAt zG).hom).snd =
        (hd_snd.hom.as.app ⟨op T⟩).toNatTrans.app
          ((scalarSectionOnTest πG p T s).obj zG) := by
    intro zG
    simp only [isoAt, CategoryTheory.Limits.CategoricalPullback.mkIso_hom_snd]
  apply CategoryTheory.Limits.CategoricalPullback.hom_ext
  · apply CategoryTheory.Limits.CategoricalPullback.hom_ext
    · exact Discrete.hom_eq (X := _) (Y := _)
    · have hL : ((scalarSectionOnTest πG p T s ⋙ (d.app ⟨op T⟩).toFunctor).map u ≫
            (isoAt z₂).hom).fst.snd =
          ((d.app ⟨op T⟩).toFunctor.map
              ((scalarSectionOnTest πG p T s).map u)).fst.snd ≫
            (((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app
                ((scalarSectionOnTest πG p T s).obj z₂)).snd ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z₂) hπG)) := by
        calc ((scalarSectionOnTest πG p T s ⋙ (d.app ⟨op T⟩).toFunctor).map u ≫
                (isoAt z₂).hom).fst.snd
            = ((scalarSectionOnTest πG p T s ⋙ (d.app ⟨op T⟩).toFunctor).map u).fst.snd ≫
                ((isoAt z₂).hom.fst).snd :=
              (congrArg (fun ψ => ψ.snd)
                (CategoryTheory.Limits.CategoricalPullback.comp_fst
                  ((scalarSectionOnTest πG p T s ⋙ (d.app ⟨op T⟩).toFunctor).map u)
                  (isoAt z₂).hom)).trans
                (CategoryTheory.Limits.CategoricalPullback.comp_snd _ _)
          _ = ((d.app ⟨op T⟩).toFunctor.map
                ((scalarSectionOnTest πG p T s).map u)).fst.snd ≫
              ((isoAt z₂).hom.fst).snd :=
            congrArg (fun f => f ≫ ((isoAt z₂).hom.fst).snd)
              (congrArg (fun ψ => ψ.fst.snd)
                (Functor.comp_map (scalarSectionOnTest πG p T s) (d.app ⟨op T⟩).toFunctor u))
          _ = ((d.app ⟨op T⟩).toFunctor.map
                ((scalarSectionOnTest πG p T s).map u)).fst.snd ≫
              (((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app
                  ((scalarSectionOnTest πG p T s).obj z₂)).snd ≫
                eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z₂) hπG)) :=
            congrArg (fun f => ((d.app ⟨op T⟩).toFunctor.map
                ((scalarSectionOnTest πG p T s).map u)).fst.snd ≫ f) (hfst z₂)
      have hR : ((isoAt z₁).hom ≫
            ((ι.app ⟨op T⟩).toFunctor ⋙ scalarSectionOnTest π p T s).map u).fst.snd =
          (((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app
              ((scalarSectionOnTest πG p T s).obj z₁)).snd ≫
            eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z₁) hπG)) ≫
            (π.app ⟨op T⟩).toFunctor.map ((ι.app ⟨op T⟩).toFunctor.map u) := by
        calc ((isoAt z₁).hom ≫
                ((ι.app ⟨op T⟩).toFunctor ⋙ scalarSectionOnTest π p T s).map u).fst.snd
            = ((isoAt z₁).hom.fst).snd ≫
                (((ι.app ⟨op T⟩).toFunctor ⋙
                  scalarSectionOnTest π p T s).map u).fst.snd :=
              (congrArg (fun ψ => ψ.snd)
                (CategoryTheory.Limits.CategoricalPullback.comp_fst (isoAt z₁).hom
                  (((ι.app ⟨op T⟩).toFunctor ⋙ scalarSectionOnTest π p T s).map u))).trans
                (CategoryTheory.Limits.CategoricalPullback.comp_snd _ _)
          _ = ((isoAt z₁).hom.fst).snd ≫
                ((scalarSectionOnTest π p T s).map
                  ((ι.app ⟨op T⟩).toFunctor.map u)).fst.snd :=
            congrArg (fun f => ((isoAt z₁).hom.fst).snd ≫ f)
              (congrArg (fun ψ => ψ.fst.snd)
                (Functor.comp_map (ι.app ⟨op T⟩).toFunctor (scalarSectionOnTest π p T s) u))
          _ = ((isoAt z₁).hom.fst).snd ≫
                (π.app ⟨op T⟩).toFunctor.map ((ι.app ⟨op T⟩).toFunctor.map u) :=
            congrArg (fun f => ((isoAt z₁).hom.fst).snd ≫ f) (hmap_fst_sndZ _)
          _ = (((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app
                ((scalarSectionOnTest πG p T s).obj z₁)).snd ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z₁) hπG)) ≫
              (π.app ⟨op T⟩).toFunctor.map ((ι.app ⟨op T⟩).toFunctor.map u) :=
            congrArg (fun f => f ≫ (π.app ⟨op T⟩).toFunctor.map
              ((ι.app ⟨op T⟩).toFunctor.map u)) (hfst z₁)
      rw [hL, hR]
      calc ((d.app ⟨op T⟩).toFunctor.map
              ((scalarSectionOnTest πG p T s).map u)).fst.snd ≫
            (((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app
                ((scalarSectionOnTest πG p T s).obj z₂)).snd ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z₂) hπG))
          = (((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app
                ((scalarSectionOnTest πG p T s).obj z₁)).snd ≫
              (πG.app ⟨op T⟩).toFunctor.map u) ≫
            eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z₂) hπG) := by
            rw [← Category.assoc, hf2, hmap_fst_snd]
        _ = (((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app
                ((scalarSectionOnTest πG p T s).obj z₁)).snd ≫
              eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z₁) hπG)) ≫
              (π.app ⟨op T⟩).toFunctor.map ((ι.app ⟨op T⟩).toFunctor.map u) := by
            rw [Category.assoc, ← heZ u, Category.assoc]
  · have hL2 : ((scalarSectionOnTest πG p T s ⋙ (d.app ⟨op T⟩).toFunctor).map u ≫
          (isoAt z₂).hom).snd =
        ((d.app ⟨op T⟩).toFunctor.map ((scalarSectionOnTest πG p T s).map u)).snd ≫
          (hd_snd.hom.as.app ⟨op T⟩).toNatTrans.app
            ((scalarSectionOnTest πG p T s).obj z₂) := by
      calc ((scalarSectionOnTest πG p T s ⋙ (d.app ⟨op T⟩).toFunctor).map u ≫
              (isoAt z₂).hom).snd
          = ((scalarSectionOnTest πG p T s ⋙ (d.app ⟨op T⟩).toFunctor).map u).snd ≫
              ((isoAt z₂).hom).snd :=
            CategoryTheory.Limits.CategoricalPullback.comp_snd _ _
        _ = ((d.app ⟨op T⟩).toFunctor.map
              ((scalarSectionOnTest πG p T s).map u)).snd ≫ ((isoAt z₂).hom).snd :=
            congrArg (fun f => f ≫ ((isoAt z₂).hom).snd)
              (congrArg (fun ψ => ψ.snd)
                (Functor.comp_map (scalarSectionOnTest πG p T s) (d.app ⟨op T⟩).toFunctor u))
        _ = ((d.app ⟨op T⟩).toFunctor.map
              ((scalarSectionOnTest πG p T s).map u)).snd ≫
            (hd_snd.hom.as.app ⟨op T⟩).toNatTrans.app
              ((scalarSectionOnTest πG p T s).obj z₂) :=
            congrArg (fun f => ((d.app ⟨op T⟩).toFunctor.map
                ((scalarSectionOnTest πG p T s).map u)).snd ≫ f) (hsnd z₂)
    have hR2 : ((isoAt z₁).hom ≫
          ((ι.app ⟨op T⟩).toFunctor ⋙ scalarSectionOnTest π p T s).map u).snd =
        (hd_snd.hom.as.app ⟨op T⟩).toNatTrans.app
            ((scalarSectionOnTest πG p T s).obj z₁) ≫
          (ι.app ⟨op T⟩).toFunctor.map u := by
      calc ((isoAt z₁).hom ≫
              ((ι.app ⟨op T⟩).toFunctor ⋙ scalarSectionOnTest π p T s).map u).snd
          = ((isoAt z₁).hom).snd ≫
              (((ι.app ⟨op T⟩).toFunctor ⋙ scalarSectionOnTest π p T s).map u).snd :=
            CategoryTheory.Limits.CategoricalPullback.comp_snd _ _
        _ = ((isoAt z₁).hom).snd ≫
              ((scalarSectionOnTest π p T s).map
                ((ι.app ⟨op T⟩).toFunctor.map u)).snd :=
            congrArg (fun f => ((isoAt z₁).hom).snd ≫ f)
              (congrArg (fun ψ => ψ.snd)
                (Functor.comp_map (ι.app ⟨op T⟩).toFunctor (scalarSectionOnTest π p T s) u))
        _ = ((isoAt z₁).hom).snd ≫ (ι.app ⟨op T⟩).toFunctor.map u :=
            congrArg (fun f => ((isoAt z₁).hom).snd ≫ f) (hmap_sndZ _)
        _ = (hd_snd.hom.as.app ⟨op T⟩).toNatTrans.app
              ((scalarSectionOnTest πG p T s).obj z₁) ≫
              (ι.app ⟨op T⟩).toFunctor.map u :=
            congrArg (fun f => f ≫ (ι.app ⟨op T⟩).toFunctor.map u) (hsnd z₁)
    rw [hL2, hR2]
    exact hs_nat

set_option backward.isDefEq.respectTransparency false in
/-- The ambient action lands in the essential image of `inc` on every action-domain input whose second (stack) component does: invariance of the image under every scalar multiplication, transported along the isomorphism of the input with the corresponding scalar section. -/
private theorem action_prop_of_snd_prop {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {Y : StackInGroupoids.{u}} (inc : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (A : PointedContractingA1Action X Z π p)
    (hAct : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(Y, T)),
      (inc.app ⟨op T⟩).toFunctor.essImage
        ((A.m T s).obj ((inc.app ⟨op T⟩).toFunctor.obj w)))
    (T : Scheme.{u}) (u : (actionDomain X Z π p).obj ⟨op T⟩) (w : fibre(Y, T))
    (e : (inc.app ⟨op T⟩).toFunctor.obj w ≅ u.snd) :
    (inc.app ⟨op T⟩).toFunctor.essImage ((A.action.app ⟨op T⟩).toFunctor.obj u) := by
  let t : T ⟶ AffineSpace PUnit.{u + 1} S := u.fst.fst.down.as
  let s : Γ(T, ⊤) := t.appTop (AffineSpace.coord S PUnit.unit)
  have hiso : ((scalarSectionOnTest π p T s).obj u.snd).iso.hom = 𝟙 _ := rfl
  have baseEq : t ≫ (AffineSpace PUnit.{u + 1} S ↘ S) =
      ((p.app ⟨op T⟩).toFunctor.obj ((π.app ⟨op T⟩).toFunctor.obj u.snd)).down.as := by
    have e1 := Discrete.eq_of_hom u.fst.iso.hom
    have e2 := Discrete.eq_of_hom ((p.app ⟨op T⟩).toFunctor.map u.iso.hom)
    exact e1.trans e2
  let lineIso : u.fst.fst ≅
      ((scalarSectionOnTest π p T s).obj u.snd).fst.fst :=
    eqToIso (by
      apply ULift.ext
      apply Discrete.ext
      change t = AffineSpace.homOfVector
            (((p.app ⟨op T⟩).toFunctor.obj ((π.app ⟨op T⟩).toFunctor.obj u.snd)).down.as)
            (fun _ : PUnit.{u + 1} => s)
      calc t = AffineSpace.homOfVector (t ≫ (AffineSpace PUnit.{u + 1} S ↘ S))
              (fun i => t.appTop (AffineSpace.coord S i)) :=
            Stacks.AlgebraicGeometry.eq_homOfVector t
        _ = AffineSpace.homOfVector
              (((p.app ⟨op T⟩).toFunctor.obj ((π.app ⟨op T⟩).toFunctor.obj u.snd)).down.as)
              (fun _ : PUnit.{u + 1} => s) :=
            congrArg₂ AffineSpace.homOfVector baseEq (by funext i; cases i; rfl))
  let a1Iso : u.fst ≅ ((scalarSectionOnTest π p T s).obj u.snd).fst :=
    CategoryTheory.Limits.CategoricalPullback.mkIso lineIso u.iso
      (Discrete.hom_eq (X := _) (Y := _))
  let isoDom : u ≅ (scalarSectionOnTest π p T s).obj u.snd :=
    CategoryTheory.Limits.CategoricalPullback.mkIso a1Iso (Iso.refl u.snd) (by
      calc (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p).app
              ⟨op T⟩).toFunctor.map a1Iso.hom) ≫
            ((scalarSectionOnTest π p T s).obj u.snd).iso.hom
          = ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p).app
              ⟨op T⟩).toFunctor.map a1Iso.hom := by
            rw [hiso, Category.comp_id]
        _ = u.iso.hom :=
            CategoryTheory.Limits.CategoricalPullback.mkIso_hom_snd lineIso u.iso
              (Discrete.hom_eq (X := _) (Y := _))
        _ = u.iso.hom ≫ (π.app ⟨op T⟩).toFunctor.map (Iso.refl u.snd).hom :=
            ((Category.comp_id _).symm.trans
              (congrArg (fun f => u.iso.hom ≫ f)
                (CategoryTheory.Functor.map_id (π.app ⟨op T⟩).toFunctor u.snd).symm)).trans
              (congrArg (fun f => u.iso.hom ≫ f)
                (congrArg (π.app ⟨op T⟩).toFunctor.map (Iso.refl_hom u.snd)).symm))
  exact Functor.essImage.ofIso
    (((A.m T s).mapIso e) ≪≫ (A.action.app ⟨op T⟩).toFunctor.mapIso isoDom.symm)
    (hAct T s w)


set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the scalar compatibility `scalarCompatIso` under change of test
scheme: for `f : T' ⟶ T`, a scalar `s` on `T` and a point `z` of `Y` over `T`, the
two morphisms in the ambient action domain over `T'` from the image under the pulled-back
domain map of the scalar section at the restricted point to the restriction of the
scalar section at the included point agree: one route is the pulled-back scalar
compatibility at the restricted point, then the scalar section applied to the
naturality of `inc : Y → Z`, then the ambient action's scalar restriction
comparison; the other route is the domain map applied to the scalar-section restriction
comparison on `Y`, then the naturality of the domain map, then restriction applied to
the scalar compatibility at `z`. Here the domain map `d`, its compatibility over `X`
(`hd_snd`), and `πG` with `πG = inclusion ≫ π` are abstract, as in
`restrictedActionLift_exists`. -/
private theorem scalarCompatIso_restriction {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {Y : StackInGroupoids.{u}} (inc : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (A : PointedContractingA1Action X Z π p)
    (πG : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hπG : πG = inc ≫ π)
    (d : actionDomain X Y πG p ⟶ actionDomain X Z π p)
    (hd_fst : d ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) π ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) πG)
    (hd_snd : d ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) π ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) πG ≫
        inc)
    (hd_compat : ∀ (T : Scheme.{u}) (w : (actionDomain X Y πG p).obj ⟨op T⟩),
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p).app
          ⟨op T⟩).toFunctor.map ((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app w) ≫ w.iso.hom ≫
        eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj w.snd) hπG) =
      (((d.app ⟨op T⟩).toFunctor.obj w).iso.hom ≫
        (π.app ⟨op T⟩).toFunctor.map ((hd_snd.hom.as.app ⟨op T⟩).toNatTrans.app w)))
    {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (z : fibre(Y, T)) :
    ((scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat T'
        (f.appTop s)).hom.app
        ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z)) ≫
      (scalarSectionOnTest π p T' (f.appTop s)).map
        ((inc.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
      ((A.restrictSection f s).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z)) =
    (d.app ⟨op T'⟩).toFunctor.map
        ((scalarSectionRestrictionIso X Y πG p f s).hom.app z) ≫
      (d.naturality f.op.toLoc).hom.toNatTrans.app
        ((scalarSectionOnTest πG p T s).obj z) ≫
      (((actionDomain X Z π p).map f.op.toLoc).toFunctor).map
        ((scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat T s).hom.app z) := by
  set kfun := scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat with hkdef
  set RG := scalarSectionRestrictionIso X Y πG p f s with hRGdef
  set φ := (kfun T' (f.appTop s)).hom.app
        ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z) ≫
      (scalarSectionOnTest π p T' (f.appTop s)).map
        ((inc.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
      ((A.restrictSection f s).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z)) with hφdef
  set ψ := (d.app ⟨op T'⟩).toFunctor.map (RG.hom.app z) ≫
      (d.naturality f.op.toLoc).hom.toNatTrans.app
        ((scalarSectionOnTest πG p T s).obj z) ≫
      (((actionDomain X Z π p).map f.op.toLoc).toFunctor).map
        ((kfun T s).hom.app z) with hψdef
  have hk_snd : ∀ (T₀ : Scheme.{u}) (s₀ : Γ(T₀, ⊤)) (w : fibre(Y, T₀)),
      ((kfun T₀ s₀).hom.app w).snd =
        (hd_snd.hom.as.app ⟨op T₀⟩).toNatTrans.app
          ((scalarSectionOnTest πG p T₀ s₀).obj w) := by
    intro T₀ s₀ w
    rw [hkdef]
    rfl
  have hRG_snd : (RG.hom.app z).snd = 𝟙 _ := by
    rw [hRGdef]
    exact scalarSectionRestrictionIso_hom_snd X Y πG p f s z
  have hRZ_snd : ((A.restrictSection f s).hom.app
      ((inc.app ⟨op T⟩).toFunctor.obj z)).snd = 𝟙 _ :=
    A.coherence.2.2.2.2.2.2.1 f s _
  have hσ_snd : ((scalarSectionOnTest π p T' (f.appTop s)).map
      ((inc.naturality f.op.toLoc).hom.toNatTrans.app z)).snd =
      (inc.naturality f.op.toLoc).hom.toNatTrans.app z := rfl
  have hcomp_snd : ∀ {a b c : (actionDomain X Z π p).obj ⟨op T'⟩}
      (α : a ⟶ b) (β : b ⟶ c), (α ≫ β).snd = α.snd ≫ β.snd :=
    fun α β => CategoryTheory.Limits.CategoricalPullback.comp_snd α β
  have hEqN1 : ((d.app ⟨op T'⟩).toFunctor.map (RG.hom.app z)).snd ≫
        (hd_snd.hom.as.app ⟨op T'⟩).toNatTrans.app
          ((((actionDomain X Y πG p).map f.op.toLoc).toFunctor).obj
            ((scalarSectionOnTest πG p T s).obj z)) =
      (hd_snd.hom.as.app ⟨op T'⟩).toNatTrans.app
        ((scalarSectionOnTest πG p T' (f.appTop s)).obj
          ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z)) := by
    have h := (hd_snd.hom.as.app ⟨op T'⟩).toNatTrans.naturality (RG.hom.app z)
    have hmapR : (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) πG) ≫
          inc).app ⟨op T'⟩).toFunctor.map (RG.hom.app z) = 𝟙 _ := by
      change (inc.app ⟨op T'⟩).toFunctor.map ((RG.hom.app z).snd) = 𝟙 _
      rw [hRG_snd]
      exact CategoryTheory.Functor.map_id _ _
    rw [hmapR, CategoryTheory.Category.comp_id] at h
    exact h
  have hNatComp : ∀ {K L M : SchPseudofunctor.{u}} (α : K ⟶ L) (β : L ⟶ M)
      {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (φ₀ : a ⟶ b) (y : K.obj a),
      ((α ≫ β).naturality φ₀).hom.toNatTrans.app y =
        (β.app b).toFunctor.map ((α.naturality φ₀).hom.toNatTrans.app y) ≫
          (β.naturality φ₀).hom.toNatTrans.app ((α.app a).toFunctor.obj y) := by
    intro K L M α β a b φ₀ y
    simp
  have hSndNat : ∀ {F G H : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (φ₀ : a ⟶ b)
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).obj a),
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β).naturality φ₀).hom.toNatTrans.app y =
        𝟙 _ := by
    intro F G H α β a b φ₀ y
    rfl
  have hMod' : ((d.naturality f.op.toLoc).hom.toNatTrans.app
        ((scalarSectionOnTest πG p T s).obj z)).snd ≫
      ((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map
        ((hd_snd.hom.as.app ⟨op T⟩).toNatTrans.app
          ((scalarSectionOnTest πG p T s).obj z)) =
    (hd_snd.hom.as.app ⟨op T'⟩).toNatTrans.app
        ((((actionDomain X Y πG p).map f.op.toLoc).toFunctor).obj
          ((scalarSectionOnTest πG p T s).obj z)) ≫
      (inc.naturality f.op.toLoc).hom.toNatTrans.app z := by
    have hMod := congrArg (fun t => t.toNatTrans.app
      ((scalarSectionOnTest πG p T s).obj z)) (hd_snd.hom.as.naturality f.op.toLoc)
    simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerLeft_toNatTrans,
      Cat.whiskerRight_toNatTrans, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hMod
    rw [hNatComp, hNatComp, hSndNat, hSndNat] at hMod
    convert hMod.symm using 1
    · rfl
    · erw [CategoryTheory.Category.comp_id]
      try rfl
    · erw [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
      try rfl
  have hsndφ : φ.snd =
      (hd_snd.hom.as.app ⟨op T'⟩).toNatTrans.app
        ((scalarSectionOnTest πG p T' (f.appTop s)).obj
          ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z)) ≫
        (inc.naturality f.op.toLoc).hom.toNatTrans.app z := by
    rw [hφdef, hcomp_snd, hcomp_snd, hk_snd, hσ_snd, hRZ_snd]
    erw [CategoryTheory.Category.comp_id]
  have hsndψ : ψ.snd =
      (hd_snd.hom.as.app ⟨op T'⟩).toNatTrans.app
        ((scalarSectionOnTest πG p T' (f.appTop s)).obj
          ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z)) ≫
        (inc.naturality f.op.toLoc).hom.toNatTrans.app z := by
    have hu_snd : ∀ {a b : (actionDomain X Z π p).obj ⟨op T⟩} (α : a ⟶ b),
        ((((actionDomain X Z π p).map f.op.toLoc).toFunctor).map α).snd =
          ((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map α.snd :=
      fun α => rfl
    calc ψ.snd
        = ((d.app ⟨op T'⟩).toFunctor.map (RG.hom.app z)).snd ≫
            ((d.naturality f.op.toLoc).hom.toNatTrans.app
              ((scalarSectionOnTest πG p T s).obj z)).snd ≫
            ((((actionDomain X Z π p).map f.op.toLoc).toFunctor).map
              ((kfun T s).hom.app z)).snd := by
          rw [hψdef, hcomp_snd, hcomp_snd]
      _ = ((d.app ⟨op T'⟩).toFunctor.map (RG.hom.app z)).snd ≫
            (((d.naturality f.op.toLoc).hom.toNatTrans.app
              ((scalarSectionOnTest πG p T s).obj z)).snd ≫
            ((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map
              ((hd_snd.hom.as.app ⟨op T⟩).toNatTrans.app
                ((scalarSectionOnTest πG p T s).obj z))) := by
          rw [hu_snd, hk_snd, ← CategoryTheory.Category.assoc]
      _ = ((d.app ⟨op T'⟩).toFunctor.map (RG.hom.app z)).snd ≫
            ((hd_snd.hom.as.app ⟨op T'⟩).toNatTrans.app
              ((((actionDomain X Y πG p).map f.op.toLoc).toFunctor).obj
                ((scalarSectionOnTest πG p T s).obj z)) ≫
            (inc.naturality f.op.toLoc).hom.toNatTrans.app z) := by
          rw [hMod']
      _ = (hd_snd.hom.as.app ⟨op T'⟩).toNatTrans.app
            ((scalarSectionOnTest πG p T' (f.appTop s)).obj
              ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z)) ≫
            (inc.naturality f.op.toLoc).hom.toNatTrans.app z := by
          rw [← CategoryTheory.Category.assoc, hEqN1]
  have hsnd_eq : φ.snd = ψ.snd := hsndφ.trans hsndψ.symm
  apply CategoryTheory.Limits.CategoricalPullback.hom_ext
  · apply CategoryTheory.Limits.CategoricalPullback.hom_ext
    · exact Discrete.hom_eq
    · have hwφ := φ.w
      have hwψ := ψ.w
      rw [hsnd_eq] at hwφ
      have h := hwφ.trans hwψ.symm
      exact (CategoryTheory.cancel_mono _).mp h
  · exact hsnd_eq

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the scalar comparisons of a restricted action: for abstract
action-domain and action maps `d` and `a` with an isomorphism `haIso` identifying
`a` followed by `inc` with `d` followed by the ambient action,
for `f : T' ⟶ T`, a scalar `s` on `T` and a point `z` of `Y` over `T`, the
`actMod_natural` equation holds after prepending the `haIso.hom` component at each
whiskered scalar-compatibility comparison `c` (so sources match): one route is
`haIso.hom` at the restricted scalar section, then `c` at the restricted scalar
and point, then the ambient scalar multiplication applied to the naturality of
the inclusion, then `scalarActionPullbackAt` for the ambient action; the other
route is the inclusion at `T'` applied to `scalarActionPullbackAt` for `a` with
`scalarSectionRestrictionIso` on `Y`, then the naturality of the inclusion, then
restriction along `f` applied to `haIso.hom` at the scalar section followed by
`c` at `s` and `z`. Here `πG` is abstract with `πG = inclusion ≫ π`, as in
`scalarCompatIso_restriction`. -/
private theorem restrictedActionLift_natural {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {Y : StackInGroupoids.{u}} (inc : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (A : PointedContractingA1Action X Z π p)
    (πG : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hπG : πG = inc ≫ π)
    (d : actionDomain X Y πG p ⟶ actionDomain X Z π p)
    (hd_fst : d ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) π ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) πG)
    (hd_snd : d ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) π ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) πG ≫
        inc)
    (hd_compat : ∀ (T : Scheme.{u}) (w : (actionDomain X Y πG p).obj ⟨op T⟩),
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p).app
          ⟨op T⟩).toFunctor.map ((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app w) ≫ w.iso.hom ≫
        eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj w.snd) hπG) =
      (((d.app ⟨op T⟩).toFunctor.obj w).iso.hom ≫
        (π.app ⟨op T⟩).toFunctor.map ((hd_snd.hom.as.app ⟨op T⟩).toNatTrans.app w)))
    (a : actionDomain X Y πG p ⟶ Y.toSchPseudofunctor)
    (haIso : (a ≫ inc) ≅ (d ≫ A.action)) :
    ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (z : fibre(Y, T)),
      (haIso.hom.as.app ⟨op T'⟩).toNatTrans.app
          ((scalarSectionOnTest πG p T' (f.appTop s)).obj
            ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z)) ≫
        ((Functor.isoWhiskerRight
            (scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat
              T' (f.appTop s)) (A.action.app ⟨op T'⟩).toFunctor).hom.app
            ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z)) ≫
        (A.m T' (f.appTop s)).map
          ((inc.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
        scalarActionPullbackAt π p A.action f s (A.restrictSection f s)
          ((inc.app ⟨op T⟩).toFunctor.obj z) =
      ((inc.app ⟨op T'⟩).toFunctor).map
          (scalarActionPullbackAt πG p a f s
            (scalarSectionRestrictionIso X Y πG p f s) z) ≫
        ((inc.naturality f.op.toLoc).hom.toNatTrans.app
          ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
        (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map
          ((haIso.hom.as.app ⟨op T⟩).toNatTrans.app
              ((scalarSectionOnTest πG p T s).obj z) ≫
            ((Functor.isoWhiskerRight
                (scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat T s)
                (A.action.app ⟨op T⟩).toFunctor).hom.app z))) := by
  intro T T' f s z
  have hSquare := scalarCompatIso_restriction p π inc A πG hπG d hd_fst hd_snd
    hd_compat f s z
  have hAct := congrArg (fun α => (A.action.app ⟨op T'⟩).toFunctor.map α) hSquare
  simp only [CategoryTheory.Functor.map_comp] at hAct
  have hc' : ((Functor.isoWhiskerRight ((scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat) T' (f.appTop s))
        (A.action.app ⟨op T'⟩).toFunctor).hom.app
        ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z)) =
      (A.action.app ⟨op T'⟩).toFunctor.map (((scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat) T' (f.appTop s)).hom.app
        ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z)) := by
    simp [Functor.isoWhiskerRight]
  have hc : ((Functor.isoWhiskerRight ((scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat) T s)
        (A.action.app ⟨op T⟩).toFunctor).hom.app z) =
      (A.action.app ⟨op T⟩).toFunctor.map (((scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat) T s).hom.app z) := by
    simp [Functor.isoWhiskerRight]
  have hpullZ : scalarActionPullbackAt π p A.action f s (A.restrictSection f s)
        ((inc.app ⟨op T⟩).toFunctor.obj z) =
      (A.action.app ⟨op T'⟩).toFunctor.map
          ((A.restrictSection f s).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z)) ≫
        (A.action.naturality f.op.toLoc).hom.toNatTrans.app
          ((scalarSectionOnTest π p T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z)) :=
    rfl
  have hpullG : scalarActionPullbackAt πG p a f s
        (scalarSectionRestrictionIso X Y πG p f s) z =
      (a.app ⟨op T'⟩).toFunctor.map
          ((scalarSectionRestrictionIso X Y πG p f s).hom.app z) ≫
        (a.naturality f.op.toLoc).hom.toNatTrans.app
          ((scalarSectionOnTest πG p T s).obj z) :=
    rfl
  have hm : (A.m T' (f.appTop s)).map
        ((inc.naturality f.op.toLoc).hom.toNatTrans.app z) =
      (A.action.app ⟨op T'⟩).toFunctor.map
        ((scalarSectionOnTest π p T' (f.appTop s)).map
          ((inc.naturality f.op.toLoc).hom.toNatTrans.app z)) :=
    rfl
  have hNatA : (A.action.app ⟨op T'⟩).toFunctor.map
        ((((actionDomain X Z π p).map f.op.toLoc).toFunctor).map
          (((scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat) T s).hom.app z)) ≫
        (A.action.naturality f.op.toLoc).hom.toNatTrans.app
          ((scalarSectionOnTest π p T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z)) =
      (A.action.naturality f.op.toLoc).hom.toNatTrans.app
          ((d.app ⟨op T⟩).toFunctor.obj ((scalarSectionOnTest πG p T s).obj z)) ≫
        (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map
          ((A.action.app ⟨op T⟩).toFunctor.map (((scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat) T s).hom.app z))) :=
    (A.action.naturality f.op.toLoc).hom.toNatTrans.naturality (((scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat) T s).hom.app z)
  have hNatComp : ∀ {K L M : SchPseudofunctor.{u}} (α : K ⟶ L) (β : L ⟶ M)
      {a₁ b₁ : LocallyDiscrete Scheme.{u}ᵒᵖ} (φ₀ : a₁ ⟶ b₁) (y : K.obj a₁),
      ((α ≫ β).naturality φ₀).hom.toNatTrans.app y =
        (β.app b₁).toFunctor.map ((α.naturality φ₀).hom.toNatTrans.app y) ≫
          (β.naturality φ₀).hom.toNatTrans.app ((α.app a₁).toFunctor.obj y) := by
    intro K L M α β a₁ b₁ φ₀ y
    simp
  set η' := (haIso.hom.as.app ⟨op T'⟩).toNatTrans.app
      ((scalarSectionOnTest πG p T' (f.appTop s)).obj
        ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z)) with hη'def
  set η'mid := (haIso.hom.as.app ⟨op T'⟩).toNatTrans.app
      ((((actionDomain X Y πG p).map f.op.toLoc).toFunctor).obj
        ((scalarSectionOnTest πG p T s).obj z)) with hη'middef
  set ηT := (haIso.hom.as.app ⟨op T⟩).toNatTrans.app
      ((scalarSectionOnTest πG p T s).obj z) with hηTdef
  have himapRG :
      ((a ≫ inc).app ⟨op T'⟩).toFunctor.map
          ((scalarSectionRestrictionIso X Y πG p f s).hom.app z) ≫ η'mid =
      η' ≫
        ((d ≫ A.action).app ⟨op T'⟩).toFunctor.map
          ((scalarSectionRestrictionIso X Y πG p f s).hom.app z) := by
    simpa [hη'def, hη'middef, CategoryTheory.Functor.comp_obj] using
      (haIso.hom.as.app ⟨op T'⟩).toNatTrans.naturality
        ((scalarSectionRestrictionIso X Y πG p f s).hom.app z)
  have himapRG' :
      (inc.app ⟨op T'⟩).toFunctor.map
          ((a.app ⟨op T'⟩).toFunctor.map
            ((scalarSectionRestrictionIso X Y πG p f s).hom.app z)) ≫ η'mid =
      η' ≫
        (A.action.app ⟨op T'⟩).toFunctor.map
          ((d.app ⟨op T'⟩).toFunctor.map
            ((scalarSectionRestrictionIso X Y πG p f s).hom.app z)) := by
    simpa [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
      CategoryTheory.Functor.comp_map] using himapRG
  have hcompNatIso :
      ((a ≫ inc).naturality f.op.toLoc).hom.toNatTrans.app
          ((scalarSectionOnTest πG p T s).obj z) ≫
        (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map ηT) =
      η'mid ≫
        ((d ≫ A.action).naturality f.op.toLoc).hom.toNatTrans.app
          ((scalarSectionOnTest πG p T s).obj z) := by
    have hηfraw := congrArg (fun t => t.toNatTrans.app
      ((scalarSectionOnTest πG p T s).obj z)) (haIso.hom.as.naturality f.op.toLoc)
    simpa [hηTdef, hη'middef, Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
      Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      CategoryTheory.Functor.comp_obj] using hηfraw.symm
  have hcompNatIso' :
      (inc.app ⟨op T'⟩).toFunctor.map
          ((a.naturality f.op.toLoc).hom.toNatTrans.app
            ((scalarSectionOnTest πG p T s).obj z)) ≫
        (inc.naturality f.op.toLoc).hom.toNatTrans.app
          ((a.app ⟨op T⟩).toFunctor.obj ((scalarSectionOnTest πG p T s).obj z)) ≫
        (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map ηT) =
      η'mid ≫
        (A.action.app ⟨op T'⟩).toFunctor.map
          ((d.naturality f.op.toLoc).hom.toNatTrans.app
            ((scalarSectionOnTest πG p T s).obj z)) ≫
        (A.action.naturality f.op.toLoc).hom.toNatTrans.app
          ((d.app ⟨op T⟩).toFunctor.obj ((scalarSectionOnTest πG p T s).obj z)) := by
    have h := hcompNatIso
    rw [hNatComp, hNatComp] at h
    simpa [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
      CategoryTheory.Functor.comp_map, CategoryTheory.Category.assoc] using h
  simp only [hc', hc, hm, hpullZ, hpullG, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.comp_obj, CategoryTheory.Category.assoc]
  set A1 := (A.action.app ⟨op T'⟩).toFunctor.map
      (((scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat) T' (f.appTop s)).hom.app
        ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z)) with hA1
  set A2 := (A.action.app ⟨op T'⟩).toFunctor.map
      ((scalarSectionOnTest π p T' (f.appTop s)).map
        ((inc.naturality f.op.toLoc).hom.toNatTrans.app z)) with hA2
  set A3 := (A.action.app ⟨op T'⟩).toFunctor.map
      ((A.restrictSection f s).hom.app ((inc.app ⟨op T⟩).toFunctor.obj z)) with hA3
  set NA := (A.action.naturality f.op.toLoc).hom.toNatTrans.app
      ((scalarSectionOnTest π p T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z)) with hNA
  set B1 := (inc.app ⟨op T'⟩).toFunctor.map
      ((a.app ⟨op T'⟩).toFunctor.map
        ((scalarSectionRestrictionIso X Y πG p f s).hom.app z)) with hB1
  set B2 := (inc.app ⟨op T'⟩).toFunctor.map
      ((a.naturality f.op.toLoc).hom.toNatTrans.app
        ((scalarSectionOnTest πG p T s).obj z)) with hB2
  set B3 := (inc.naturality f.op.toLoc).hom.toNatTrans.app
      ((a.app ⟨op T⟩).toFunctor.obj ((scalarSectionOnTest πG p T s).obj z)) with hB3
  set B4c := ((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map
      ((A.action.app ⟨op T⟩).toFunctor.map
        (((scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat) T s).hom.app z)) with hB4c
  set B4 := ((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map
      (ηT ≫ (A.action.app ⟨op T⟩).toFunctor.map
        (((scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat) T s).hom.app z)) with hB4
  set C1 := (A.action.app ⟨op T'⟩).toFunctor.map
      ((d.app ⟨op T'⟩).toFunctor.map
        ((scalarSectionRestrictionIso X Y πG p f s).hom.app z)) with hC1
  set C2 := (A.action.app ⟨op T'⟩).toFunctor.map
      ((d.naturality f.op.toLoc).hom.toNatTrans.app
        ((scalarSectionOnTest πG p T s).obj z)) with hC2
  set C3 := (A.action.app ⟨op T'⟩).toFunctor.map
      ((((actionDomain X Z π p).map f.op.toLoc).toFunctor).map
        (((scalarCompatIso p π πG inc hπG d hd_fst hd_snd hd_compat) T s).hom.app z)) with hC3
  set D1 := (A.action.naturality f.op.toLoc).hom.toNatTrans.app
      ((d.app ⟨op T⟩).toFunctor.obj ((scalarSectionOnTest πG p T s).obj z)) with hD1
  have hB4split : B4 = (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map ηT) ≫ B4c := by
    simp only [hB4, hB4c, CategoryTheory.Functor.map_comp]
  -- Assemble outside calc to control association.
  have hAct' : η' ≫ A1 ≫ A2 ≫ A3 ≫ NA = η' ≫ C1 ≫ C2 ≫ D1 ≫ B4c := by
    have h := congrArg (η' ≫ ·) (congrArg (· ≫ NA) hAct)
    -- h: η' ≫ (A1 ≫ A2 ≫ A3) ≫ NA = η' ≫ (C1 ≫ C2 ≫ C3) ≫ NA
    have hNat := congrArg (η' ≫ C1 ≫ ·)
      ((CategoryTheory.Category.assoc _ _ _).trans (congrArg (C2 ≫ ·) hNatA))
    -- hNat: η' ≫ C1 ≫ ((C2 ≫ C3) ≫ NA) = η' ≫ C1 ≫ C2 ≫ (D1 ≫ B4c)
    simp only [CategoryTheory.Category.assoc] at h hNat ⊢
    exact h.trans hNat
  have hBridge : η' ≫ C1 ≫ C2 ≫ D1 ≫ B4c =
      B1 ≫ B2 ≫ B3 ≫
        ((((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map ηT) ≫ B4c) := by
    have h1 := himapRG'.symm
    have hre1 : η' ≫ C1 ≫ C2 ≫ D1 ≫ B4c = (η' ≫ C1) ≫ (C2 ≫ D1 ≫ B4c) := by
      simp only [CategoryTheory.Category.assoc]
    refine hre1.trans ?_
    rw [h1]
    have hre2 : (B1 ≫ η'mid) ≫ (C2 ≫ D1 ≫ B4c) =
        (B1 ≫ (η'mid ≫ C2 ≫ D1)) ≫ B4c := by
      simp only [CategoryTheory.Category.assoc]
    refine hre2.trans ?_
    have h2 := congrArg (fun t => (B1 ≫ t) ≫ B4c) hcompNatIso'.symm
    refine h2.trans ?_
    simp only [CategoryTheory.Category.assoc]
  -- After simp [map_comp], the goal RHS is already B1 ≫ B2 ≫ B3 ≫ map ηT ≫ B4c.
  exact hAct'.trans hBridge

set_option backward.isDefEq.respectTransparency false in
/-- The ambient action restricts to a morphism `inc : Y → Z`: the action-domain map induced
by `inc`, followed by the ambient action, lands in `Y` and hence lifts to
`Y`; the lifted action `a` is over `X` via an isomorphism `o` (by the ambient action's
over-`X` comparison) and its scalar sections are those of the ambient action, read in
`Y`, via isomorphisms `c`. Moreover `o` and `c` are compatible over `X`: at every scalar
section, the base comparison of `a` is the transport along `πG = inclusion followed by π`,
then the image under `π` of `c`, then the ambient base comparison, then the inverse
transport. Moreover `c` is natural under change of test scheme: for `f : T' ⟶ T`, a
scalar `s` on `T` and a point `z` of `Y` over `T`, the `actMod_natural` equation holds
for `c`, with `scalarActionPullbackAt` for `a` using `scalarSectionRestrictionIso` on
`Y` and for `A.action` using `A.restrictSection`. Here `πG` is the structure morphism
of `Y`, equal to `inc` followed by `π`. -/
theorem restrictedActionLift_exists {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {Y : StackInGroupoids.{u}} (inc : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hinc : ∀ T : Scheme.{u}, (inc.app ⟨op T⟩).toFunctor.FullyFaithful)
    (A : PointedContractingA1Action X Z π p)
    (hAct : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(Y, T)),
      (inc.app ⟨op T⟩).toFunctor.essImage
        ((A.m T s).obj ((inc.app ⟨op T⟩).toFunctor.obj w)))
    (πG : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hπG : πG = inc.vcomp π) :
    ∃ a : actionDomain X Y πG p ⟶ Y.toSchPseudofunctor,
    ∃ o : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := actionDomain X Y πG p) (G := X.toSchPseudofunctor))
        (a.vcomp πG)
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) πG).vcomp πG),
    ∃ c : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor) ⋙
            (inc.app ⟨op T⟩).toFunctor ≅
          (inc.app ⟨op T⟩).toFunctor ⋙ A.m T s),
    (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(Y, T)),
      scalarOverAt πG p a o T s z =
        eqToHom (congrArg
            (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
              ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) ≫
          (π.app ⟨op T⟩).toFunctor.map ((c T s).hom.app z) ≫
          scalarOverAt π p A.action A.action_over T s
            ((inc.app ⟨op T⟩).toFunctor.obj z) ≫
          eqToHom (congrArg
            (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm)) ∧
    ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (z : fibre(Y, T)),
      (c T' (f.appTop s)).hom.app
          ((((Y.toSchPseudofunctor).map f.op.toLoc).toFunctor).obj z) ≫
        (A.m T' (f.appTop s)).map
          ((inc.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
        scalarActionPullbackAt π p A.action f s (A.restrictSection f s)
          ((inc.app ⟨op T⟩).toFunctor.obj z) =
      ((inc.app ⟨op T'⟩).toFunctor).map
          (scalarActionPullbackAt πG p a f s
            (scalarSectionRestrictionIso X Y πG p f s) z) ≫
        ((inc.naturality f.op.toLoc).hom.toNatTrans.app
          ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) ≫
        (((Z.toSchPseudofunctor.map f.op.toLoc).toFunctor).map
          ((c T s).hom.app z)) := by
  have hπG' : πG = inc ≫ π := hπG
  let α := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
    (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p
  let d : actionDomain X Y πG p ⟶ actionDomain X Z π p :=
    TauCeti.Stack.twoFiberProduct.lift α π
      (TauCeti.Stack.twoFiberProduct.fst α πG)
      (TauCeti.Stack.twoFiberProduct.snd α πG ≫ inc)
      ((TauCeti.Stack.twoFiberProduct.iso α πG) ≪≫
        Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd α πG) (eqToIso hπG') ≪≫
        (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd α πG)
          inc π).symm)
  let hd_fst : d ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α π ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α πG :=
    TauCeti.Stack.twoFiberProduct.liftCompFst α π _ _ _
  let hd_snd : d ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α π ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α πG ≫ inc :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd α π _ _ _
  have hd_compat : ∀ (T : Scheme.{u}) (w : (actionDomain X Y πG p).obj ⟨op T⟩),
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p).app
          ⟨op T⟩).toFunctor.map ((hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app w) ≫ w.iso.hom ≫
        eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj w.snd) hπG') =
      (((d.app ⟨op T⟩).toFunctor.obj w).iso.hom ≫
        (π.app ⟨op T⟩).toFunctor.map ((hd_snd.hom.as.app ⟨op T⟩).toNatTrans.app w)) := by
    intro T w
    have hfst_comp : (hd_fst.hom.as.app ⟨op T⟩).toNatTrans.app w = 𝟙 _ := by
      simp [hd_fst, TauCeti.Stack.twoFiberProduct.liftCompFst]
      rfl
    have hsnd_comp : (hd_snd.hom.as.app ⟨op T⟩).toNatTrans.app w =
        𝟙 (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α πG ≫ inc).app ⟨op T⟩).toFunctor.obj w) := by
      simp [hd_snd, TauCeti.Stack.twoFiberProduct.liftCompSnd]
    have hiso_comp : ((d.app ⟨op T⟩).toFunctor.obj w).iso.hom =
        w.iso.hom ≫ eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj w.snd) hπG') := by
      change (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} α π _ _ _ ⟨op T⟩ w).hom = _
      rw [TauCeti.Stack.twoFiberProduct.liftIso_hom]
      simp only [Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Cat.Hom₂.comp_app, Bicategory.whiskerLeftIso_hom,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app,
        TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
        Iso.symm_hom]
      simp
    rw [hfst_comp, hsnd_comp, hiso_comp, CategoryTheory.Functor.map_id]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp,
      CategoryTheory.Category.comp_id]
  obtain ⟨a, ⟨haIso⟩⟩ := HodgeAtoms.exists_strongTrans_lift_of_fullyFaithful.{u, u + 1, u, u + 1}
    (d ≫ A.action) inc (fun T => hinc T.as.unop) (fun T w =>
      action_prop_of_snd_prop p π inc A hAct T.as.unop ((d.app T).toFunctor.obj w) w.snd
        (Iso.refl _))
  let haT : ∀ T : Scheme.{u}, (a ≫ inc).app ⟨op T⟩ ≅ (d ≫ A.action).app ⟨op T⟩ := fun T =>
    { hom := haIso.hom.as.app ⟨op T⟩
      inv := haIso.inv.as.app ⟨op T⟩
      hom_inv_id := by exact congrArg (fun η => η.as.app ⟨op T⟩) haIso.hom_inv_id
      inv_hom_id := by exact congrArg (fun η => η.as.app ⟨op T⟩) haIso.inv_hom_id }
  let hcompat : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      scalarSectionOnTest πG p T s ⋙ (d.app ⟨op T⟩).toFunctor ≅
        (inc.app ⟨op T⟩).toFunctor ⋙ scalarSectionOnTest π p T s :=
    scalarCompatIso p π πG inc hπG' d hd_fst hd_snd hd_compat
  let c : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      (scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor) ⋙
          (inc.app ⟨op T⟩).toFunctor ≅
        (inc.app ⟨op T⟩).toFunctor ⋙ A.m T s := fun T s =>
    Functor.isoWhiskerLeft (scalarSectionOnTest πG p T s) (Cat.Hom.toNatIso (haT T)) ≪≫
      Functor.isoWhiskerRight (hcompat T s) (A.action.app ⟨op T⟩).toFunctor
  refine ⟨a, Bicategory.whiskerLeftIso a (eqToIso hπG') ≪≫
      (Bicategory.associator a inc π).symm ≪≫
      Bicategory.whiskerRightIso haIso π ≪≫
      Bicategory.associator d A.action π ≪≫
      Bicategory.whiskerLeftIso d A.action_over ≪≫
      (Bicategory.associator d (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α π) π).symm ≪≫
      Bicategory.whiskerRightIso hd_snd π ≪≫
      Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α πG)
        inc π ≪≫
      Bicategory.whiskerLeftIso _ (eqToIso hπG'.symm),
    c, ⟨fun T s z => ?_, ?_⟩⟩
  have hnat := (A.action_over.hom.as.app ⟨op T⟩).toNatTrans.naturality
    ((hcompat T s).hom.app z)
  have hδ : ((eqToIso hπG').hom.as.app ⟨op T⟩).toNatTrans.app
        ((a.app ⟨op T⟩).toFunctor.obj ((scalarSectionOnTest πG p T s).obj z)) =
      eqToHom (congrArg
        (fun φ => (φ.app ⟨op T⟩).toFunctor.obj
          ((scalarSectionOnTest πG p T s ⋙ (a.app ⟨op T⟩).toFunctor).obj z)) hπG) := by
    simp
  have hδinv : ((eqToIso hπG'.symm).hom.as.app ⟨op T⟩).toNatTrans.app
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α πG).app ⟨op T⟩).toFunctor.obj
          ((scalarSectionOnTest πG p T s).obj z)) =
      eqToHom (congrArg
        (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm) := by
    simp
  have hc : (c T s).hom.app z =
      (haIso.hom.as.app ⟨op T⟩).toNatTrans.app ((scalarSectionOnTest πG p T s).obj z) ≫
        (A.action.app ⟨op T⟩).toFunctor.map ((hcompat T s).hom.app z) := rfl
  have hnat' : (π.app ⟨op T⟩).toFunctor.map
        ((A.action.app ⟨op T⟩).toFunctor.map ((hcompat T s).hom.app z)) ≫
        (A.action_over.hom.as.app ⟨op T⟩).toNatTrans.app
          ((scalarSectionOnTest π p T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z)) =
      (A.action_over.hom.as.app ⟨op T⟩).toNatTrans.app
          ((d.app ⟨op T⟩).toFunctor.obj ((scalarSectionOnTest πG p T s).obj z)) ≫
        (π.app ⟨op T⟩).toFunctor.map
          ((hd_snd.hom.as.app ⟨op T⟩).toNatTrans.app
            ((scalarSectionOnTest πG p T s).obj z)) :=
    hnat
  simp only [scalarOverAt, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Functor.comp_obj,
    Functor.comp_map, Cat.associator_hom_app, Cat.associator_inv_app,
    eqToHom_refl, Category.id_comp, Category.comp_id,
    hδ, hδinv, hc, Category.assoc]
  repeat erw [Category.id_comp]
  rw [← Category.assoc
    ((A.action_over.hom.as.app ⟨op T⟩).toNatTrans.app
      ((d.app ⟨op T⟩).toFunctor.obj ((scalarSectionOnTest πG p T s).obj z)))
    ((π.app ⟨op T⟩).toFunctor.map
      ((hd_snd.hom.as.app ⟨op T⟩).toNatTrans.app
        ((scalarSectionOnTest πG p T s).obj z)))
    (eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm)),
    ← hnat',
    Category.assoc
      ((π.app ⟨op T⟩).toFunctor.map
        ((A.action.app ⟨op T⟩).toFunctor.map ((hcompat T s).hom.app z)))
      ((A.action_over.hom.as.app ⟨op T⟩).toNatTrans.app
        ((scalarSectionOnTest π p T s).obj ((inc.app ⟨op T⟩).toFunctor.obj z)))
      (eqToHom (congrArg (fun φ => (φ.app ⟨op T⟩).toFunctor.obj z) hπG.symm))]
  exact congrArg (eqToHom _ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((π.app ⟨op T⟩).toFunctor.map_comp _ _).symm))
  intro T T' f s z
  have hNat := restrictedActionLift_natural p π inc A πG hπG' d hd_fst hd_snd hd_compat a haIso f s z
  exact (Category.assoc _ _ _).trans hNat

end HodgeAtoms.IntrinsicConeDescent
