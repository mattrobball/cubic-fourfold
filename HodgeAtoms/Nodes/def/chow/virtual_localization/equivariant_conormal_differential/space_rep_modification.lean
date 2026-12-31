module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import Mathlib.CategoryTheory.Category.ULift

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- The 2-isomorphism relating the composite `f ≫ a` to `b ≫ g`, where `b` is induced by a map
`πa : V ⟶ R.space` into a space representation `R` of the 2-fibre product of `g` and `a`. -/
def spaceRep_modification {X' X : StackInGroupoids.{u}}
    {U V : Scheme.{u}} {g : StackInGroupoids.Hom X' X}
    {a : StackInGroupoids.Hom (schemeStack U) X}
    (R : SpaceRep g a) (πa : yoneda.obj V ⟶ R.space)
    (f : V ⟶ U) (hf_map : yoneda.map f = πa ≫ R.toBase) :
    let Rspace : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
    let pr₁ : (ofAlgSpace Rspace).toSchPseudofunctor.StrongTrans X'.toSchPseudofunctor :=
      R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g a)
    let b : StackInGroupoids.Hom (schemeStack V) X' :=
      (ofPresheafHom πa).vcomp pr₁
    @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g) := by
  intro Rspace pr₁ b
  let qR : ∀ {c : Scheme.{u}ᵒᵖ} (h : c.unop ⟶ V),
      CategoricalPullback (g.app ⟨c⟩).toFunctor (a.app ⟨c⟩).toFunctor :=
    fun {c} h => (R.equiv c).obj (ULift.up (Discrete.mk (πa.app c h)))
  have hqR_snd : ∀ {c : Scheme.{u}ᵒᵖ} (h : c.unop ⟶ V),
      (qR h).snd = ULift.up (Discrete.mk (h ≫ f)) := by
    intro c h
    have h1 : pt (yoneda.obj U) (qR h).snd = (πa ≫ R.toBase).app c h := rfl
    have h2 : (πa ≫ R.toBase).app c h = h ≫ f := by rw [← hf_map]; rfl
    have hx : (qR h).snd = ULift.up (Discrete.mk (qR h).snd.down.as) := by
      cases (qR h).snd with
      | up x =>
        cases x with
        | mk x => rfl
    exact hx.trans
      (congrArg (fun u => ULift.up (Discrete.mk u)) (h1.trans h2))
  let ηApp : ∀ (c : Scheme.{u}ᵒᵖ) (h : c.unop ⟶ V),
      ((Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (yoneda.map f)) a).app ⟨c⟩).toFunctor.obj
        (ULift.up (Discrete.mk h)) ≅
      ((Pseudofunctor.StrongTrans.vcomp b g).app ⟨c⟩).toFunctor.obj
        (ULift.up (Discrete.mk h)) :=
    fun c h =>
      (a.app ⟨c⟩).toFunctor.mapIso (eqToIso (hqR_snd h).symm) ≪≫ (qR h).iso.symm
  exact Pseudofunctor.StrongTrans.isoMk
    (fun c => Cat.Hom.isoMk (NatIso.ofComponents (fun h => ηApp c.as h.down.as) (by
      intro h₁ h₂ m
      cases h₁ with | up h₁ => cases h₂ with | up h₂ =>
      cases h₁ with | mk h₁ => cases h₂ with | mk h₂ =>
      have hh : h₁ = h₂ := Discrete.eq_of_hom m; subst hh
      have hm : m = 𝟙 _ := rfl; rw [hm]
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id])))
    (fun {c c'} u => by
      apply Cat.Hom₂.ext; ext h
      cases h with | up h => cases h with | mk h =>
      have hπ : πa.app c'.as (u.as.unop ≫ h) = R.space.map u.as (πa.app c.as h) :=
        NatTrans.naturality_apply πa u.as h
      let eNat := (R.naturality u.as).app (ULift.up (Discrete.mk (πa.app c.as h)))
      let eEq : qR (u.as.unop ≫ h) ≅
          (R.equiv c'.as).obj (ULift.up (Discrete.mk (R.space.map u.as (πa.app c.as h)))) :=
        eqToIso (by
          change (R.equiv c'.as).obj (ULift.up (Discrete.mk (πa.app c'.as (u.as.unop ≫ h)))) = _
          rw [hπ])
      let eAll := eEq ≪≫ eNat
      have hw : (g.app ⟨c'.as⟩).toFunctor.map eAll.hom.fst ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g a u.as).obj (qR h)).iso.hom =
          (qR (u.as.unop ≫ h)).iso.hom ≫ (a.app ⟨c'.as⟩).toFunctor.map eAll.hom.snd := eAll.hom.w
      have htwo : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g a u.as).obj (qR h)).iso.hom =
          (g.naturality u).hom.toNatTrans.app (qR h).fst ≫
            (X.toSchPseudofunctor.map u).toFunctor.map (qR h).iso.hom ≫
              (a.naturality u).inv.toNatTrans.app (qR h).snd := by
        dsimp [TauCeti.Stack.twoFiberProduct.map]
        simp; rfl
      rw [htwo] at hw
      have hTinv : (a.naturality u).inv.toNatTrans.app (qR h).snd ≫
          (a.naturality u).hom.toNatTrans.app (qR h).snd = 𝟙 _ := by simp
      have hw_inv : (a.app ⟨c'.as⟩).toFunctor.map eAll.hom.snd ≫
          (a.naturality u).hom.toNatTrans.app (qR h).snd ≫
            (X.toSchPseudofunctor.map u).toFunctor.map (qR h).iso.inv =
          (qR (u.as.unop ≫ h)).iso.inv ≫ (g.app ⟨c'.as⟩).toFunctor.map eAll.hom.fst ≫
            (g.naturality u).hom.toNatTrans.app (qR h).fst := by
        have h1 := congrArg (fun m => (qR (u.as.unop ≫ h)).iso.inv ≫ m ≫
          (a.naturality u).hom.toNatTrans.app (qR h).snd ≫
          (X.toSchPseudofunctor.map u).toFunctor.map (qR h).iso.inv) hw
        simp only [Category.assoc] at h1
        rw [Iso.inv_hom_id_assoc] at h1
        rw [reassoc_of% hTinv, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id] at h1
        erw [Category.comp_id] at h1
        exact h1.symm
      have hnat_L : ((Pseudofunctor.StrongTrans.vcomp
          (ofPresheafHom (yoneda.map f)) a).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk h)) =
          (a.app ⟨c'.as⟩).toFunctor.map
            (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) (Category.assoc u.as.unop h f))) ≫
          (a.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk (h ≫ f))) := by
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
        erw [Category.id_comp, Category.id_comp, Category.comp_id]
        change (a.app ⟨c'.as⟩).toFunctor.map _ ≫ _ = _
        congr 1
      have hnat_R : ((Pseudofunctor.StrongTrans.vcomp b g).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk h)) =
          (g.app ⟨c'.as⟩).toFunctor.map eAll.hom.fst ≫
            (g.naturality u).hom.toNatTrans.app (qR h).fst := by
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
        erw [Category.id_comp, Category.id_comp, Category.comp_id]
        change (g.app ⟨c'.as⟩).toFunctor.map
            ((b.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk h))) ≫ _ = _
        congr 1
        have hb_nat : (b.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk h)) =
            eAll.hom.fst := by
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
          erw [Category.id_comp, Category.id_comp, Category.comp_id]
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
          erw [Category.id_comp, Category.id_comp, Category.comp_id]
          have h1 : ((R.equiv c'.as).map
              (⟨hπ⟩ : (ULift.up (Discrete.mk (πa.app c'.as (u.as.unop ≫ h)))) ⟶
                (ULift.up (Discrete.mk (R.space.map u.as (πa.app c.as h)))))).fst ≫
              ((R.naturality u.as).hom.app (ULift.up (Discrete.mk (πa.app c.as h)))).fst ≫
              𝟙 _ = eAll.hom.fst := by
            erw [Category.comp_id]
            have hfst_eq : (R.equiv c'.as).map
                (⟨hπ⟩ : (ULift.up (Discrete.mk (πa.app c'.as (u.as.unop ≫ h)))) ⟶
                  (ULift.up (Discrete.mk (R.space.map u.as (πa.app c.as h))))) =
                eEq.hom := by
              have hgen : ∀ (x y : R.space.obj c'.as) (hxy : x = y),
                  (R.equiv c'.as).map (⟨hxy⟩ : ULift.up (Discrete.mk x) ⟶ ULift.up (Discrete.mk y)) =
                    eqToHom (congrArg (fun z => (R.equiv c'.as).obj (ULift.up (Discrete.mk z))) hxy) := by
                rintro x _ rfl; exact CategoryTheory.Functor.map_id _ _
              exact hgen _ _ hπ
            rw [hfst_eq]; rfl
          exact h1
        rw [hb_nat]
      have hnat_a_eq : ∀ {a₁ a₂ : ULift.{u + 1} (Discrete (c.as.unop ⟶ U))} (ha : a₁ = a₂),
          (a.naturality u).hom.toNatTrans.app a₁ ≫
            (X.toSchPseudofunctor.map u).toFunctor.map ((a.app ⟨c.as⟩).toFunctor.map (eqToHom ha)) =
          (a.app ⟨c'.as⟩).toFunctor.map
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u).toFunctor.map
              (eqToHom ha)) ≫
            (a.naturality u).hom.toNatTrans.app a₂ := by
        rintro a₁ _ rfl; simp
      change (ηApp c'.as (u.as.unop ≫ h)).hom ≫
          ((Pseudofunctor.StrongTrans.vcomp b g).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk h)) =
        ((Pseudofunctor.StrongTrans.vcomp
            (ofPresheafHom (yoneda.map f)) a).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk h)) ≫
          (X.toSchPseudofunctor.map u).toFunctor.map (ηApp c.as h).hom
      dsimp only [ηApp, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      rw [hnat_L, hnat_R]
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      erw [reassoc_of% (hnat_a_eq (hqR_snd h).symm)]
      have hsd : eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) (Category.assoc u.as.unop h f)) ≫
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u).toFunctor.map
            (eqToHom (hqR_snd h).symm)) =
          eqToHom (hqR_snd (u.as.unop ≫ h)).symm ≫ eAll.hom.snd := Subsingleton.elim _ _
      rw [← CategoryTheory.Functor.map_comp_assoc, hsd, CategoryTheory.Functor.map_comp_assoc]
      erw [hw_inv]
      rfl)

/-- The component of the inverse of `spaceRep_modification` at a morphism `h` of a test
scheme. -/
theorem spaceRep_modification_inv_app {X' X : StackInGroupoids.{u}}
    {U V : Scheme.{u}} {g : StackInGroupoids.Hom X' X}
    {a : StackInGroupoids.Hom (schemeStack U) X}
    (R : SpaceRep g a) (πa : yoneda.obj V ⟶ R.space)
    (f : V ⟶ U) (hf_map : yoneda.map f = πa ≫ R.toBase)
    {c : Scheme.{u}ᵒᵖ} (h : c.unop ⟶ V)
    (hs : ((R.equiv c).obj (ULift.up (Discrete.mk (πa.app c h)))).snd =
      ULift.up (Discrete.mk (h ≫ f))) :
    (((spaceRep_modification R πa f hf_map).inv).as.app ⟨c⟩).toNatTrans.app
        (ULift.up (Discrete.mk h)) =
      ((R.equiv c).obj (ULift.up (Discrete.mk (πa.app c h)))).iso.hom ≫
        (a.app ⟨c⟩).toFunctor.map (eqToHom hs) := by
  change ((R.equiv c).obj (ULift.up (Discrete.mk (πa.app c h)))).iso.hom ≫
      (a.app ⟨c⟩).toFunctor.map (eqToHom hs) =
    ((R.equiv c).obj (ULift.up (Discrete.mk (πa.app c h)))).iso.hom ≫
      (a.app ⟨c⟩).toFunctor.map (eqToHom hs)
  rfl

end HodgeAtoms
