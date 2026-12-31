module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- If a 2-fibre product `F ×_G h_T` is represented by a scheme `X` with projection `π : X ⟶ T`,
then any étale-representable map `p : h_U ⟶ F ×_G h_T` from a scheme `U` factors through an
étale morphism of schemes `q : U ⟶ X` compatible with the projection to `T`. -/
@[blueprint "etale_factor_of_space_rep_scheme"]
theorem etale_factor_of_spaceRep_scheme
    {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) {X : Scheme.{u}} (e : R.space ≅ yoneda.obj X) (π : X ⟶ T)
    (hR : R.toBase = e.hom ≫ yoneda.map π)
    {U : Scheme.{u}}
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t))
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p) :
    ∃ q : U ⟶ X,
      Etale q ∧
      yoneda.preimage (homOfStrongTrans
        (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))) = q ≫ π := by
  let E := R.bicategoricalEquivalence
  let eInv : (schemeStack X).toSchPseudofunctor.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
    HodgeAtoms.Stack.ofPresheafHom e.inv
  let eHom : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).StrongTrans (schemeStack X).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom e.hom
  let ι : (schemeStack X).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t) :=
    eInv.vcomp E.hom
  let qTrans : (schemeStack U).toSchPseudofunctor.StrongTrans (schemeStack X).toSchPseudofunctor :=
    (p.vcomp E.inv).vcomp eHom
  let q : U ⟶ X := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj X) qTrans)
  have hq_map : yoneda.map q = homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj X) qTrans :=
    yoneda.map_preimage _
  have hdiscR (b : Scheme.{u}ᵒᵖ)
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩}
      (a₁ a₂ : x ⟶ y) : a₁ = a₂ :=
    Subsingleton.elim (α := x.down ⟶ y.down) a₁ a₂
  have thin (b : Scheme.{u}ᵒᵖ)
      {c₁ c₂ : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
      (k₁ k₂ : c₁ ⟶ c₂) : k₁ = k₂ := by
    have := R.isEquivalence b
    exact (R.equiv b).asEquivalence.inverse.map_injective (hdiscR b _ _)
  have hdiscU (b : Scheme.{u}ᵒᵖ)
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩}
      (a₁ a₂ : x ⟶ y) : a₁ = a₂ :=
    Subsingleton.elim (α := x.down ⟶ y.down) a₁ a₂
  have hdiscX (b : Scheme.{u}ᵒᵖ)
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj X)).obj ⟨b⟩}
      (a₁ a₂ : x ⟶ y) : a₁ = a₂ :=
    Subsingleton.elim (α := x.down ⟶ y.down) a₁ a₂
  let counitObjIso (b : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      (E.hom.app ⟨b⟩).toFunctor.obj ((E.inv.app ⟨b⟩).toFunctor.obj c) ≅ c :=
    { hom := (E.counit.hom.as.app ⟨b⟩).toNatTrans.app c
      inv := (E.counit.inv.as.app ⟨b⟩).toNatTrans.app c
      hom_inv_id := thin b _ _
      inv_hom_id := thin b _ _ }
  let unitObjIso (b : Scheme.{u}ᵒᵖ)
      (r : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) :
      r ≅ (E.inv.app ⟨b⟩).toFunctor.obj ((E.hom.app ⟨b⟩).toFunctor.obj r) :=
    { hom := (E.unit.hom.as.app ⟨b⟩).toNatTrans.app r
      inv := (E.unit.inv.as.app ⟨b⟩).toNatTrans.app r
      hom_inv_id := hdiscR b _ _
      inv_hom_id := hdiscR b _ _ }
  have hfac : yoneda.preimage (homOfStrongTrans
      (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))) = q ≫ π := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, Functor.map_comp, hq_map]
    ext b g
    symm
    change ((homOfStrongTrans qTrans ≫ yoneda.map π).app b) g = _
    have h1 : ((homOfStrongTrans qTrans ≫ yoneda.map π).app b) g =
        (e.hom ≫ yoneda.map π).app b
          (pt R.space ((E.inv.app ⟨b⟩).toFunctor.obj ((p.app ⟨b⟩).toFunctor.obj ⟨⟨g⟩⟩))) := rfl
    rw [h1, ← hR]
    let c := (p.app ⟨b⟩).toFunctor.obj (show (schemeStack U).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨g⟩⟩)
    exact hom_eq (yoneda.obj T) (counitObjIso b c).hom.snd
  obtain ⟨Rp, hRpEt⟩ := hpEt.2.2 X ι
  have heInvHom (b : Scheme.{u}ᵒᵖ) (r : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) :
      (eInv.app ⟨b⟩).toFunctor.obj ((eHom.app ⟨b⟩).toFunctor.obj r) = r := by
    rcases r with ⟨⟨rx⟩⟩
    have hrx : e.inv.app b (e.hom.app b rx) = rx :=
      congrArg (fun η => η.app b rx) e.hom_inv_id
    exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b)))) hrx
  have heHomInv (b : Scheme.{u}ᵒᵖ) (x : (schemeStack X).toSchPseudofunctor.obj ⟨b⟩) :
      (eHom.app ⟨b⟩).toFunctor.obj ((eInv.app ⟨b⟩).toFunctor.obj x) = x := by
    rcases x with ⟨⟨xx⟩⟩
    have hxx : e.hom.app b (e.inv.app b xx) = xx :=
      congrArg (fun η => η.app b xx) e.inv_hom_id
    exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete ((yoneda.obj X).obj b)))) hxx
  let RuEquivFun (b : Scheme.{u}ᵒᵖ) :
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ ⥤
        CategoricalPullback (p.app ⟨b⟩).toFunctor (ι.app ⟨b⟩).toFunctor :=
    { obj := fun x =>
        { fst := x
          snd := (qTrans.app ⟨b⟩).toFunctor.obj x
          iso :=
            let c := (p.app ⟨b⟩).toFunctor.obj x
            let r := (E.inv.app ⟨b⟩).toFunctor.obj c
            (counitObjIso b c).symm ≪≫
              (E.hom.app ⟨b⟩).toFunctor.mapIso (eqToIso (heInvHom b r).symm) }
      map := fun {x y} k =>
        { fst := k
          snd := (qTrans.app ⟨b⟩).toFunctor.map k
          w := thin b _ _ }
      map_id := fun x => by
        ext
        · rfl
        · exact (qTrans.app ⟨b⟩).toFunctor.map_id x
      map_comp := fun {x y z} k₁ k₂ => by
        ext
        · rfl
        · exact (qTrans.app ⟨b⟩).toFunctor.map_comp k₁ k₂ }
  let Ru : SpaceRep p ι :=
    { space := yoneda.obj U
      isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj U
      equiv := RuEquivFun
      isEquivalence := fun b => by
        let invF : CategoricalPullback (p.app ⟨b⟩).toFunctor (ι.app ⟨b⟩).toFunctor ⥤
            (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩ :=
          { obj := fun c => c.fst
            map := fun k => k.fst }
        let sndIso (c : CategoricalPullback (p.app ⟨b⟩).toFunctor (ι.app ⟨b⟩).toFunctor) :
            (qTrans.app ⟨b⟩).toFunctor.obj c.fst ≅ c.snd :=
          (eHom.app ⟨b⟩).toFunctor.mapIso
            ((E.inv.app ⟨b⟩).toFunctor.mapIso c.iso ≪≫
              (unitObjIso b ((eInv.app ⟨b⟩).toFunctor.obj c.snd)).symm) ≪≫
            eqToIso (heHomInv b c.snd)
        let counitIso : invF ⋙ RuEquivFun b ≅ 𝟭 _ :=
          NatIso.ofComponents
            (fun c =>
              { hom := { fst := 𝟙 c.fst, snd := (sndIso c).hom, w := thin b _ _ }
                inv := { fst := 𝟙 c.fst, snd := (sndIso c).inv, w := thin b _ _ }
                hom_inv_id := by
                  ext
                  · exact hdiscU b _ _
                  · exact hdiscX b _ _
                inv_hom_id := by
                  ext
                  · exact hdiscU b _ _
                  · exact hdiscX b _ _ })
            (fun {c₁ c₂} k => by
              ext
              · exact hdiscU b _ _
              · exact hdiscX b _ _)
        exact (CategoryTheory.Equivalence.mk (RuEquivFun b) invF (Iso.refl _) counitIso).isEquivalence_functor
      naturality := fun {b b'} u =>
        NatIso.ofComponents
          (fun x =>
            { hom :=
                { fst := 𝟙 _
                  snd := ((Cat.Hom.toNatIso (qTrans.naturality u.toLoc)).app x).hom
                  w := thin b' _ _ }
              inv :=
                { fst := 𝟙 _
                  snd := ((Cat.Hom.toNatIso (qTrans.naturality u.toLoc)).app x).inv
                  w := thin b' _ _ }
              hom_inv_id := by
                ext
                · exact hdiscU b' _ _
                · exact hdiscX b' _ _
              inv_hom_id := by
                ext
                · exact hdiscU b' _ _
                · exact hdiscX b' _ _ })
          (fun {x y} k => by
            ext
            · exact hdiscU b' _ _
            · exact hdiscX b' _ _) }
  have hRuBase : Ru.toBase = yoneda.map q := by
    rw [hq_map]
    ext b x
    rfl
  obtain ⟨isoU, hisoU⟩ := space_representation_iso_over_base Rp Ru
  have hqHolds : HoldsViaSome @Etale (yoneda.map q) := by
    rcases hRpEt with ⟨π₀, hπ₀⟩
    refine ⟨⟨π₀.U, π₀.a ≫ isoU.hom, π₀.isEtaleAtlas.comp_iso isoU⟩, ?_⟩
    have heq : (π₀.a ≫ isoU.hom) ≫ yoneda.map q = π₀.a ≫ Rp.toBase := by
      rw [Category.assoc, ← hRuBase, hisoU]
    show Etale (yoneda.preimage ((π₀.a ≫ isoU.hom) ≫ yoneda.map q))
    rw [heq]
    exact hπ₀
  exact ⟨q, (holdsViaSome_etale_iff_scheme_etale_component q).mp hqHolds, hfac⟩

end HodgeAtoms.Stack
