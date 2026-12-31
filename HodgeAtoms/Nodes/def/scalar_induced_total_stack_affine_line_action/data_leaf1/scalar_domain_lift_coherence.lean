module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift_naturality

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)


variable {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}} (q : K ⟶ totalStack P)
  (r : ∀ T, K.obj T → R.obj T.as)
  (rMap : ∀ T {x y : K.obj T}, (x ⟶ y) → r T x = r T y)
  (rPull : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : K.obj a),
    R.map f.as (r a x) = r b ((K.map f).toFunctor.obj x))


private theorem scalarDomainLiftNat_coherence_identity_component
    (a : LocallyDiscrete Cᵒᵖ) (x : K.obj a) :
    ((Cat.Hom.isoMk (scalarDomainLiftNat q r rMap rPull (𝟙 a))).hom ≫
      (scalarDomainLiftApp q r rMap a).toCatHom ◁ ((D).mapId a).hom).toNatTrans.app x =
    ((K.mapId a).hom ▷ (scalarDomainLiftApp q r rMap a).toCatHom ≫
      (λ_ (scalarDomainLiftApp q r rMap a).toCatHom).hom ≫
      (ρ_ (scalarDomainLiftApp q r rMap a).toCatHom).inv).toNatTrans.app x := by
  apply CategoryTheory.Limits.CategoricalPullback.hom_ext
  · apply CategoryTheory.Prod.hom_ext
    · exact Subsingleton.elim _ _
    · simp
      erw [prod_comp_snd]
      have hf1 : ((scalarDomainLiftNat q r rMap rPull (𝟙 a)).hom.app x).fst.2 =
          ((totalStackProj P).app a).toFunctor.map
            ((Cat.Hom.toNatIso (q.naturality (𝟙 a))).app x).hom := by
        simp only [scalarDomainLiftNat, NatIso.ofComponents_hom_app]
        dsimp only [scalarDomainLiftNatApp]
        rfl
      rw [hf1]
      have hf2 : ((((TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)).mapId a).hom.toNatTrans.app
            ((scalarDomainLiftApp q r rMap a).obj x)).fst).2 =
          (X.mapId a).hom.toNatTrans.app (((totalStackProj P).app a).toFunctor.obj ((q.app a).toFunctor.obj x)) := by
        rw [← Pseudofunctor.mapId'_eq_mapId]
        rw [TauCeti.Stack.twoFiberProduct.mapId'_hom_app_fst]
        rw [Pseudofunctor.mapId'_eq_mapId]
        rfl
      rw [hf2]
      have hf3 : ((scalarDomainLiftApp q r rMap a).map ((K.mapId a).hom.toNatTrans.app x)).fst.2 =
          ((totalStackProj P).app a).toFunctor.map ((q.app a).toFunctor.map ((K.mapId a).hom.toNatTrans.app x)) := by
        dsimp only [scalarDomainLiftApp]
        simp only [CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_fst,
          Functor.comp_map]
        rfl
      rw [hf3]
      have h1b : ((Cat.Hom.toNatIso (q.naturality (𝟙 a))).app x).hom =
          (q.naturality (𝟙 a)).hom.toNatTrans.app x := rfl
      rw [h1b, Pseudofunctor.StrongTrans.naturality_id_hom_app]
      have hcan : ((totalStackProj P).app a).toFunctor.map (((totalStack P).mapId a).inv.toNatTrans.app ((q.app a).toFunctor.obj x)) ≫
            (X.mapId a).hom.toNatTrans.app (((totalStackProj P).app a).toFunctor.obj ((q.app a).toFunctor.obj x)) = 𝟙 _ :=
        Iso.inv_hom_id_app (Cat.Hom.toNatIso (X.mapId a)) (((totalStackProj P).app a).toFunctor.obj ((q.app a).toFunctor.obj x))
      erw [Functor.map_comp, Category.assoc, hcan, Category.comp_id]
  · simp
    have h1 : ((scalarDomainLiftNat q r rMap rPull (𝟙 a)).hom.app x).snd =
        ((Cat.Hom.toNatIso (q.naturality (𝟙 a))).app x).hom := by
      simp only [scalarDomainLiftNat, NatIso.ofComponents_hom_app]
      dsimp only [scalarDomainLiftNatApp]
      rfl
    rw [h1]
    have h1b : ((Cat.Hom.toNatIso (q.naturality (𝟙 a))).app x).hom =
        (q.naturality (𝟙 a)).hom.toNatTrans.app x := rfl
    rw [h1b]
    have h2 : (((TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)).mapId a).hom.toNatTrans.app
          ((scalarDomainLiftApp q r rMap a).obj x)).snd =
        ((totalStack P).mapId a).hom.toNatTrans.app ((q.app a).toFunctor.obj x) := by
      rw [← Pseudofunctor.mapId'_eq_mapId]
      rw [TauCeti.Stack.twoFiberProduct.mapId'_hom_app_snd]
      rw [Pseudofunctor.mapId'_eq_mapId]
      rfl
    rw [h2]
    have h3 : ((scalarDomainLiftApp q r rMap a).map ((K.mapId a).hom.toNatTrans.app x)).snd =
        (q.app a).toFunctor.map ((K.mapId a).hom.toNatTrans.app x) := by
      dsimp only [scalarDomainLiftApp]
      simp only [CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_snd]
      rfl
    rw [h3]
    rw [Pseudofunctor.StrongTrans.naturality_id_hom_app]
    erw [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem scalarDomainLiftNat_coherence_composition_component
    {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (x : K.obj a) :
    ((Cat.Hom.isoMk (scalarDomainLiftNat q r rMap rPull (f ≫ g))).hom ≫
      (scalarDomainLiftApp q r rMap a).toCatHom ◁ ((D).mapComp f g).hom).toNatTrans.app x =
    (((K.mapComp f g).hom ▷ (scalarDomainLiftApp q r rMap c).toCatHom ≫
      (α_ _ _ _).hom ≫
      K.map f ◁ (Cat.Hom.isoMk (scalarDomainLiftNat q r rMap rPull g)).hom ≫
      (α_ _ _ _).inv ≫
      (Cat.Hom.isoMk (scalarDomainLiftNat q r rMap rPull f)).hom ▷ (D).map g ≫
      (α_ _ _ _).hom).toNatTrans.app x) := by
  have hsnd : (((Cat.Hom.isoMk (scalarDomainLiftNat q r rMap rPull (f ≫ g))).hom ≫
      (scalarDomainLiftApp q r rMap a).toCatHom ◁ ((D).mapComp f g).hom).toNatTrans.app x).snd =
      (((K.mapComp f g).hom ▷ (scalarDomainLiftApp q r rMap c).toCatHom ≫
      (α_ _ _ _).hom ≫
      K.map f ◁ (Cat.Hom.isoMk (scalarDomainLiftNat q r rMap rPull g)).hom ≫
      (α_ _ _ _).inv ≫
      (Cat.Hom.isoMk (scalarDomainLiftNat q r rMap rPull f)).hom ▷ (D).map g ≫
      (α_ _ _ _).hom).toNatTrans.app x).snd := by
    simp
    have h1 : ((scalarDomainLiftNat q r rMap rPull (f ≫ g)).hom.app x).snd =
        ((Cat.Hom.toNatIso (q.naturality (f ≫ g))).app x).hom := by
      simp only [scalarDomainLiftNat, NatIso.ofComponents_hom_app]
      dsimp only [scalarDomainLiftNatApp]
      rfl
    rw [h1]
    have h1b : ((Cat.Hom.toNatIso (q.naturality (f ≫ g))).app x).hom =
        (q.naturality (f ≫ g)).hom.toNatTrans.app x := rfl
    rw [h1b]
    have h2 : (((TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)).mapComp f g).hom.toNatTrans.app
          ((scalarDomainLiftApp q r rMap a).obj x)).snd =
        ((totalStack P).mapComp f g).hom.toNatTrans.app ((q.app a).toFunctor.obj x) := by
      rw [← Pseudofunctor.mapComp'_eq_mapComp]
      rw [TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_snd]
      rw [Pseudofunctor.mapComp'_eq_mapComp]
      rfl
    rw [h2]
    have h3 : ((scalarDomainLiftApp q r rMap c).map ((K.mapComp f g).hom.toNatTrans.app x)).snd =
        (q.app c).toFunctor.map ((K.mapComp f g).hom.toNatTrans.app x) := by
      dsimp only [scalarDomainLiftApp]
      simp only [CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_snd]
    rw [h3]
    have h4 : ((scalarDomainLiftNat q r rMap rPull g).hom.app ((K.map f).toFunctor.obj x)).snd =
        ((Cat.Hom.toNatIso (q.naturality g)).app ((K.map f).toFunctor.obj x)).hom := by
      simp only [scalarDomainLiftNat, NatIso.ofComponents_hom_app]
      dsimp only [scalarDomainLiftNatApp]
      rfl
    rw [h4]
    have h4b : ((Cat.Hom.toNatIso (q.naturality g)).app ((K.map f).toFunctor.obj x)).hom =
        (q.naturality g).hom.toNatTrans.app ((K.map f).toFunctor.obj x) := rfl
    rw [h4b]
    have h1f : ((scalarDomainLiftNat q r rMap rPull f).hom.app x).snd =
        ((Cat.Hom.toNatIso (q.naturality f)).app x).hom := by
      simp only [scalarDomainLiftNat, NatIso.ofComponents_hom_app]
      dsimp only [scalarDomainLiftNatApp]
      rfl
    have h1fb : ((Cat.Hom.toNatIso (q.naturality f)).app x).hom =
        (q.naturality f).hom.toNatTrans.app x := rfl
    rw [Pseudofunctor.StrongTrans.naturality_comp_hom_app]
    simp only [h1f, h1fb]
    simp [Cat.Hom.inv_hom_id_toNatTrans_app, Category.assoc, Category.comp_id]
    erw [Category.id_comp, Category.comp_id]
  apply CategoryTheory.Limits.CategoricalPullback.hom_ext
  · apply CategoryTheory.Prod.hom_ext
    · exact Subsingleton.elim _ _
    · have hwL := ((Cat.Hom.isoMk (scalarDomainLiftNat q r rMap rPull (f ≫ g))).hom ≫
          (scalarDomainLiftApp q r rMap a).toCatHom ◁ ((D).mapComp f g).hom).toNatTrans.app x |>.w
      have hwR := (((K.mapComp f g).hom ▷ (scalarDomainLiftApp q r rMap c).toCatHom ≫
          (α_ _ _ _).hom ≫
          K.map f ◁ (Cat.Hom.isoMk (scalarDomainLiftNat q r rMap rPull g)).hom ≫
          (α_ _ _ _).inv ≫
          (Cat.Hom.isoMk (scalarDomainLiftNat q r rMap rPull f)).hom ▷ (D).map g ≫
          (α_ _ _ _).hom).toNatTrans.app x).w
      rw [hsnd] at hwL
      have h := hwL.trans hwR.symm
      dsimp only [Functor.toCatHom, scalarProdSnd] at h
      simp only [Prod.snd_map, Functor.comp_obj] at h
      exact (CategoryTheory.Iso.cancel_iso_hom_right _ _ _).mp h
  · exact hsnd
set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_domain_lift_coherence"]
theorem scalarDomainLiftNat_coherence :
    (∀ (a : LocallyDiscrete Cᵒᵖ), (Cat.Hom.isoMk (scalarDomainLiftNat q r rMap rPull (𝟙 a))).hom ≫
        (scalarDomainLiftApp q r rMap a).toCatHom ◁ ((D).mapId a).hom =
      (K.mapId a).hom ▷ (scalarDomainLiftApp q r rMap a).toCatHom ≫
        (λ_ (scalarDomainLiftApp q r rMap a).toCatHom).hom ≫
        (ρ_ (scalarDomainLiftApp q r rMap a).toCatHom).inv) ∧
    (∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c), (Cat.Hom.isoMk (scalarDomainLiftNat q r rMap rPull (f ≫ g))).hom ≫
        (scalarDomainLiftApp q r rMap a).toCatHom ◁ ((D).mapComp f g).hom =
      (K.mapComp f g).hom ▷ (scalarDomainLiftApp q r rMap c).toCatHom ≫
        (α_ _ _ _).hom ≫ K.map f ◁ (Cat.Hom.isoMk (scalarDomainLiftNat q r rMap rPull g)).hom ≫
        (α_ _ _ _).inv ≫ (Cat.Hom.isoMk (scalarDomainLiftNat q r rMap rPull f)).hom ▷ (D).map g ≫
        (α_ _ _ _).hom) := by
  constructor
  · intro a
    apply Cat.Hom₂.ext
    ext x
    exact scalarDomainLiftNat_coherence_identity_component q r rMap rPull a x
  · intro a b c f g
    apply Cat.Hom₂.ext
    ext x
    exact scalarDomainLiftNat_coherence_composition_component q r rMap rPull f g x

end HodgeAtoms.Stack
