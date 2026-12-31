module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_beta_nat
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An isomorphism on algebraic spaces under a chart morphism lifts to an isomorphism of charts. -/
@[blueprint "etale_chart_hom_underlying_iso"]
theorem etaleSiteHom_isIso_of_underlying_isIso {X : SchPseudofunctor.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {V W : AlgebraicSpaceEtaleObject X P} (f : V ⟶ W)
    [IsIso (EtaleSiteHom.φ f)] : IsIso f := by
  set ψ : W.V ⟶ V.V := inv (EtaleSiteHom.φ f) with hψdef
  have hcomp : EtaleSiteHom.φ f ≫ ψ = 𝟙 V.V := IsIso.hom_inv_id _
  have hψcomp : ψ ≫ EtaleSiteHom.φ f = 𝟙 W.V := IsIso.inv_hom_id _
  have hψh : ψ.hom ≫ (EtaleSiteHom.φ f).hom = 𝟙 W.V.obj := by
    exact congrArg (fun m : W.V ⟶ W.V ↦ m.hom) hψcomp
  have hfh : (EtaleSiteHom.φ f).hom ≫ ψ.hom = 𝟙 V.V.obj := by
    exact congrArg (fun m : V.V ⟶ V.V ↦ m.hom) hcomp
  have h1 : ∀ T (x : W.V.obj.obj T),
      f.φ.hom.app T (ψ.hom.app T x) = x := by
    intro T x
    have e : ((ψ.hom.app T ≫ f.φ.hom.app T) x) = x := by
      rw [← NatTrans.comp_app, hψh]
      rfl
    exact e
  -- pointwise inverse isomorphism of the modification
  let β : ∀ T (x : W.V.obj.obj T),
      (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (ψ.hom.app T x))) :=
    fun T x =>
      (eqToIso (congrArg
        (fun a ↦ (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk a)))
        (h1 T x))).symm ≪≫ (f.α T (ψ.hom.app T x)).symm
  have hβ : ∀ (T : Scheme.{u}ᵒᵖ) (x : W.V.obj.obj T),
      (β T x).hom = eqToHom (congrArg
        (fun a ↦ (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk a)))
        (h1 T x).symm) ≫ (f.α T (ψ.hom.app T x)).inv :=
    fun T x => rfl
  -- uniqueness of morphisms in a fiber over a discrete category, after ULift
  have fiber_eq : ∀ {α : Type u} {a b : α}
      (p : ULift.up.{u + 1, u} (Discrete.mk a) ⟶ ULift.up.{u + 1, u} (Discrete.mk b))
      (h : a = b),
      p = eqToHom (congrArg (ULift.up.{u + 1, u}) (congrArg Discrete.mk h)) := by
    intro α a b p h
    subst b
    rw [eqToHom_refl]
    exact Discrete.hom_eq (X := Discrete.mk a) (Y := Discrete.mk a)
  have hnat : ∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : W.V.obj.obj T),
      (W.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (X.map u.toLoc).toFunctor.map (β T x).hom =
        (β T' (W.V.obj.map u x)).hom ≫
          (V.v.app ⟨T'⟩).toFunctor.map
            (⟨by exact NatTrans.naturality_apply ψ.hom u x⟩ :
              (ULift.up (Discrete.mk (ψ.hom.app T'
                  (W.V.obj.map u x)))) ⟶
                (ULift.up (Discrete.mk (V.V.obj.map u
                  (ψ.hom.app T x))))) ≫
          (V.v.naturality u.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (ψ.hom.app T x))) := by
    intro T T' u x
    exact etaleChartBetaNat f h1 β hβ u x
  have α_of {U' V' : AlgebraicSpaceEtaleObject X P} (φ : U'.V ⟶ V'.V)
      (α : ∀ (T : Scheme.{u}ᵒᵖ) (x : U'.V.obj.obj T),
        (U'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
          (V'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app T x))))
      (nat : ∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : U'.V.obj.obj T),
        (U'.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (X.map u.toLoc).toFunctor.map (α T x).hom =
          (α T' (U'.V.obj.map u x)).hom ≫
            (V'.v.app ⟨T'⟩).toFunctor.map
              (⟨by exact NatTrans.naturality_apply φ.hom u x⟩ :
                (ULift.up (Discrete.mk (φ.hom.app T' (U'.V.obj.map u x)))) ⟶
                  (ULift.up (Discrete.mk (V'.V.obj.map u (φ.hom.app T x))))) ≫
            (V'.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app T x))))
      (T : Scheme.{u}ᵒᵖ) (x : U'.V.obj.obj T) :
      (EtaleSiteHom.ofComponents φ α nat).α T x = α T x := by
    apply Iso.ext
    change (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.ofComponents φ α nat).iso ⟨T⟩)).hom.app
        (ULift.up (Discrete.mk x)) = (α T x).hom
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have comp_α_hom : ∀ {A B C : AlgebraicSpaceEtaleObject X P}
      (g : A ⟶ B) (h : B ⟶ C) (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
      (EtaleSiteHom.α (g ≫ h) T x).hom =
        (EtaleSiteHom.α g T x).hom ≫
          (EtaleSiteHom.α h T ((EtaleSiteHom.φ g).hom.app T x)).hom := by
    intro A B C g h T x
    change (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp (g ≫ h).iso ⟨T⟩)).hom.app
        (ULift.up (Discrete.mk x)) = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have id_α : ∀ (U : AlgebraicSpaceEtaleObject X P) (T : Scheme.{u}ᵒᵖ)
      (x : U.V.obj.obj T), (EtaleSiteHom.α (𝟙 U) T x) = Iso.refl _ := by
    intro U T x
    change ((EtaleSiteHom.ofComponents (𝟙 U.V) (fun _ _ => Iso.refl _)
        (fun {T T'} u x => by
          have e : ∀ (a : U.V.obj.obj T') (p :
              (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk a))),
              (U.v.app ⟨T'⟩).toFunctor.map p = 𝟙 _ :=
            fun _ _ => CategoryTheory.Functor.map_id _ _
          rw [e]
          simp only [Iso.refl_hom]
          erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
            Category.id_comp]
          rfl)).α T x) = Iso.refl _
    simp only [α_of]
    rfl
  have disc_map_heq : ∀ {V₀ : AlgebraicSpaceEtaleObject X P}
      (T : Scheme.{u}ᵒᵖ) {y₁ y₂ : V₀.V.obj.obj T}
      (e : (ULift.up (Discrete.mk y₁)) ⟶ (ULift.up (Discrete.mk y₂)))
      {O : X.obj ⟨T⟩}
      (r : O ⟶ (V₀.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y₁))),
      r ≫ (V₀.v.app ⟨T⟩).toFunctor.map e ≍ r := by
    intro V₀ T y₁ y₂ e O r
    have h : y₁ = y₂ := Discrete.eq_of_hom e
    subst h
    have he : e = 𝟙 _ := Subsingleton.elim _ _
    rw [he]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have fα_key : ∀ {S : Scheme.{u}ᵒᵖ} {a b : V.V.obj.obj S} (h : a = b),
      (V.v.app ⟨S⟩).toFunctor.map (⟨h⟩ : (ULift.up (Discrete.mk a)) ⟶
          (ULift.up (Discrete.mk b))) ≫ (f.α S b).hom =
        (f.α S a).hom ≫ (W.v.app ⟨S⟩).toFunctor.map
          (⟨congrArg (fun z ↦ f.φ.hom.app S z) h⟩ :
            (ULift.up (Discrete.mk (f.φ.hom.app S a))) ⟶
              (ULift.up (Discrete.mk (f.φ.hom.app S b)))) := by
    intro S a b h
    subst h
    have e : ∀ (a : V.V.obj.obj S) (p :
        (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk a))),
        (V.v.app ⟨S⟩).toFunctor.map p = 𝟙 _ :=
      fun _ _ => CategoryTheory.Functor.map_id _ _
    have e' : ∀ (a : W.V.obj.obj S) (p :
        (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk a))),
        (W.v.app ⟨S⟩).toFunctor.map p = 𝟙 _ :=
      fun _ _ => CategoryTheory.Functor.map_id _ _
    rw [e, e']
    simp
  refine ⟨EtaleSiteHom.ofComponents ψ β hnat, ?_, ?_⟩
  · refine EtaleSiteHom.ext_α hcomp fun T x => ?_
    have hfhp : ∀ (a : V.V.obj.obj T), ψ.hom.app T (f.φ.hom.app T a) = a := by
      intro a
      have e : (f.φ.hom.app T ≫ ψ.hom.app T) a = a := by
        rw [← NatTrans.comp_app, hfh]
        rfl
      exact e
    rw [comp_α_hom, id_α]
    simp only [α_of, Iso.trans_hom, Iso.refl_hom, hβ]
    have h1φ := h1 T (f.φ.hom.app T x)
    have eW : ULift.up.{u + 1, u} (Discrete.mk (f.φ.hom.app T x)) ⟶
        ULift.up.{u + 1, u} (Discrete.mk (f.φ.hom.app T (ψ.hom.app T (f.φ.hom.app T x)))) :=
      ⟨h1φ.symm⟩
    have hmapW : (W.v.app ⟨T⟩).toFunctor.map eW =
        eqToHom (congrArg (fun z ↦ (W.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk z))) (h1φ.symm)) := by
      rw [fiber_eq eW h1φ.symm]
      erw [eqToHom_map]
    rw [← hmapW]
    erw [← Category.assoc]
    have eV : ULift.up.{u + 1, u} (Discrete.mk x) ⟶
        ULift.up.{u + 1, u} (Discrete.mk (ψ.hom.app T (f.φ.hom.app T x))) :=
      ⟨(hfhp x).symm⟩
    have hkey := fα_key (S := T) (a := x)
      (b := ψ.hom.app T (f.φ.hom.app T x)) (hfhp x).symm
    have hW : eW = (⟨congrArg (fun z ↦ f.φ.hom.app T z) (hfhp x).symm⟩ :
        (ULift.up.{u + 1, u} (Discrete.mk (f.φ.hom.app T x))) ⟶
          (ULift.up.{u + 1, u} (Discrete.mk (f.φ.hom.app T (ψ.hom.app T (f.φ.hom.app T x)))))) :=
      rfl
    rw [hW, ← hkey]
    erw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hdisc := disc_map_heq (V₀ := V) T eV (r := 𝟙 _)
    simp only [Category.id_comp] at hdisc
    exact hdisc
  · refine EtaleSiteHom.ext_α hψcomp fun T x => ?_
    rw [comp_α_hom, id_α]
    simp only [α_of, Iso.trans_hom, Iso.refl_hom, hβ]
    erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h1x := h1 T x
    have e : ULift.up.{u + 1, u} (Discrete.mk x) ⟶
        ULift.up.{u + 1, u} (Discrete.mk (f.φ.hom.app T (ψ.hom.app T x))) :=
      ⟨h1x.symm⟩
    have hmap : (W.v.app ⟨T⟩).toFunctor.map e =
        eqToHom (congrArg (fun z ↦ (W.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk z))) (h1x.symm)) := by
      rw [fiber_eq e h1x.symm]
      erw [eqToHom_map]
    have hdisc := disc_map_heq (V₀ := W) T e (r := 𝟙 _)
    simp only [Category.id_comp] at hdisc
    rwa [hmap] at hdisc

end HodgeAtoms.Stack
