module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The arrow scheme of the kernel pair of a finite flat presentation `pW'`: applying
representability of `pW'` to the test morphism `pW'` itself gives a scheme `Z`
representing `P ×_{W'} P`; both projections `s t : Z ⟶ P` are finite, flat and locally of
finite presentation (the second, `SpaceRep.toBase`, by representability, the first,
`SpaceRep.toSource`, by symmetry of the 2-fibre product). -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_data_arrow_scheme"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openData_arrowScheme
    (W' : StackInGroupoids.{u}) (P : Scheme.{u})
    (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hpW' : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := W'.toSchPseudofunctor) pW') :
    ∃ (Z : Scheme.{u}) (s t : Z ⟶ P) (Rrep : SpaceRep pW' pW')
      (e : yoneda.obj Z ≅ Rrep.space),
      yoneda.map s = e.hom ≫ Rrep.toSource ∧ yoneda.map t = e.hom ≫ Rrep.toBase ∧
      IsFinite s ∧ Flat s ∧ LocallyOfFinitePresentation s ∧
      IsFinite t ∧ Flat t ∧ LocallyOfFinitePresentation t := by
  classical
  obtain ⟨R0, hR0⟩ := hpW'.2.2 P pW'
  obtain ⟨Z0, e0, t0, ht0eq, ht0fin, ht0flat, ht0lfp, -⟩ := hR0
  obtain ⟨R1, hR1⟩ := hpW'.2.2 P pW'
  obtain ⟨Z1, e1, t1, ht1eq, ht1fin, ht1flat, ht1lfp, -⟩ := hR1
  have hsub : ∀ {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack P).toSchPseudofunctor.obj ⟨b⟩} (f g : x ⟶ y), f = g := by
    intro b x y f g
    have h : ∀ a c : (x.down ⟶ y.down), a = c := fun a c => by cases a; cases c; rfl
    exact h f g
  let swapF : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback (pW'.app ⟨b⟩).toFunctor (pW'.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (pW'.app ⟨b⟩).toFunctor (pW'.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun k => ⟨k.snd, k.fst, k.iso.symm⟩
      map := fun {k₁ k₂} h =>
        ⟨h.snd, h.fst, by
          have hw := h.w
          calc (pW'.app ⟨b⟩).toFunctor.map h.snd ≫ k₂.iso.inv
              = k₁.iso.inv ≫ (k₁.iso.hom ≫ (pW'.app ⟨b⟩).toFunctor.map h.snd) ≫ k₂.iso.inv := by
                  simp [Category.assoc]
            _ = k₁.iso.inv ≫ ((pW'.app ⟨b⟩).toFunctor.map h.fst ≫ k₂.iso.hom) ≫ k₂.iso.inv := by
                  rw [← hw]
            _ = k₁.iso.inv ≫ (pW'.app ⟨b⟩).toFunctor.map h.fst := by simp [Category.assoc]⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have hswap_equiv : ∀ b : Scheme.{u}ᵒᵖ, (swapF b).IsEquivalence := fun b =>
    Equivalence.isEquivalence_functor
      { functor := swapF b
        inverse := swapF b
        unitIso := NatIso.ofComponents (fun k => Iso.refl k) (fun _ => by
          refine CategoricalPullback.Hom.ext ?_ ?_ <;> apply hsub)
        counitIso := NatIso.ofComponents (fun k => Iso.refl k) (fun _ => by
          refine CategoricalPullback.Hom.ext ?_ ?_ <;> apply hsub) }
  let Rswap : SpaceRep pW' pW' :=
    { space := R0.space
      isAlgebraicSpace := R0.isAlgebraicSpace
      equiv := fun b => R0.equiv b ⋙ swapF b
      isEquivalence := fun b => by
        have := R0.isEquivalence b
        have := hswap_equiv b
        infer_instance
      naturality := fun {b b'} u =>
        let hcomm : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pW' pW' u ⋙ swapF b') ≅
            (swapF b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pW' pW' u) :=
          NatIso.ofComponents
            (fun k => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
              dsimp only [Functor.comp_obj, TauCeti.Stack.twoFiberProduct.map, swapF, Iso.refl_hom]
              rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]
              simp [TauCeti.Stack.twoFiberProduct.mapIso]))
            (fun {k₁ k₂} h => by
              refine CategoricalPullback.Hom.ext ?_ ?_ <;> apply hsub)
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R0.naturality u) (swapF b') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R0.equiv b) hcomm ≪≫
          (Functor.associator _ _ _).symm }
  have hswap_toBase : Rswap.toBase = R0.toSource := by ext b x; rfl
  have hswap_toSource : Rswap.toSource = R0.toBase := by ext b x; rfl
  obtain ⟨φ, hφ⟩ := space_representation_iso_over_base Rswap R1
  let tF : Z0 ⟶ P := yoneda.preimage (e0.hom ≫ Rswap.toBase)
  have htF : yoneda.map tF = e0.hom ≫ Rswap.toBase := yoneda.map_preimage _
  let ψ : yoneda.obj Z0 ≅ yoneda.obj Z1 := e0 ≪≫ φ ≪≫ e1.symm
  let ψs : Z0 ≅ Z1 := yoneda.preimageIso ψ
  have hψs : yoneda.map ψs.hom = ψ.hom := by
    show yoneda.map (yoneda.preimageIso ψ).hom = ψ.hom
    rw [yoneda.preimageIso_hom, yoneda.map_preimage]
  have hψhom : ψ.hom = e0.hom ≫ φ.hom ≫ e1.inv := rfl
  have htF_eq : tF = ψs.hom ≫ t1 := by
    apply yoneda.map_injective
    rw [Functor.map_comp]
    have h1 : e1.inv ≫ yoneda.map t1 = R1.toBase := by
      rw [← ht1eq, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [htF, hψs, hψhom]
    simp only [Category.assoc]
    rw [h1, hφ]
  refine ⟨Z0, t0, tF, Rswap, e0, ?_, htF, ht0fin, ht0flat, ht0lfp, ?_, ?_, ?_⟩
  · rw [hswap_toSource]; exact ht0eq.symm
  · rw [htF_eq]; have := ht1fin; infer_instance
  · rw [htF_eq]; have := ht1flat; infer_instance
  · rw [htF_eq]; have := ht1lfp; infer_instance

end HodgeAtoms.Stack
