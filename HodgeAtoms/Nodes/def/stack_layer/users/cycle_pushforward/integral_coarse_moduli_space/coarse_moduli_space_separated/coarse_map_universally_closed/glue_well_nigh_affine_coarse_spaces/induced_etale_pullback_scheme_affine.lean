module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.exists_finite_space_quotient.etale_relation_of_slice_cover.isAffine_of_finite_surjective

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The scheme representing the pullback of a representable étale morphism along a
well-nigh affine chart is affine, because it receives a finite surjective morphism from an
affine scheme obtained by pulling back the other well-nigh affine chart (Tag 0DUQ with
Lemma 106.13.3, Tag 0DUN). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_pullback_scheme_affine"]
theorem wellNighAffine_coarseInduced_etale_pullbackScheme_affine
    (W' W : StackInGroupoids.{u})
    (V' V : Scheme.{u}) (hV' : IsAffine V') (hV : IsAffine V)
    (v' : StackInGroupoids.Hom (schemeStack V') W')
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W'),
      ∃ (R : SpaceRep v' t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (g : StackInGroupoids.Hom W' W)
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
    (R : SpaceRep g v) (P : Scheme.{u}) (gP : P ⟶ V)
    (e : yoneda.obj P ≅ R.space) (he : e.hom ≫ R.toBase = yoneda.map gP) :
    IsAffine P := by
  classical
  obtain ⟨hgW', hgW, -⟩ := hg_et
  have ha_v : IsRepresentableWith (fun {F : SchemePresheaf.{u}} {T : Scheme.{u}}
      (q : F ⟶ yoneda.obj T) =>
      ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ F) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v := by
    refine ⟨fun T => (schemeStack V).isGroupoid T, hgW, fun T t => hv T t⟩
  have hfstR := SpaceRep.firstProjection_isRepresentableWith (R := R) hgW' ha_v
  have hη : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((ofPresheafHom e.hom).app a).toFunctor).IsEquivalence := by
    intro a
    refine Functor.IsEquivalence.mk' (((ofPresheafHom e.inv).app a).toFunctor) ?_ ?_
    · exact NatIso.ofComponents (fun x => eqToIso (by
        obtain ⟨⟨y⟩⟩ := x
        have h : e.inv.app a.as (e.hom.app a.as y) = y := by
          have h2 := congrArg (fun α : yoneda.obj P ⟶ yoneda.obj P =>
            ConcreteCategory.hom (α.app a.as) y) e.hom_inv_id
          simpa using h2
        exact congrArg ULift.up (congrArg Discrete.mk h.symm)))
        (fun {X Y} _ => Subsingleton.elim _ _)
    · exact NatIso.ofComponents (fun x => eqToIso (by
        obtain ⟨⟨y⟩⟩ := x
        have h : e.hom.app a.as (e.inv.app a.as y) = y := by
          have h2 := congrArg (fun α : R.space ⟶ R.space =>
            ConcreteCategory.hom (α.app a.as) y) e.inv_hom_id
          simpa using h2
        exact congrArg ULift.up (congrArg Discrete.mk h)))
        (fun {X Y} _ => Subsingleton.elim _ _)
  haveI : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((ofPresheafHom e.hom).app a).toFunctor).IsEquivalence := hη
  let Eη : Bicategory.Equivalence
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P))
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
    (ofPresheafHom e.hom).equivalenceOfIsEquivalence
  have hEη : Eη.hom = ofPresheafHom e.hom :=
    CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom _
  have hvP_rep := IsRepresentableWith.comp_equivalence Eη hfstR
  rw [hEη] at hvP_rep
  let tP : StackInGroupoids.Hom (schemeStack P) W' :=
    (ofPresheafHom e.hom).vcomp
      (R.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))
  obtain ⟨R1, Z1, e1, p1, hp1eq, hp1fin, -, -, hp1surj⟩ := hv' P tP
  let φ1 := R1.bicategoricalEquivalence.hom.vcomp
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v' tP)
  have hφ1 : IsRepresentableWith (fun {F : SchemePresheaf.{u}} {T : Scheme.{u}}
      (q : F ⟶ yoneda.obj T) =>
      ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ F) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) φ1 :=
    SpaceRep.firstProjection_isRepresentableWith R1
      (fun T => (schemeStack V').isGroupoid T) hvP_rep
  obtain ⟨R', hR'⟩ := hφ1.2.2 V' (Pseudofunctor.StrongTrans.id _)
  obtain ⟨Z2, eZ, p2, hp2eq, hp2fin, -, -, -⟩ := hR'
  have hRnew : ∃ eU : R'.space ≅ R1.space, eU.hom ≫ R1.toSource = R'.toBase := by
    let Fb : ∀ b : Scheme.{u}ᵒᵖ,
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R1.space).obj ⟨b⟩ ⥤
          Limits.CategoricalPullback (φ1.app ⟨b⟩).toFunctor
            ((Pseudofunctor.StrongTrans.id
              (schemeStack V').toSchPseudofunctor).app ⟨b⟩).toFunctor := fun b =>
      { obj := fun x =>
          { fst := x
            snd := (φ1.app ⟨b⟩).toFunctor.obj x
            iso := Iso.refl _ }
        map := fun {x y} k =>
          { fst := k
            snd := (φ1.app ⟨b⟩).toFunctor.map k
            w := by
              show (φ1.app ⟨b⟩).toFunctor.map k ≫ 𝟙 _ = 𝟙 _ ≫ (φ1.app ⟨b⟩).toFunctor.map k
              simp }
        map_id := fun x => by
          apply Limits.CategoricalPullback.hom_ext <;> simp
        map_comp := fun k l => by
          apply Limits.CategoricalPullback.hom_ext <;> simp }
    have hFbEq : ∀ b : Scheme.{u}ᵒᵖ, (Fb b).IsEquivalence := fun b =>
      Functor.IsEquivalence.mk'
        (Limits.CategoricalPullback.π₁ (φ1.app ⟨b⟩).toFunctor
          ((Pseudofunctor.StrongTrans.id
            (schemeStack V').toSchPseudofunctor).app ⟨b⟩).toFunctor)
        (NatIso.ofComponents (fun x => Iso.refl _) (fun {x y} k => by
          show k ≫ 𝟙 y = 𝟙 x ≫ k
          simp))
        (NatIso.ofComponents
          (fun c => Limits.CategoricalPullback.mkIso (Iso.refl _) c.iso (by
            show (φ1.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ c.iso.hom = 𝟙 _ ≫ c.iso.hom
            simp))
          (fun {c d} m => by
            apply Limits.CategoricalPullback.hom_ext
            · show m.fst ≫ 𝟙 _ = 𝟙 _ ≫ m.fst
              simp
            · exact m.w))
    have hFbNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R1.space).map u.toLoc).toFunctor ⋙
            Fb b' ≅
          Fb b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} φ1
            (Pseudofunctor.StrongTrans.id _) u := by
      intro b b' u
      refine NatIso.ofComponents (fun x => Limits.CategoricalPullback.mkIso (Iso.refl _)
        ((Cat.Hom.toNatIso (φ1.naturality u.toLoc)).app x) ?_) ?_
      · rfl
      · intro x y k
        apply Limits.CategoricalPullback.hom_ext
        · show ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R1.space).map
              u.toLoc).toFunctor.map k ≫ 𝟙 _ =
            𝟙 _ ≫ ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R1.space).map
              u.toLoc).toFunctor.map k
          rw [Category.comp_id, Category.id_comp]
        · exact (Cat.Hom.toNatIso (φ1.naturality u.toLoc)).hom.naturality k
    let Rnew : SpaceRep φ1 (Pseudofunctor.StrongTrans.id _) :=
      { space := R1.space
        isAlgebraicSpace := R1.isAlgebraicSpace
        equiv := Fb
        isEquivalence := hFbEq
        naturality := hFbNat }
    have hbase : Rnew.toBase = R1.toSource := by
      ext b x
      rfl
    obtain ⟨eU, heU⟩ := space_representation_iso_over_base R' Rnew
    exact ⟨eU, by rw [← hbase]; exact heU⟩
  obtain ⟨eU, heU⟩ := hRnew
  have hPfinSource : ∃ (Z : Scheme.{u}) (e' : yoneda.obj Z ≅ R1.space) (p : Z ⟶ V'),
      e'.hom ≫ R1.toSource = yoneda.map p ∧ IsFinite p := by
    refine ⟨Z2, eZ.trans eU, p2, ?_, hp2fin⟩
    rw [Iso.trans_hom, Category.assoc, heU, hp2eq]
  obtain ⟨Z3, e3, p3, hp3eq, hp3fin⟩ := hPfinSource
  have hY : ∀ {A B : Scheme.{u}} (f : yoneda.obj A ⟶ yoneda.obj B),
      f = yoneda.map (CategoryTheory.yonedaEquiv f) := fun f =>
    CategoryTheory.yonedaEquiv.injective
      (show CategoryTheory.yonedaEquiv f =
        CategoryTheory.yonedaEquiv (yoneda.map (CategoryTheory.yonedaEquiv f)) by
        rw [CategoryTheory.yonedaEquiv_yoneda_map])
  let q1 : Z1 ⟶ V' := CategoryTheory.yonedaEquiv (e1.hom ≫ R1.toSource)
  have hq1 : e1.hom ≫ R1.toSource = yoneda.map q1 := hY _
  have hq1fin : IsFinite q1 := by
    let θ : yoneda.obj Z3 ≅ yoneda.obj Z1 := e3.trans e1.symm
    let i : Z3 ⟶ Z1 := CategoryTheory.yonedaEquiv θ.hom
    let j : Z1 ⟶ Z3 := CategoryTheory.yonedaEquiv θ.inv
    have hθi : θ.hom = yoneda.map i := hY _
    have hθj : θ.inv = yoneda.map j := hY _
    have hij : i ≫ j = 𝟙 Z3 := by
      apply CategoryTheory.yoneda.map_injective
      rw [CategoryTheory.yoneda.map_comp, ← hθi, ← hθj, Iso.hom_inv_id,
        CategoryTheory.yoneda.map_id]
    have hji : j ≫ i = 𝟙 Z1 := by
      apply CategoryTheory.yoneda.map_injective
      rw [CategoryTheory.yoneda.map_comp, ← hθj, ← hθi, Iso.inv_hom_id,
        CategoryTheory.yoneda.map_id]
    haveI : IsIso i := ⟨⟨j, hij, hji⟩⟩
    haveI : IsIso j := ⟨⟨i, hji, hij⟩⟩
    have hp3 : p3 = i ≫ q1 := by
      apply CategoryTheory.yoneda.map_injective
      rw [CategoryTheory.yoneda.map_comp, ← hq1, ← hp3eq, ← hθi]
      simp [θ, Category.assoc]
    haveI : IsFinite p3 := hp3fin
    have hjfin : IsFinite j := by infer_instance
    have hcomp : IsFinite (j ≫ p3) := IsFinite.comp_iff.2 hjfin
    have hjp : j ≫ p3 = q1 := by rw [hp3, ← Category.assoc, hji, Category.id_comp]
    rwa [hjp] at hcomp
  haveI : IsFinite q1 := hq1fin
  haveI : IsAffine V' := hV'
  have hZ1aff : IsAffine Z1 := by
    haveI : IsAffineHom q1 := IsFinite.toIsAffineHom
    exact isAffine_of_isAffineHom (f := q1)
  haveI : IsAffine Z1 := hZ1aff
  haveI : IsFinite p1 := hp1fin
  haveI : Surjective p1 := hp1surj
  exact isAffine_of_finite_surjective p1

end HodgeAtoms.Stack
