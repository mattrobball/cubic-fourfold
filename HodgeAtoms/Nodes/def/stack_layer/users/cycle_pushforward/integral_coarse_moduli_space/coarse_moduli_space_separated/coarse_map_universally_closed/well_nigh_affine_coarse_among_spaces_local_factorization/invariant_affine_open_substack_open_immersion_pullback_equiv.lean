module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_open_immersion_pullback_equiv_lift_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Over the open locus of `T` cut out by the saturated open `V0`, the 2-fibre product of
`W0 → W'` with `t : h_T → W'` is fibrewise equivalent to the stack of that open locus, where
`π0` is the morphism from the stack of `V0` to `W0` in the given 2-cartesian square: the
object of `W0` over the locus supplied by the lifting property gives the comparison, and the
factorisation and saturation properties make it an equivalence on every fibre. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_substack_open_immersion_pullback_equiv"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openSubstack_openImmersion_pullbackEquiv
    (W' : StackInGroupoids.{u})
    (P : Scheme.{u}) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hpW' : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := W'.toSchPseudofunctor) pW')
    (V0 : Scheme.{u}) (o : V0 ⟶ P) (ho : AlgebraicGeometry.IsOpenImmersion o)
    (hsat : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
      Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp pW').app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp pW').app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ V0, w ≫ o = u₁) ↔ ∃ w : T ⟶ V0, w ≫ o = u₂))
    (W0 : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W0 W')
    (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (hcart : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) π0
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) ι pW')
    (hfac : ∀ (T : Scheme.{u}) (y : W0.toSchPseudofunctor.obj ⟨op T⟩)
      (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ P),
      Nonempty (((ι.app ⟨op S⟩).toFunctor.obj
          ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
          ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
      ∃ w : S ⟶ V0, w ≫ o = u)
    (hlift : ∀ (T : Scheme.{u}) (x : W'.toSchPseudofunctor.obj ⟨op T⟩),
      (∀ (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ P),
        Nonempty (((W'.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
            ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
        ∃ w : S ⟶ V0, w ≫ o = u) →
      ∃ y : W0.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty (((ι.app ⟨op T⟩).toFunctor.obj y) ≅ x))
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W')
    (U : Scheme.{u}) (ιU : U ⟶ T) (_hιU : AlgebraicGeometry.IsOpenImmersion ιU)
    (hchar : ∀ (S : Scheme.{u}) (g : S ⟶ T),
      (∃ f : S ⟶ U, f ≫ ιU = g) ↔
        ∀ (S' : Scheme.{u}) (g' : S' ⟶ S) (u : S' ⟶ P),
          Nonempty
            (((W'.toSchPseudofunctor.map g'.op.toLoc).toFunctor.obj
                ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g)))) ≅
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
                ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S')))) →
          ∃ w : S' ⟶ V0, w ≫ o = u) :
    ∃ φ : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack ι t),
      φ.IsFiberwiseEquiv ∧
      Nonempty
        ((show (schemeStack U).toSchPseudofunctor ⟶
            (schemeStack T).toSchPseudofunctor from
            φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι t)) ≅
          (show (schemeStack U).toSchPseudofunctor ⟶
            (schemeStack T).toSchPseudofunctor from
            HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU))) := by
  classical
  -- The morphism `h_U → h_T`, and the point of `W'` over `U` classified by it.
  set b : StackInGroupoids.Hom (schemeStack U) (schemeStack T) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιU) with hb
  set xU := (((b.vcomp t).app ⟨op U⟩).toFunctor.obj
    (ULift.up (Discrete.mk (𝟙 U)))) with hxU
  -- Every lift of every pullback of `xU` to `P` factors through `V0`, by the locus
  -- characterisation applied to the map into `T` factoring through `U`.
  have hfacU : ∀ (S : Scheme.{u}) (g : S ⟶ U) (u : S ⟶ P),
      Nonempty (((W'.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj xU) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
          ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
      ∃ w : S ⟶ V0, w ≫ o = u := by
    intro S g u ⟨θ⟩
    have h := (hchar S (g ≫ ιU)).mp ⟨g, rfl⟩ S (𝟙 S) u
    apply h
    refine ⟨?_⟩
    -- The object of the `hchar` hypothesis is a pullback of `xU` along `g`.
    have hmapobj : ((schemeStack U).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 U))) = ULift.up (Discrete.mk g) := by
      apply ULift.ext
      apply Discrete.ext
      show ((yoneda.obj U).map g.op (𝟙 U)) = g
      simp
    have e1 : ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (g ≫ ιU)))) ≅
        (((b.vcomp t).app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g))) := by
      apply eqToIso
      have hobj : (ULift.up (Discrete.mk (g ≫ ιU)) :
          (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩) =
          ((b.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g))) := by
        apply ULift.ext
        apply Discrete.ext
        show (g ≫ ιU) = (yoneda.map ιU).app (op S) g
        simp
      rw [hobj]
      rfl
    have e2 : (((b.vcomp t).app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g))) ≅
        ((W'.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj xU) := by
      have hnat := (Cat.Hom.toNatIso ((b.vcomp t).naturality g.op.toLoc)).app
        (ULift.up (Discrete.mk (𝟙 U)))
      rw [hxU]
      simp only [Cat.Hom.comp_toFunctor] at hnat
      have hobj2 : (((schemeStack U).toSchPseudofunctor.map g.op.toLoc).toFunctor ⋙
            ((b.vcomp t).app ⟨op S⟩).toFunctor).obj (ULift.up (Discrete.mk (𝟙 U))) =
          (((b.vcomp t).app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g))) := by
        show ((b.vcomp t).app ⟨op S⟩).toFunctor.obj
            (((schemeStack U).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 U)))) = _
        rw [hmapobj]
      have hobj1 : (((b.vcomp t).app ⟨op U⟩).toFunctor ⋙
            (W'.toSchPseudofunctor.map g.op.toLoc).toFunctor).obj
          (ULift.up (Discrete.mk (𝟙 U))) =
          ((W'.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            (((b.vcomp t).app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))))) :=
        rfl
      exact (eqToIso hobj2).symm.trans (hnat.trans (eqToIso hobj1))
    have e3 : ((W'.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.obj
        ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (g ≫ ιU))))) ≅
        ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (g ≫ ιU)))) :=
      (Cat.Hom.toNatIso (W'.toSchPseudofunctor.mapId ⟨op S⟩)).app _
    exact e3 ≪≫ e1 ≪≫ e2 ≪≫ θ
  obtain ⟨yU, ⟨eU⟩⟩ := hlift U xU hfacU
  -- The morphism `a : h_U → W0` classified by `yU`, and its compatibility over `W'`.
  set a : StackInGroupoids.Hom (schemeStack U) W0 :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv U W0).inverse.obj yU with ha
  have hc : Nonempty (@Iso ((schemeStack U).toSchPseudofunctor ⟶ W'.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (a.vcomp ι) (b.vcomp t)) := by
    set E := TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv U W' with hE
    have iso1 : E.functor.obj (a.vcomp ι) ≅ (ι.app ⟨op U⟩).toFunctor.obj yU := by
      have h1 : E.functor.obj (a.vcomp ι) =
          (ι.app ⟨op U⟩).toFunctor.obj
            ((W0.toSchPseudofunctor.map (𝟙 U).op.toLoc).toFunctor.obj yU) := by
        rw [hE, TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv_functor,
          Pseudofunctor.yonedaEvaluation_obj (F := W'.toSchPseudofunctor) (X := U)
            (η := a.vcomp ι)]
        show (ι.app ⟨op U⟩).toFunctor.obj
            ((a.app ⟨op U⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv (op U)).symm (𝟙 U))) = _
        rw [ha]
        simp only [TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv_inverse,
          Pseudofunctor.yonedaPullback_obj, Pseudofunctor.yonedaPullbackObj_app,
          Pseudofunctor.yonedaPullbackApp_toFunctor_obj, Equiv.apply_symm_apply]
      rw [h1]
      exact (ι.app ⟨op U⟩).toFunctor.mapIso
        ((Cat.Hom.toNatIso (W0.toSchPseudofunctor.mapId ⟨op U⟩)).app yU)
    have iso2 : E.functor.obj (b.vcomp t) ≅ xU := by
      apply eqToIso
      rw [hE, TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv_functor,
        Pseudofunctor.yonedaEvaluation_obj (F := W'.toSchPseudofunctor) (X := U)
          (η := b.vcomp t), hxU]
      rfl
    exact ⟨(E.unitIso.app (a.vcomp ι)).trans
      ((E.inverse.mapIso (iso1 ≪≫ eU ≪≫ iso2.symm)).trans
        (E.unitIso.app (b.vcomp t)).symm)⟩
  -- The comparison to the 2-fibre product, induced by `a`, `b` and `hc`.
  set φ : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack ι t) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ι t a b hc.some with hφ
  -- The component of `hc` at a map `f : S → U`.
  set hc_app : ∀ (S : Scheme.{u}) (f : S ⟶ U),
      (ι.app ⟨op S⟩).toFunctor.obj
          ((a.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk f))) ≅
        (t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (f ≫ ιU))) :=
    fun S f => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hc.some ⟨op S⟩)).app
      (ULift.up (Discrete.mk f)) with hhc_app
  -- Key step: an isomorphism between two objects of `W0` over `S` whose images in `W'`
  -- are isomorphic, at a point all of whose `P`-lifts factor through `V0`, lifts uniquely
  -- through the 2-cartesian square.
  have key : ∀ (S : Scheme.{u}) (z₁ z₂ : W0.toSchPseudofunctor.obj ⟨op S⟩)
      (α : (ι.app ⟨op S⟩).toFunctor.obj z₁ ≅ (ι.app ⟨op S⟩).toFunctor.obj z₂),
      (∀ (S' : Scheme.{u}) (g : S' ⟶ S) (u : S' ⟶ P),
        Nonempty (((W'.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            ((ι.app ⟨op S⟩).toFunctor.obj z₁)) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
            ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S')))) →
        ∃ w : S' ⟶ V0, w ≫ o = u) →
      ∃! β : z₁ ≅ z₂, ((ι.app ⟨op S⟩).toFunctor.map β.hom) = α.hom :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openSubstack_openImmersion_pullbackEquiv_liftIso
      W' P pW' hpW' V0 o ho W0 ι π0 hcart
  refine ⟨φ, ?_, ⟨?_⟩⟩
  · rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff φ]
    intro S
    constructor
    · exact ⟨fun _ => Discrete.hom_eq⟩
    · -- Full: a morphism between two objects in the image is the identity, since `ιU`
      -- is a monomorphism and the first component is determined by its image under `ι`.
      refine ⟨fun {x y} k => ?_⟩
      obtain ⟨⟨f₁⟩⟩ := x
      obtain ⟨⟨f₂⟩⟩ := y
      change S ⟶ U at f₁
      change S ⟶ U at f₂
      have hcomp : f₁ ≫ ιU = f₂ ≫ ιU := Discrete.eq_of_hom k.snd
      have hff : f₁ = f₂ := by
        have range₁ : Set.range ⇑(f₁ ≫ ιU) ⊆ Set.range ⇑ιU := by
          rintro x ⟨y, hy⟩
          exact ⟨f₁ y, by rw [← hy]; rfl⟩
        have range₂ : Set.range ⇑(f₂ ≫ ιU) ⊆ Set.range ⇑ιU := by
          rintro x ⟨y, hy⟩
          exact ⟨f₂ y, by rw [← hy]; rfl⟩
        haveI := _hιU
        have h1 : f₁ = AlgebraicGeometry.IsOpenImmersion.lift ιU (f₁ ≫ ιU) range₁ :=
          AlgebraicGeometry.IsOpenImmersion.lift_uniq _ _ range₁ f₁ rfl
        exact h1.trans
          (AlgebraicGeometry.IsOpenImmersion.lift_uniq _ _ range₁ f₂ hcomp.symm).symm
      subst hff
      have hw : (ι.app ⟨op S⟩).toFunctor.map k.fst = 𝟙 _ := by
        have h := k.w
        have hsnd : k.snd = 𝟙 _ := Discrete.hom_eq
        rw [hsnd, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id] at h
        exact (cancel_mono _).mp (by rw [CategoryTheory.Category.id_comp]; exact h)
      have hfact1 : ∀ (S' : Scheme.{u}) (g' : S' ⟶ S) (u : S' ⟶ P),
          Nonempty (((W'.toSchPseudofunctor.map g'.op.toLoc).toFunctor.obj
              ((ι.app ⟨op S⟩).toFunctor.obj
                ((a.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk f₁))))) ≅
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
              ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S')))) →
          ∃ w : S' ⟶ V0, w ≫ o = u := by
        intro S' g' u ⟨θ⟩
        exact (hchar S (f₁ ≫ ιU)).mp ⟨f₁, rfl⟩ S' g' u
          ⟨(W'.toSchPseudofunctor.map g'.op.toLoc).toFunctor.mapIso
            (hc_app S f₁).symm ≪≫ θ⟩
      obtain ⟨β, -, huniq⟩ := key S _ _ (Iso.refl _) hfact1
      have hiso : IsIso (k.fst : ((a.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk f₁))) ⟶
          ((a.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk f₁)))) :=
        CategoryTheory.IsGroupoid.all_isIso _
      set β' : ((a.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk f₁))) ≅
          ((a.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk f₁))) :=
        @CategoryTheory.asIso _ _ _ _ k.fst hiso with hβ'def
      have hβ' : (ι.app ⟨op S⟩).toFunctor.map β'.hom = (Iso.refl _).hom := by
        have hhom : β'.hom = k.fst := @CategoryTheory.asIso_hom _ _ _ _ _ hiso
        rw [hhom]
        exact hw
      have h1 := huniq β' hβ'
      have h2 := huniq (Iso.refl _) (by simp)
      have hkfst : k.fst = 𝟙 _ := by
        have hα : β' = Iso.refl _ := h1.trans h2.symm
        have hhom : β'.hom = k.fst := @CategoryTheory.asIso_hom _ _ _ _ _ hiso
        have hthis : β'.hom = 𝟙 _ := by rw [hα]; rfl
        exact hhom.symm.trans hthis
      refine ⟨𝟙 _, ?_⟩
      have hid := CategoryTheory.Functor.map_id (φ.app ⟨op S⟩).toFunctor
        (ULift.up (Discrete.mk f₁))
      rw [hid]
      apply Limits.CategoricalPullback.hom_ext
      · simp only [TauCeti.Stack.twoFiberProduct.id_fst']
        exact hkfst.symm
      · exact Discrete.hom_eq
    · -- Essential surjectivity: the second component factors through `U` by the locus
      -- characterisation, and the key step identifies the first components.
      refine ⟨fun z => ?_⟩
      set g : S ⟶ T := z.snd.down.as with hg
      have hz2 : z.snd = ULift.up (Discrete.mk g) := by
        apply ULift.ext
        apply Discrete.ext
        exact hg.symm
      have hfact : ∀ (S' : Scheme.{u}) (g' : S' ⟶ S) (u : S' ⟶ P),
          Nonempty (((W'.toSchPseudofunctor.map g'.op.toLoc).toFunctor.obj
              ((t.app ⟨op S⟩).toFunctor.obj z.snd)) ≅
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
              ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S')))) →
          ∃ w : S' ⟶ V0, w ≫ o = u := by
        intro S' g' u ⟨θ⟩
        have hnat := (Cat.Hom.toNatIso (ι.naturality g'.op.toLoc)).app z.fst
        simp only [Cat.Hom.comp_toFunctor] at hnat
        have hobj1 : (((ι.app ⟨op S⟩).toFunctor ⋙
              (W'.toSchPseudofunctor.map g'.op.toLoc).toFunctor).obj z.fst) =
            ((W'.toSchPseudofunctor.map g'.op.toLoc).toFunctor.obj
              ((ι.app ⟨op S⟩).toFunctor.obj z.fst)) := rfl
        have hobj2 : (((W0.toSchPseudofunctor.map g'.op.toLoc).toFunctor ⋙
              (ι.app ⟨op S'⟩).toFunctor).obj z.fst) =
            ((ι.app ⟨op S'⟩).toFunctor.obj
              ((W0.toSchPseudofunctor.map g'.op.toLoc).toFunctor.obj z.fst)) := rfl
        exact hfac S z.fst S' g' u
          ⟨(eqToIso hobj2).symm ≪≫ hnat ≪≫ eqToIso hobj1 ≪≫
            (W'.toSchPseudofunctor.map g'.op.toLoc).toFunctor.mapIso z.iso ≪≫ θ⟩
      have hfact' := hfact
      rw [hz2] at hfact'
      obtain ⟨f, hf⟩ := (hchar S g).2 hfact'
      have e2nd : (ULift.up (Discrete.mk (f ≫ ιU)) :
            (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩) ≅ z.snd :=
        eqToIso (by rw [hf, hz2])
      set e_t : ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (f ≫ ιU)))) ≅
          ((t.app ⟨op S⟩).toFunctor.obj z.snd) :=
        (t.app ⟨op S⟩).toFunctor.mapIso e2nd with he_t
      have hfact1 : ∀ (S' : Scheme.{u}) (g' : S' ⟶ S) (u : S' ⟶ P),
          Nonempty (((W'.toSchPseudofunctor.map g'.op.toLoc).toFunctor.obj
              ((ι.app ⟨op S⟩).toFunctor.obj
                ((a.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk f))))) ≅
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
              ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S')))) →
          ∃ w : S' ⟶ V0, w ≫ o = u := by
        intro S' g' u ⟨θ⟩
        exact hfact S' g' u
          ⟨(W'.toSchPseudofunctor.map g'.op.toLoc).toFunctor.mapIso
            ((hc_app S f) ≪≫ e_t).symm ≪≫ θ⟩
      obtain ⟨β, hβ, -⟩ := key S _ _ ((hc_app S f) ≪≫ e_t ≪≫ z.iso.symm) hfact1
      refine ⟨ULift.up (Discrete.mk f), ⟨Limits.CategoricalPullback.mkIso β e2nd ?_⟩⟩
      have hrhs : (hc_app S f).hom =
          (hc.some.hom.as.app ⟨op S⟩).toNatTrans.app (ULift.up (Discrete.mk f)) := by
        show ((Cat.Hom.toNatIso
            (Pseudofunctor.StrongTrans.isoApp hc.some ⟨op S⟩)).hom).app
          (ULift.up (Discrete.mk f)) = _
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      have hφiso : ((φ.app ⟨op S⟩).toFunctor.obj
            (ULift.up (Discrete.mk f))).iso.hom = (hc_app S f).hom := by
        have hlhs : ((φ.app ⟨op S⟩).toFunctor.obj
              (ULift.up (Discrete.mk f))).iso.hom =
            (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} ι t a b hc.some ⟨op S⟩
              (ULift.up (Discrete.mk f))).hom := rfl
        have hmid : (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} ι t a b hc.some ⟨op S⟩
              (ULift.up (Discrete.mk f))).hom =
            (hc.some.hom.as.app ⟨op S⟩).toNatTrans.app (ULift.up (Discrete.mk f)) :=
          TauCeti.Stack.twoFiberProduct.liftIso_hom ..
        exact hlhs.trans (hmid.trans hrhs.symm)
      rw [hφiso]
      have hβ2 : (ι.app ⟨op S⟩).toFunctor.map β.hom ≫ z.iso.hom =
          (hc_app S f).hom ≫ (t.app ⟨op S⟩).toFunctor.map e2nd.hom := by
        rw [hβ]
        simp only [he_t, CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom,
          CategoryTheory.Category.assoc, CategoryTheory.Iso.inv_hom_id,
          CategoryTheory.Category.comp_id]
        rfl
      exact hβ2
  · exact TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} ι t a b hc.some

end HodgeAtoms.Stack
