module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_data
import StacksFrontier.AlgebraicGeometry.Quot.NumericalSubstackLocus

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- A saturated affine open of the pulled-back presentation `P` through the point lying over
the lifted point `p : κ' → V`: saturated means that a map into `P` factors through the open
whenever another map with the same `W'`-point does. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_open
    (W : StackInGroupoids.{u})
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (VA : Scheme.{u}) (hVA : IsAffine VA)
    (a : yoneda.obj VA ⟶ A.obj)
    (hAet : (MorphismProperty.presheaf (@Etale) a))
    (hAsep : (MorphismProperty.presheaf (@IsSeparated) a))
    (W' : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom W' W)
    (snd : StackInGroupoids.Hom W' (schemeStack VA))
    (comm : Nonempty (Pseudofunctor.StrongTrans.Modification
      (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom a)) (fst.vcomp h)))
    (hCart : HodgeAtoms.Stack.IsTwoCartesian fst snd h
      (HodgeAtoms.Stack.ofPresheafHom a))
    (κ : Scheme.{u}) (hκ : IsSpecOfField κ)
    (xκ : W.toSchPseudofunctor.obj ⟨op κ⟩)
    (κ' : Scheme.{u}) (hκ' : IsSpecOfField κ') (r : κ' ⟶ κ) (j : κ' ⟶ VA) (p : κ' ⟶ V)
    (hj : pt A.obj ((h.app ⟨op κ'⟩).toFunctor.obj
        ((W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ)) = a.app (op κ') j)
    (hp : Nonempty
      ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)).vcomp v).app ⟨op κ'⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 κ'))) ≅
        (W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ))
    (P : Scheme.{u}) (pV : P ⟶ V) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hP : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) pW'
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)) fst v) :
    ∃ (V0 : Scheme.{u}) (o : V0 ⟶ P) (z : κ' ⟶ V0),
      AlgebraicGeometry.IsOpenImmersion o ∧ IsAffine V0 ∧ z ≫ o ≫ pV = p ∧
      ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
        Nonempty
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp pW').app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp pW').app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
        ((∃ w : T ⟶ V0, w ≫ o = u₁) ↔ ∃ w : T ⟶ V0, w ≫ o = u₂) := by
  obtain ⟨S, G, eU, hfin_source, hfin_target, hsep, hqf, hlft, ⟨zP, zU, hzP, hzU⟩,
    hrep⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openData
      W V hV v hv A h VA hVA a hAet hAsep W' fst snd comm hCart κ hκ xκ κ' hκ' r j p hj hp
      P pV pW' hP
  haveI := hfin_source
  haveI := hfin_target
  haveI := hsep
  haveI := hqf
  haveI := hlft
  haveI := hV
  obtain ⟨Wopen, hWaff, hzW, hinv⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openScheme
      G (eU.hom ≫ pV) hκ' zU
  obtain ⟨z0, hz0⟩ :=
    (Stacks.AlgebraicGeometry.Scheme.Opens.exists_comp_ι_eq_iff_range_subset Wopen zU).mpr
      (fun x hx => by obtain ⟨y, hy⟩ := hx; rw [← hy]; exact hzW y)
  refine ⟨Wopen.toScheme, Wopen.ι ≫ eU.hom, z0, inferInstance, hWaff, ?_, ?_⟩
  · calc z0 ≫ Wopen.ι ≫ eU.hom ≫ pV = zU ≫ eU.hom ≫ pV := by
          simp only [← Category.assoc, hz0]
      _ = zP ≫ pV := by simp only [← Category.assoc, hzU]
      _ = p := hzP
  · intro T u₁ u₂ hiso
    have key : ∀ u : T ⟶ P,
        (∃ w : T ⟶ Wopen.toScheme, w ≫ (Wopen.ι ≫ eU.hom) = u) ↔
          Set.range ⇑(u ≫ eU.inv) ⊆ ↑Wopen := by
      intro u
      rw [← Stacks.AlgebraicGeometry.Scheme.Opens.exists_comp_ι_eq_iff_range_subset Wopen
        (u ≫ eU.inv)]
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨w, by rw [← hw]; simp [Category.assoc]⟩
      · rintro ⟨l, hl⟩
        exact ⟨l, by rw [← Category.assoc, hl]; simp [Category.assoc]⟩
    rw [key u₁, key u₂]
    obtain ⟨wR, hw1, hw2⟩ := hrep T u₁ u₂ hiso
    have e1 : ∀ θ : T, (u₁ ≫ eU.inv).base θ = G.source.left.base (wR.base θ) := by
      intro θ
      rw [← hw1]
      rfl
    have e2 : ∀ θ : T, (u₂ ≫ eU.inv).base θ = G.target.left.base (wR.base θ) := by
      intro θ
      rw [← hw2]
      rfl
    constructor
    · intro hsub x hx
      obtain ⟨θ, hθ⟩ := hx
      rw [← hθ, e2 θ]
      exact (hinv (wR.base θ)).mp (hsub ⟨θ, by rw [e1 θ]⟩)
    · intro hsub x hx
      obtain ⟨θ, hθ⟩ := hx
      rw [← hθ, e1 θ]
      exact (hinv (wR.base θ)).mpr (hsub ⟨θ, by rw [e2 θ]⟩)

end HodgeAtoms.Stack
