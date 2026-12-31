module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_unique_pointwise
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_q_surjective
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_equalizer_factorization
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_surj_mono_affine
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The uniqueness part of the upgrade from affine targets to algebraic-space targets in
Stacks Project, Tag 0DUR. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_unique"]
theorem wellNighAffine_coarse_among_spaces_unique (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun X T (g : X ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ X) (p : Z ⟶ T),
          e.hom ≫ g = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (d₁ d₂ : AlgSpace.ofScheme.obj U ⟶ A)
    (hd₁ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d₁.hom)) h))
    (hd₂ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d₂.hom)) h)) :
    d₂ = d₁ := by
  -- The pointwise content of the two modifications: d₁(w(x)) = h(x) = d₂(w(x)) in A(T).
  have hpt := wellNighAffine_coarse_spaces_unique_pointwise W U w A h d₁ d₂ hd₁ hd₂
  -- The comparison morphism q is surjective.
  have hqSurj := wellNighAffine_coarse_spaces_q_surjective W hW V hV v hv U w q hU hq hmod haff
  -- The equalizer of d₁ and d₂ is a scheme E, monomorphic, surjective and universally closed
  -- over U, with w factoring through E.
  obtain ⟨E, ι, w', hMono, hSurjι, hClosedι, hFact, hEqd⟩ :=
    wellNighAffine_coarse_spaces_equalizer_factorization W hW V hV v hv U w q hU hq hmod
      A h d₁ d₂ hd₁ hd₂ hpt hqSurj
  -- A universally closed surjective monomorphism into the affine scheme U has affine source.
  have hEaff := wellNighAffine_coarse_spaces_surj_mono_affine E U ι hMono hSurjι hClosedι hU
  -- Initiality at the affine scheme E lifts w through the equalizer.
  obtain ⟨e, he⟩ := haff E hEaff w'
  -- The factorization of w through E composes with the lift e to qualify e followed by ι
  -- for the affine target U (whisker the lift by ι, then vertically compose with the
  -- factorization, transporting along the associator and the Yoneda/ofPresheafMap coherence).
  have hqual : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (e ≫ ι)))) w) := by
    obtain ⟨γ₁⟩ := he.1
    obtain ⟨γ₂⟩ := hFact
    have hdisc : ∀ (T : Scheme) (x y : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩) (f₁ f₂ : x ⟶ y), f₁ = f₂ := by
      intro T x y f₁ f₂
      cases f₁; cases f₂; congr
    refine ⟨⟨?_, ?_⟩⟩
    · intro a
      obtain ⟨T⟩ := a
      obtain ⟨S⟩ := T
      have hpt : ∀ (x : W.toSchPseudofunctor.obj ⟨Opposite.op S⟩),
          pt (yoneda.obj U) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (e ≫ ι)))).app ⟨Opposite.op S⟩).toFunctor.obj x) =
            pt (yoneda.obj U) ((w.app ⟨Opposite.op S⟩).toFunctor.obj x) := by
        intro x
        have heq1 := hom_eq (yoneda.obj E) ((γ₁.app ⟨Opposite.op S⟩).toNatTrans.app x)
        have hpt1 : pt (yoneda.obj E) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e))).app ⟨Opposite.op S⟩).toFunctor.obj x) =
            (pt (yoneda.obj U) ((w.app ⟨Opposite.op S⟩).toFunctor.obj x)) ≫ e := rfl
        have heq2 := hom_eq (yoneda.obj U) ((γ₂.app ⟨Opposite.op S⟩).toNatTrans.app x)
        have hpt2 : pt (yoneda.obj U) (((w'.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι))).app ⟨Opposite.op S⟩).toFunctor.obj x) =
            (pt (yoneda.obj E) ((w'.app ⟨Opposite.op S⟩).toFunctor.obj x)) ≫ ι := rfl
        have hpt3 : pt (yoneda.obj U) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (e ≫ ι)))).app ⟨Opposite.op S⟩).toFunctor.obj x) =
            (pt (yoneda.obj U) ((w.app ⟨Opposite.op S⟩).toFunctor.obj x)) ≫ (e ≫ ι) := rfl
        rw [hpt1] at heq1
        rw [hpt2] at heq2
        rw [hpt3, ← Category.assoc, heq1, heq2]
      refine ⟨⟨fun x => homOfEq (yoneda.obj U) (hpt x), ?_⟩⟩
      intro x y f
      exact hdisc _ _ _ _ _
    · intro a b f
      obtain ⟨T⟩ := a
      obtain ⟨S⟩ := T
      obtain ⟨T'⟩ := b
      obtain ⟨S'⟩ := T'
      refine Cat.Hom₂.ext ?_
      ext z
      exact hdisc _ _ _ _ _
  -- The identity of U qualifies as well, pointwise.
  have hid : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 U)))) w) := by
    refine ⟨⟨?_, ?_⟩⟩
    · intro a
      obtain ⟨T⟩ := a
      obtain ⟨S⟩ := T
      have hpt : ∀ (x : W.toSchPseudofunctor.obj ⟨Opposite.op S⟩),
          pt (yoneda.obj U) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 U)))).app ⟨Opposite.op S⟩).toFunctor.obj x) =
            pt (yoneda.obj U) ((w.app ⟨Opposite.op S⟩).toFunctor.obj x) := by
        intro x
        simp only [yoneda.map_id]
        rfl
      refine ⟨⟨fun x => homOfEq (yoneda.obj U) (hpt x), ?_⟩⟩
      intro x y f
      exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
    · intro a b f
      obtain ⟨T⟩ := a
      obtain ⟨S⟩ := T
      obtain ⟨T'⟩ := b
      obtain ⟨S'⟩ := T'
      refine Cat.Hom₂.ext ?_
      ext z
      rfl
  -- Uniqueness in haff at the affine target U: e followed by ι is the identity.
  obtain ⟨d₀, -, huniq⟩ := haff U hU w
  have hEtriv : e ≫ ι = 𝟙 U :=
    (huniq (e ≫ ι) hqual).trans (huniq (𝟙 U) hid).symm
  have hmap : AlgSpace.ofScheme.map (e ≫ ι) = 𝟙 (AlgSpace.ofScheme.obj U) := by
    rw [hEtriv]
    simp
  calc d₂ = (AlgSpace.ofScheme.map (e ≫ ι)) ≫ d₂ := by rw [hmap]; simp
    _ = AlgSpace.ofScheme.map e ≫ AlgSpace.ofScheme.map ι ≫ d₂ := by
        rw [AlgSpace.ofScheme.map_comp, Category.assoc]
    _ = AlgSpace.ofScheme.map e ≫ AlgSpace.ofScheme.map ι ≫ d₁ := by rw [← hEqd]
    _ = (AlgSpace.ofScheme.map (e ≫ ι)) ≫ d₁ := by
        rw [AlgSpace.ofScheme.map_comp, Category.assoc]
    _ = d₁ := by rw [hmap]; simp

end HodgeAtoms.Stack
