module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_geometric_injective_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_geometric_injective_fibre_related
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.well_nigh_affine_coarse_mod_map
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A well-nigh affine stack with a finite, flat, locally finitely presented, surjective
scheme atlas `V` has its coarse map `w : W ⟶ h_U`, initial among morphisms to algebraic
spaces, injective on geometric points. This is Stacks Project, Lemma 106.13.4 (Tag 0DUP)
(the constructed moduli map is a universal homeomorphism) and Lemma 106.13.6 (Tag 0DUR)
(it is initial among morphisms to algebraic spaces): two initial coarse maps agree up to
unique isomorphism, so `w` is a universal homeomorphism, and universal injectivity after
base change to `Spec K` gives the claim. Initiality alone, without the well-nigh affine
atlas, does not suffice. -/
@[blueprint "well_nigh_affine_coarse_geometric_injective"]
theorem wellNighAffine_coarse_geometric_injective (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v)
    (U : Scheme.{u}) (hU : IsAffine U)
    (w : StackInGroupoids.Hom W (schemeStack U))
    (hw_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :
    ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (x x' : W.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      pt (yoneda.obj U)
          ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) =
        pt (yoneda.obj U)
          ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj x') →
      Nonempty (x ≅ x') := by
  intro K _ _ x x' hx
  -- Lift both geometric points through the well-nigh affine atlas.
  obtain ⟨a, ⟨ea⟩⟩ := wellNighAffine_coarse_geometric_injective_atlas_lift W hW V hV v hv K x
  obtain ⟨b, ⟨eb⟩⟩ := wellNighAffine_coarse_geometric_injective_atlas_lift W hW V hV v hv K x'
  -- The comparison morphism `q : V ⟶ U` of the constructed coarse map, transported to `w`.
  have hv_all := hv
  have hv' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p := by
    rcases hv with ⟨-, -, hcov⟩
    intro T t
    obtain ⟨R, Z, e, p, hp⟩ := hcov T t
    exact ⟨R, Z, e, p, hp⟩
  obtain ⟨q, hqint, hqsurj, hqapp, hmod⟩ :=
    wellNighAffine_coarse_mod_map (W := ⟨W, w⟩) hW V hV v hv' U w hw_init
  -- The point of `U` under `q` attached to a lift equals the point of `U` attached by `w`.
  have hmodpt := modification_pointwise_iff.mp hmod
  have hqa : pt (yoneda.obj U)
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app
          ⟨op (Spec (.of K))⟩).toFunctor.obj a) =
      pt (yoneda.obj U) ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) := by
    calc pt (yoneda.obj U)
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app
            ⟨op (Spec (.of K))⟩).toFunctor.obj a)
        = pt (yoneda.obj U)
            (((v.vcomp w).app ⟨op (Spec (.of K))⟩).toFunctor.obj a) :=
          (hmodpt (Spec (.of K)) a).symm
      _ = pt (yoneda.obj U)
            ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj
              ((v.app ⟨op (Spec (.of K))⟩).toFunctor.obj a)) := rfl
      _ = pt (yoneda.obj U) ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) :=
          hom_eq (yoneda.obj U) ((w.app ⟨op (Spec (.of K))⟩).toFunctor.map ea.hom)
  have hqb : pt (yoneda.obj U)
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app
          ⟨op (Spec (.of K))⟩).toFunctor.obj b) =
      pt (yoneda.obj U) ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj x') := by
    calc pt (yoneda.obj U)
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app
            ⟨op (Spec (.of K))⟩).toFunctor.obj b)
        = pt (yoneda.obj U)
            (((v.vcomp w).app ⟨op (Spec (.of K))⟩).toFunctor.obj b) :=
          (hmodpt (Spec (.of K)) b).symm
      _ = pt (yoneda.obj U)
            ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj
              ((v.app ⟨op (Spec (.of K))⟩).toFunctor.obj b)) := rfl
      _ = pt (yoneda.obj U) ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj x') :=
          hom_eq (yoneda.obj U) ((w.app ⟨op (Spec (.of K))⟩).toFunctor.map eb.hom)
  -- Equal points of `U` under `q` give isomorphic images in `W`; combine with the lifts.
  obtain ⟨ef⟩ := wellNighAffine_coarse_geometric_injective_fibre_related
    W hW V hV v hv_all U hU w hw_init q hqint hqsurj hqapp hmod K a b
    (hqa.trans (hx.trans hqb.symm))
  exact ⟨ea.symm.trans (ef.trans eb)⟩

end HodgeAtoms.Stack
