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
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_data.arrow_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_data.groupoid_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_data.projection_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_data.point_lift
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.Comp
import StacksFrontier.AlgebraicGeometry.GroupScheme.ZPowRank0BFG

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The scheme data behind the invariant affine open (Stacks Project, Tag 0DUR, existence
paragraph, invoking Tag 03JE): a groupoid scheme over `S` representing isomorphisms of
`W'`-points of maps into `P`, with finite locally free source and target, identity, inverse and
composition given by the groupoid scheme structure, the separated locally quasi-finite projection
from its object scheme to `V` (transported from `P → V`), the lifted field point of `P` over `p`,
and the representing property for pairs of maps into `P` equipped with an isomorphism of their
`W'`-points. No monomorphism (equivalence relation) claim is made: the arrow scheme is the
2-fibre product over `W'`, which parametrizes isomorphisms, not mere equality of points. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_data"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openData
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
    ∃ (S : Scheme.{u}) (G : Stacks.Groupoids.GroupoidScheme S) (eU : G.objects.left ≅ P),
      Stacks.Morphisms.IsFiniteLocallyFree G.source.left ∧
      Stacks.Morphisms.IsFiniteLocallyFree G.target.left ∧
      IsSeparated (eU.hom ≫ pV) ∧ LocallyQuasiFinite (eU.hom ≫ pV) ∧
      LocallyOfFiniteType (eU.hom ≫ pV) ∧
      (∃ (zP : κ' ⟶ P) (zU : κ' ⟶ G.objects.left), zP ≫ pV = p ∧ zU ≫ eU.hom = zP) ∧
      ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
        Nonempty
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp pW').app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp pW').app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
        ∃ w : T ⟶ G.arrows.left, w ≫ G.source.left = u₁ ≫ eU.inv ∧
          w ≫ G.target.left = u₂ ≫ eU.inv := by
  classical
  have hpW' := wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_presentationProperties
    W V hV v hv W' fst P pV pW' hP
  obtain ⟨Z, s, t, Rrep, e, hs, ht, hsfin, hsflat, hslfp, htfin, htflat, htllfp⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openData_arrowScheme
      W' P pW' hpW'
  obtain ⟨G, eU, eR, _, _, hsrc, htgt, hrepG⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openData_groupoidScheme
      W' P pW' Rrep Z e s t hs ht (CategoryTheory.Limits.terminal Scheme.{u})
        (CategoryTheory.Limits.terminal.from P)
        (CategoryTheory.Limits.terminalIsTerminal.hom_ext _ _)
  obtain ⟨hsepP, hqfP, hlftP⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openData_projectionProperties
      W V v A h VA a hAet hAsep W' fst snd hCart P pV pW' hP
  obtain ⟨zP, hzP⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openData_pointLift
      W V v A h VA a W' fst snd hCart κ hκ xκ κ' hκ' r j p hj hp P pV pW' hP
  haveI : Stacks.Morphisms.IsFiniteLocallyFree s :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation s).mpr
      ⟨hsfin, hsflat, hslfp⟩
  haveI : Stacks.Morphisms.IsFiniteLocallyFree t :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation t).mpr
      ⟨htfin, htflat, htllfp⟩
  haveI : Stacks.Morphisms.IsFiniteLocallyFree eR.hom :=
    Stacks.Morphisms.isFiniteLocallyFree_of_isIso eR.hom
  haveI : Stacks.Morphisms.IsFiniteLocallyFree eU.inv :=
    Stacks.Morphisms.isFiniteLocallyFree_of_isIso eU.inv
  refine ⟨CategoryTheory.Limits.terminal Scheme.{u}, G, eU, ?_, ?_, ?_, ?_, ?_,
    ⟨zP, zP ≫ eU.inv, hzP, ?_⟩, hrepG⟩
  · have h1 : Stacks.Morphisms.IsFiniteLocallyFree (eR.hom ≫ s) :=
      Stacks.Morphisms.isFiniteLocallyFree_comp eR.hom s
    rw [hsrc] at h1
    haveI := h1
    have h2 := Stacks.Morphisms.isFiniteLocallyFree_comp (G.source.left ≫ eU.hom) eU.inv
    rwa [Category.assoc, eU.hom_inv_id, Category.comp_id] at h2
  · have h1 : Stacks.Morphisms.IsFiniteLocallyFree (eR.hom ≫ t) :=
      Stacks.Morphisms.isFiniteLocallyFree_comp eR.hom t
    rw [htgt] at h1
    haveI := h1
    have h2 := Stacks.Morphisms.isFiniteLocallyFree_comp (G.target.left ≫ eU.hom) eU.inv
    rwa [Category.assoc, eU.hom_inv_id, Category.comp_id] at h2
  · haveI := hsepP
    infer_instance
  · haveI := hqfP
    infer_instance
  · haveI := hlftP
    infer_instance
  · rw [Category.assoc, eU.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack
