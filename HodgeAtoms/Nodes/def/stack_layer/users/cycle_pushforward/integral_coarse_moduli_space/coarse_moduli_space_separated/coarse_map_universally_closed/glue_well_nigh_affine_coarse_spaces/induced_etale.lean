module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_pullback_package
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_cartesian_invariants

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The morphism induced between the coarse schemes of two well-nigh affine stacks by a
representable étale stabilizer-preserving morphism is étale (Stacks Project, Tag 0DUQ).
The morphism `m` is the unique map `U' → U` supplied by the initiality of `w'` applied to
`g` followed by `w`; it is étale because, after the finite flat locally finitely presented
surjective base change given by the presentation of `W`, it becomes the representing
projection of the well-nigh presentation of `W'` pulled back along `g`, which is étale by
representable étaleness of `g`, the stabilizer hypothesis makes the squares of automorphism
groupoids cartesian, and étaleness descends along such a cover. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale"]
theorem wellNighAffine_coarseInduced_etale (W' W : StackInGroupoids.{u})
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
    (U' U : Scheme.{u}) (hU' : IsAffine U') (hU : IsAffine U)
    (w' : StackInGroupoids.Hom W' (schemeStack U'))
    (w : StackInGroupoids.Hom W (schemeStack U))
    (hw'_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W' (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U' ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w').vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (hw_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (g : StackInGroupoids.Hom W' W)
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hg_stab : IsStabilizerPreserving g) :
    ∃ m : U' ⟶ U, Etale m ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((w').vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map m).hom))
        ((g).vcomp w)) := by
  classical
  obtain ⟨d₀, hd₀, -⟩ := hw'_init (AlgSpace.ofScheme.obj U) (g.vcomp w)
  let FF := Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme
  let m : U' ⟶ U := FF.preimage d₀
  have hd₀map : AlgSpace.ofScheme.map m = d₀ := FF.map_preimage d₀
  have hm : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((w').vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map m).hom))
      ((g).vcomp w)) := by
    rw [hd₀map]
    exact hd₀
  obtain ⟨Bs, G, G', F, q, pP, hGobj, hGarr, hG'obj, hG'arr, hGsrc, hGtgt, hG'src, hG'tgt,
    hgP, hsq, htsq, hstab, hcompat, hqinj, hpPinj, hqEq, hpPEq, hqInv, hpPInv⟩ :=
    wellNighAffine_coarseInduced_etale_pullbackPackage W' W V' V hV' hV v' v hv' hv
      U' U hU' hU w' w hw'_init hw_init g hg_et hg_stab m hm
  exact ⟨m,
    wellNighAffine_coarseInduced_etale_ofCartesianInvariants Bs G G' F U U' hU hU'
      hGobj hGarr hG'obj hG'arr q pP m hGsrc hGtgt hG'src hG'tgt hgP hsq htsq hstab
      hcompat hqinj hpPinj hqEq hpPEq hqInv hpPInv,
    hm⟩

end HodgeAtoms.Stack
