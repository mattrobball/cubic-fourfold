module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The comparison maps `ek : Uk → M` of the saturated pieces jointly cover `M` on
points, assuming the scheme morphism `pM : P → M` induced by the coarse map `c` along
the presentation `vP` is surjective on points. Surjectivity of `pM` is an explicit
hypothesis: it fails for a general presentation, and in the parent situation it is
supplied by the separated-cover atlas lemma. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_well_nigh_affine_target_pieces_cover"]
theorem coarseInduced_etale_of_wellNighAffineTarget_piecesCover
    (Y' : StackInGroupoids.{u}) (M : Scheme.{u})
    (c : StackInGroupoids.Hom Y' (schemeStack M))
    (hc_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom Y' (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj M ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (P : Scheme.{u}) (vP : StackInGroupoids.Hom (schemeStack P) Y')
    (hvP : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y'),
      ∃ (R : SpaceRep vP t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (pM : P ⟶ M)
    (hpMmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vP.vcomp c) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pM))))
    (hpMsurj : Surjective pM)
    (K : Type u) (Ak : K → Scheme.{u}) (ι : ∀ k, Ak k ⟶ P)
    (hιopen : ∀ k, IsOpenImmersion (ι k))
    (hιcov : ∀ x : P.carrier, ∃ k, ∃ y : (Ak k).carrier, (ι k).base y = x)
    (Uk : K → Scheme.{u}) (ek : ∀ k, Uk k ⟶ M) (qk : ∀ k, Ak k ⟶ Uk k)
    (hqsurj : ∀ k, Surjective (qk k))
    (hqeq : ∀ k, qk k ≫ ek k = ι k ≫ pM) :
    ∀ x : M.carrier, ∃ k, ∃ y : (Uk k).carrier, (ek k).base y = x := by
  intro x
  obtain ⟨p, hp⟩ := hpMsurj.surj x
  obtain ⟨k, a, ha⟩ := hιcov p
  refine ⟨k, (qk k).base a, ?_⟩
  have hcomp : (ek k).base ((qk k).base a) = pM.base ((ι k).base a) := by
    have h := congrArg (fun f : Ak k ⟶ M => f.base a) (hqeq k)
    simpa using h
  rw [hcomp, ha]
  exact hp

end HodgeAtoms.Stack
