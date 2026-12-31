module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_separated_cover_atlas_relation_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_separated_cover_atlas_glue_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_separated_cover_atlas_invariant_glue
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.InvariantAffineOpenQuasiFinite

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Atlas-to-coarse map for a well-nigh affine presentation, with the separated étale
reduction to an affine scheme (the final step of Stacks Project Tag 0DUS): if
`a : h_P ⟶ W` is a presentation whose 2-fibre products with scheme test objects are
represented by schemes finite, flat, locally of finite presentation and surjective over the
test scheme, if `V` is affine and `gP : P ⟶ V` is separated étale, and
`c : W ⟶ h_M` is initial among morphisms to algebraic spaces, then the induced morphism
of schemes `pP : P ⟶ M` is surjective and universally closed. Route: the relation groupoid
of `a` has finite flat, hence finite locally free, source and target over `P`; since `gP`
is separated étale with `V` affine, Tag 07S0 puts each finite orbit in an affine open of
`P` and Tag 03JE gives an invariant affine open cover of `P`; on each invariant affine
chart the map to the categorical quotient is integral by Tag 03BJ, hence surjective and
universally closed; gluing the quotients and identifying the result with `M` by the
global initiality of `c` gives the conclusion for `pP`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_well_nigh_affine_target_separated_cover_atlas"]
theorem coarseInduced_etale_of_wellNighAffineTarget_separatedCover_atlas
    (W : StackInGroupoids.{u})
    (P : Scheme.{u})
    (a : StackInGroupoids.Hom (schemeStack P) W)
    (ha : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep a t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (V : Scheme.{u}) (hV : IsAffine V) (gP : P ⟶ V)
    (hgPet : Etale gP) (hgPsep : IsSeparated gP)
    (M : Scheme.{u})
    (c : StackInGroupoids.Hom W (schemeStack M))
    (hc_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj M ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (pP : P ⟶ M)
    (hmodp : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((a).vcomp c)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pP)))) :
    Surjective pP ∧ UniversallyClosed pP := by
  obtain ⟨Z, s, t, G, eU, eR, -, -, -, -, -, -, hflfs, hflft, heU, -, -, hrep⟩ :=
    separatedCover_atlas_relationGroupoid W P a ha M c pP hmodp
  haveI := hflfs
  haveI := hflft
  haveI : IsAffine V := hV
  haveI : Etale (eU.hom ≫ gP) := by
    haveI := hgPet
    infer_instance
  haveI : IsSeparated (eU.hom ≫ gP) := by
    haveI := hgPsep
    infer_instance
  choose Q hQinv hQaff hQmem using fun u : G.objects.left =>
    Stacks.AlgebraicGeometry.GroupoidScheme.exists_isInvariantOpen_isAffineOpen_mem_of_etale
      G (eU.hom ≫ gP) u
  have hcov : ∀ w : G.objects.left, ∃ i, w ∈ Q i := fun w => ⟨w, hQmem w⟩
  obtain ⟨N, q, ι, hiopen, hirestr, hpb, hqsurj, hqUC⟩ :=
    exists_terminalGluedInvariantQuotient G Q hQinv hQaff hcov
  have hinvar : G.source.left ≫ eU.hom ≫ pP = G.target.left ≫ eU.hom ≫ pP := by
    rw [heU, Over.w G.source, Over.w G.target]
  obtain ⟨ψ, hψ⟩ := terminalGluedInvariantQuotient_iso_coarse W P a ha M c hc_init pP hmodp
    G eU hrep Q hQinv hQaff hcov N q ι hiopen hirestr hpb hqsurj hinvar
  haveI := hqsurj
  haveI := hqUC
  rw [← hψ]
  exact ⟨inferInstance, inferInstance⟩

end HodgeAtoms.Stack
