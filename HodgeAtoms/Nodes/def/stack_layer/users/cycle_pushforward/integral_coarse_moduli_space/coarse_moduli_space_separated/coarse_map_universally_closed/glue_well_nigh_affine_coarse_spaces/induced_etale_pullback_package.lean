module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_pullback_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_groupoid_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_invariant_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_coarse_compatibility

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Pullback-presentation package for `wellNighAffine_coarseInduced_etale` (Stacks Project,
Tag 0DUQ): from the hypotheses of that lemma and a morphism `m : U' → U` already related by a
modification to `g` followed by `w`, one obtains groupoid schemes `G'` and `G` over a common
base scheme, with affine object and arrow schemes and finite locally free source and target
maps (the relation groupoids of the pullback presentation and of `v`, Tag 0DUS), a morphism of
groupoid schemes `F : G' → G` whose map on object schemes is étale by representable étaleness
of `g`, making the source and target squares cartesian by transitivity of 2-fibre products
and the stabilizer square cartesian because `g` is stabilizer-preserving (Tag 0DT9, Tag
0DU9), the coarse maps `q` and `pP` of the two presentations with `pP ≫ m = F.mapObjects.left
≫ q`, and the global sections of `U` (resp. `U'`) mapping injectively into those of the object
scheme of `G` (resp. `G'`) with image exactly the invariant sections equalizing the source
and target pullbacks (Tag 0DUP). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_pullback_package"]
theorem wellNighAffine_coarseInduced_etale_pullbackPackage (W' W : StackInGroupoids.{u})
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
    (hg_stab : IsStabilizerPreserving g)
    (m : U' ⟶ U)
    (hm : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((w').vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map m).hom))
      ((g).vcomp w))) :
    ∃ (Bs : Scheme.{u}) (G G' : Stacks.Groupoids.GroupoidScheme Bs) (F : G'.Hom G)
      (q : G.objects.left ⟶ U) (pP : G'.objects.left ⟶ U'),
      IsAffine G.objects.left ∧ IsAffine G.arrows.left ∧
      IsAffine G'.objects.left ∧ IsAffine G'.arrows.left ∧
      Stacks.Morphisms.IsFiniteLocallyFree G.source.left ∧
      Stacks.Morphisms.IsFiniteLocallyFree G.target.left ∧
      Stacks.Morphisms.IsFiniteLocallyFree G'.source.left ∧
      Stacks.Morphisms.IsFiniteLocallyFree G'.target.left ∧
      Etale F.mapObjects.left ∧
      IsPullback F.mapArrows.left G'.source.left G.source.left F.mapObjects.left ∧
      IsPullback F.mapArrows.left G'.target.left G.target.left F.mapObjects.left ∧
      IsPullback (Stacks.AlgebraicGeometry.stabilizerMap F).left
        (Stacks.AlgebraicGeometry.stabilizer G').hom (Stacks.AlgebraicGeometry.stabilizer G).hom
        F.mapObjects.left ∧
      pP ≫ m = F.mapObjects.left ≫ q ∧
      Function.Injective q.appTop.hom ∧ Function.Injective pP.appTop.hom ∧
      (∀ x : ↥(Γ(G.objects.left, ⊤)),
        G.source.left.appTop.hom x = G.target.left.appTop.hom x →
          ∃ a : ↥(Γ(U, ⊤)), q.appTop.hom a = x) ∧
      (∀ x : ↥(Γ(G'.objects.left, ⊤)),
        G'.source.left.appTop.hom x = G'.target.left.appTop.hom x →
          ∃ a : ↥(Γ(U', ⊤)), pP.appTop.hom a = x) ∧
      (∀ a : ↥(Γ(U, ⊤)),
        G.source.left.appTop.hom (q.appTop.hom a) =
          G.target.left.appTop.hom (q.appTop.hom a)) ∧
      (∀ a : ↥(Γ(U', ⊤)),
        G'.source.left.appTop.hom (pP.appTop.hom a) =
          G'.target.left.appTop.hom (pP.appTop.hom a)) := by
  obtain ⟨P, gP, vP, hP, hgP, hvP, hcart, hsquare⟩ :=
    wellNighAffine_coarseInduced_etale_pullbackScheme W' W V' V hV' hV v' v hv' hv g hg_et
  obtain ⟨Bs, G, G', F, eU, eP, hGobj, hGarr, hG'obj, hG'arr, hGsrc, hGtgt, hG'src, hG'tgt,
      hFet, hsq, htsq, hstab, hobj, hrep, hrep'⟩ :=
    wellNighAffine_coarseInduced_etale_groupoidHom W' W V P hV hP v vP hv hvP g gP hgP
      hg_stab hcart hsquare
  obtain ⟨q, hqinj, hqEq, hqInv, hmodq⟩ :=
    wellNighAffine_coarseInduced_etale_invariantSections W V hV v hv U hU w hw_init Bs G eU
      hGobj hGarr hGsrc hGtgt hrep
  obtain ⟨pP, hpPinj, hpPEq, hpPInv, hmodp⟩ :=
    wellNighAffine_coarseInduced_etale_invariantSections W' P hP vP hvP U' hU' w' hw'_init Bs
      G' eP hG'obj hG'arr hG'src hG'tgt hrep'
  have hcompat : pP ≫ m = F.mapObjects.left ≫ q :=
    wellNighAffine_coarseInduced_etale_coarseCompatibility hobj hsquare hmodq hmodp hm
  exact ⟨Bs, G, G', F, q, pP, hGobj, hGarr, hG'obj, hG'arr, hGsrc, hGtgt, hG'src, hG'tgt,
    hFet, hsq, htsq, hstab, hcompat, hqinj, hpPinj, hqEq, hpPEq, hqInv, hpPInv⟩

end HodgeAtoms.Stack
