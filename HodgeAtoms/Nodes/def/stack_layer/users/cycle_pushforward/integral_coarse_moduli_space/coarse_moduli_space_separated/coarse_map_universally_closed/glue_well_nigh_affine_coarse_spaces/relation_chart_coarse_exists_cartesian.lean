module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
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
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.map_and_lifts
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_compatibility
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- For a scheme `M` obtained by glueing the affine coarse schemes `U k` of an etale
separated stabilizer-preserving cover `o k : O k -> D` of an algebraic stack `D`, jointly
surjective on points and satisfying the overlap criterion, the map `c : D -> M` descends
from the local initial maps, the squares `(o k, w k, c, j k)` are 2-cartesian, and maps out
of the `U k` compatible with a map out of `D` agree on overlaps in `M`. This assembles
`glue_wellNighAffine_coarseSpaces_mapAndLifts` and
`glueWellNighAffine_coarseSpaces_localCompatibility` for the double chart in
`glue_wellNighAffine_coarseSpaces_relationChartCoarseExists`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_cartesian"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsCartesian
    (Dstk : StackInGroupoids.{u}) (hD : IsAlgebraicStack Dstk)
    {K : Type u} (O : K → StackInGroupoids.{u}) (hO : ∀ k, IsAlgebraicStack (O k))
    (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k))
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
    (hv : ∀ k, IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        ((@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) :
          MorphismProperty Scheme.{u}) yoneda q) (a k))
    (o : ∀ k, StackInGroupoids.Hom (O k) Dstk)
    (hf_et : ∀ k, IsRepresentableWith (HoldsViaSome @Etale) (o k))
    (hf_sep : ∀ k, IsRepresentableWith IsSeparatedHom (o k))
    (hf_stab : ∀ k, IsStabilizerPreserving (o k))
    (hf_cov : ∀ x : dmFiniteTypeProperStacks.points Dstk,
      ∃ k, x ∈ Set.range (Classical.choose (stackPoints_map_continuous (o k))))
    (U : K → Scheme.{u}) (hU : ∀ k, IsAffine (U k))
    (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
    (hwinit : ∀ k (A' : AlgSpace.{u}) (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj (U k) ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M : Scheme.{u}) (jj : ∀ k, U k ⟶ M)
    (hEt : ∀ k, MorphismProperty.presheaf @Etale (AlgSpace.ofScheme.map (jj k)).hom)
    (hCovM : ∀ m : Points (AlgSpace.ofScheme.obj M).obj,
      ∃ k, m ∈ Set.range (Points.map (AlgSpace.ofScheme.map (jj k)).hom))
    (hGlue : ∀ (i j : K) (T : Scheme.{u}) (zᵢ : (O i).toSchPseudofunctor.obj ⟨op T⟩)
      (uⱼ : T ⟶ U j),
      (AlgSpace.ofScheme.map (jj i)).hom.app (op T)
          (pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ)) =
        (AlgSpace.ofScheme.map (jj j)).hom.app (op T) uⱼ ↔
      ∃ (zⱼ : (O j).toSchPseudofunctor.obj ⟨op T⟩)
        (_e : ((o i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
          ((o j).app ⟨op T⟩).toFunctor.obj zⱼ),
        pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) :
    ∃ c : StackInGroupoids.Hom Dstk (ofAlgSpace (AlgSpace.ofScheme.obj M)),
      (∀ k, HodgeAtoms.Stack.IsTwoCartesian (o k) (w k) c
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (jj k)).hom)) ∧
      ∀ (A' : AlgSpace.{u}) (h : StackInGroupoids.Hom Dstk (ofAlgSpace A'))
        (d : ∀ k, AlgSpace.ofScheme.obj (U k) ⟶ A'),
        (∀ k,
          letI : Category (StackInGroupoids.Hom (O k) (ofAlgSpace A')) :=
            Pseudofunctor.StrongTrans.homCategory
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom (d k).hom))
            ((o k).vcomp h))) →
        ∀ (i j : K) (L : Scheme.{u}) (uᵢ : L ⟶ U i) (uⱼ : L ⟶ U j),
          (AlgSpace.ofScheme.map (jj i)).hom.app (op L) uᵢ =
            (AlgSpace.ofScheme.map (jj j)).hom.app (op L) uⱼ →
            (d i).hom.app (op L) uᵢ = (d j).hom.app (op L) uⱼ := by
  obtain ⟨c, hLocal⟩ :=
    glue_wellNighAffine_coarseSpaces_mapAndLifts Dstk hD O hO A hA a hv o hf_et hf_sep
      hf_stab hf_cov U hU w hwinit (AlgSpace.ofScheme.obj M)
      (fun k => AlgSpace.ofScheme.map (jj k)) hEt hCovM hGlue
  exact ⟨c, glueWellNighAffine_coarseSpaces_localCompatibility Dstk hD O hO A hA a hv o
    hf_et hf_sep hf_stab hf_cov U hU w hwinit (AlgSpace.ofScheme.obj M) c
    (fun k => AlgSpace.ofScheme.map (jj k)) hEt hCovM hLocal⟩

end HodgeAtoms.Stack
