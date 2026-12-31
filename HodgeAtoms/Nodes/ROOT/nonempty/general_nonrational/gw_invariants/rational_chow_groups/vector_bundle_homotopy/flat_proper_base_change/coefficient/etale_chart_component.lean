module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_component_generic_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_component_contained
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_component_maximal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.strict_transform.substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- A generic point of a scheme with a representable étale map to the inverse
image `X' ×_X W`, lying over the generic point of `W`, lies over the generic
point of a unique inverse-image component `Z` of `W`. Step of
`flatProperChartPullbackBaseChange`. -/
@[blueprint "stack_flat_proper_inverse_image_component_of_etale_chart"]
theorem exists_inverseImageComponent_of_etale_chart_generic_point
    {B : Scheme.{u}} {X' X : StackOver B}
    (hX' : IsDeligneMumford X'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X')
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (f : StackOver.Hom X' X) (hf : IsFlatMorphismDMStacks f.left)
    (W : IntegralClosedSubstack X)
    (S : Scheme.{u}) (hS : IsLocallyNoetherian S)
    (q : (schemeStack S).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (W.W.inclusionOver X).left))
    (hq : IsRepresentableWith (HoldsViaSome @Etale) q)
    (r : StackInGroupoids.Hom (schemeStack S) X'.X)
    (hr : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack S).toSchPseudofunctor)
        (G := X'.X.toSchPseudofunctor))
      r
      (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
        (W.W.inclusionOver X).left))))
    (c : S) (hc : c ∈ genericPoints S)
    (hgen : IsSubstackGenericPointImage X.X W.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X S (r.vcomp f.left) c)) :
    ∃ Z : IntegralClosedSubstack X',
      IsInverseImageComponent f W Z ∧
      IsSubstackGenericPointImage X'.X Z.W
        (dmFiniteTypeProperStacks.pointOfScheme X'.X S r c) := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X'.X) :=
    dmFiniteTypeProperStacks.pointsTopology X'.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  obtain ⟨Z, hZgen⟩ := cyclePushforward_strict_transform_substack hX'
    (dmFiniteTypeProperStacks.pointOfScheme X'.X S r c)
  obtain ⟨φ, hφcont, hφmk⟩ := exists_continuous_points_map_mk f.left
  have hφξeq : φ (dmFiniteTypeProperStacks.pointOfScheme X'.X S r c) =
      dmFiniteTypeProperStacks.pointOfScheme X.X S (r.vcomp f.left) c := by
    have h1 := hφmk ⟨Spec (S.residueField c),
      ⟨S.residueField c, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (X'.X.toSchPseudofunctor.map (S.fromSpecResidueField c).op.toLoc).toFunctor.obj
        ((r.app (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S⟩⟩)⟩
    refine h1.trans ?_
    refine Quot.sound ⟨Spec (S.residueField c),
      ⟨S.residueField c, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
        (.mk (op (Spec (S.residueField c)))))).app _ ≪≫
      (Cat.Hom.toNatIso (f.left.naturality (S.fromSpecResidueField c).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
        (.mk (op (Spec (S.residueField c)))))).symm.app _
  have hφξgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology X.X) (φ
      (dmFiniteTypeProperStacks.pointOfScheme X'.X S r c)) (Set.range W.W.pointsMap) := by
    rw [hφξeq]
    obtain ⟨T, t, x, htgen, htx⟩ := hgen
    obtain ⟨ιW, hιW, hιW_mk⟩ := W.W.exists_isClosedEmbedding_points
    have hιW_eq : ιW = W.W.pointsMap := by
      funext q
      induction q using Quot.ind with
      | _ a => exact hιW_mk ⟨a.S, a.isSpecOfField, a.x⟩
    letI : W.W.objects.IsClosedUnderMapObj := W.W.isClosedUnderMapObj
    have hιW_scheme : ιW (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x) =
        dmFiniteTypeProperStacks.pointOfScheme X.X T (t.vcomp W.W.objects.ι) x := by
      have h1 := hιW_mk ⟨Spec (T.residueField x),
        ⟨T.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (W.W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField x).op.toLoc).toFunctor.obj
          ((t.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩)⟩
      refine h1.trans ?_
      refine Quot.sound ⟨Spec (T.residueField x),
        ⟨T.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
          (.mk (op (Spec (T.residueField x)))))).app _ ≪≫
        (Cat.Hom.toNatIso (W.W.objects.ι.naturality
          (T.fromSpecResidueField x).op.toLoc)).app _ ≪≫
        (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
          (.mk (op (Spec (T.residueField x)))))).symm.app _
    have hpt : W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x) =
        dmFiniteTypeProperStacks.pointOfScheme X.X S (r.vcomp f.left) c := by
      rw [← hιW_eq, hιW_scheme]
      exact htx
    rw [← hpt, ← hιW_eq]
    have hclos : closure ({ιW (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x)} :
        Set (dmFiniteTypeProperStacks.points X.X)) =
        ιW '' closure ({dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x} : Set _) := by
      rw [← Set.image_singleton]
      exact hιW.closure_image_eq _
    show closure ({ιW (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x)} :
        Set (dmFiniteTypeProperStacks.points X.X)) = Set.range ιW
    rw [hclos, htgen.def, Set.image_univ]
  have hcont : IsContainedInInverseImage f.left W.W Z.W :=
    isContainedInInverseImage_of_generic_range_pointsMap f W Z _ φ hφcont hφmk hZgen hφξgen
  have hmax : ∀ Z' : IntegralClosedSubstack X',
      IsContainedInInverseImage f.left W.W Z'.W → Z.W ≤ Z'.W → Z'.W ≤ Z.W :=
    fun Z' hZ' hle => le_inverseImageComponent_of_etale_chart_generic_point
      hX' hX f hf W S hS q hq r hr c hc hgen Z Z' hZgen hZ' hle
  refine ⟨Z, ⟨hcont, hmax⟩, ?_⟩
  exact isSubstackGenericPointImage_of_isGenericPoint_range_pointsMap Z _ hZgen

end HodgeAtoms.Stack
