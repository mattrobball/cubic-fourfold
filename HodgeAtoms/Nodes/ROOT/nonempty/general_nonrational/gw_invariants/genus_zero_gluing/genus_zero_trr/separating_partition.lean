module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_points
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_atlas
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.holds_via_some_strong_trans_id
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)

/-- Two isomorphic points of a scheme are equal. -/
theorem schemeStack_point_eq {T L : Scheme.{0}} {a b : L ⟶ T}
    (e : Nonempty (@Iso ((schemeStack T).toSchPseudofunctor.obj ⟨op L⟩) _ ⟨⟨a⟩⟩ ⟨⟨b⟩⟩)) : a = b :=
  Discrete.eq_of_hom (X := ⟨a⟩) (Y := ⟨b⟩) e.some.hom

/-- A flat closed immersion of schemes into an integral scheme with a point in its image is an isomorphism. -/
theorem isIso_of_flat_closed_of_nonempty {V T : Scheme.{0}} [IsIntegral T] (i : V ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] [Flat i] (h : Nonempty V) : IsIso i := by
  obtain ⟨v⟩ := h
  have hη : genericPoint T ∈ Set.range i := by
    obtain ⟨w, -, hw⟩ := Flat.generalizingMap i (genericPoint_specializes (i v))
    exact ⟨w, hw⟩
  have hs : Surjective i := ⟨by
    rw [← Set.range_eq_univ, ← Set.univ_subset_iff, ← genericPoint_closure (α := T)]
    exact closure_minimal (Set.singleton_subset_iff.2 hη) i.isClosedEmbedding.isClosed_range⟩
  exact Flat.isIso_of_surjective_of_mono i

/-- The base change of a flat closed immersion of stacks to a scheme is a flat closed subscheme, whose points are
the points of the scheme that lift. -/
theorem exists_flat_closed_chart {Q Z : StackInGroupoids.{0}} (u : StackInGroupoids.Hom Q Z)
    (hu : HodgeAtoms.Stack.IsClosedImmersion u) (hf : IsFlatMorphismDMStacks u)
    (hz : IsPureRelativeDimensionDMStacks u 0) {T : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack T) Z) :
    ∃ (V : Scheme.{0}) (i : V ⟶ T), AlgebraicGeometry.IsClosedImmersion i ∧ Flat i ∧
      ∀ (L : Scheme.{0}) (h : L ⟶ T), (∃ l : L ⟶ V, l ≫ i = h) ↔
        ∃ q : Q.toSchPseudofunctor.obj ⟨op L⟩, Nonempty (at(u,L).obj q ≅ at(v,L).obj ⟨⟨h⟩⟩) := by
  obtain ⟨V, i, k, hi, sq⟩ := exists_scheme_closed_chart u hu v
  have hF := (isFlat_and_pure_of_isTwoCartesian_left sq hf hz).1
  refine ⟨V, i, hi, ?_, fun L h => ⟨?_, ?_⟩⟩
  · exact flat_of_isFlatMorphismDMStacks (schemeStackMap i) hF
      (Pseudofunctor.StrongTrans.id (schemeStack V).toSchPseudofunctor)
      (isRepresentableWith_strongTrans_id fun _ => inferInstance)
      (isRepresentableWith_strongTrans_id fun _ => inferInstance) i
      (Category.id_comp (obj := StackInGroupoids.{0}) (show schemeStack V ⟶ schemeStack T from schemeStackMap i))
  · rintro ⟨l, rfl⟩
    obtain ⟨θ⟩ := nonempty_iso_of_isTwoCartesian sq
    exact ⟨at(k,L).obj ⟨⟨l⟩⟩, ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op L⟩)).app ⟨⟨l⟩⟩⟩⟩
  · rintro ⟨q, ⟨e⟩⟩
    obtain ⟨⟨⟨l⟩⟩, -, hl⟩ := sq.exists_obj_of_iso q ⟨⟨h⟩⟩ e
    exact ⟨l, schemeStack_point_eq hl⟩

/-- **A partition over integral schemes.** Flat closed immersions of stacks of relative dimension zero, such that
every geometric point of the target lies in the image of one of them and of no other, form a partition over every
integral scheme: one of them is everything and the others are empty. -/
theorem exists_part_of_geometric_points {I : Type} {Z : StackOver S₀} (X : I → StackOver S₀)
    (u : ∀ i, StackOver.Hom (X i) Z) (hu : ∀ i, HodgeAtoms.Stack.IsClosedImmersion (u i).left)
    (hf : ∀ i, IsFlatMorphismDMStacks (u i).left) (hz : ∀ i, IsPureRelativeDimensionDMStacks (u i).left 0)
    (cover : ∀ (K : Type) [Field K] [IsAlgClosed K] (z : Z.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      ∃ (i : I) (q : (X i).X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
        Nonempty (at((u i).left,(Spec (.of K))).obj q ≅ z))
    (disjoint : ∀ (K : Type) [Field K] [IsAlgClosed K] (i j : I)
      (q : (X i).X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
      (q' : (X j).X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      Nonempty (at((u i).left,(Spec (.of K))).obj q ≅ at((u j).left,(Spec (.of K))).obj q') → i = j)
    (T : Over S₀) (hT : IsIntegral T.left)
    (v : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))) Z) :
    ∃ i, (StackOver.twoFibreProductFst v (u i)).left.IsFiberwiseEquiv ∧
      ∀ j, j ≠ i → IsEmpty (StackPoints (StackOver.twoFibreProduct v (u j)).X) := by
  let v' : StackInGroupoids.Hom (schemeStack T.left) Z.X := v.left
  let K := AlgebraicClosure (T.left.residueField (genericPoint T.left))
  let h : Spec (.of K) ⟶ T.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (T.left.residueField (genericPoint T.left)) K)) ≫
      T.left.fromSpecResidueField (genericPoint T.left)
  obtain ⟨i, q, hq⟩ := cover K (at(v',(Spec (.of K))).obj ⟨⟨h⟩⟩)
  obtain ⟨V, k, hk, hk', hV⟩ := exists_flat_closed_chart (u i).left (hu i) (hf i) (hz i) v'
  obtain ⟨l, -⟩ := (hV _ h).2 ⟨q, hq⟩
  have hiso : IsIso k := isIso_of_flat_closed_of_nonempty k ⟨l default⟩
  have lift : ∀ (L : Scheme.{0}) (t : L ⟶ T.left), ∃ q : (X i).X.toSchPseudofunctor.obj ⟨op L⟩,
      Nonempty (at((u i).left,L).obj q ≅ at(v',L).obj ⟨⟨t⟩⟩) := fun L t =>
    (hV L t).1 ⟨t ≫ inv k, by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  refine ⟨i, (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun L => ?_, fun j hj => ?_⟩
  · obtain ⟨h1, h2⟩ := isClosedImmersion_fibrewise_fullyFaithful _
      (isClosedImmersion_twoFibreProductFst (u i) v (hu i)) L
    have h3 : (at((StackOver.twoFibreProductFst v (u i)).left,L)).EssSurj := ⟨fun t => by
      obtain ⟨⟨t⟩⟩ := t
      obtain ⟨q, ⟨e⟩⟩ := lift L t
      obtain ⟨a, ha, -⟩ := (twoFibreProduct_cartesian v (u i)).exists_obj_of_iso ⟨⟨t⟩⟩ q e.symm
      exact ⟨a, ha⟩⟩
    exact { }
  · refine stackPoints_isEmpty_of_not_nonempty_geometricPoint _ ?_
    rintro ⟨⟨K', p⟩⟩
    obtain ⟨θ⟩ := nonempty_iso_of_isTwoCartesian (twoFibreProduct_cartesian v (u j))
    let w := at(p,(Spec (.of K'))).obj ⟨⟨𝟙 _⟩⟩
    let e := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op (Spec (.of K'))⟩)).app w
    obtain ⟨q', ⟨e'⟩⟩ := lift _ (at((StackOver.twoFibreProductFst v (u j)).left,(Spec (.of K'))).obj w).down.as
    exact hj (disjoint K' i j q' _ ⟨e' ≪≫ e⟩).symm

end HodgeAtoms.Stack
