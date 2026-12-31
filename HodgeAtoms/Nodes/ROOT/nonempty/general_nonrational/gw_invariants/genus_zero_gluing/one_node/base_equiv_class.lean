module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base
import HodgeAtoms.Nodes.Concepts.relative_perfect_obstruction_theory_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.is_two_cartesian_with_cell_of_is_fiberwise_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.fiberwise_equiv_preserves_dimension_at
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition.dimension_independence
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.theta_trace_pair
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.inverse_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- **The virtual class depends only on the complex and on the base up to equivalence.** Two obstruction
theories of `X` over equivalent smooth stacks `B` and `B'`, with isomorphic complexes, have the same
Behrend–Fantechi class. -/
theorem behrendFantechiVirtualClass_eq_of_baseEquiv {K : Type} [Field K]
    {X B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (hB' : SmoothAlgebraicStackOfDimension B' b') (p : StackOver.Hom X B) (p' : StackOver.Hom X B')
    (w : StackOver.Hom B B') (hw : w.left.IsFiberwiseEquiv)
    (cell : Nonempty (Cell(X.X, B'.X; p.left.vcomp w.left, p'.left)))
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) p.left hX.1 hB.1)
    (E' : RelativePerfectObstructionTheory (X := X.X) (Y := B'.X) p'.left hX.1 hB'.1)
    (W : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (W' : BehrendFantechiConeWitness (E := E') hX hB' p' s₁ s₀)
    (θ : Nonempty (@Iso (DerivedCategory.{1} (DifferentialStackModules X.X)) inferInstance
      (DerivedCategory.Q.obj E.resolution) (DerivedCategory.Q.obj E'.resolution))) {m : ℤ}
    (hd : b + (r₀ : ℤ) - r₁ = m) (hd' : b' + (s₀ : ℤ) - s₁ = m) :
    rationalChowReindex hd (behrendFantechiVirtualClass hX hB p E W) =
      rationalChowReindex hd' (behrendFantechiVirtualClass hX hB' p' E' W') := by

  by_cases hne : Nonempty (GeometricPoint X.X)
  · -- dimension equality
    have hb : b = b' := by
      obtain ⟨y⟩ := nonempty_geometricPoint_of_hom p'.left hne
      exact hasDimensionAt_unique hB'.1
        (hasDimensionAt_of_isFiberwiseEquiv w hw hB.2.2 y) (hB'.2.2 y)
    subst hb
    -- the cell in the form needed below
    obtain ⟨c⟩ := cell
    have ecell : (((𝟙 X.X : StackInGroupoids.Hom X.X X.X) ≫ p'.left : X.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor) ≅ p.left ≫ w.left) :=
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p'.left) ≪≫ c.symm
    -- cartesian square over p' and w
    obtain ⟨sq, apex, first, second, comm⟩ :=
      (HodgeAtoms.isTwoCartesianWithCell_of_isFiberwiseEquiv (i := p'.left) (f := w.left)
        (g := (𝟙 X.X : StackInGroupoids.Hom X.X X.X)) (i' := p.left) (c := ecell)
        (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id X.X) hw).exists_square
    -- pull E' back along w to a theory over p
    obtain ⟨Ê, hpres, compat, hranks⟩ := E'.exists_compatibleBaseChange (hX' := hX.1) (hB' := hB.1)
      (𝟙 X.X : StackInGroupoids.Hom X.X X.X) w.left ecell sq apex first second comm
      (RelativeDmCotangentPresentation.ofSmoothAtlas hX.1 hB.1 hB.1.nonempty_smoothAtlas.some)
    have hrÊ : Ê.HasRanks s₁ s₀ := hranks s₁ s₀ W'.geometry.ranks
    obtain ⟨Ŵ⟩ := relativeBehrendFantechiConePresentation hX hB p Ê
      (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hX hB p Ê hrÊ)
    -- etale comparison: class of E' equals class of Ê
    have het := behrendFantechiVirtualClass_etaleRelativeBase hX hB' hB p' p w ecell
      (isRepresentableEtale_of_isFiberwiseEquiv w.left hw) E' Ê compat W' Ŵ
    -- resolution iso for Ê vs E
    obtain ⟨θE'⟩ := θ
    obtain ⟨compIso, -⟩ := compat
    have hθid : ∀ T : LocallyDiscrete AlgebraicGeometry.Scheme.{0}ᵒᵖ,
        (((𝟙 X.X : StackInGroupoids.Hom X.X X.X).app T).toFunctor).IsEquivalence := by
      intro T
      obtain ⟨⟨S⟩⟩ := T
      exact (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
        (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id X.X) S
    obtain ⟨θinv, ⟨hinv1⟩, ⟨hinv2⟩⟩ := nonempty_dmStackDerivedPullback_inverse hX.1
      (𝟙 X.X : StackInGroupoids.Hom X.X X.X) hθid
    obtain ⟨hcomp⟩ := nonempty_dmStackDerivedPullback_comp_iso θinv
      (𝟙 X.X : StackInGroupoids.Hom X.X X.X)
      ((𝟙 X.X : StackInGroupoids.Hom X.X X.X).vcomp θinv) rfl hX.1 hX.1 hX.1
    have hFv : dmStackDerivedPullback
        ((𝟙 X.X : StackInGroupoids.Hom X.X X.X).vcomp θinv) hX.1 hX.1 ≅
        dmStackDerivedPullback θinv hX.1 hX.1 :=
      dmEtaleDerivedTwoMorphism hX.1 hX.1
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) θinv)
    have hF0 : dmStackDerivedPullback θinv hX.1 hX.1 ≅ 𝟭 _ := (hcomp ≪≫ hFv).symm ≪≫ hinv2
    have idIso : (dmStackDerivedPullback (𝟙 X.X : StackInGroupoids.Hom X.X X.X) hX.1 hX.1).obj
        (DerivedCategory.Q.obj E'.resolution) ≅ DerivedCategory.Q.obj E'.resolution :=
      hF0.symm.app _ ≪≫ hinv1.app _
    have θÊ : DerivedCategory.Q.obj Ê.resolution ≅ DerivedCategory.Q.obj E.resolution :=
      compIso.symm ≪≫ idIso ≪≫ θE'.symm
    have hd_eq : b + (s₀ : ℤ) - s₁ = b + (r₀ : ℤ) - r₁ := by omega
    have harrows := behrendFantechiVirtualClass_eq_of_arrows hX hB p E Ê W Ŵ θÊ hd_eq
    rw [← harrows, ← het]
    exact (rationalChowReindex_trans _ _ _).trans (rationalChowReindex_eq_proof _ _ _)
  · have := stackPoints_isEmpty_of_not_nonempty_geometricPoint X.X hne
    have := rationalChowGroup_subsingleton_of_isEmpty X.X m
    exact Subsingleton.elim _ _

end HodgeAtoms.Stack
