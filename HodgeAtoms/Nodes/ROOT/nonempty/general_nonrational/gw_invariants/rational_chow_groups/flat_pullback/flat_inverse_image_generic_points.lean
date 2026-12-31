module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_point_of_scheme_specializes
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FlatCodimensionZero
import TauCeti.Topology.Sober
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.etale_chart_generic_height

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Generic points of the fibre-product chart with heights: fourth step of
`dm_stack_flat_inverse_image_chart_generic_point`. -/
@[blueprint "dm_stack_flat_inverse_image_generic_points"]
theorem flat_inverse_image_generic_points
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z)
    (U_V : Scheme.{u}) (p_V : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (sV : U_V ⟶ Spec (CommRingCat.of K))
    (hpV : IsRepresentableWith (HoldsViaSome @Etale) p_V)
    (hsV : LocallyOfFiniteType sV)
    (hVgen : ∃ y : U_V,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U_V p_V y) Set.univ)
    (U_Z : Scheme.{u}) (p_Z : StackInGroupoids.Hom (schemeStack U_Z) Z.W.toStack)
    (sZ : U_Z ⟶ Spec (CommRingCat.of K))
    (hpZ : IsRepresentableWith (HoldsViaSome @Etale) p_Z)
    (hsZ : LocallyOfFiniteType sZ)
    (hZgen : ∃ x : U_Z,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U_Z p_Z x) Set.univ)
    (r : StackInGroupoids.Hom (schemeStack U_Z)
      (twoFibreProductStack
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V))
    (g : U_Z ⟶ U_V)
    (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (_eZ : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (ClosedSubstack.liftOver Z.W V.W f (by
        intro T w
        exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ p_Z)
    (_eV : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (ClosedSubstack.liftOver Z.W V.W f (by
        intro T w
        exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ schemeStackMap g)
    (hFlat : Flat g) (hPure : TauCeti.AlgebraicGeometry.PureRelativeDimension n g)
    (heq : g ≫ sV = sZ) :
    ∃ (y : U_V) (x : U_Z), g x = y ∧
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U_V p_V y) Set.univ ∧
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U_Z p_Z x) Set.univ ∧
      (∀ x' : U_Z, g x' = g x → x' ⤳ x → x' = x) ∧
      Order.height y = (Int.toNat k : ℕ∞) ∧
      (Order.height x : WithBot ℕ∞) ≤ Z.dimension := by
  classical
  obtain ⟨x0, hx0⟩ := hZgen
  have hx0' : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (StackPoints.ofScheme p_Z x0) Set.univ := by
    simpa [dmFiniteTypeProperStacks_pointOfScheme] using hx0
  have hx0'' : @IsGenericPoint _ (StackPoints.instTopologicalSpace Z.W.toStack)
      (StackPoints.ofScheme p_Z x0) Set.univ := hx0'
  -- A point of an etale chart over the generic point of the substack is generic in the chart.
  have hA : x0 ∈ genericPoints U_Z := by
    have hZstack : IsDeligneMumford (Z.W.toStackOver X).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (Z.W.toStackOver X) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z.W.toStackOver X) :=
      closedSubstack_inherits_stack_properties X Z
    apply TauCeti.mem_genericPoints_iff.mpr
    intro z hz
    have himg : StackPoints.ofScheme p_Z z ⤳ StackPoints.ofScheme p_Z x0 :=
      stackPoint_ofScheme_specializes p_Z hz
    have hηcl : closure ({StackPoints.ofScheme p_Z x0} :
        Set (StackPoints Z.W.toStack)) = Set.univ := hx0''
    have hξgen : IsGenericPoint (StackPoints.ofScheme p_Z z) Set.univ := by
      show closure ({StackPoints.ofScheme p_Z z} : Set (StackPoints Z.W.toStack)) = Set.univ
      apply Set.eq_univ_of_forall
      intro w
      have hsub : closure ({StackPoints.ofScheme p_Z x0} :
          Set (StackPoints Z.W.toStack)) ⊆
          closure ({StackPoints.ofScheme p_Z z} : Set (StackPoints Z.W.toStack)) :=
        closure_minimal (Set.singleton_subset_iff.mpr
          (specializes_iff_mem_closure.mp himg)) isClosed_closure
      rw [hηcl] at hsub
      exact hsub (Set.mem_univ w)
    have hgen_eq : StackPoints.ofScheme p_Z z = StackPoints.ofScheme p_Z x0 :=
      stackPoints_generic_eq_qs_base (Z.W.toStackOver X) hZstack _ _ hξgen hx0''
    exact etaleChart_eq_of_specializes_of_map_eq (Z.W.toStackOver X) hZstack p_Z hpZ z x0 hz
      hgen_eq
  haveI : Flat g := hFlat
  have hygenU : g x0 ∈ genericPoints U_V :=
    Stacks.AlgebraicGeometry.mem_genericPoints_of_flat g hA
  -- A generic point of the chart has no proper generization, in particular in its fibre.
  have hmax : ∀ x' : U_Z, g x' = g x0 → x' ⤳ x0 → x' = x0 := by
    intro x' _ hsp
    exact (TauCeti.mem_genericPoints_iff.mp hA) x' hsp
  -- A generic point of an etale chart maps to the generic point of the substack.
  have hB : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      (StackPoints.ofScheme p_V (g x0)) Set.univ := by
    have hVstack : IsDeligneMumford (V.W.toStackOver Y).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver Y) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver Y) :=
      closedSubstack_inherits_stack_properties Y V
    have hmaxV : ∀ ξ : StackPoints V.W.toStack,
        ξ ⤳ StackPoints.ofScheme p_V (g x0) → ξ = StackPoints.ofScheme p_V (g x0) := by
      intro ξ hξ
      obtain ⟨y', hy'y, hy'eq⟩ := etaleChart_lift_generization (V.W.toStackOver Y) hVstack
        p_V hpV (g x0) ξ hξ
      have hy'y' : y' = g x0 := (TauCeti.mem_genericPoints_iff.mp hygenU) y' hy'y
      rw [hy'y'] at hy'eq
      exact hy'eq.symm
    haveI : QuasiSober (StackPoints V.W.toStack) :=
      stackPoints_quasiSober (V.W.toStackOver Y) hVstack
    haveI : IrreducibleSpace (StackPoints V.W.toStack) := V.irreducible
    have hγ : IsGenericPoint (genericPoint (StackPoints V.W.toStack)) Set.univ :=
      genericPoint_spec _
    have hγη : genericPoint (StackPoints V.W.toStack) = StackPoints.ofScheme p_V (g x0) :=
      hmaxV _ (hγ.specializes (Set.mem_univ _))
    rw [hγη] at hγ
    exact hγ
  -- Etale charts preserve height at points over the generic point, and the height of a
  -- generic point of an integral closed substack is its dimension.
  have hC_V : (Order.height (g x0) : WithBot ℕ∞) = V.dimension :=
    etaleChart_generic_height K V U_V p_V sV hpV hsV (g x0) hB
  have hC_Z : (Order.height x0 : WithBot ℕ∞) = Z.dimension :=
    etaleChart_generic_height K Z U_Z p_Z sZ hpZ hsZ x0 hx0'
  have hheighty : Order.height (g x0) = (Int.toNat k : ℕ∞) := by
    have h := hC_V.trans hV
    exact WithBot.coe_injective h
  exact ⟨g x0, x0, rfl, by
    rw [dmFiniteTypeProperStacks_pointOfScheme]
    exact hB, hx0, hmax, hheighty, hC_Z.le⟩

end HodgeAtoms.Stack
