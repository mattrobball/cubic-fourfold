module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_fibre_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_fibre_flat_pure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_generic_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.Algebra.UniformMulAction

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Etale charts of a flat inverse-image component with a flat pure-relative-dimension
morphism between them and a maximal point over a point of height `k`. -/
@[blueprint "dm_stack_flat_inverse_image_chart_generic_point"]
theorem flat_inverse_image_chart_generic_point
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z) :
    ∃ (U_V : Scheme.{u}) (p_V : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p_V ∧
      ∃ (U_Z : Scheme.{u}) (p_Z : StackInGroupoids.Hom (schemeStack U_Z) Z.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) p_Z ∧
        ∃ (sV : U_V ⟶ Spec (CommRingCat.of K)) (sZ : U_Z ⟶ Spec (CommRingCat.of K)),
          LocallyOfFiniteType sV ∧ LocallyOfFiniteType sZ ∧
          ∃ (r : StackInGroupoids.Hom (schemeStack U_Z)
              (twoFibreProductStack
                (ClosedSubstack.liftOver Z.W V.W f (by
                  intro T w
                  exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V))
            (g : U_Z ⟶ U_V),
              IsRepresentableWith (HoldsViaSome @Etale) r ∧
              (∃ (_eZ : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
                (ClosedSubstack.liftOver Z.W V.W f (by
                  intro T w
                  exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ p_Z)
                (_eV : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
                (ClosedSubstack.liftOver Z.W V.W f (by
                  intro T w
                  exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ schemeStackMap g),
                Flat g ∧ TauCeti.AlgebraicGeometry.PureRelativeDimension n g ∧
              g ≫ sV = sZ ∧
              ∃ (y : U_V) (x : U_Z), g x = y ∧
                @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
                  (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U_V p_V y) Set.univ ∧
                @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
                  (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U_Z p_Z x) Set.univ ∧
                (∀ x' : U_Z, g x' = g x → x' ⤳ x → x' = x) ∧
                Order.height y = (Int.toNat k : ℕ∞) ∧
                (Order.height x : WithBot ℕ∞) ≤ Z.dimension) := by
  obtain ⟨U_V_over, p_V_over, -, hsV, hpV, hpV_surj⟩ :=
    exists_affine_etale_atlas (V.W.toStackOver Y)
      (closedSubstack_is_delignemumford Y V) (closedSubstack_is_finite_type Y V)
  let U_V : Scheme.{u} := U_V_over.left
  let sV : U_V ⟶ Spec (CommRingCat.of K) := U_V_over.hom
  let p_V : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack := p_V_over.left
  have hpV_smooth : IsRepresentableWith (HoldsViaSome @Smooth) p_V := by
    refine ⟨hpV.1, hpV.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hpV.2.2 T t
    exact ⟨R, π, @Etale.instSmooth _ _ _ hπ⟩
  let A_V : SmoothAtlas V.W.toStack.toSchPseudofunctor :=
    { U := U_V, map := p_V, isSmooth := hpV_smooth, isSurjective := hpV_surj }
  have hsurjV : Function.Surjective
      (fun y : U_V => dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U_V p_V y) :=
    smoothAtlas_pointOfScheme_surjective V.W.toStack A_V
  obtain ⟨η, hη⟩ := integral_points_generic V
  obtain ⟨y, hy⟩ := hsurjV η
  have hVgen : ∃ y : U_V,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U_V p_V y) Set.univ :=
    ⟨y, by rw [show dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U_V p_V y = η from hy]; exact hη⟩
  obtain ⟨U_Z, p_Z, hpZ, sZ, hsZ, r, g, hr, eZ, eV, hFlat, heq, hxGenZ⟩ :=
    flat_inverse_image_fibre_chart K hX hY f hf n hn k V hV hk Z hZ U_V p_V sV hpV hsV hVgen
  obtain hPure :=
    flat_inverse_image_fibre_flat_pure K hX hY f hf n hn k V hV hk Z hZ
      U_V p_V sV U_Z p_Z sZ r g hr eZ eV heq hFlat
  obtain ⟨y, x, hgy, hyGen, hxGen, hmax, hheight, hdim⟩ :=
    flat_inverse_image_generic_points K hX hY f hf n hn k V hV hk Z hZ
      U_V p_V sV hpV hsV hVgen U_Z p_Z sZ hpZ hsZ hxGenZ r g hr eZ eV hFlat hPure heq
  exact ⟨U_V, p_V, hpV, U_Z, p_Z, hpZ, sV, sZ, hsV, hsZ, r, g, hr, eZ, eV,
    hFlat, hPure, heq, y, x, hgy, hyGen, hxGen, hmax, hheight, hdim⟩

end HodgeAtoms.Stack
