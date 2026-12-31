module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_finite_locally_free_push_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.boundary_virtual_compatibility.finite_representable_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Cancel the right-hand square of a pasted diagram: if `A` is the base change of `g` along
`b` and `V` is the base change of `g` along a map isomorphic to `t ≫ b`, then `V` is the base
change of `A ⟶ C` along `t`, with an isomorphism between the two maps `V ⟶ B`. -/
theorem exists_isTwoCartesian_of_paste {A B C D U V : StackInGroupoids.{u}}
    {a : StackInGroupoids.Hom A B} {q : StackInGroupoids.Hom A C}
    {g : StackInGroupoids.Hom B D} {b : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian a q g b)
    {v : StackInGroupoids.Hom V B} {l : StackInGroupoids.Hom V U}
    {t : StackInGroupoids.Hom U C} {c : StackInGroupoids.Hom U D}
    (e : @Iso (U.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (t.vcomp b) c)
    (h' : IsTwoCartesian v l g c) :
    ∃ w : StackInGroupoids.Hom V A, IsTwoCartesian w l q t ∧
      Nonempty (@Iso (V.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (w.vcomp a) v) := by
  let W : StackInGroupoids.{u} := twoFibreProductStack q t
  let p : StackInGroupoids.Hom W A := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t
  let r : StackInGroupoids.Hom W U := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t
  have hs : IsTwoCartesian p r q t := stackTwoFibreProductCartesianCell_isTwoCartesian q t
  have ho : IsTwoCartesian (p.vcomp a) r g c :=
    isTwoCartesian_of_iso_bottom e (isTwoCartesian_paste_left h hs rfl rfl)
  obtain ⟨k, hk, ⟨i, hi⟩, j, hj⟩ := exists_apex_equivalence_both_edges h' ho
  obtain ⟨i'⟩ := nonempty_iso_of_modification_isIso i hi
  obtain ⟨j'⟩ := nonempty_iso_of_modification_isIso j hj
  have h1 := isTwoCartesian_vcomp_fiberwiseEquiv
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff k).mpr fun T => hk (op T)) hs
  refine ⟨k.vcomp p, isTwoCartesian_swap
    (isTwoCartesian_of_iso_top_bot i' (Iso.refl _) (isTwoCartesian_swap h1)), ⟨?_⟩⟩
  exact Bicategory.associator (B := SchPseudofunctor.{u}) k p a ≪≫ j'

/-- Flat pullback of rational Chow classes along a base change of a finite locally free
morphism of schemes of constant positive degree is injective: pushing forward again multiplies
by the degree. -/
theorem flatPullback_injective_of_finiteLocallyFree_square {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom X Y) {X₀ Y₀ : Scheme.{u}} (g : X₀ ⟶ Y₀) [IsFinite g] [Flat g] {d : ℕ}
    (hd : 0 < d) (hg : Stacks.Morphisms.IsFiniteLocallyFreeOfRank g d)
    (a : StackInGroupoids.Hom X.X (schemeStack X₀))
    (b : StackInGroupoids.Hom Y.X (schemeStack Y₀))
    (hsq : IsTwoCartesian a q.left (schemeStackMap g) b) :
    ∃ (hq : IsFlatMorphismDMStacks q.left) (hn : IsPureRelativeDimensionDMStacks q.left 0),
      ∀ k : ℤ, Function.Injective (rationalChowFlatPullback hX hY q hq 0 hn k) := by
  obtain ⟨hq, hn⟩ := isFlat_and_pure_of_isTwoCartesian_left hsq
    (schemeStackMap_isFlatMorphismDMStacks (φ := g))
    (schemeStackMap_isPureRelativeDimensionDMStacks (φ := g) (n := 0))
  have hr : IsRepresentableWith (HoldsViaSome @IsFinite) q.left :=
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hsq)
      (schemeMap_isRepresentableWith (P := @IsFinite) g inferInstance)
  have hp := isProperMorphismDMStacks_of_holdsViaSome_isFinite hX hY q hr
  have hfin : ∀ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) Y.X),
      ∃ (V : Scheme.{u}) (f : V ⟶ U) (qV : StackInGroupoids.Hom (schemeStack V) X.X),
        Stacks.Morphisms.IsFiniteLocallyFreeOfRank f d ∧
        IsTwoCartesian qV (schemeStackMap f) q.left t := by
    intro U t
    let φ : U ⟶ Y₀ := yoneda.preimage
      (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj Y₀) (t.vcomp b))
    have hφ : schemeStackMap φ = t.vcomp b := schemeStackMap_preimage_homOfStrongTrans _
    have hc := schemePullbackIsTwoCartesian (IsPullback.of_hasPullback g φ)
    obtain ⟨w, hw, _⟩ := exists_isTwoCartesian_of_paste hsq (eqToIso hφ.symm) hc
    exact ⟨Limits.pullback g φ, Limits.pullback.snd g φ, w,
      Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback
        (IsPullback.of_hasPullback g φ), hw⟩
  refine ⟨hq, hn, fun k => ?_⟩
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have h := chowProperPushforward_flatPullback_of_finiteLocallyFree hX hY q hp hq hn d hfin k x
  rw [hx, map_zero, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr hd.ne')

end HodgeAtoms.Stack
