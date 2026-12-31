module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.compatible_dense_affine_opens
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.reduced_image_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_component_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finsupp_linear_map_surjective_from_generator_scalars

/-! # Proper push-forward along a finite surjective scheme cover over a field -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The stack over `B` of a scheme over `B`. -/
local notation "stackOf" Z => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

/-- A finite surjective scheme cover is representable by finite maps of schemes. -/
theorem finiteSurjectiveCover_representable {B : Scheme.{u}} {X : StackOver B} {Z : Over B}
    {p : StackOver.Hom (stackOf Z) X} (h : IsFiniteSurjectiveSchemeCoverDMStack X Z p) :
    IsRepresentableWith
      (fun {Y : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Y ⟶ yoneda.obj T) =>
        ∃ (S : Scheme.{u}) (e : yoneda.obj S ≅ Y), IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left :=
  ⟨h.2.2.2.2.2.2.1.1, h.2.2.2.2.2.2.1.2.1, fun T t =>
    let ⟨R, hR⟩ := h.2.2.2.2.2.2.1.2.2 T t
    ⟨R, hR.2⟩⟩

/-- A finite surjective scheme cover is proper. -/
theorem finiteSurjectiveCover_isProper {B : Scheme.{u}} {X : StackOver B} {Z : Over B}
    {p : StackOver.Hom (stackOf Z) X} (h : IsFiniteSurjectiveSchemeCoverDMStack X Z p)
    (hZ : IsSeparatedDMFiniteType (stackOf Z)) (hX : IsSeparatedDMFiniteType X) :
    IsProperMorphismDMStacks hZ hX p :=
  have hp := finiteSurjectiveCover_representable h
  ⟨isProperMorphismDMStacks_of_representable_finite_qc hZ hX p hp,
    isProperMorphismDMStacks_of_representable_finite_lft hZ hX p hp,
    isProperMorphismDMStacks_of_representable_finite_separated hZ hX p hp,
    isProperMorphismDMStacks_of_representable_finite_closed hZ hX p hp⟩

/-- Over a field, every integral closed substack of dimension `k` is, up to a nonzero rational
factor, the push-forward of an integral closed substack of a finite surjective scheme cover. -/
theorem finiteSurjectiveCover_generatorLift {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (Z : Over (Spec (CommRingCat.of K))) (p : StackOver.Hom (stackOf Z) X)
    (hcover : IsFiniteSurjectiveSchemeCoverDMStack X Z p)
    (hZ : IsSeparatedDMFiniteType (stackOf Z)) (hp : IsProperMorphismDMStacks hZ hX p) (k : ℤ)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) :
    ∃ (D : {D : IntegralClosedSubstack (stackOf Z) //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) (c : ℚ),
      c ≠ 0 ∧ cyclePushforward hZ hX p hp k (Finsupp.single D (1 : ℚ)) =
        c • Finsupp.single W (1 : ℚ) := by
  classical
  obtain ⟨Wst, hWdim, hW0⟩ := W
  obtain ⟨D, r, hDdim, hrcomm, hrdense⟩ := finiteCover_componentLift X hX Z p hcover hZ hp Wst
  obtain ⟨V, r', d', hprop', hiso', hdense', hdeg, hval, _hzero⟩ :=
    cyclePushforward_single_spec hZ hX p hp k ⟨D, hDdim.trans hWdim, hW0⟩
  obtain ⟨hiso⟩ := hiso'
  obtain ⟨hrcom⟩ := hrcomm
  have hVW : Wst = V :=
    (reducedImage_unique D V Wst r' r ⟨hiso.trans hrcom.symm⟩ hdense' hrdense).symm
  subst hVW
  have hdeg' : HasCoarseDegree D Wst r' d' := hdeg
  obtain ⟨A, Bq, g, hAi, hBi, hgd, f₀, jA, jB, hfd, hmod, haf₀, hne₀, haf₁, hne₁, hoa, hda,
    hob, hdb, hsq, hfin⟩ := compatibleDenseAffineOpens D Wst r' hprop' hdense'
  let : Algebra Bq.functionField A.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  have hfin' : FiniteDimensional Bq.functionField A.functionField := hfin hDdim
  have hCDdeg : HasCoarseDegree D Wst r' (Module.finrank Bq.functionField A.functionField) :=
    ⟨A, Bq, g, hAi, hBi, hgd, f₀, jA, jB, hfd, hmod, haf₀, hne₀, haf₁, hne₁, hoa, hda, hob,
      hdb, hsq, rfl⟩
  have hfr0 : Module.finrank Bq.functionField A.functionField ≠ 0 :=
    ne_of_gt (Module.finrank_pos (R := Bq.functionField) (M := A.functionField))
  have hd_eq : d' = Module.finrank Bq.functionField A.functionField :=
    (HasCoarseDegree.unique ⟨Iso.refl _⟩ hCDdeg hdeg').symm
  refine ⟨⟨D, hDdim.trans hWdim, hW0⟩,
    (d' : ℚ) * (genericStabilizerOrder X Wst : ℚ) / (genericStabilizerOrder (stackOf Z) D : ℚ),
    ?_, ?_⟩
  · rw [hd_eq]
    exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hfr0)
        (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (genericStabilizerOrder_pos X Wst))))
      (Nat.cast_ne_zero.mpr
        (Nat.pos_iff_ne_zero.mp (genericStabilizerOrder_pos (stackOf Z) D)))
  · rw [hval ⟨hWdim, hW0⟩, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Over a field, proper push-forward of rational Chow classes along a finite surjective scheme
cover is surjective. -/
theorem chowProperPushforward_surjective_of_finiteSurjectiveCover {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (Z : Over (Spec (CommRingCat.of K))) (p : StackOver.Hom (stackOf Z) X)
    (hcover : IsFiniteSurjectiveSchemeCoverDMStack X Z p)
    (hZ : IsSeparatedDMFiniteType (stackOf Z)) (hp : IsProperMorphismDMStacks hZ hX p) (k : ℤ) :
    Function.Surjective (chowProperPushforward K k hZ hX p hp) := by
  intro y
  obtain ⟨y', rfl⟩ := (rationalChowQuotientComparison X hX k).exists.choose.surjective y
  obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ y'
  obtain ⟨α, rfl⟩ := finsuppLinearMap_surjective_from_generator_scalars
    (cyclePushforward hZ hX p hp k)
    (fun W => finiteSurjectiveCover_generatorLift hX Z p hcover hZ hp k W) β
  exact ⟨_, chowProperPushforward_cycleClass hZ hX p hp k α⟩

end HodgeAtoms.Stack
