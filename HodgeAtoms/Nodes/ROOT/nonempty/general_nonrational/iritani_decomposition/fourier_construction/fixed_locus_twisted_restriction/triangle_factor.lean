module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor.whitney.two_term
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension.of_triangle
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.foundations
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor.whitney.factor
import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor.whitney.pullback
import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor.whitney.dual_exact
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.derived_extension
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.presentation_lemmas
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.extension_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.finite_frames
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.connected_realization
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Eu[" X ", " π ", " E ", " n ", " χ "]" =>
  localizedEquivariantChowCap X
    (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π E) n χ)

open CategoryTheory.Pretriangulated

/-- Adding a bundle in degree zero by a cone extends the negative term.
The character cap of its dual therefore picks up exactly one Euler factor. -/
theorem weightFactorCap_of_triangle {B : Scheme.{u}} (X : AffineEquivariantDMStack k r)
    {Y : StackOver B} (hY : IsDeligneMumford Y.X)
    (π : StackInGroupoids.Hom (Quo[X]).X Y.X)
    {C : CochainComplex (DifferentialStackModules Y.X) ℤ}
    [C.IsStrictlyGE (-1)] [C.IsStrictlyLE 0]
    {P : DifferentialStackModules Y.X} {A M : DerivedCategory (DifferentialStackModules Y.X)}
    (cmp : A ≅ DerivedCategory.Q.obj C)
    {δ : (DerivedCategory.singleFunctor _ 0).obj P ⟶ A} {j : A ⟶ M}
    {d : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj P)⟦(1 : ℤ)⟧}
    (triangle : Triangle.mk δ j d ∈ distTriang _)
    (hC₁ : FLF[C.X (-1)]) (hC₀ : FLF[C.X 0]) (hP : FLF[P])
    (C₁ V : StackFiniteLocallyFreeModule Y.X) (c₁ v : ℕ)
    (rC₁ : ∀ x, ∀ t : x.base, (C₁.pullback x).rank t = c₁)
    (rV : ∀ x, ∀ t : x.base, (V.pullback x).rank t = v)
    (eC₁ : EtaleOf C₁ ≅ (C.X (-1)).dual) (eV : EtaleOf V ≅ P.dual)
    (χ : ULift.{u} (Fin r) →₀ ℤ) :
    ∃ (T : CochainComplex (DifferentialStackModules Y.X) ℤ)
      (_ : DerivedCategory.Q.obj T ≅ M) (_ : C.X 0 ≅ T.X 0)
      (W : StackFiniteLocallyFreeModule Y.X),
      T.IsStrictlyGE (-1) ∧ T.IsStrictlyLE 0 ∧ FLF[T.X (-1)] ∧ FLF[T.X 0] ∧
      (∀ x, ∀ t : x.base, (W.pullback x).rank t = v + c₁) ∧
      Nonempty (EtaleOf W ≅ (T.X (-1)).dual) ∧
      Eu[X, π, W, v + c₁, χ] = Eu[X, π, V, v, χ] * Eu[X, π, C₁, c₁, χ] := by
  obtain ⟨T, θ, f, g, w, hlo, hhi, -, h0, h⟩ :=
    exists_twoTerm_of_triangle (by infer_instance) (by infer_instance) cmp δ j d triangle
  have hT : FLF[T.X (-1)] :=
    isFiniteLocallyFree_of_shortExact_site.{u + 1, u + 1, u + 1} _ h hC₁ hP
  have dual (M : DifferentialStackModules Y.X) (hM : FLF[M]) : FLF[M.dual] := by
    have := etaleSite_hasPullbacks Y.X.toSchPseudofunctor
    have : M.IsLocallyFree := hM.1
    have : M.IsFinitePresentation := hM.2
    have : ∀ A : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor,
        HasSheafify ((etaleTopology Y.X.toSchPseudofunctor).over A) AddCommGrpCat.{u + 1} :=
      fun A => by infer_instance
    have : ∀ A : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor,
        ((etaleTopology Y.X.toSchPseudofunctor).over A).WEqualsLocallyBijective
          AddCommGrpCat.{u + 1} := fun A => by infer_instance
    have : ∀ (A : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor) (V : Over A),
        HasSheafify (((etaleTopology Y.X.toSchPseudofunctor).over A).over V)
          AddCommGrpCat.{u + 1} :=
      fun A V => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
    have : ∀ (A : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor) (V : Over A),
        (((etaleTopology Y.X.toSchPseudofunctor).over A).over V).WEqualsLocallyBijective
          AddCommGrpCat.{u + 1} := fun A V => by infer_instance
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit M
  obtain ⟨a, b, z, hs⟩ := exists_shortExact_dual_of_isFiniteLocallyFree _ _ h hC₁ hT hP
  obtain ⟨W, hW, ⟨eW⟩⟩ := exists_bundle_of_shortExact hY _ hs V C₁ v c₁ rV rC₁ eV eC₁
  refine ⟨T, θ, asIso (f.f 0), W, hlo, hhi, hT, ?_, hW, ⟨eW⟩, ?_⟩
  · exact (SheafOfModules.isFiniteLocallyFree.{u + 1, u + 1, u + 1} (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))).prop_of_iso (asIso (f.f 0)) hC₀
  · exact weightFactorCap_mul_of_shortExact X hY π _ hs (dual _ hP) (dual _ hT)
      (dual _ hC₁) V W C₁ v _ c₁ rfl rV hW rC₁ eV eW eC₁ χ

end HodgeAtoms.Stack
