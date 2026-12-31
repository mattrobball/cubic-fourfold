module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«change».«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Dual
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

/-- The middle term of a short exact sequence of étale modules whose outer terms come from
bundles of constant ranks comes from a bundle whose rank is the sum. -/
theorem exists_bundle_of_shortExact {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (S : ShortComplex (DifferentialStackModules Y)) (hS : S.ShortExact)
    (E₁ E₃ : StackFiniteLocallyFreeModule Y) (a b : ℕ)
    (r₁ : ∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E₁.pullback x).rank t = a)
    (r₃ : ∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E₃.pullback x).rank t = b)
    (e₁ : EtaleOf E₁ ≅ S.X₁) (e₃ : EtaleOf E₃ ≅ S.X₃) :
    ∃ E : StackFiniteLocallyFreeModule Y,
      (∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = a + b) ∧
        Nonempty (EtaleOf E ≅ S.X₂) := by
  let c := structureSheafComparison Y
  let G := SheafOfModules.restrictScalars.{u + 1} c.inv
  have hG : (S.map G).ShortExact :=
    Stacks.SheafOfModules.ChangeOfRings.shortExact_map_restrictScalars c.inv hS
  have h₁ : EtaleModuleHasRank (S.map G).X₁ a :=
    etaleModuleHasRank_of_iso ((sheafRestrictEquiv c).unitIso.app _ ≪≫ G.mapIso e₁)
      (stackFiniteLocallyFree_toEtale_hasRank hY E₁ a r₁)
  have h₃ : EtaleModuleHasRank (S.map G).X₃ b :=
    etaleModuleHasRank_of_iso ((sheafRestrictEquiv c).unitIso.app _ ≪≫ G.mapIso e₃)
      (stackFiniteLocallyFree_toEtale_hasRank hY E₃ b r₃)
  obtain ⟨E, hE, ⟨e⟩⟩ := stackFiniteLocallyFree_ofEtale_hasRank hY (S.map G).X₂ (a + b)
    (etaleModuleHasRank_of_shortExact _ hG h₁ h₃)
  exact ⟨E, hE, ⟨(SheafOfModules.restrictScalars c.hom).mapIso e ≪≫
    (sheafRestrictEquiv c).counitIso.app S.X₂⟩⟩

/-- The localized cap of the character-weight Euler factor is multiplicative along a short exact
sequence of bundles on a Deligne-Mumford stack to which the action quotient maps. -/
theorem weightFactorCap_mul_of_shortExact (X : AffineEquivariantDMStack k r)
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (π : StackInGroupoids.Hom (Quo[X]).X Y)
    (S : ShortComplex (DifferentialStackModules Y)) (hS : S.ShortExact)
    (h₁ : FLF[S.X₁]) (h₂ : FLF[S.X₂]) (h₃ : FLF[S.X₃])
    (E₁ E₂ E₃ : StackFiniteLocallyFreeModule Y) (a n b : ℕ) (hn : n = a + b)
    (r₁ : ∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E₁.pullback x).rank t = a)
    (r₂ : ∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E₂.pullback x).rank t = n)
    (r₃ : ∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E₃.pullback x).rank t = b)
    (e₁ : EtaleOf E₁ ≅ S.X₁) (e₂ : EtaleOf E₂ ≅ S.X₂) (e₃ : EtaleOf E₃ ≅ S.X₃)
    (χ : ULift.{u} (Fin r) →₀ ℤ) :
    Eu[X, π, E₂, n, χ] = Eu[X, π, E₁, a, χ] * Eu[X, π, E₃, b, χ] := by
  subst hn
  refine localizedEquivariantChowCap_characterWeightEulerFactor_mul X _ _ _ a b
    (stackFiniteLocallyFree_pullback_rank π E₁ a r₁)
    (stackFiniteLocallyFree_pullback_rank π E₂ (a + b) r₂)
    (stackFiniteLocallyFree_pullback_rank π E₃ b r₃) (fun v c => ?_) χ
  exact exists_toEtale_shortExact_pullback_pullback _ π hY ((X.comparisons v).mixedDM c).1
    S hS h₁ h₂ h₃ E₁ E₂ E₃ e₁ e₂ e₃

/-- Let two complexes of finite locally free modules in degrees 0 and 1 be isomorphic in the
derived category, and let bundles of constant ranks realize the duals of their terms. Then the
quotient of the weight Euler factors of the terms agrees, in cross-multiplied form. -/
theorem weightFactorCap_twoTerm {B : Scheme.{u}} (X : AffineEquivariantDMStack k r)
    {Y : StackOver B} (hY : IsDeligneMumford Y.X) (gp : GeometricPoint Y.X)
    (π : StackInGroupoids.Hom (Quo[X]).X Y.X)
    (C D : CochainComplex (DifferentialStackModules Y.X) ℤ)
    [C.IsStrictlyGE 0] [C.IsStrictlyLE 1] [D.IsStrictlyGE 0] [D.IsStrictlyLE 1]
    (e : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj D)
    (hC₀ : FLF[C.X 0]) (hC₁ : FLF[C.X 1]) (hD₀ : FLF[D.X 0]) (hD₁ : FLF[D.X 1])
    (C₀ C₁ D₀ D₁ : StackFiniteLocallyFreeModule Y.X) (c₀ c₁ d₀ d₁ : ℕ)
    (rC₀ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (C₀.pullback x).rank t = c₀)
    (rC₁ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (C₁.pullback x).rank t = c₁)
    (rD₀ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (D₀.pullback x).rank t = d₀)
    (rD₁ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (D₁.pullback x).rank t = d₁)
    (eC₀ : EtaleOf C₀ ≅ (C.X 0).dual) (eC₁ : EtaleOf C₁ ≅ (C.X 1).dual)
    (eD₀ : EtaleOf D₀ ≅ (D.X 0).dual) (eD₁ : EtaleOf D₁ ≅ (D.X 1).dual)
    (χ : ULift.{u} (Fin r) →₀ ℤ) :
    Eu[X, π, C₁, c₁, χ] * Eu[X, π, D₀, d₀, χ] = Eu[X, π, D₁, d₁, χ] * Eu[X, π, C₀, c₀, χ] := by
  obtain ⟨W, p, q, i, j, hi, hj, hp, hq, -⟩ := twoTermDerivedExtension C D e
  have hW : FLF[W] :=
    isFiniteLocallyFree_of_shortExact_site.{u + 1, u + 1, u + 1} _ hp hD₀ hC₁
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
  obtain ⟨f, g, w, s⟩ := exists_shortExact_dual_of_isFiniteLocallyFree _ _ hp hD₀ hW hC₁
  obtain ⟨f', g', w', s'⟩ := exists_shortExact_dual_of_isFiniteLocallyFree _ _ hq hC₀ hW hD₁
  obtain ⟨E, hE, ⟨eE⟩⟩ := exists_bundle_of_shortExact hY _ s C₁ D₀ c₁ d₀ rC₁ rD₀ eC₁ eD₀
  obtain ⟨E', hE', ⟨eE'⟩⟩ := exists_bundle_of_shortExact hY _ s' D₁ C₀ d₁ c₀ rD₁ rC₀ eD₁ eC₀
  have hn : c₁ + d₀ = d₁ + c₀ := by
    have := Stacks.SheafOfModules.RestrictScalars.isEquivalence.{u + 1}
      (structureSheafComparison Y.X).hom
    have : (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom).Full :=
      Functor.IsEquivalence.full
    have : (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom).Faithful :=
      Functor.IsEquivalence.faithful
    exact rank_eq_of_carrierIso_of_geometricPoint hY E E'
      (etaleIso_carrierIsoVar Y hY E E' hE hE'
        ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).preimageIso
          (eE ≪≫ eE'.symm))) hE hE' gp
  exact (weightFactorCap_mul_of_shortExact X hY π _ s (dual _ hC₁) (dual _ hW) (dual _ hD₀)
      C₁ E D₀ c₁ _ d₀ rfl rC₁ hE rD₀ eC₁ eE eD₀ χ).symm.trans
    (weightFactorCap_mul_of_shortExact X hY π _ s' (dual _ hD₁) (dual _ hW) (dual _ hC₀)
      D₁ E C₀ d₁ _ c₀ hn rD₁ hE rC₀ eD₁ eE eC₀ χ)

/-- The same comparison for complexes in degrees -1 and 0. -/
theorem weightFactorCap_twoTerm_negOne {B : Scheme.{u}} (X : AffineEquivariantDMStack k r)
    {Y : StackOver B} (hY : IsDeligneMumford Y.X) (gp : GeometricPoint Y.X)
    (π : StackInGroupoids.Hom (Quo[X]).X Y.X)
    (C D : CochainComplex (DifferentialStackModules Y.X) ℤ)
    [C.IsStrictlyGE (-1)] [C.IsStrictlyLE 0] [D.IsStrictlyGE (-1)] [D.IsStrictlyLE 0]
    (e : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj D)
    (hC₁ : FLF[C.X (-1)]) (hC₀ : FLF[C.X 0]) (hD₁ : FLF[D.X (-1)]) (hD₀ : FLF[D.X 0])
    (C₁ C₀ D₁ D₀ : StackFiniteLocallyFreeModule Y.X) (c₁ c₀ d₁ d₀ : ℕ)
    (rC₁ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (C₁.pullback x).rank t = c₁)
    (rC₀ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (C₀.pullback x).rank t = c₀)
    (rD₁ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (D₁.pullback x).rank t = d₁)
    (rD₀ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (D₀.pullback x).rank t = d₀)
    (eC₁ : EtaleOf C₁ ≅ (C.X (-1)).dual) (eC₀ : EtaleOf C₀ ≅ (C.X 0).dual)
    (eD₁ : EtaleOf D₁ ≅ (D.X (-1)).dual) (eD₀ : EtaleOf D₀ ≅ (D.X 0).dual)
    (χ : ULift.{u} (Fin r) →₀ ℤ) :
    Eu[X, π, C₀, c₀, χ] * Eu[X, π, D₁, d₁, χ] = Eu[X, π, D₀, d₀, χ] * Eu[X, π, C₁, c₁, χ] := by
  have : (C⟦(-1 : ℤ)⟧).IsStrictlyGE 0 := C.isStrictlyGE_shift (-1) (-1) 0 (by omega)
  have : (C⟦(-1 : ℤ)⟧).IsStrictlyLE 1 := C.isStrictlyLE_shift 0 (-1) 1 (by omega)
  have : (D⟦(-1 : ℤ)⟧).IsStrictlyGE 0 := D.isStrictlyGE_shift (-1) (-1) 0 (by omega)
  have : (D⟦(-1 : ℤ)⟧).IsStrictlyLE 1 := D.isStrictlyLE_shift 0 (-1) 1 (by omega)
  exact weightFactorCap_twoTerm X hY gp π (C⟦(-1 : ℤ)⟧) (D⟦(-1 : ℤ)⟧)
    ((DerivedCategory.Q.commShiftIso (-1 : ℤ)).app C ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso e ≪≫
      ((DerivedCategory.Q.commShiftIso (-1 : ℤ)).app D).symm)
    hC₁ hC₀ hD₁ hD₀ C₁ C₀ D₁ D₀ c₁ c₀ d₁ d₀ rC₁ rC₀ rD₁ rD₀ eC₁ eC₀ eD₁ eD₀ χ

end HodgeAtoms.Stack
