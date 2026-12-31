module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_dual_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex.eq_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_rhom_plus_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option backward.isDefEq.respectTransparency false in
/-- Let `f : A ⟶ B` be a morphism from a perfect complex of amplitude `[-1, 0]` to a complex
with no positive cohomology which is an isomorphism on `H⁰` and an epimorphism on `H⁻¹`.  Then the
underlying abelian map of the big fppf dual of `f` is an isomorphism on `H⁰` and a monomorphism on
`H¹`. -/
theorem dualPicardCriterionDualMapCohomology
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (A : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hA : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hDM A)
    (B : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hBle : ∀ i : ℤ, 0 < i →
      IsZero ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) i).obj B))
    (f : A ⟶ B)
    (h0 : IsIso ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) 0).map f))
    (hm1 : Epi ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) (-1)).map f)) :
    letI := derived_monoidal_structure (FlatRing(site))
    let dual := DmStackDualComplex F hF hStk site hDM v
      (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site)))
    let forgetAb := SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))
    IsIso ((DerivedCategory.homologyFunctor (Sheaf FlatTopology(F, site) AddCommGrpCat.{1}) 0).map
        (forgetAb.mapDerivedCategory.map (dual.map f.op))) ∧
      Mono ((DerivedCategory.homologyFunctor (Sheaf FlatTopology(F, site) AddCommGrpCat.{1}) 1).map
        (forgetAb.mapDerivedCategory.map (dual.map f.op))) := by
  let := derived_monoidal_structure (FlatRing(site))
  let := derived_symmetric_monoidal_tensor (FlatRing(site))
  let := HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site))
  intro dual forgetAb
  have hdual : dual =
      (Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk) FlatRing(site) v).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _) :=
    DmStackDualComplex_eq_comp F hF hStk site hDM v _
  have hL := Sheaf.ringedToposTotalLeftPullback_structures EtaleRing(F, hF, hStk) FlatRing(site) v
  have hTri : ∃ _ : (Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk)
        FlatRing(site) v).CommShift ℤ,
      (Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk)
        FlatRing(site) v).IsTriangulated := hL.1
  obtain ⟨_, _⟩ := hTri
  have hLE : ∀ (n : ℤ) (X : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))), X.IsLE n →
      ((Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk)
        FlatRing(site) v).obj X).IsLE n := hL.2.1
  have hbound : ∀ (n : ℤ) (Y : DerivedCategory.{1} Modules(FlatRing(site))), Y.IsLE n →
      (((MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj (op Y)).IsGE (-n) := by
    intro n Y hY
    have h1 := dmStackDualRHomBounded (FlatRing(site)) n Y hY
    obtain ⟨e⟩ := nonempty_iso_dualHom_of_monoidalClosed
      (derivedSheafMonoidalClosed (FlatRing(site))).some
      (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site))) Y
    exact DerivedCategory.TStructure.t.isGE_of_iso e (-n)
  have hAle : ∀ i : ℤ, 0 < i →
      IsZero ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) i).obj A) :=
    fun i hi => (perfectAmplitudeComplex_qc_bounded hDM A hA).2 i (by omega) (by omega)
  rw [hdual]
  exact isIso_mono_homology_dualHom_map
    (Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk) FlatRing(site) v)
    hLE hbound forgetAb f hAle hBle h0 hm1

end HodgeAtoms
