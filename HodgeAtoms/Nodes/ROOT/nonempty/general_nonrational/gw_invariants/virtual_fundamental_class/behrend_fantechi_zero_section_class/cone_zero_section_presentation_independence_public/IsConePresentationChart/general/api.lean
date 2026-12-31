module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_sheaf_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_dual_after_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_dual_total_left_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.pullback_sheaf_cochain_dual_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open Pseudofunctor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open Opposite MonoidalCategory MonoidalClosed Pseudofunctor.CoGrothendieck
attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

section
variable {S : Scheme.{0}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
  {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {hStk : F.IsStack (Scheme.fppfTopology.over S)}
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

local notation "Xₛ" => StackOver.ofSlice F hF hStk
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (Xₛ).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => site.structureSheafAsSmall.{0, 1, 1}
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology

set_option backward.isDefEq.respectTransparency false in
/-- The signed dual of a global two-term presentation is realized by the big flat pullback
of the signed dual complex: the derived dual of the presented object equals the localization
of the two-term complex formed from the pulled-back transposed differential. -/
theorem exists_derivedDual_realization
    [GrothendieckTopology.HasSheafCompose J𝒻 (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify J𝒻 AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻 AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf Rₑ))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻))]
    (hDM : IsDeligneMumford (Xₛ).X)
    (v : Sheaf.RingedToposMorphism Rₑ R𝒻)
    (E : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ)))
    (P : GlobalTwoTermPresentation (Xₛ).X hDM E) :
    let pull := Sheaf.modulePullback Rₑ R𝒻 v
    let dualDifferential :=
      (MonoidalClosed.pre P.differential).app (SheafOfModules.unit (ringCatSheaf Rₑ))
    Nonempty (DerivedCategory.Q.obj
        ((cochainDoubleFunctor _ 0).obj (Arrow.mk (pull.map dualDifferential))) ≅
      (DmStackDualComplex F hF hStk site hDM v
        (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj
        (op (DerivedCategory.Q.obj
          (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
            P.differential (by decide))))) := by
  classical
  intro pull dualDifferential
  let A := SheafOfModules.{1} (ringCatSheaf Rₑ)
  let B := SheafOfModules.{1} (ringCatSheaf R𝒻)
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure Rₑ
  letI : MonoidalCategory (DerivedCategory B) := derived_monoidal_structure R𝒻
  letI : MonoidalClosed (DerivedCategory A) := HodgeAtoms.derivedSheafMonoidalClosedData Rₑ
  letI : MonoidalClosed (DerivedCategory B) := HodgeAtoms.derivedSheafMonoidalClosedData R𝒻
  letI : (pull).Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso Rₑ R𝒻 v).choose
  letI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject (Xₛ).X.toSchPseudofunctor) :=
    HodgeAtoms.Stack.etaleSite_hasPullbacks (Xₛ).X.toSchPseudofunctor
  let hrel : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  let Kc := HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
    P.differential hrel
  have hzero : ∀ i : ℤ, i < -1 ∨ 0 < i → IsZero (Kc.X i) := fun i hi =>
    HomologicalComplex.isZero_double_X P.differential hrel i (by omega) (by omega)
  have hfree : ∀ i : ℤ, -1 ≤ i → i ≤ 0 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf Rₑ) (Kc.X i) := by
    intro i h1 h2
    have hi : i = -1 ∨ i = 0 := by omega
    rcases hi with rfl | rfl
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf Rₑ)).prop_of_iso
        (HomologicalComplex.doubleXIso₀ P.differential hrel).symm P.neg_locallyFree
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf Rₑ)).prop_of_iso
        (HomologicalComplex.doubleXIso₁ P.differential hrel (by decide)).symm
        P.zero_locallyFree
  let L := Sheaf.ringedToposTotalLeftPullback Rₑ R𝒻 v
  -- The derived dual is the internal Hom of the left-pulled complex.
  have hdual :
      (DmStackDualComplex F hF hStk site hDM v
        (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj
        (op (DerivedCategory.Q.obj Kc)) ≅
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory B))).obj
        (op (L.obj (DerivedCategory.Q.obj Kc))) := by
    exact eqToIso (HodgeAtoms.DmStackDualComplex_obj F hF hStk site hDM v
      (DerivedCategory.Q.obj Kc) (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻))
  -- The source dual of the two-term complex is bounded and finite locally free.
  let dualK := (sheafCochainDual Rₑ).obj (op Kc)
  have heD : ∀ i : ℤ, dualK.X i ≅ (ihom (Kc.X (-i))).obj (𝟙_ A) := fun i =>
    CochainComplex.scaleDifferentialXIso _ (fun j => (j + 1).negOnePow) i
  have hihom : ∀ M : A, IsZero M → ∀ N : A, IsZero ((ihom M).obj N) := by
    intro M hM N
    rw [IsZero.iff_id_eq_zero]
    apply MonoidalClosed.uncurry_injective
    exact ((MonoidalCategory.tensorRight _).map_isZero hM).eq_of_src _ _
  have hzeroDual : ∀ i : ℤ, i < 0 ∨ 1 < i → IsZero (dualK.X i) := fun i hi =>
    (hihom _ (hzero (-i) (by omega)) _).of_iso (heD i)
  have hfreeDual : ∀ i : ℤ, 0 ≤ i → i ≤ 1 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf Rₑ) (dualK.X i) := by
    intro i h1 h2
    have hflfi : SheafOfModules.isFiniteLocallyFree (ringCatSheaf Rₑ)
        ((ihom (Kc.X (-i))).obj (𝟙_ A)) := by
      have hK := hfree (-i) (by omega) (by omega)
      haveI : (Kc.X (-i)).IsLocallyFree := hK.1
      haveI : (Kc.X (-i)).IsFinitePresentation := hK.2
      haveI : (Kc.X (-i)).IsFiniteType := inferInstance
      exact SheafOfModules.isFiniteLocallyFree_ihom_unit (Kc.X (-i))
    exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf Rₑ)).prop_of_iso
      (heD i).symm hflfi
  -- The pullback comparison identifies the derived dual on the source with the
  -- localization of the pulled-back complex.
  have hCsrc : ((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory A))).obj
        (op (DerivedCategory.Q.obj Kc)) ≅
      DerivedCategory.Q.obj dualK :=
    HodgeAtoms.derivedSheafDual_of_bounded_finite_locally_free Rₑ Kc (-1) 0 hzero hfree
  have h4 := (HodgeAtoms.totalLeftPullback_derivedDual_of_bounded_finite_locally_free
    Rₑ R𝒻 v Kc (-1) 0 hzero hfree).some
  have hCompareDual : L.obj (DerivedCategory.Q.obj dualK) ≅
      DerivedCategory.Q.obj
        (((Sheaf.modulePullback Rₑ R𝒻 v).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          dualK) := by
    haveI := HodgeAtoms.Stack.boundedFiniteLocallyFreeCochainComparisonIso
      Rₑ R𝒻 v dualK 0 1 hzeroDual hfreeDual
    exact asIso ((Sheaf.ringedToposPullbackCochainComparison Rₑ R𝒻 v).app dualK)
  have hpullDual :
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory B))).obj
        (op (L.obj (DerivedCategory.Q.obj Kc))) ≅
      DerivedCategory.Q.obj ((sheafCochainDual R𝒻).obj
        (op (((Sheaf.modulePullback Rₑ R𝒻 v).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj Kc))) := by
    -- `dualK` is the termwise dual of `Kc`, so its pullback is the termwise dual
    -- of the pullback by the commutation theorem.
    have hcommSrc := (HodgeAtoms.pullback_sheafCochainDual_derived_iso Rₑ R𝒻 v Kc (-1) 0
      hzero hfree).some
    -- Here we only need the version with the pullback on `dualK`, which is the same
    -- statement read backwards.
    exact h4.symm ≪≫ L.mapIso hCsrc ≪≫ hCompareDual ≪≫ hcommSrc
  have hD : Kc.d (-1) 0 =
      (HomologicalComplex.doubleXIso₀ P.differential hrel).hom ≫ P.differential ≫
        (HomologicalComplex.doubleXIso₁ P.differential hrel (by decide)).inv :=
    HomologicalComplex.double_d P.differential hrel (by decide)
  let dbl0 := HomologicalComplex.doubleXIso₀ P.differential hrel
  let dbl1 := HomologicalComplex.doubleXIso₁ P.differential hrel (by decide)
  let unitA := SheafOfModules.unit (ringCatSheaf Rₑ)
  have preIso : ∀ {X Y : A} (f : X ≅ Y), IsIso (MonoidalClosed.pre f.inv) := by
    intro X Y f
    refine ⟨MonoidalClosed.pre f.hom, ?_, ?_⟩
    · rw [← MonoidalClosed.pre_map]
      simp [MonoidalClosed.pre_id]
    · rw [← MonoidalClosed.pre_map]
      simp [MonoidalClosed.pre_id]
  let e0 : (ihom (Kc.X 0)).obj unitA ≅ (ihom P.zero).obj unitA :=
    (asIso (MonoidalClosed.pre dbl1.inv)).app unitA
  let e1 : (ihom P.neg).obj unitA ≅ (ihom (Kc.X (-1))).obj unitA :=
    (asIso (MonoidalClosed.pre dbl0.hom)).app unitA
  let trK := (MonoidalClosed.pre (Kc.d (-1) 0)).app unitA
  have htr : trK = e0.hom ≫ dualDifferential ≫ e1.hom := by
    dsimp only [trK, dualDifferential, e0, e1, dbl0, dbl1, unitA]
    rw [hD, MonoidalClosed.pre_map, MonoidalClosed.pre_map]
    rfl
  let arrowIso : Arrow.mk trK ≅ Arrow.mk dualDifferential :=
    Arrow.isoMk e0 e1.symm (by
      rw [htr]
      simp [Iso.symm_hom, Category.assoc])
  let hzeroK : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (Kc.X i) :=
    fun i h1 h2 => hzero i (by omega)
  have hdualTwo : dualK ≅ (cochainDoubleFunctor A 0).obj (Arrow.mk trK) :=
    (HodgeAtoms.sheafCochainDualTwoTermIso Rₑ Kc hzeroK).trans (eqToIso (by
      rfl))
  -- Pullback commutes with the signed termwise dual on the localization.
  have hcomm := (HodgeAtoms.pullback_sheafCochainDual_derived_iso Rₑ R𝒻 v Kc (-1) 0
    hzero hfree).some
  obtain ⟨eMap, -⟩ := HodgeAtoms.cochainDoubleFunctor_mapComplex
    (Sheaf.modulePullback Rₑ R𝒻 v) 0
  let pIso := (((Sheaf.modulePullback Rₑ R𝒻 v).mapHomologicalComplex
    (ComplexShape.up ℤ)).mapIso hdualTwo)
  let eMapTr := eMap.app (Arrow.mk trK)
  let cIso := (cochainDoubleFunctor B 0).mapIso
    ((Sheaf.modulePullback Rₑ R𝒻 v).mapArrow.mapIso arrowIso)
  -- Assemble from the target to the left-hand side.
  refine ⟨(hdual ≪≫ hpullDual ≪≫ hcomm.symm ≪≫
    DerivedCategory.Q.mapIso pIso ≪≫
    DerivedCategory.Q.mapIso eMapTr.symm ≪≫
    DerivedCategory.Q.mapIso cIso).symm⟩

end

end HodgeAtoms.Stack
