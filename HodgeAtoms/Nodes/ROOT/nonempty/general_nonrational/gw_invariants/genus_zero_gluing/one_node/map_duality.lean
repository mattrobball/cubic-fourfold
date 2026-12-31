module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_on_composite_scheme_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_trace_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.pullback_shift_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.trace_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_perfect_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_cartesian_base_change_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.internal_dual_comparison
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

/-- The hypotheses of relative duality for a proper flat family of nodal curves over a Deligne–Mumford
stack. -/
abbrev IsProperNodalFamily {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M) : Prop :=
  @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U) ∧
  @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology M) ∧
  dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U ∧
  dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal M ∧
  IsProperStack π ∧ IsRepresentableWith (HoldsViaSome @Flat) π ∧
  IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) π ∧
  ∃ V : NodalSchemeChart π, IsRepresentableWith (HoldsViaSome @Etale) V.toBase ∧
    IsRepresentableWith (HoldsViaSome @Surjective) V.toBase

/-- **Base change for the sections of a pulled-back bundle.** For a proper family of nodal curves with
a map `F` to a scheme `Y` and a vector bundle `Z` on `Y`, the derived direct image of `F^* Z` commutes
with base change, and so does its dual. -/
theorem mapBaseChange_isIso {M U N P : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hN : IsDeligneMumford N)
    (hP : IsDeligneMumford P) {π : StackInGroupoids.Hom U M} (hπ : IsProperNodalFamily π)
    (F : StackInGroupoids.Hom U (schemeStack Y)) {k : StackInGroupoids.Hom P U}
    {ϖ : StackInGroupoids.Hom P N} {g : StackInGroupoids.Hom N M}
    (sq : TwoCartesianSquareAt (Y := P.toSchPseudofunctor) π g k ϖ)
    {G : StackInGroupoids.Hom P (schemeStack Y)} (ε : Cell(P, schemeStack Y; k.vcomp F, G))
    {Z : D[schemeStack Y]} (hZb : IsBundleComplex Z) :
    IsIso (mapBaseChange hM hU hP (SDM Y) π F k hN (cartesianSquareCell sq).symm ε Z) ∧
      IsIso (dualPullback hM hN g
        ((R*(π,hM,hU)).obj ((dmStackDerivedPullback F (SDM Y) hU).obj Z))) := by
  have iso_of_comp_left : ∀ {C : Type 2} [Category.{1} C] {X Y Z : C}
      {a : X ⟶ Y} {b : Y ⟶ Z}, IsIso a → IsIso (a ≫ b) → IsIso b := by
    intro C _ X Y Z a b ha hab
    haveI := ha
    haveI := hab
    refine ⟨inv (a ≫ b) ≫ a, ?_, ?_⟩
    · apply (cancel_epi a).mp
      simp only [← Category.assoc, Category.comp_id]
      rw [IsIso.hom_inv_id, Category.id_comp]
    · rw [Category.assoc, IsIso.inv_hom_id]
  have iso_of_comp_right : ∀ {C : Type 2} [Category.{1} C] {X Y Z : C}
      {a : X ⟶ Y} {b : Y ⟶ Z}, IsIso b → IsIso (a ≫ b) → IsIso a := by
    intro C _ X Y Z a b hb hab
    haveI := hb
    haveI := hab
    refine ⟨b ≫ inv (a ≫ b), ?_, ?_⟩
    · rw [← Category.assoc, IsIso.hom_inv_id]
    · apply (cancel_mono b).mp
      simp only [Category.assoc, Category.id_comp]
      rw [IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨hUc, hMc, hUd, hMd, hproper, hflat, hfp, hAtlas⟩ := hπ
  obtain ⟨TZ, hTZ, ⟨eZ⟩⟩ := hZb
  let V : DifferentialStackModules U := dmModulePullbackObj (SDM Y) hU F TZ
  have hV : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[U]) V := by
    haveI : Limits.HasPullbacks
        (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) :=
      etaleSite_hasPullbacks _
    exact modulePullback_preserves_isFiniteLocallyFree
      (inducedEtaleRingedToposMorphism F (SDM Y) hU) hTZ
  let A : D[U] := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj V
  have eF : (dmStackDerivedPullback F (SDM Y) hU).obj Z ≅ A :=
    (dmStackDerivedPullback F (SDM Y) hU).mapIso eZ ≪≫
      (dmStackDerivedPullback_single_iso F (SDM Y) hU TZ hTZ 0).some
  let eKA : (dmStackDerivedPullback k hU hP).obj A ≅
      (dmStackDerivedPullback G (SDM Y) hP).obj Z :=
    (dmStackDerivedPullback k hU hP).mapIso eF.symm ≪≫
      (dmDerivedPullbackCompIso F k (SDM Y) hU hP).symm.app Z ≪≫
      (dmEtaleDerivedTwoMorphism (SDM Y) hP ε).app Z
  obtain ⟨U₀,het,hsurj⟩ := hAtlas
  have hf : IsRepresentableWith (fun _ _ _ => True) π := by
    obtain ⟨h₁,h₂,H⟩ := (isRepresentableWith_iff _).mp hflat
    refine (isRepresentableWith_iff _).mpr ⟨h₁,h₂,fun T t => ?_⟩
    obtain ⟨R,_⟩ := H T t
    exact ⟨R,trivial⟩
  have hp : IsIso (nodalCartesianDerivedComparison sq hU hM hP hN A) :=
    nodalCartesianDerivedComparison_isIso_single sq hU hM hP hN hf U₀ het hsurj V hV 0
  have perf := directImage_single_etalePerfect_of_nodalChart hU hM U₀ het hsurj V hV 0
    (nodalCartesianDerivedComparison_isIso_single U₀.cartesian hU hM _ _ hf U₀ het hsurj V hV 0)
  letI := derivedSheafMonoidalClosedData Ret[M]
  letI := derivedSheafMonoidalClosedData Ret[N]
  letI : (dmStackDerivedPullback g hM hN).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hN)
  have hd : IsIso (((dmStackDerivedPullback g hM hN).ihomComparison
      ((R*(π,hM,hU)).obj A)).app
        ((DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf Ret[M]))) ≫
      (ihom ((dmStackDerivedPullback g hM hN).obj ((R*(π,hM,hU)).obj A))).map
        (etaleStructureSheafPullback g hM hN)) := by
    have h5 := etalePerfect_internalDual_pullback_isIso g hM hN _ perf
    simpa [dmStackDerivedPullback_eq] using h5
  have htwo : (dmEtaleDerivedTwoMorphism hM hP (cartesianSquareCell sq).symm).hom.app
        ((R*(π,hM,hU)).obj A) =
      (dmEtaleDerivedTwoMorphism hM hP (cartesianSquareCell sq)).inv.app
        ((R*(π,hM,hU)).obj A) := by
    have h1 := dmEtaleDerivedTwoMorphism_trans_app hM hP (cartesianSquareCell sq)
      (cartesianSquareCell sq).symm ((R*(π,hM,hU)).obj A)
    rw [show cartesianSquareCell sq ≪≫ (cartesianSquareCell sq).symm = Iso.refl _
        from Iso.ext (Iso.hom_inv_id _),
      dmEtaleDerivedTwoMorphism_refl_app] at h1
    have h2 := congrFun (congrArg NatTrans.app
      (Iso.hom_inv_id (dmEtaleDerivedTwoMorphism hM hP (cartesianSquareCell sq))))
      ((R*(π,hM,hU)).obj A)
    simp only [NatTrans.comp_app, NatTrans.id_app] at h2
    exact (cancel_epi ((dmEtaleDerivedTwoMorphism hM hP (cartesianSquareCell sq)).hom.app
      ((R*(π,hM,hU)).obj A))).mp (h1.symm.trans h2.symm)
  have hmate : (ringedToposTotalLeftPullback Ret[N] Ret[P]
        (inducedEtaleRingedToposMorphism ϖ hN hP)).map
        (nodalCartesianDerivedComparison sq hU hM hP hN A) ≫
      (adj(ϖ,hN,hP)).counit.app ((dmStackDerivedPullback k hU hP).obj A) =
      (dmDerivedPullbackCompIso g ϖ hM hN hP).inv.app ((R*(π,hM,hU)).obj A) ≫
        (dmEtaleDerivedTwoMorphism hM hP (cartesianSquareCell sq).symm).hom.app
          ((R*(π,hM,hU)).obj A) ≫
        (dmDerivedPullbackCompIso π k hM hU hP).hom.app ((R*(π,hM,hU)).obj A) ≫
        (dmStackDerivedPullback k hU hP).map ((adj(π,hM,hU)).counit.app A) := by
    rw [nodalCartesianDerivedComparison_def, dmDerivedBaseChangeComparisonOfCell_eq,
      mateEquiv_counit]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, ← htwo, Category.assoc]
  have eKAhom : eKA.hom = (dmStackDerivedPullback k hU hP).map eF.inv ≫
      (dmDerivedPullbackCompIso F k (SDM Y) hU hP).inv.app Z ≫
      (dmEtaleDerivedTwoMorphism (SDM Y) hP ε).hom.app Z := rfl
  have hEq1 : mapBaseChange hM hU hP (SDM Y) π F k hN (cartesianSquareCell sq).symm ε Z =
      ((dmStackDerivedPullback g hM hN).mapIso ((R*(π,hM,hU)).mapIso eF)).hom ≫
      nodalCartesianDerivedComparison sq hU hM hP hN A ≫
      (R*(ϖ,hN,hP)).map eKA.hom := by
    have n1 := (dmDerivedPullbackCompIso g ϖ hM hN hP).inv.naturality
      ((R*(π,hM,hU)).map eF.hom)
    have n2 : (dmStackDerivedPullback (ϖ.vcomp g) hM hP).map
          ((R*(π,hM,hU)).map eF.hom) ≫
        (dmEtaleDerivedTwoMorphism hM hP (cartesianSquareCell sq).symm).hom.app
          ((R*(π,hM,hU)).obj A) =
      (dmEtaleDerivedTwoMorphism hM hP (cartesianSquareCell sq).symm).hom.app
          ((R*(π,hM,hU)).obj ((dmStackDerivedPullback F (SDM Y) hU).obj Z)) ≫
        (dmStackDerivedPullback (k.vcomp π) hM hP).map
          ((R*(π,hM,hU)).map eF.hom) :=
      (dmEtaleDerivedTwoMorphism hM hP (cartesianSquareCell sq).symm).hom.naturality
        ((R*(π,hM,hU)).map eF.hom)
    have n3 := (dmDerivedPullbackCompIso π k hM hU hP).hom.naturality
      ((R*(π,hM,hU)).map eF.hom)
    have n4 : (dmStackDerivedPullback π hM hU).map ((R*(π,hM,hU)).map eF.hom) ≫
        (adj(π,hM,hU)).counit.app A =
      (adj(π,hM,hU)).counit.app ((dmStackDerivedPullback F (SDM Y) hU).obj Z) ≫
        eF.hom := (adj(π,hM,hU)).counit.naturality eF.hom
    simp only [Functor.comp_map] at n1 n3
    have nc : (ringedToposTotalLeftPullback Ret[N] Ret[P]
          (inducedEtaleRingedToposMorphism ϖ hN hP)).map
          ((R*(ϖ,hN,hP)).map eKA.hom) ≫
        (adj(ϖ,hN,hP)).counit.app ((dmStackDerivedPullback G (SDM Y) hP).obj Z) =
      (adj(ϖ,hN,hP)).counit.app ((dmStackDerivedPullback k hU hP).obj A) ≫
        eKA.hom := (adj(ϖ,hN,hP)).counit.naturality eKA.hom
    apply ((adj(ϖ,hN,hP)).homEquiv _ _).symm.injective
    rw [mapBaseChange_eq, Equiv.symm_apply_apply, mapEvaluation_eq]
    rw [Adjunction.homEquiv_symm_apply]
    simp only [Functor.map_comp, Category.assoc, Iso.trans_hom, NatTrans.comp_app,
      Functor.mapIso_hom]
    slice_rhs 3 4 => rw [nc]
    slice_rhs 1 3 => rw [hmate]
    rw [eKAhom]
    simp only [← dmStackDerivedPullback_eq]
    slice_rhs 1 2 => rw [n1]
    slice_rhs 1 3 => rw [n2]
    slice_rhs 1 4 => rw [n3]
    slice_rhs 4 5 => rw [← Functor.map_comp, n4, Functor.map_comp]
    slice_rhs 5 6 => rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    simp only [Category.id_comp]
  -- key2 ingredients
  let P0 : D[M] := (R*(π,hM,hU)).obj ((dmStackDerivedPullback F (SDM Y) hU).obj Z)
  let α : P0 ≅ (R*(π,hM,hU)).obj A := (R*(π,hM,hU)).mapIso eF
  have htu : (dmStackDerivedPullback g hM hN).map (etaleDerivedTensorUnitIso M).hom ≫
        etaleStructureSheafPullback g hM hN ≫ (etaleDerivedTensorUnitIso N).inv =
      (Functor.Monoidal.εIso (dmStackDerivedPullback g hM hN)).inv :=
    etaleStructureSheafPullback_tensorUnit g hM hN
  have hη : Functor.OplaxMonoidal.η (dmStackDerivedPullback g hM hN) =
      (Functor.Monoidal.εIso (dmStackDerivedPullback g hM hN)).inv := rfl
  have hetale : etaleStructureSheafPullback g hM hN =
      (dmStackDerivedPullback g hM hN).map (etaleDerivedTensorUnitIso M).inv ≫
        Functor.OplaxMonoidal.η (dmStackDerivedPullback g hM hN) ≫
        (etaleDerivedTensorUnitIso N).hom := by
    rw [hη, ← htu]
    simp [Category.assoc, ← Functor.map_comp]
  have key1 : IsIso (mapBaseChange hM hU hP (SDM Y) π F k hN
      (cartesianSquareCell sq).symm ε Z) := by
    rw [hEq1]
    haveI := hp
    infer_instance
  have E2 : (dmStackDerivedPullback g hM hN).map
        ((ihom ((R*(π,hM,hU)).obj A)).map (etaleDerivedTensorUnitIso M).hom) ≫
      (((dmStackDerivedPullback g hM hN).ihomComparison ((R*(π,hM,hU)).obj A)).app
        ((DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf Ret[M]))) ≫
      (ihom ((dmStackDerivedPullback g hM hN).obj ((R*(π,hM,hU)).obj A))).map
        (etaleStructureSheafPullback g hM hN)) =
    ((dmStackDerivedPullback g hM hN).ihomComparison ((R*(π,hM,hU)).obj A)).app
        (𝟙_ D[M]) ≫
      (ihom ((dmStackDerivedPullback g hM hN).obj ((R*(π,hM,hU)).obj A))).map
        (Functor.OplaxMonoidal.η (dmStackDerivedPullback g hM hN)) ≫
      (ihom ((dmStackDerivedPullback g hM hN).obj ((R*(π,hM,hU)).obj A))).map
        (etaleDerivedTensorUnitIso N).hom := by
    have hn := ((dmStackDerivedPullback g hM hN).ihomComparison
      ((R*(π,hM,hU)).obj A)).naturality (etaleDerivedTensorUnitIso M).hom
    simp only [Functor.comp_map] at hn
    rw [hetale]
    simp only [Functor.map_comp, Category.assoc]
    slice_lhs 1 2 => rw [hn]
    simp [Category.assoc, ← Functor.map_comp]
  have E1 : (dmStackDerivedPullback g hM hN).map
        ((MonoidalClosed.pre α.hom).app (𝟙_ D[M])) ≫
      (((dmStackDerivedPullback g hM hN).ihomComparison P0).app (𝟙_ D[M]) ≫
        (ihom ((dmStackDerivedPullback g hM hN).obj P0)).map
          (Functor.OplaxMonoidal.η (dmStackDerivedPullback g hM hN))) =
    (((dmStackDerivedPullback g hM hN).ihomComparison ((R*(π,hM,hU)).obj A)).app
        (𝟙_ D[M]) ≫
      (ihom ((dmStackDerivedPullback g hM hN).obj ((R*(π,hM,hU)).obj A))).map
        (Functor.OplaxMonoidal.η (dmStackDerivedPullback g hM hN))) ≫
      (MonoidalClosed.pre ((dmStackDerivedPullback g hM hN).map α.hom)).app (𝟙_ D[N]) := by
    simp only [Category.assoc]
    slice_lhs 1 2 => rw [CategoryTheory.Functor.map_pre_app_comp_ihomComparison_app]
    slice_lhs 2 3 => rw [← (MonoidalClosed.pre
      ((dmStackDerivedPullback g hM hN).map α.hom)).naturality
      (Functor.OplaxMonoidal.η (dmStackDerivedPullback g hM hN))]
  have key2 : IsIso (dualPullback hM hN g
      ((R*(π,hM,hU)).obj ((dmStackDerivedPullback F (SDM Y) hU).obj Z))) := by
    rw [dualPullback_eq]
    show IsIso (((dmStackDerivedPullback g hM hN).ihomComparison P0).app (𝟙_ D[M]) ≫
      (ihom ((dmStackDerivedPullback g hM hN).obj P0)).map
        (Functor.OplaxMonoidal.η (dmStackDerivedPullback g hM hN)))
    have hTA : IsIso (((dmStackDerivedPullback g hM hN).ihomComparison
        ((R*(π,hM,hU)).obj A)).app (𝟙_ D[M]) ≫
      (ihom ((dmStackDerivedPullback g hM hN).obj ((R*(π,hM,hU)).obj A))).map
        (Functor.OplaxMonoidal.η (dmStackDerivedPullback g hM hN))) := by
      haveI : IsIso ((((dmStackDerivedPullback g hM hN).ihomComparison
          ((R*(π,hM,hU)).obj A)).app (𝟙_ D[M]) ≫
        (ihom ((dmStackDerivedPullback g hM hN).obj ((R*(π,hM,hU)).obj A))).map
          (Functor.OplaxMonoidal.η (dmStackDerivedPullback g hM hN))) ≫
        (ihom ((dmStackDerivedPullback g hM hN).obj ((R*(π,hM,hU)).obj A))).map
          (etaleDerivedTensorUnitIso N).hom) := by
        simp only [Category.assoc]
        rw [← E2]
        haveI := hd
        infer_instance
      exact iso_of_comp_right (b := (ihom ((dmStackDerivedPullback g hM hN).obj
        ((R*(π,hM,hU)).obj A))).map (etaleDerivedTensorUnitIso N).hom)
        inferInstance inferInstance
    have ha : IsIso ((dmStackDerivedPullback g hM hN).map
        ((MonoidalClosed.pre α.hom).app (𝟙_ D[M]))) := inferInstance
    have hcomp : IsIso ((dmStackDerivedPullback g hM hN).map
        ((MonoidalClosed.pre α.hom).app (𝟙_ D[M])) ≫
      (((dmStackDerivedPullback g hM hN).ihomComparison P0).app (𝟙_ D[M]) ≫
        (ihom ((dmStackDerivedPullback g hM hN).obj P0)).map
          (Functor.OplaxMonoidal.η (dmStackDerivedPullback g hM hN)))) := by
      rw [E1]
      haveI := hTA
      infer_instance
    exact iso_of_comp_left ha hcomp
  exact ⟨key1, key2⟩

end HodgeAtoms.Stack
