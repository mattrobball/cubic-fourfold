module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_obstruction_amplitude_of_universal_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.api
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] HasDerivedCategory.standard

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

set_option linter.style.haveILetI false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Der" X => DerivedCategory (DifferentialStackModules X)

/-- On any Deligne–Mumford stack, the cohomology group defined as maps from the
derived tensor unit into a single object in positive cohomological degree vanishes. -/
theorem dmCohomGroup_eq_zero_of_neg
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T)
    (i : ℤ) (hi : i < 0)
    (z : dmCohomGroup hY hT hP f π A J i) : z = 0 := by
  haveI hle : (𝟙_ (Der P)).IsLE 0 :=
    (DerivedCategory.TStructure.t (C := DifferentialStackModules P)).isLE_of_iso
      (etaleDerivedTensorUnitIso P).symm 0
  exact CategoryTheory.Triangulated.TStructure.zero (t := DerivedCategory.TStructure.t)
    z 0 (-i) (by omega)

/-- If the derived pullback of `E` lies in cohomological degrees at most zero, then its
negative derived Ext groups vanish. -/
theorem dmExtGroup_eq_zero_of_isLE
    {M T : StackInGroupoids.{u}} (hM : IsDeligneMumford M) (hT : IsDeligneMumford T)
    (g : StackInGroupoids.Hom T M) (E : Der M)
    (J : DifferentialStackModules T) (i : ℤ) (hi : i < 0)
    (hE : ((dmStackDerivedPullback g hM hT).obj E).IsLE 0)
    (x : dmExtGroup hM hT g E J i) : x = 0 := by
  exact CategoryTheory.Triangulated.TStructure.zero (t := DerivedCategory.TStructure.t)
    x 0 (-i) (by omega)

/-- A complex perfect of amplitude contained in `[-1, 0]` lies in the subcategory of
cohomological degrees at most zero. -/
theorem perfectAmplitudeComplex_isLE_zero
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (E : Der X) (hE : PerfectAmplitudeComplex X hX E) : E.IsLE 0 := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  exact (perfectAmplitudeComplex_qc_bounded hX E hE).2 i (by omega) (by omega)

/-- Derived pullback along a morphism of Deligne–Mumford stacks preserves the
cohomological bound `IsLE 0`. -/
theorem dmStackDerivedPullback_isLE_zero
    {X Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (E : Der X) (hE : E.IsLE 0) :
    ((dmStackDerivedPullback f hX hY).obj E).IsLE 0 := by
  let R := structureSheafCommRing X.toSchPseudofunctor
  let S := structureSheafCommRing Y.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism f hX hY
  have hLE : ((Sheaf.ringedToposTotalLeftPullback R S φ).obj E).IsLE 0 := by
    simpa [CategoryTheory.Sheaf.ringedToposTotalLeftPullback] using
      (CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures R S φ).2.1 0 E hE
  exact hLE

/-- For a universal target lift and an obstruction complex isomorphic to the relative map
obstruction complex, the derived Ext groups of the obstruction complex vanish in strictly
negative degrees on every affine test. -/
theorem stableMapObstructionExt_eq_zero_of_negative
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (E : DerivedCategory (DifferentialStackModules (stableMapDMRealization Y n β).X))
    (hE : Nonempty (E ≅ relativeMapObstructionComplex F
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q) (SDM Y.scheme) hU hM
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap Y.structureMap)
        (SDM (Spec (.of ℂ))) (SDM Y.scheme)).structureMap).1))
    (T : Over (Spec (.of ℂ))) [IsAffine T.left]
    (g : StackOver.Hom (schemeOverStack T) (stableMapDMRealization Y n β))
    (J : DifferentialStackModules (schemeStack T.left))
    (i : ℤ) (hi : i < 0) :
    Subsingleton (dmExtGroup hM (schemeStack_isDeligneMumford T.left) g.left E J i) := by
  have hPerf : PerfectAmplitudeComplex (stableMapDMRealization Y n β).X hM E :=
    stableMapObstructionAmplitudeOfUniversalLift Y n β p q hM hU h F hF E hE
  have hLE : E.IsLE 0 := perfectAmplitudeComplex_isLE_zero hM E hPerf
  have hLEpull :
      ((dmStackDerivedPullback g.left hM (schemeStack_isDeligneMumford T.left)).obj E).IsLE 0 :=
    dmStackDerivedPullback_isLE_zero g.left hM (schemeStack_isDeligneMumford T.left) E hLE
  exact ⟨fun x y => by
    exact (dmExtGroup_eq_zero_of_isLE hM (schemeStack_isDeligneMumford T.left) g.left E J i hi
      hLEpull x).trans
      (dmExtGroup_eq_zero_of_isLE hM (schemeStack_isDeligneMumford T.left) g.left E J i hi
        hLEpull y).symm⟩

/-- The transported fixed-source cohomology class map is additive in the negative of a
class. -/
theorem dmCohomClassInFixedSource_neg
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T)
    {F : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}}
    (e : (SheafOfModules.toSheaf
      (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
        Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat)).obj
      (dmTensorCoefficientOnSchemeCharts hY hT hP f π X v A J) ≅ F)
    (n : ℕ) (x : dmCohomGroup hY hT hP f π A J n) :
    letI : HasExt.{u + 1}
      (Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
        AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    dmCohomClassInFixedSource hY hT hP f π X v A J e n (-x) =
      -dmCohomClassInFixedSource hY hT hP f π X v A J e n x := by
  letI : HasExt.{u + 1}
      (Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
        AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
  let f' : dmCohomGroup hY hT hP f π A J n →+
      Sheaf.H F n :=
    AddMonoidHom.mk' (fun z => dmCohomClassInFixedSource hY hT hP f π X v A J e n z)
      (fun z w => dmCohomClassInFixedSource_add hY hT hP f π X v A J e n z w)
  exact f'.map_neg x

end HodgeAtoms.Stack
