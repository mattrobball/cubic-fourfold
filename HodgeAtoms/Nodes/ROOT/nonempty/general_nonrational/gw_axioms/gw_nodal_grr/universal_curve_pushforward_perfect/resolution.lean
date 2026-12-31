module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.perfect_amplitude_zero_one
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.GroupTheory.Finiteness

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

set_option warn.classDefReducibility false in
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0
set_option quotPrecheck false in
local notation "step₀₁" => (show (ComplexShape.up ℤ).Rel 0 1 from by decide)

/-- The index `Rπ_* f^* V` of a vector bundle on `Y` has perfect amplitude `[0, 1]`, and it has a two-term
resolution `0 ⟶ V ⟶ A ⟶ B ⟶ 0` with `π_* f^* A` and `π_* f^* B` finite locally free,
`R¹π_* f^* A = R¹π_* f^* B = 0`, and `Rπ_* f^* V` isomorphic to the complex `π_* f^* A ⟶ π_* f^* B` in
degrees `0` and `1`, compatibly with every base change `T ⟶ M`. -/
@[blueprint "universal_curve_pushforward_resolution"]
def UniversalCurvePushforwardResolution (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : StableMapUniversalCurve Y n β)
    (V₀ : FiniteLocallyFreeSheaf Y.scheme) : Prop :=
  let M := stableMapDMRealization Y n β
  let hMall := stableMapDMRealization_dm Y n β
  let hM := hMall.1
  let hY := schemeStack_isDeligneMumford Y.scheme
  let πEt := inducedEtaleRingedToposMorphism U.proj hM U.isDeligneMumford
  let fEt := inducedEtaleRingedToposMorphism U.f hY U.isDeligneMumford
  let push := Sheaf.moduleDirectImage πEt
  let pull : ModEt[schemeStack Y.scheme] ⥤ ModEt[U.curve] :=
    Sheaf.modulePullback (RingEt[schemeStack Y.scheme]) (RingEt[U.curve]) fEt
  let Rπ := unboundedTotalDirectImage πEt
  let P (E : ModEt[schemeStack Y.scheme]) : ModEt[M.X] := push.obj (pull.obj E)
  let K (E : ModEt[schemeStack Y.scheme]) : DerEt[M.X] :=
    Rπ.obj ((single₀[U.curve]).obj (pull.obj E))
  let H (i : ℤ) : DerEt[M.X] ⥤ ModEt[M.X] :=
    DerivedCategory.homologyFunctor (ModEt[M.X]) i
  let V : ModEt[schemeStack Y.scheme] := (normalChartEtaleModule Y.scheme).obj V₀.obj
  perfectAmplitudeZeroOne M.X.toSchPseudofunctor
      ((etaleDerivedModuleEquivalence M.X hM).inverse.obj (K V)) ∧
    ∃ R : StableMapIndexResolution U hM V,
        let δ := push.map (pull.map R.b)
        let D := HomologicalComplex.double δ step₀₁
        SheafOfModules.isFiniteLocallyFree (Oet[M.X]) (P R.A) ∧
        SheafOfModules.isFiniteLocallyFree (Oet[M.X]) (P R.B) ∧
        IsZero ((H 1).obj (K R.A)) ∧ IsZero ((H 1).obj (K R.B)) ∧
        ∃ (iA : (single₀[M.X]).obj (P R.A) ≅ K R.A)
          (iB : (single₀[M.X]).obj (P R.B) ≅ K R.B)
          (iV : K V ≅ DerivedCategory.Q.obj D),
        ∀ (T : Scheme.{0}) (g : StackInGroupoids.Hom (schemeStack T) M.X),
          let T' := schemeStack T
          let hT := schemeStack_isDeligneMumford T
          let C_T := twoFibreProductStack U.proj g
          let hCT := dmStackFibreProduct_isDeligneMumford U.proj g U.isDeligneMumford hM hT
          let r : StackInGroupoids.Hom C_T U.curve := TauCeti.Stack.twoFiberProduct.fst.{1, 0} U.proj g
          let πT : StackInGroupoids.Hom C_T T' := TauCeti.Stack.twoFiberProduct.snd.{1, 0} U.proj g
          let fT : StackInGroupoids.Hom C_T (schemeStack Y.scheme) := r.vcomp U.f
          let rEt := inducedEtaleRingedToposMorphism r U.isDeligneMumford hCT
          let gEt := inducedEtaleRingedToposMorphism g hM hT
          let πTEt := inducedEtaleRingedToposMorphism πT hT hCT
          let fTEt := inducedEtaleRingedToposMorphism fT hY hCT
          let pushT := moduleDirectImage πTEt
          let pullT := modulePullback (RingEt[schemeStack Y.scheme]) (RingEt[C_T]) fTEt
          let gstar := modulePullback (RingEt[M.X]) (RingEt[T']) gEt
          let RT := unboundedTotalDirectImage πTEt
          let Lg := dmStackDerivedPullback g hM hT
          let PT (E : ModEt[schemeStack Y.scheme]) : ModEt[T'] := pushT.obj (pullT.obj E)
          let KT (E : ModEt[schemeStack Y.scheme]) : DerEt[T'] :=
            RT.obj ((single₀[C_T]).obj (pullT.obj E))
          let δT := pushT.map (pullT.map R.b)
          let DT := HomologicalComplex.double δT step₀₁
          let pullComp := etaleModuleCompIso U.f r hY U.isDeligneMumford hCT
          let derivedBC := dmDerivedBaseChangeComparison U.proj g U.isDeligneMumford hM hT hCT
          let bc (E : ModEt[schemeStack Y.scheme]) : Lg.obj (K E) ⟶ KT E :=
            derivedBC.app ((single₀[U.curve]).obj (pull.obj E)) ≫
              RT.map (ringedToposSinglePullbackComparison rEt 0 (pull.obj E) ≫
                (single₀[C_T]).map (pullComp.inv.app E))
          -- The ordinary comparison is the right mate of the pullback square.
          let square :=
            (etaleModuleCompIso U.proj r hM U.isDeligneMumford hCT).symm ≪≫
              etaleModuleTwoIso (twoFibreProductComm.{0, 1} U.proj g) hM hCT ≪≫
              etaleModuleCompIso g πT hM hT hCT
          let ordinaryBC := mateEquiv
            (modulePullbackDirectImageAdjunction _ _ πEt)
            (modulePullbackDirectImageAdjunction _ _ πTEt) square.inv
          let bc₀ (E : ModEt[schemeStack Y.scheme]) : gstar.obj (P E) ⟶ PT E :=
            ordinaryBC.app (pull.obj E) ≫ pushT.map (pullComp.inv.app E)
          letI : gstar.Additive :=
            (modulePullback_preserves_kflat_and_quasi_iso _ _ gEt).choose
          let gComplex := gstar.mapHomologicalComplex (ComplexShape.up ℤ)
          let compare := ringedToposPullbackCochainComparison _ _ gEt
          IsIso (bc V) ∧ IsIso (bc R.A) ∧ IsIso (bc R.B) ∧
          SheafOfModules.isFiniteLocallyFree (Oet[T']) (PT R.A) ∧
          SheafOfModules.isFiniteLocallyFree (Oet[T']) (PT R.B) ∧
          IsIso (bc₀ R.A) ∧ IsIso (bc₀ R.B) ∧
          IsIso (compare.app D) ∧
          ∃ (iAT : (single₀[T']).obj (PT R.A) ≅ KT R.A)
            (iBT : (single₀[T']).obj (PT R.B) ≅ KT R.B)
            (iVT : KT V ≅ DerivedCategory.Q.obj DT) (γ : gComplex.obj D ≅ DT),
            Lg.map iA.hom ≫ bc R.A =
              ringedToposSinglePullbackComparison gEt 0 (P R.A) ≫
                (single₀[T']).map (bc₀ R.A) ≫ iAT.hom ∧
            Lg.map iB.hom ≫ bc R.B =
              ringedToposSinglePullbackComparison gEt 0 (P R.B) ≫
                (single₀[T']).map (bc₀ R.B) ≫ iBT.hom ∧
            γ.hom.f 0 ≫ (HomologicalComplex.doubleXIso₀ δT step₀₁).hom =
              gstar.map (HomologicalComplex.doubleXIso₀ δ step₀₁).hom ≫ bc₀ R.A ∧
            γ.hom.f 1 ≫ (HomologicalComplex.doubleXIso₁ δT step₀₁ (by decide)).hom =
              gstar.map (HomologicalComplex.doubleXIso₁ δ step₀₁ (by decide)).hom ≫ bc₀ R.B ∧
            bc V ≫ iVT.hom =
                  Lg.map iV.hom ≫ compare.app D ≫ DerivedCategory.Q.map γ.hom

end HodgeAtoms.Stack
