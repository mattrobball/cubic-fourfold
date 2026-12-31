module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceDataUnique.chartRefinements
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceDataUnique.curveOverlapSieve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.etale_slice_pullback_module_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.slice_forget_ringed_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.slice_forget_is_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeEtaleLineBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.siteModuleGlue
import StacksFrontier.AlgebraicGeometry.Adequate.AdequateModules.AffineSectionsInjectivesSmall
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_preserves_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


set_option backward.isDefEq.respectTransparency false in
/-- An invertible pullback on a scheme chart gives an invertible module on
the corresponding slice of the stack site. -/
theorem isInvertible_over_of_scheme_pullback
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (M : Mod[X])
    {T : Scheme.{u}} (g : StackInGroupoids.Hom (schemeStack T) X)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hM : TauCeti.SheafOfModules.IsInvertible.{u+1,u+1,u+1}
      ((P(E[g,hX,DM[T]])).obj M)) :
    TauCeti.SheafOfModules.IsInvertible.{u+1,u+1,u+1}
      (M.over (⟨AlgSpace.ofScheme.obj T, g, hg⟩ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)) := by
  let U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj T, g, hg⟩
  let J := (etaleTopology X.toSchPseudofunctor).over U
  let K := etaleTopology (ofAlgSpace U.V).toSchPseudofunctor
  obtain ⟨η, eps, -, -⟩ := sliceSiteInverse hX U
  let e := CategoryTheory.Equivalence.mk (sliceForgetFunctor hX U) (sliceChartFunctor hX U) eps.symm η
  have hd : e.inverse.IsDenseSubsite K J := sliceChartDense hX U
  have hd' : e.functor.IsDenseSubsite J K := inferInstance
  have hcont : (sliceForgetFunctor hX U).IsContinuous J K := sliceForget_isContinuous hX U
  obtain ⟨φ, hφ, hu, hadj⟩ := sliceForget_ringedComparison hX U
  let R := ringCatSheaf (Oet[ofAlgSpace U.V])
  let S := (ringCatSheaf (Oet[X])).over U
  have heq : (e.functor.sheafPushforwardContinuous AddCommGrpCat.{u+1} J K).IsEquivalence :=
    inferInstanceAs (e.sheafCongr J K AddCommGrpCat.{u+1}).inverse.IsEquivalence
  let Psh := SheafOfModules.pushforward.{u+1} φ
  have he : Psh.IsEquivalence :=
    Stacks.DenseSubsiteModules.isEquivalence_pushforward J K e.functor φ
  obtain ⟨b⟩ := etaleSlicePullback_modulePullback_iso hX U (A := T) (Iso.refl _) e rfl φ (by
    intro D s unit j
    have hj : j.hom = 𝟙 D.left.V.obj := rfl
    rw [hj]
    erw [HodgeAtoms.Stack.globalFunctionsMap_id_apply s]
    exact hu D s) M
  have hb := TauCeti.SheafOfModules.IsInvertible.of_iso b.symm (h := hM)
  have hi := isInvertible_of_pushforward_equiv R S e φ _ hb
  let adj := SheafOfModules.pullbackPushforwardAdjunction.{u+1} φ
  let eqv := Psh.asEquivalence
  let iso := Adjunction.leftAdjointUniq adj eqv.symm.toAdjunction
  exact TauCeti.SheafOfModules.IsInvertible.of_iso
    (Psh.mapIso (iso.app (M.over U)) ≪≫ eqv.counitIso.app (M.over U)) (h := hi)

/-- The module on an étale nodal atlas is invertible and quasi-coherent. -/
theorem nodalLineAtlas_invertible
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    {τ : NodalLineTransitions f} (A : NodalLineAtlas hX τ) :
      TauCeti.SheafOfModules.IsInvertible (R := ringCatSheaf (Oet[X])) A.line ∧
      SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[X])) A.line := by
  classical
  let atlas := A
  obtain ⟨A, a, haEt, haSurj⟩ := hS.exists_etale_atlas
  have hchart (x : A) := (hasAffineNodalSchemeCharts_iff f).mp hf A a x
  let U : A → NodalSchemeChart f := fun x => (hchart x).choose
  let r : ∀ x : A, (U x).base ⟶ A := fun x => (hchart x).choose_spec.choose
  have hrEt : ∀ x : A, Etale (r x) := fun x => (hchart x).choose_spec.choose_spec.2.1
  have hry : ∀ x : A, ∃ y : (U x).base, r x y = x :=
    fun x => (hchart x).choose_spec.choose_spec.2.2.1
  have hcell : ∀ x : A,
      Nonempty (Cell(schemeStack (U x).base, S; (schemeStackMap (r x)).vcomp a, (U x).toBase)) :=
    fun x => (hchart x).choose_spec.choose_spec.2.2.2
  have hvBase : ∀ x : A, IsRepresentableWith (HoldsViaSome @Etale) (U x).toBase := by
    intro x
    have : Etale (r x) := hrEt x
    have hcomp : IsRepresentableWith (HoldsViaSome @Etale) ((schemeStackMap (r x)).vcomp a) := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact HodgeAtoms.Stack.isRepresentableWith_etale_ofPresheafHom_vcomp (r x) a haEt
    obtain ⟨e⟩ := hcell x
    exact HodgeAtoms.Stack.isRepresentableWith_of_iso e hcomp
  have hvCurve : ∀ x : A, IsRepresentableWith (HoldsViaSome @Etale) (U x).toCurve :=
    fun x => nodalChart_toCurve_isRepresentableEtale (U x) (hvBase x)
  have hjointX := nodalAtlas_curve_jointCover A a haEt haSurj U r hry hcell hvCurve
  have hcoverX : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun x : A => ⟨AlgSpace.ofScheme.obj (U x).curve, (U x).toCurve, hvCurve x⟩) :=
    jointEtaleCharts_coversTop hX (fun x => (U x).curve) (fun x => (U x).toCurve) hvCurve hjointX
  let Z (x : ULift.{u+1} A) : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (U x.down).curve, (U x.down).toCurve, hvCurve x.down⟩
  have hc : (etaleTopology X.toSchPseudofunctor).CoversTop Z := by
    intro Q
    refine (etaleTopology X.toSchPseudofunctor).superset_covering ?_ (hcoverX Q)
    rintro B g ⟨x, hg⟩
    exact ⟨ULift.up x, hg⟩
  have hi : TauCeti.SheafOfModules.IsInvertible atlas.line := by
    apply isInvertible_of_coversTop_over (ringCatSheaf (Oet[X])) atlas.line Z hc
    intro x
    apply isInvertible_over_of_scheme_pullback hX atlas.line (U x.down).toCurve (hvCurve x.down)
    have : TauCeti.SheafOfModules.IsInvertible.{u+1,u+1,u+1} (U x.down).etaleLine :=
      @schemeNodalEtaleLine_isInvertible _ _ (U x.down).family (U x.down).prestable
    exact TauCeti.SheafOfModules.IsInvertible.of_iso
      (atlas.iso (U x.down) (hchart x.down).choose_spec.choose_spec.1 (hvBase x.down)).symm
  exact ⟨hi, inferInstance⟩

end HodgeAtoms
