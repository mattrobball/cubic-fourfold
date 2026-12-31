module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.complexes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLift_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal.scheme_derived_pullback_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.bounded_above_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.exists.child1.child2
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
  _root_.AlgebraicGeometry.Scheme.Modules.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms
  nativeZariskiModuleLift_additive nativeZariskiModuleLift_preservesFiniteLimits
  nativeZariskiModuleLift_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency false

local notation "cochain" => ComplexShape.up ℤ

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)

/-- The derived inverse image along a morphism of schemes is computed termwise on a
bounded-above complex of flat modules. -/
theorem isIso_totalLeftDerivedCounit_of_boundedAbove_flat {X S : Scheme.{u}} (f : X ⟶ S)
    (P : CochainComplex S.Modules ℤ) (n : ℤ) (hb : ∀ i, n < i → IsZero (P.X i))
    (hflat : ∀ i, _root_.Flat.{u} S.sheaf (P.X i)) :
    IsIso (α[f].app P) := by
  have hk : CochainComplex.IsKFlat P := FlatKResolution.bounded_above_flat S.sheaf P n hb hflat
  have hc := schemeDerivedPullbackCounitIso f
    (fun K : CochainComplex S.Modules ℤ => CochainComplex.IsKFlat K ∧
      ∀ m, _root_.Flat.{u} S.sheaf (K.X m))
    (fun K => K.property) ⟨P, hk, hflat⟩
  dsimp only at hc
  have h1 : IsIso ((Functor.totalLeftDerived
      (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
      DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)).map
      ((DerivedCategory.quotientCompQhIso
        (SheafOfModules.{u} (ringCatSheaf S.sheaf))).hom.app P)) :=
    Functor.map_isIso _ _
  have h2 := (@isIso_comp_left_iff _ _ _ _ _ _ _ h1).mp hc
  have h3 : IsIso ((DerivedCategory.quotientCompQhIso
      (SheafOfModules.{u} (ringCatSheaf X.sheaf))).inv.app
      (((Scheme.Modules.pullback f).mapHomologicalComplex cochain).obj P)) := inferInstance
  exact (@isIso_comp_right_iff _ _ _ _ _ _ _ h3).mp h2

/-- The derived inverse image of lifted Zariski topoi is computed termwise on the lift of a
bounded-above complex of flat modules. -/
theorem isIso_cochainComparison_lift_of_boundedAbove_flat {X S : Scheme.{u}} (f : X ⟶ S)
    (P : CochainComplex S.Modules ℤ) (n : ℤ) (hb : ∀ i, n < i → IsZero (P.X i))
    (hflat : ∀ i, _root_.Flat.{u} S.sheaf (P.X i)) :
    IsIso ((ringedToposPullbackCochainComparison _ _
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).app
      (((nativeZariskiModuleLift S).mapHomologicalComplex cochain).obj P)) := by
  have hf : ∀ i, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      ((((nativeZariskiModuleLift S).mapHomologicalComplex cochain).obj P).X i) := fun i =>
    nativeZariskiModuleLift_flat_obj S (hflat i)
  have hz : ∀ i, n < i →
      IsZero ((((nativeZariskiModuleLift S).mapHomologicalComplex cochain).obj P).X i) :=
    fun i hi => (nativeZariskiModuleLift S).map_isZero (hb i hi)
  exact Sheaf.cochainComparison_isIso_of_flat_kflat _ _
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f) _ hf
    (FlatKResolution.bounded_above_flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 _ n hz hf)

/-- The native-to-lifted Zariski comparison of derived inverse images is an isomorphism on
a bounded-above complex of flat modules. -/
theorem nativeZariskiDerivedPullbackComparison_isIso_Q_of_flat {X S : Scheme.{u}} (f : X ⟶ S)
    (P : CochainComplex S.Modules ℤ) (n : ℤ) (hb : ∀ i, n < i → IsZero (P.X i))
    (hflat : ∀ i, _root_.Flat.{u} S.sheaf (P.X i)) :
    IsIso ((nativeZariskiDerivedPullbackComparison f).app (DerivedCategory.Q.obj P)) := by
  let _ : (modulePullback _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
  have := isIso_cochainComparison_lift_of_boundedAbove_flat f P n hb hflat
  have := isIso_totalLeftDerivedCounit_of_boundedAbove_flat f P n hb hflat
  have := HodgeAtoms.Stack.nativeZariskiLift_pullback_isIso f
  have : IsIso ((NatTrans.mapHomologicalComplex
      (HodgeAtoms.Stack.nativeZariskiLift_pullback f) cochain).app P) := by
    have : ∀ i, IsIso (((NatTrans.mapHomologicalComplex
        (HodgeAtoms.Stack.nativeZariskiLift_pullback f) cochain).app P).f i) := fun i =>
      inferInstanceAs (IsIso ((HodgeAtoms.Stack.nativeZariskiLift_pullback f).app (P.X i)))
    exact HomologicalComplex.Hom.isIso_of_components _
  have hK : IsIso ((nativeZariskiDerivedPullbackComparison f).app (DerivedCategory.Q.obj P) ≫
      (nativeZariskiDerivedLift X).map (α[f].app P)) := by
    rw [nativeZariskiDerivedPullbackComparison_app_Q f P]
    infer_instance
  have h2 : IsIso ((nativeZariskiDerivedLift X).map (α[f].app P)) := Functor.map_isIso _ _
  exact (@isIso_comp_right_iff _ _ _ _ _ _ _ h2).mp hK

/-- A complex of modules with no cohomology above `n` is represented by a complex of flat
modules which vanishes above `n`. -/
theorem exists_flat_Q_iso_of_isLE {S : Scheme.{u}} (K : DerivedCategory S.Modules) (n : ℤ)
    [K.IsLE n] :
    ∃ P : CochainComplex S.Modules ℤ, (∀ i, n < i → IsZero (P.X i)) ∧
      (∀ i, _root_.Flat.{u} S.sheaf (P.X i)) ∧ Nonempty (DerivedCategory.Q.obj P ≅ K) := by
  let L : CochainComplex S.Modules ℤ := DerivedCategory.Q.objPreimage K
  let e : DerivedCategory.Q.obj L ≅ K := DerivedCategory.Q.objObjPreimageIso K
  have hL : L.IsLE n := (DerivedCategory.isLE_Q_obj_iff L n).1
    ((DerivedCategory.TStructure.t (C := S.Modules)).isLE_of_iso e.symm n)
  obtain ⟨P, p, hb, hflat, -, hp⟩ := boundedAboveFlatResolution S.sheaf (L.truncLE n) n
    (fun i hi => (L.truncLE n).isZero_of_isStrictlyLE n i hi)
  have := hp
  exact ⟨P, hb, hflat, ⟨asIso (DerivedCategory.Q.map p) ≪≫
    asIso (DerivedCategory.Q.map (L.ιTruncLE n)) ≪≫ e⟩⟩

/-- The native-to-étale comparison of derived inverse images is an isomorphism on every
complex whose cohomology is bounded above. -/
theorem nativeEtaleDerivedPullbackComparison_isIso_of_isLE {X S : Scheme.{u}} (f : X ⟶ S)
    (K : DerivedCategory S.Modules) (n : ℤ) [K.IsLE n] :
    IsIso ((nativeEtaleDerivedPullbackComparison f).app K) := by
  obtain ⟨P, hb, hflat, ⟨e⟩⟩ := exists_flat_Q_iso_of_isLE K n
  have hP := nativeZariskiDerivedPullbackComparison_isIso_Q_of_flat f P n hb hflat
  have hK : IsIso ((nativeZariskiDerivedPullbackComparison f).app K) :=
    (NatTrans.isIso_app_iff_of_iso _ e).mp hP
  rw [nativeEtaleDerivedPullbackComparison_app]
  have h1 : IsIso ((schemeEtaleZariskiDerivedPullbackComparison f).inv.app
    ((nativeZariskiDerivedLift S).obj K)) := inferInstance
  have h2 := Functor.map_isIso (ringedToposTotalLeftPullback _ _
    (etaleZariskiRingedToposMorphism X)) ((nativeZariskiDerivedPullbackComparison f).app K)
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

end HodgeAtoms.SchemeEtaleZariski
