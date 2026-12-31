module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.comp_Q
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal.scheme_derived_pullback_comparison_iso

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
  _root_.AlgebraicGeometry.Scheme.Modules.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

local notation "cochain" => ComplexShape.up ℤ

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)

/-- Composition coherence for the native-to-lifted Zariski derived pullback comparison:
for composable scheme morphisms `a : X ⟶ Y` and `b : Y ⟶ Z` and any invertible
ring-compatible 2-cell `z` identifying the lifted Zariski ringed-topos morphism of
`a ≫ b` with the composite of the lifted morphisms, the derived pullback comparison for
`a ≫ b` factors through the 2-cell and composition comparisons for total left derived
pullbacks, the comparisons for `b` and `a`, and the scheme derived pullback composition
isomorphism. -/
theorem nativeZariskiDerivedPullbackComparison_comp {X Y Z : Scheme.{u}}
    (a : X ⟶ Y) (b : Y ⟶ Z)
    (z : RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))
      (RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} b)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a))) :
    let bZ := zariskiLiftedRingedToposMorphism.{u, u + 1} b
    let aZ := zariskiLiftedRingedToposMorphism.{u, u + 1} a
    let abZ := zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b)
    letI : (modulePullback _ _ bZ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ bZ).choose
    letI : (modulePullback _ _ aZ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ aZ).choose
    letI : (modulePullback _ _ abZ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ abZ).choose
    letI : (modulePullback _ _ (RingedToposMorphism.comp bZ aZ)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp bZ aZ)).choose
    letI : Functor.HasLeftDerivedFunctor
        ((modulePullback _ _ bZ).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ cochain) :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ bZ).choose_spec.2
    letI : Functor.HasLeftDerivedFunctor
        ((modulePullback _ _ aZ).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ cochain) :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ aZ).choose_spec.2
    letI : Functor.HasLeftDerivedFunctor
        ((modulePullback _ _ abZ).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ cochain) :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ abZ).choose_spec.2
    letI : Functor.HasLeftDerivedFunctor
        ((modulePullback _ _ (RingedToposMorphism.comp bZ aZ)).mapHomotopyCategory cochain ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ cochain) :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp bZ aZ)).choose_spec.2
    ∀ K : DerivedCategory Z.Modules,
      (nativeZariskiDerivedPullbackComparison (a ≫ b)).app K =
        (totalPullbackTwoMorphismComparison.{u + 1} z).hom.app ((nativeZariskiDerivedLift Z).obj K) ≫
        (totalPullbackCompositionComparison.{u + 1} bZ aZ).hom.app
          ((nativeZariskiDerivedLift Z).obj K) ≫
        (ringedToposTotalLeftPullback _ _ aZ).map
          ((nativeZariskiDerivedPullbackComparison b).app K) ≫
        (nativeZariskiDerivedPullbackComparison a).app (L[b].obj K) ≫
        (nativeZariskiDerivedLift X).map ((Scheme.Modules.derivedPullbackComp a b).hom.app K) := by
  intro bZ aZ abZ
  letI : (modulePullback _ _ bZ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ bZ).choose
  letI : (modulePullback _ _ aZ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ aZ).choose
  letI : (modulePullback _ _ abZ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ abZ).choose
  letI : (modulePullback _ _ (RingedToposMorphism.comp bZ aZ)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp bZ aZ)).choose
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ bZ).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ bZ).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ aZ).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ aZ).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ abZ).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ abZ).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ (RingedToposMorphism.comp bZ aZ)).mapHomotopyCategory cochain ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp bZ aZ)).choose_spec.2
  let τ₁ : nativeZariskiDerivedLift Z ⋙ ringedToposTotalLeftPullback _ _ abZ ⟶
      L[a ≫ b] ⋙ nativeZariskiDerivedLift X :=
    nativeZariskiDerivedPullbackComparison (a ≫ b)
  let τ₂ : nativeZariskiDerivedLift Z ⋙ ringedToposTotalLeftPullback _ _ abZ ⟶
      L[a ≫ b] ⋙ nativeZariskiDerivedLift X :=
    Functor.whiskerLeft (nativeZariskiDerivedLift Z)
        (totalPullbackTwoMorphismComparison.{u + 1} z).hom ≫
      Functor.whiskerLeft (nativeZariskiDerivedLift Z)
        (totalPullbackCompositionComparison.{u + 1} bZ aZ).hom ≫
      (Functor.associator (nativeZariskiDerivedLift Z)
        (ringedToposTotalLeftPullback _ _ bZ) (ringedToposTotalLeftPullback _ _ aZ)).inv ≫
      Functor.whiskerRight (nativeZariskiDerivedPullbackComparison b)
        (ringedToposTotalLeftPullback _ _ aZ) ≫
      (Functor.associator L[b] (nativeZariskiDerivedLift Y)
        (ringedToposTotalLeftPullback _ _ aZ)).hom ≫
      Functor.whiskerLeft L[b] (nativeZariskiDerivedPullbackComparison a) ≫
      (Functor.associator L[b] L[a] (nativeZariskiDerivedLift X)).inv ≫
      Functor.whiskerRight (Scheme.Modules.derivedPullbackComp a b).hom
        (nativeZariskiDerivedLift X)
  have hτ₂_app : ∀ M : DerivedCategory Z.Modules,
      τ₂.app M =
        (totalPullbackTwoMorphismComparison.{u + 1} z).hom.app ((nativeZariskiDerivedLift Z).obj M) ≫
        (totalPullbackCompositionComparison.{u + 1} bZ aZ).hom.app
          ((nativeZariskiDerivedLift Z).obj M) ≫
        (ringedToposTotalLeftPullback _ _ aZ).map
          ((nativeZariskiDerivedPullbackComparison b).app M) ≫
        (nativeZariskiDerivedPullbackComparison a).app (L[b].obj M) ≫
        (nativeZariskiDerivedLift X).map ((Scheme.Modules.derivedPullbackComp a b).hom.app M) := by
    intro M
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj,
      Category.id_comp, τ₂]
    erw [Category.id_comp]
  intro M
  let K₀ : CochainComplex Z.Modules ℤ := (DerivedCategory.Q (C := Z.Modules)).objPreimage M
  let e₀ : DerivedCategory.Q.obj K₀ ≅ M :=
    (DerivedCategory.Q (C := Z.Modules)).objObjPreimageIso M
  obtain ⟨res⟩ := (FlatKResolution.exists Z.sheaf).1 K₀
  let toK : (res.P : CochainComplex Z.Modules ℤ) ⟶ K₀ := res.toK
  haveI hq : QuasiIso toK := res.quasi_iso
  haveI hQtoK : IsIso ((DerivedCategory.Q (C := Z.Modules)).map toK) :=
    Localization.inverts (DerivedCategory.Q (C := Z.Modules))
      (HomologicalComplex.quasiIso Z.Modules cochain)
      toK ((HomologicalComplex.mem_quasiIso_iff _).mpr hq)
  let e : (DerivedCategory.Q (C := Z.Modules)).obj res.P ≅ M :=
    asIso ((DerivedCategory.Q (C := Z.Modules)).map toK) ≪≫ e₀
  have hc := HodgeAtoms.schemeDerivedPullbackCounitIso (a ≫ b)
    (fun K : CochainComplex Z.Modules ℤ =>
      CochainComplex.IsKFlat K ∧ ∀ n, _root_.Flat.{u} Z.sheaf (K.X n))
    (fun K => K.property)
    ⟨res.P, res.kFlat, res.flat_terms⟩
  dsimp only at hc
  let eZ := DerivedCategory.quotientCompQhIso Z.Modules
  let eX := DerivedCategory.quotientCompQhIso X.Modules
  haveI h_appL : IsIso (eZ.hom.app res.P) := NatIso.isIso_app_of_isIso eZ.hom res.P
  haveI h_appR : IsIso (eX.inv.app (((Scheme.Modules.pullback (a ≫ b)).mapHomologicalComplex
      cochain).obj res.P)) := NatIso.isIso_app_of_isIso eX.inv _
  haveI hleft : IsIso (L[a ≫ b].map (eZ.hom.app res.P)) := Functor.map_isIso _ _
  haveI hα : IsIso (α[a ≫ b].app res.P) :=
    (isIso_comp_right_iff (α[a ≫ b].app res.P) _).mp
      ((isIso_comp_left_iff (L[a ≫ b].map (eZ.hom.app res.P)) _).mp hc)
  haveI hLiftα : IsIso ((nativeZariskiDerivedLift X).map (α[a ≫ b].app res.P)) :=
    Functor.map_isIso _ _
  have hQP : τ₁.app (DerivedCategory.Q.obj res.P) ≫
        (nativeZariskiDerivedLift X).map (α[a ≫ b].app res.P) =
      τ₂.app (DerivedCategory.Q.obj res.P) ≫
        (nativeZariskiDerivedLift X).map (α[a ≫ b].app res.P) := by
    rw [hτ₂_app]
    exact nativeZariskiDerivedPullbackComparison_comp_Q a b z res.P
  have hP : τ₁.app (DerivedCategory.Q.obj res.P) = τ₂.app (DerivedCategory.Q.obj res.P) :=
    (cancel_mono ((nativeZariskiDerivedLift X).map (α[a ≫ b].app res.P))).mp hQP
  have h1 := τ₁.naturality e.hom
  have h2 := τ₂.naturality e.hom
  have hM : τ₁.app M = τ₂.app M := by
    have h1' : τ₁.app M =
        (nativeZariskiDerivedLift Z ⋙ ringedToposTotalLeftPullback _ _ abZ).map e.inv ≫
          τ₁.app (DerivedCategory.Q.obj res.P) ≫
          (L[a ≫ b] ⋙ nativeZariskiDerivedLift X).map e.hom := by
      rw [← h1, ← Functor.map_comp_assoc, e.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have h2' : τ₂.app M =
        (nativeZariskiDerivedLift Z ⋙ ringedToposTotalLeftPullback _ _ abZ).map e.inv ≫
          τ₂.app (DerivedCategory.Q.obj res.P) ≫
          (L[a ≫ b] ⋙ nativeZariskiDerivedLift X).map e.hom := by
      rw [← h2, ← Functor.map_comp_assoc, e.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [h1', hP, ← h2']
  rw [← hτ₂_app M]
  exact hM

end HodgeAtoms.SchemeEtaleZariski
