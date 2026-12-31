module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_terminal
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

@[expose] public noncomputable section

open TopologicalSpace CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
set_option backward.isDefEq.respectTransparency false in
/-- The absolute-to-relative differential map of a scheme over a stack exists
and is computed on absolute differentials by the descended cotangent
comparison for the square over `Spec ℤ`, transported through the ordinary
degree-zero model of the absolute structure morphism. -/
@[blueprint "smooth_chart_absolute_derivation_t"]
theorem smoothChartAbsoluteDerivationExistsT
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (Ω : P.Modules) :
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
    let L := A.cotangentObject hP hS
    ∀ (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj L)),
    letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    let Ωabs := P.relativeDifferentials (ULift.{u} ℤ)
    let Z := Spec (.of (ULift.{u} ℤ))
    let f_abs := schemeStackMap (specULiftZIsTerminal.from P)
    let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
    let hZalg := hZ.isAlgebraicStack
    let aZ := hZalg.nonempty_smoothAtlas.some
    let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f_abs) hP hZalg aZ
    let Labs := Aabs.cotangentObject hP hZalg
    let hterm := (smoothChartAbsoluteDerivationTerminal p).choose
    let ecell := (smoothChartAbsoluteDerivationTerminal p).choose_spec.some
    let desc := (@RelativeDmCotangentDescent (schemeStack P) (schemeStack Z) (schemeStack P) S
      hP hP hZalg hS f_abs p (𝟙 _) hterm ecell Aabs A locP locP).val
    let ι := dmDerivedPullbackIdentityIso (schemeStack P) hP
    let presIso := @dmCotangentPresentationIso (schemeStack P) (schemeStack Z) hP hZ f_abs Aabs locP
    let μet := presIso.hom ≫ ι.inv.app Labs ≫ desc
    let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) P Z (Iso.refl _)
      (specULiftZIsTerminal.from P) locP).exists.choose
    let gabs := (schemeEtaleZariskiModulePresheafMap
      ((DerivedCategory.homologyFunctor _ 0).map μet)).choose
    ∃ t : Ωabs ⟶ Ω, ∀ (U : P.Opens) (x : Γ(P, U)),
      model.hom.app (op U) (ULift.up (t.app U ((P.universalDerivation (ULift.{u} ℤ)).d x))) =
        gabs.app (op U) (babs.hom.app (op U)
          (ULift.up ((P.universalDerivation (ULift.{u} ℤ)).d x))) := by
  have descend : ∀ (M N : P.Modules)
      (m : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj M.val ⟶
        uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val),
      ∃ t : M ⟶ N, ∀ (U : P.Opens) (x : Γ(M, U)),
        ULift.up (t.app U x) = m.app (op U) (ULift.up x) := by
    intro M N m
    have hadd : ∀ (V : P.Opensᵒᵖ) (x y : ↑(M.val.obj V)),
        (m.app V (ULift.up (x + y))).down =
          (m.app V (ULift.up x)).down + (m.app V (ULift.up y)).down := by
      intro V x y
      exact congrArg ULift.down ((m.app V).hom.map_add (ULift.up x) (ULift.up y))
    have hsmul : ∀ (V : P.Opensᵒᵖ) (r : P.ringCatSheaf.obj.obj V) (x : ↑(M.val.obj V)),
        (m.app V (ULift.up (r • x))).down = r • (m.app V (ULift.up x)).down := by
      intro V r x
      exact congrArg ULift.down ((m.app V).hom.map_smul r (ULift.up x))
    have hnatadd : ∀ {V W : P.Opensᵒᵖ} (f : V ⟶ W) (x : ↑(M.val.obj V)),
        (m.app W (ULift.up (M.val.presheaf.map f x))).down =
          N.val.presheaf.map f (m.app V (ULift.up x)).down := by
      intro V W f x
      exact congrArg ULift.down (PresheafOfModules.naturality_apply m f (ULift.up x))
    refine ⟨⟨PresheafOfModules.homMk
      { app := fun V => AddCommGrpCat.ofHom
          { toFun := fun x => (m.app V (ULift.up x)).down
            map_add' := fun x y => hadd V x y
            map_zero' := congrArg ULift.down ((m.app V).hom.map_zero) }
        naturality := fun {V W} f => by
          ext x
          exact hnatadd f x } ?_⟩, ?_⟩
    · intro V r x
      exact hsmul V r x
    · intro U x
      exact ULift.up_down _
  intro A L model Ωabs Z f_abs hZ hZalg aZ Aabs Labs hterm ecell desc ι presIso
    μet babs gabs
  obtain ⟨t, ht⟩ := descend Ωabs Ω (babs.hom ≫ gabs ≫ model.inv)
  refine ⟨t, fun U x => ?_⟩
  letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
  have hdx := ht U ((P.universalDerivation (ULift.{u} ℤ)).d x)
  have hc : ∀ z, model.hom.app (op U) (model.inv.app (op U) z) = z := by
    intro z
    rw [← CategoryTheory.ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app,
      model.inv_hom_id, PresheafOfModules.id_app, CategoryTheory.ConcreteCategory.id_apply]
  exact (congrArg (fun y => model.hom.app (op U) y) hdx).trans (hc _)

end HodgeAtoms.Stack
