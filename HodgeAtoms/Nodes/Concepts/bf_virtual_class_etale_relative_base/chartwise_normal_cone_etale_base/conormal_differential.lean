module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.chartwise_normal_cone_etale_base.differential
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.chartwise_normal_cone_etale_base.descent_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cone_scheme_map_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.chart_law_of_absolute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.differential_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_m_iso.flat_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_terminal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.descent_transport
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic

public section

open TopologicalSpace CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The smooth-chart conormal differentials of a chart and an étale base change of
its target are identified by an isomorphism of their cotangent models compatible
with the differentials. -/
@[blueprint "HodgeAtoms.Stack.conormalDifferential_etaleBase"]
theorem conormalDifferential_etaleBase
    {S S' : StackInGroupoids.{0}} {P U : Scheme.{0}}
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (hP : IsDeligneMumford (schemeStack P))
    (t : StackInGroupoids.Hom (schemeStack P) S)
    (t' : StackInGroupoids.Hom (schemeStack P) S')
    (i : StackInGroupoids.Hom S' S)
    (cmu : ((schemeStackMap (𝟙 P) : StackInGroupoids.Hom (schemeStack P) (schemeStack P)) ≫ t :
      (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor) ≅ t' ≫ i)
    (etale : IsRepresentableWith (HoldsViaSome @Etale) i)
    (hsm : IsRepresentableWith (HoldsViaSome @Smooth) t)
    (hsm' : IsRepresentableWith (HoldsViaSome @Smooth) t')
    (a : SmoothAtlas S.toSchPseudofunctor)
    (a' : SmoothAtlas S'.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    (j : U ⟶ P) [IsClosedImmersion j]
    (Ω : P.Modules) (Ω' : P.Modules)
    (hΩ : Scheme.Modules.isFiniteLocallyFree P Ω)
    (hΩ' : Scheme.Modules.isFiniteLocallyFree P Ω')
    (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((H₀).obj
        ((RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S)
          (f := t) hP hS a).cotangentObject hP hS)))
    (model' : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω'.val ≅
      schemeEtaleZariskiModulePresheaf P ((H₀).obj
        ((RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S')
          (f := t') hP hS' a').cotangentObject hP hS')))
    (d : j.conormal.obj ⟶ (Scheme.Modules.pullback j).obj Ω)
    (d' : j.conormal.obj ⟶ (Scheme.Modules.pullback j).obj Ω')
    (hD : IsSmoothChartConormalDifferential hS t hP a j Ω model d)
    (hD' : IsSmoothChartConormalDifferential hS' t' hP a' j Ω' model' d') :
    ∃ phi : Ω ≅ Ω', d ≫ (Scheme.Modules.pullback j).map phi.hom = d' := by
  let : P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
  have hpTrue : IsRepresentableWith (fun _ _ _ => True) t :=
    ⟨hsm.1, hsm.2.1, fun T s => ⟨(hsm.2.2 T s).choose, trivial⟩⟩
  have hpTrue' : IsRepresentableWith (fun _ _ _ => True) t' :=
    ⟨hsm'.1, hsm'.2.1, fun T s => ⟨(hsm'.2.2 T s).choose, trivial⟩⟩
  obtain ⟨tP, hlaw, htP⟩ :=
    SmoothAmbientConeGeometry.smoothChartConormalLawOfAbsolute hS t hsm hpTrue a j Ω model
  obtain ⟨tP', hlaw', htP'⟩ :=
    SmoothAmbientConeGeometry.smoothChartConormalLawOfAbsolute hS' t' hsm' hpTrue' a' j Ω' model'
  have hd : d = (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := ULift.{0} ℤ) j)).choose ≫
      (Scheme.Modules.pullback j).map tP :=
    SmoothAmbientConeGeometry.smoothChartConormalDifferentialUnique hS t hP hsm a j Ω hΩ model hD hlaw
  have hd' : d' = (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := ULift.{0} ℤ) j)).choose ≫
      (Scheme.Modules.pullback j).map tP' :=
    SmoothAmbientConeGeometry.smoothChartConormalDifferentialUnique hS' t' hP hsm' a' j Ω' hΩ' model' hD' hlaw'
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S)
    (f := t) hP hS a
  let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S')
    (f := t') hP hS' a'
  let μ := (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P) S' hP hP hS hS'
    t t' (schemeStackMap (𝟙 P)) i cmu A A' locP locP).val
  have hμIso : IsIso μ :=
    descent_isIso_coneSchemeMapId_etaleBase hP hS hS' t t' i cmu etale A A'
  let m : (Scheme.Modules.pullback (𝟙 P)).obj Ω ⟶ Ω' :=
    ((@flatSchemeDegreeZeroComparison P P (𝟙 P) inferInstance locP locP
      (A.cotangentObject hP hS) (A'.cotangentObject hP hS')
      Ω Ω' model model').choose_spec.choose_spec μ).exists.choose
  have hmIso : IsIso m :=
    @flatSchemeDegreeZeroComparisonIsIso P P (𝟙 P) inferInstance locP locP
      (A.cotangentObject hP hS) (A'.cotangentObject hP hS') Ω Ω' model model'
      (relativeDmCotangent_cohomology_isQuasicoherent A hP hS 0)
      (relativeDmCotangent_cohomology_isQuasicoherent A' hP hS' 0) μ hμIso
  let phi : Ω ≅ Ω' := (Scheme.Modules.pullbackId P).symm.app Ω ≪≫ asIso m
  have hphi_hom : phi.hom = (Scheme.Modules.pullbackId P).inv.app Ω ≫ m := by
    dsimp only [phi]
    rw [Iso.trans_hom]
    rfl
  have hphi_app : ∀ (V : P.Opens) (s : Ω.presheaf.obj (op V)),
      phi.hom.app V s =
        m.app V ((((Scheme.Modules.pullbackId P).inv.app Ω).app V) s) := by
    intro V s
    rw [hphi_hom]
    rfl
  have hsec : ∀ (V : P.Opens) (s : Ω.presheaf.obj (op V)),
      (((Scheme.Modules.pullbackId P).inv.app Ω).app V s) =
        Scheme.Hom.pullbackSections (𝟙 P) Ω V s := by
    intro V s
    have h1 := Scheme.Hom.pullbackSections_id (X := P) Ω V s
    have h2 := congrArg (fun z => (((Scheme.Modules.pullbackId P).inv.app Ω).app V) z) h1
    have hcomp := CategoryTheory.Iso.hom_inv_id_app (Scheme.Modules.pullbackId P) Ω
    have hcompV := congrArg (fun f =>
      (Scheme.Modules.Hom.app f V) (Scheme.Hom.pullbackSections (𝟙 P) Ω V s)) hcomp
    exact h2.symm.trans hcompV
  have hm : IsFlatDegreeZeroMap (X := P) (Y := P) (r := (𝟙 P : P ⟶ P))
      (hr := (inferInstance : Flat (𝟙 P : P ⟶ P))) (locX := locP) (locY := locP)
      (A.cotangentObject hP hS) (A'.cotangentObject hP hS')
      Ω Ω' model model' μ m := ⟨rfl⟩
  have hval_apply : ∀ (V : P.Opens) (x : P.presheaf.obj (op V)),
      m.app ((TopologicalSpace.Opens.map ((𝟙 P : P ⟶ P)).base).obj V)
        (Scheme.Hom.pullbackSections (𝟙 P : P ⟶ P) Ω V
          (tP.app V ((P.universalDerivation (ULift.{0} ℤ)).d x))) =
        tP'.app (((𝟙 P : P ⟶ P)) ⁻¹ᵁ V)
          ((P.universalDerivation (ULift.{0} ℤ)).d (((𝟙 P : P ⟶ P)).app V x)) := by
    intro V x
    let k := (smoothChartAbsoluteDerivationTerminal t).choose
    let k' := (smoothChartAbsoluteDerivationTerminal t').choose
    let ecell := (smoothChartAbsoluteDerivationTerminal t).choose_spec.some
    let ecell' := (smoothChartAbsoluteDerivationTerminal t').choose_spec.some
    have hval := cotangentAbsoluteDerivationSquare_etaleBase_apply hS hS' t t' i (𝟙 P) cmu a a'
      Ω Ω' model model' k k' ecell ecell' tP tP' htP htP'
    exact hval m hm V x
  have hphi_eq : tP ≫ phi.hom = tP' := by
    apply AlgebraicGeometry.Scheme.relativeDifferentials_hom_ext (R := ULift.{0} ℤ) (X := P)
    intro U x
    let V := U.unop
    have hid_open : ((TopologicalSpace.Opens.map ((𝟙 P : P ⟶ P)).base).obj V) = V := by
      rw [Scheme.Hom.id_base, TopologicalSpace.Opens.map_id_obj]
    have hid_mem : ((𝟙 P : P ⟶ P)) ⁻¹ᵁ V = V := hid_open
    have hid_app : ((𝟙 P : P ⟶ P)).app V x = x := by
      rw [Scheme.Hom.id_app]
      rfl
    have hval' : m.app V (Scheme.Hom.pullbackSections (𝟙 P : P ⟶ P) Ω V
        (tP.app V ((P.universalDerivation (ULift.{0} ℤ)).d x))) =
        tP'.app V ((P.universalDerivation (ULift.{0} ℤ)).d x) := by
      exact hval_apply V x
    calc
      ((tP ≫ phi.hom).val.app U) ((P.universalDerivation (ULift.{0} ℤ)).d x)
          = phi.hom.app V (tP.app V ((P.universalDerivation (ULift.{0} ℤ)).d x)) := rfl
      _ = m.app V ((((Scheme.Modules.pullbackId P).inv.app Ω).app V)
            (tP.app V ((P.universalDerivation (ULift.{0} ℤ)).d x))) :=
          hphi_app V (tP.app V ((P.universalDerivation (ULift.{0} ℤ)).d x))
      _ = m.app V (Scheme.Hom.pullbackSections (𝟙 P : P ⟶ P) Ω V
            (tP.app V ((P.universalDerivation (ULift.{0} ℤ)).d x))) := by
          rw [hsec V (tP.app V ((P.universalDerivation (ULift.{0} ℤ)).d x))]
      _ = tP'.app V ((P.universalDerivation (ULift.{0} ℤ)).d x) := hval'
  refine ⟨phi, ?_⟩
  rw [hd, hd', Category.assoc, ← Functor.map_comp, hphi_eq]

end HodgeAtoms.Stack
