module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_m_iso.cotangent_descent_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_m_iso.flat_comparison_is_iso
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

@[expose] public noncomputable section

open TopologicalSpace CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

private theorem isQuasicoherent_of_iso
    {C : Type (u + 1)} [Category.{u + 1} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u + 1}}
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u + 1}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {M N : SheafOfModules.{u + 1} R} (e : M ≅ N)
    (hM : SheafOfModules.isQuasicoherent R M) :
    SheafOfModules.isQuasicoherent R N := by
  obtain ⟨q⟩ := hM.nonempty_quasicoherentData
  refine ⟨⟨{
    I := q.I
    X := q.X
    coversTop := q.coversTop
    presentation := fun i =>
      let σ := q.presentation i
      let f : M.over (q.X i) ⟶ N.over (q.X i) := e.hom.over (q.X i)
      let g : N.over (q.X i) ⟶ M.over (q.X i) := e.inv.over (q.X i)
      have : IsIso f := ⟨⟨g,
        by
          show (e.hom ≫ e.inv).over (q.X i) = 𝟙 _
          rw [e.hom_inv_id]
          rfl,
        by
          show (e.inv ≫ e.hom).over (q.X i) = 𝟙 _
          rw [e.inv_hom_id]
          rfl⟩⟩
      { generators := σ.generators.ofEpi f
        relations := σ.relations.ofEpi
          (Limits.kernel.mapIso σ.generators.π (σ.generators.ofEpi f).π
            (Iso.refl _) (asIso f)
            (by
              rw [SheafOfModules.GeneratingSections.ofEpi_π]
              exact (Category.id_comp _).symm)).hom } }⟩⟩

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine étale chart of a smooth base change, the degree-zero map
transported from the descended cotangent comparison through the flat
comparison and the ordinary degree-zero model is an isomorphism. -/
@[blueprint "smooth_chart_absolute_derivation_m_iso"]
theorem smoothChartAbsoluteDerivationMIso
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
      ∀ (R : CommRingCat.{u}) (V : Scheme.{u}) (eV : V ≅ Spec R)
        (v : StackInGroupoids.Hom (schemeStack V) S)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) v)
        (Q : Scheme.{u}) [IsAffine Q]
        (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
        (_ : IsRepresentableWith (HoldsViaSome @Etale) chart)
        (r : Q ⟶ P) (s : Q ⟶ V)
        (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v) ≅ schemeStackMap r)
        (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) ≅ schemeStackMap s)
        (hr : Flat r),
        letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
        let D := Q.relativeDifferentials R
        letI := hr
        let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
        let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
        let hA := hV.isAlgebraicStack
        let aV := hA.nonempty_smoothAtlas.some
        let pQ := schemeStackMap s
        letI locQ := smallEtaleHasDerivedCategory (schemeStack Q)
        let ρ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v
        let τ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v
        let comm := @chartSquareCell (schemeStack Q).toSchPseudofunctor
          (twoFibreProductStack p v).toSchPseudofunctor (schemeStack P).toSchPseudofunctor
          (schemeStack V).toSchPseudofunctor S.toSchPseudofunctor
          chart ρ τ p v (schemeStackMap r) pQ (twoFibreProductComm.{u, u + 1} p v) er es
        let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pQ) hQ hA aV
        let μ :=
          (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
            hP hQ hS hA p pQ (schemeStackMap r) v comm A AQ locP locQ).val ≫
          (@dmCotangentPresentationIso (schemeStack Q) (schemeStack V) hQ hV pQ AQ locQ).inv
        let b := (@ordinarySchemeDegreeZeroModel R Q V eV s locQ).exists.choose
        let L' := @dmEtaleCotangentComplex (schemeStack Q) (schemeStack V) pQ hQ hV locQ
        let m :=
          ((@flatSchemeDegreeZeroComparison P Q r hr locP locQ L L' Ω D model b).choose_spec.choose_spec
            μ).exists.choose
        ∃ e : (Scheme.Modules.pullback r).obj Ω ≅ D, e.hom = m := by
  have _ := hp
  intro A L model R V eV v hv Q _ chart hchart r s er es hr D hQ hV hA aV pQ ρ τ comm AQ μ b L' m
  have hDescIso : IsIso ((@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
      hP hQ hS hA p pQ (schemeStackMap r) v comm A AQ locP
      (smallEtaleHasDerivedCategory (schemeStack Q))).val) :=
    @smoothChartCotangentDescentIsIso S hS P p hP A locP V v hv Q
      (smallEtaleHasDerivedCategory (schemeStack Q)) chart hchart r s er es AQ
  have hμIso : IsIso μ :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hDescIso (Iso.isIso_inv _)
  have hE_P : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing P))
      ((@DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P))) _ _ locP 0).obj L) :=
    @relativeDmCotangent_cohomology_isQuasicoherent (schemeStack P) S p A hP hS locP 0
  have hE_Q_AQ : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing Q))
      ((@DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))) _ _
        (smallEtaleHasDerivedCategory (schemeStack Q)) 0).obj (AQ.cotangentObject hQ hA)) :=
    @relativeDmCotangent_cohomology_isQuasicoherent (schemeStack Q) (schemeStack V) pQ AQ hQ hA
      (smallEtaleHasDerivedCategory (schemeStack Q)) 0
  have hE_Q : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing Q))
      ((@DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))) _ _
        (smallEtaleHasDerivedCategory (schemeStack Q)) 0).obj L') :=
    isQuasicoherent_of_iso
      ((@DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))) _ _
        (smallEtaleHasDerivedCategory (schemeStack Q)) 0).mapIso
        (@dmCotangentPresentationIso (schemeStack Q) (schemeStack V) hQ hV pQ AQ
          (smallEtaleHasDerivedCategory (schemeStack Q)))).symm
      hE_Q_AQ
  have : IsIso m :=
    @flatSchemeDegreeZeroComparisonIsIso P Q r hr locP
      (smallEtaleHasDerivedCategory (schemeStack Q)) L L' Ω D model b hE_P hE_Q μ hμIso
  exact ⟨asIso m, rfl⟩

end HodgeAtoms.Stack
