module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_curry_value
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.coefficient_map_core
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.evaluation_sections
public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false


local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)


open MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false

theorem traceKernel_chart_curry_restrict
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}} {M N : SheafOfModules.{u} (ringCatSheaf R)}
    (φ : M ⟶ N) {U V : C} (r : V ⟶ U) (x : M.val.obj (op V)) :
    let σ := curry ((ρ_ M).hom ≫ φ)
    (M.ihomObjEquiv N U (σ.val.app (op U) (1 : R.obj.obj (op U)))).val.app
      (op (Over.mk r)) x = φ.val.app (op V) x := by
  intro σ
  have h := SheafOfModules.ihomObjEquiv_map_app M N
    (σ.val.app (op U) (1 : R.obj.obj (op U))) r (𝟙 V) x
  rw [Category.id_comp, ← PresheafOfModules.naturality_apply] at h
  have h1 : (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))).val.map r.op
      (1 : R.obj.obj (op U)) = (1 : R.obj.obj (op V)) :=
    map_one (R.obj.map r.op).hom
  rw [h1] at h
  exact h.symm.trans (traceKernel_chart_curry_value φ V x)

variable {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    (J : T.Modules) (hJ : J.IsQuasicoherent)
    (X : AlgSpace.{u}) (bX : X ⟶ AlgSpace.ofScheme.obj S)
    (π : X ⟶ AlgSpace.ofScheme.obj T) (hπ : π ≫ AlgSpace.ofScheme.map b = bX)
    (f : X ⟶ AlgSpace.ofScheme.obj Y) (hf : f ≫ AlgSpace.ofScheme.map q = bX)

/-- Evaluate the map on the whole chart after pullback along any chart morphism. -/
theorem traceKernel_chart_curry_over (U : Charts X) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let fStrong := HodgeAtoms.Stack.ofPresheafHom f.hom
    let πStrong := HodgeAtoms.Stack.ofPresheafHom π.hom
    let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let M : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let N : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X T π J hJ
    let fU := schemeChartToBase U fStrong
    let πU := schemeChartToBase U πStrong
    let D : Over U → Over U.U :=
      fun Wt => Over.mk (AlgSpace.ofScheme.preimage
        (Wt.left.chart.inv ≫ Wt.hom.hom.φ ≫ U.chart.hom))
    let E : ∀ Wt : Over U,
        Γ((Scheme.Modules.pullback (schemeChartToBase Wt.left fStrong)).obj Ω, ⊤)
          ≃ₗ[Γ(Wt.left.U, ⊤)]
          Γ((Scheme.Modules.pullback (D Wt).hom).obj
            ((Scheme.Modules.pullback fU).obj Ω), ⊤) :=
      fun Wt => (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
        ((Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ Y (op U) (op Wt.left)
            Wt.hom.op fStrong)).app Ω).symm ⊤).trans
        (Scheme.Modules.bigSectionsPullbackEquiv fU Ω (D Wt))
    let G : ∀ Wt : Over U,
        Γ((Scheme.Modules.pullback (schemeChartToBase Wt.left πStrong)).obj J, ⊤)
          ≃ₗ[Γ(Wt.left.U, ⊤)]
          Γ((Scheme.Modules.pullback (D Wt).hom).obj
            ((Scheme.Modules.pullback πU).obj J), ⊤) :=
      fun Wt => (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
        ((Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ T (op U) (op Wt.left)
            Wt.hom.op πStrong)).app J).symm ⊤).trans
        (Scheme.Modules.bigSectionsPullbackEquiv πU J (D Wt))
    ∀ (l : M ⟶ N),
      let σ := curry ((ρ_ M).hom ≫ l)
      let φ := coefficientChartEquiv q b J hJ X bX π hπ f hf U
        (σ.val.app (op U) (1 : RC.obj.obj (op U)))
      (∀ (W : Over U)
        (y : Γ((Scheme.Modules.pullback (D W).hom).obj
          ((Scheme.Modules.pullback fU).obj Ω), ⊤)),
        ((Scheme.Modules.pullback (D W).hom).map φ).app ⊤ y =
          G W ((l.val.app (op W.left) (ULift.up ((E W).symm y))).down)) := by
  intro Ω fStrong πStrong RC M N fU πU D E G l σ φ W y
  let s := σ.val.app (op U) (1 : RC.obj.obj (op U))
  have h := coefficientChartSection_indexed_of_evaluation q J hJ X π f U
    (M.ihomObjEquiv N U s) φ (coefficientChartEquiv_eval q b J hJ X bX π hπ f hf U s) W y
  exact h.trans (congrArg (fun z => G W z.down)
    (traceKernel_chart_curry_restrict l W.hom (ULift.up ((E W).symm y))))

end HodgeAtoms.Stack
