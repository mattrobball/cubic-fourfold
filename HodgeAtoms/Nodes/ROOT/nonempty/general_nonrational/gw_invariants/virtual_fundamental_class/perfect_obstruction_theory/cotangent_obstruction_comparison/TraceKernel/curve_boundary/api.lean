module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.dmCohomGroupToSchemeCharts_bijective.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pull_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_chart.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.one_chart_iso
public noncomputable section
namespace HodgeAtoms.Stack
universe u v w
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)


set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
/-- After transport to the fixed source, a boundary on the curve is the
boundary of the restricted section with kernel changed by the coefficient
isomorphism. -/
theorem dmCohomClassInFixedSource_boundary
    {Z T₀ P : StackInGroupoids.{0}} (hY : IsDeligneMumford Z)
    (hT : IsDeligneMumford T₀) (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P Z) (πP : StackInGroupoids.Hom P T₀)
    (X : AlgSpace.{0}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Z) (J : DifferentialStackModules T₀)
    (x : dmCohomGroup hY hT hP fP πP A J 1) :
    letI : HasExt.{1} (Sheaf (Et X) AddCommGrpCat.{1}) := hasExt_of_enoughInjectives _
    ∀ {F : Sheaf (Et X) AddCommGrpCat.{1}}
      (e : (SheafOfModules.toSheaf (O X)).obj
      (dmTensorCoefficientOnSchemeCharts hY hT hP fP πP X r A J) ≅ F),
    let hX := algebraicSpace_isDeligneMumford X
    let RX := Ret[ofAlgSpace X]
    let B := ringCatSheaf RX
    let M := dmModulePullbackObj hY hP fP A ⊗ dmModulePullbackObj hT hP πP J
    let g := inducedEtaleRingedToposMorphism r hP hX
    let G := modulePullback (Ret[P]) RX g
    let L := dmStackDerivedPullback r hP hX
    let u := (pullback_symmetric_monoidal (Ret[P]) RX g).toLaxMonoidal.ε
    let z := (etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫ u ≫ L.map x ≫
      ringedToposSinglePullbackComparison g (-1) M
    let C := DifferentialStackModules (ofAlgSpace X)
    ∀ {N W : C} (l : G.obj M ⟶ N) (p : N ⟶ W) (h₀ : l ≫ p = 0)
      (hE : (ShortComplex.mk l p h₀).ShortExact) (σ : SheafOfModules.unit B ⟶ W),
    z = ((DerivedCategory.singleFunctor C 0).map σ ≫ hE.singleδ) ≫
      ((DerivedCategory.singleFunctors C).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom.app (G.obj M) →
    let K := etaleTopology (ofAlgSpace X).toSchPseudofunctor
    let ι := inducedFunctor (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
    letI := schemeChartsDense X
    let R := ι.sheafPushforwardContinuous AddCommGrpCat.{1} (Et X) K
    letI : R.Additive := R.additive_of_preserves_binary_products
    let E := ((ShortComplex.mk l p h₀).map (SheafOfModules.toSheaf B)).map R
    ∃ e₀ : E.X₁ ≅ F, HEq e₀ e ∧
    ∃ (h₁ : (e₀.inv ≫ E.f) ≫ E.g = 0)
      (hD : (ShortComplex.mk (e₀.inv ≫ E.f) E.g h₁).ShortExact) (q₀ : Sheaf.H E.X₃ 0),
      dmCohomClassInFixedSource hY hT hP fP πP X r A J e 1 x = Sheaf.H.δ hD 0 1 rfl q₀ ∧
      ∀ V : Charts X, E.X₃.ΓRes (op V) (HodgeAtoms.PseudoTorsor.hZeroEquivGamma.{1,1,1,1} E.X₃ q₀) =
        σ.val.app (op V.object) (1 : B.obj.obj (op V.object)) := by
  refine fun {F} e {N W} l p h₀ hE σ hz => ⟨e, HEq.refl e, ?_⟩
  letI : HasExt.{1} (DifferentialStackModules (ofAlgSpace X)) :=
    hasExt_of_hasDerivedCategory _
  refine (dmCohomClass_one_chart_iso X (ringCatSheaf (Ret[ofAlgSpace X])) hE σ e).elim ?_
  refine fun h₁ h => ⟨h₁, ?_⟩
  obtain ⟨hD, q₀, hq, hv⟩ := h
  refine ⟨hD, q₀, ?_, hv⟩
  dsimp only [dmCohomClassInFixedSource]
  rw [dmCohomGroupToSchemeCharts_apply]
  exact (congrArg (fun z => Sheaf.H.map e.hom 1 (restrictEtaleCohomologyToSchemeCharts X _ 1
    (moduleSheafCohomologyComparison (ringCatSheaf (Ret[ofAlgSpace X])) _ 1 z))) hz).trans hq

end HodgeAtoms.Stack
