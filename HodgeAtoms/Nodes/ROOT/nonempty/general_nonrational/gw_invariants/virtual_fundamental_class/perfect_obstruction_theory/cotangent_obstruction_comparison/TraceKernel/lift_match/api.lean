module

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pull_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_chart.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_boundary.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.cech_chart_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.fixedSourceObstructionClass_eq_affineEtaleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.fixedSourceChartCoefficientModule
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


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local instance] HasDerivedCategory.standard
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

open HodgeAtoms.Nodes.«def».c.square_zero_thickening
local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
variable {S T T' Y : Scheme.{0}}
    (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    (b' : T' ⟶ S)
    (q : Y ⟶ S) [Smooth q]
    {X X' : AlgSpace.{0}} (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (square : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (flat : HoldsViaSome @Flat π'.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))

include hi square flat in
/-- A connecting class on the curve model is the fixed-source obstruction
if its lifts on an affine chart cover have the prescribed differences. -/
theorem dmCohomClassInFixedSource_eq_obstruction_of_lifts
    {Z T₀ P : StackInGroupoids.{0}} (hY : IsDeligneMumford Z)
    (hT : IsDeligneMumford T₀) (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P Z) (πP : StackInGroupoids.Hom P T₀)
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Z) (J : DifferentialStackModules T₀)
    (x : dmCohomGroup hY hT hP fP πP A J 1) :
    letI : HasExt.{1} (Sheaf (Et X) AddCommGrpCat.{1}) := hasExt_of_enoughInjectives _
    let F := (SheafOfModules.toSheaf (O X)).obj (fixedSourceChartCoefficientModule i b' q X π f hf)
    ∀ (e : (SheafOfModules.toSheaf (O X)).obj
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
    (∀ (e₀ : E.X₁ ≅ F), HEq e₀ e →
    let a : F ⟶ E.X₂ := e₀.inv ≫ E.f
    let H := canonicalDerivationPseudoTorsor i hi b' q j π π' square flat f hf
    ∃ (V : FormalCoproduct.{1} (Charts X))
      (hV : (Et X).CoversTop V.obj ∧ ∀ k, IsAffine (V.obj k).U)
      (s : ∀ k, H.sheaf.obj.obj (op (V.obj k)))
      (y : ∀ k, E.X₂.obj.obj (op (V.obj k))),
    (∀ k, E.g.hom.app (op (V.obj k)) (y k) =
      σ.val.app (op (V.obj k).object) (1 : B.obj.obj (op (V.obj k).object))) ∧
    (∀ (k k' : V.I) (U : Charts X) (m : U ⟶ V.obj k) (n : U ⟶ V.obj k')
      (v : F.obj.obj (op U)),
      abelianSheafToGrpSheafObjEquiv F (op U) (.ofAdd v) •
        H.sheaf.obj.map n.op (s k') = H.sheaf.obj.map m.op (s k) →
      a.hom.app (op U) v = E.X₂.obj.map n.op (y k') - E.X₂.obj.map m.op (y k))) →
    dmCohomClassInFixedSource hY hT hP fP πP X r A J e 1 x =
      fixedSourceObstructionClass i hi b' q j π π' square flat f hf := by
  refine fun e {N W} l p h₀ hE σ hz lifts => ?_
  obtain ⟨e₀, he₀, h₁, hD, q₀, hq, hv⟩ :=
    dmCohomClassInFixedSource_boundary hY hT hP fP πP X r A J x e l p h₀ hE σ hz
  obtain ⟨V, hV, s, y, hy, hd⟩ := lifts e₀ he₀
  letI : HasFiniteProducts (WithTerminal (Charts X)) := schemeObjectSite_withTerminal_hasFiniteProducts X
  letI : HasExt.{1} (Sheaf (Et X) AddCommGrpCat.{1}) := hasExt_of_enoughInjectives _
  refine hq.trans (Eq.trans (fixedSourceObstructionClass_eq_affineEtaleClass
    i hi b' q j π π' square flat f hf V hV s) ?_).symm
  exact derivedCechClass_eq_delta_of_chart_values.{1,0,1,1} hD V.obj hV.1
    (canonicalDerivationPseudoTorsor i hi b' q j π π' square flat f hf) s
    (injectiveResolution _) y q₀ (fun k => (hy k).trans (hv (V.obj k)).symm) hd

end HodgeAtoms.Stack
