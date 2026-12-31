module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_differential_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_differential_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.evaluation_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.subchart_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.iso_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.etale_bidual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.derivation_value.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open HodgeAtoms.Nodes.«def».c.square_zero_thickening

local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
open scoped TensorProduct

/-- The chart derivation evaluated on a target function represents the
contraction of the corresponding pulled differential with the tangent coefficient. -/
theorem traceKernel_chart_contraction
    {S Y T T' : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    (i : T ⟶ T') (b' : T' ⟶ S)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y))
    (πP : StackInGroupoids.Hom P (schemeStack T))
    (X : AlgSpace.{0}) (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f))
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) :
    let Ω_et := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1
    let TY := (ihom Ω_et).obj (𝟙_ (Modules (schemeStack Y)))
    let J := comparisonIdeal i
    let FModule := fixedSourceChartCoefficientModule i b' y X π f hf
    ∀ (coeffModule : dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY J ≅ FModule),
    isEvaluationCoefficientIso y i b' hP fP πP X π f hf r ef eπ
      coeffModule →
  let hX := algebraicSpace_isDeligneMumford X
  let RC : Sheaf (Et X) CommRingCat.{1} :=
    ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
  let Ω_sch := (HodgeAtoms.schemeDifferentialPair y).1
  let hΩ_sch := HodgeAtoms.schemeDifferentialPair_isQuasicoherent y
  let J_sch := (Scheme.Modules.pullback i).obj i.ker.sheaf
  let hJ_sch := Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf
  let Ω_fixed : SheafOfModules.{1} (ringCatSheaf RC) := quasiCoherentPullback X Y f Ω_sch hΩ_sch
  let J_fixed : SheafOfModules.{1} (ringCatSheaf RC) := quasiCoherentPullback X T π J_sch hJ_sch
  let Ω_X_et : SheafOfModules.{1} (ringCatSheaf RC) :=
    (restrictModuleToSchemeCharts X).obj
      (dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM Y) hP fP Ω_et))
  let J_X_et : SheafOfModules.{1} (ringCatSheaf RC) :=
    (restrictModuleToSchemeCharts X).obj
      (dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM T) hP πP J))
  let εY := SchemeEtaleZariski.etaleZariskiRingedToposMorphism Y
  let ringMapY :=
    (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction εY.geometric).homEquiv
      _ _ εY.structureMap
  let opensY : Y.Opens ≌ AsSmall.{1} Y.Opens := AsSmall.equiv
  let RY := structureSheafCommRing (schemeStack Y).toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
  let φf := inducedEtaleRingedToposMorphism (X := ofAlgSpace (AlgSpace.ofScheme.obj Y)) fP (SDM Y) hP
  let φr := inducedEtaleRingedToposMorphism r hP hX
  letI := Sheaf.modulePullbackMonoidal RY RP φf
  letI := Sheaf.modulePullbackMonoidal RP RX φr
  let fΩ := dmModulePullbackObj (SDM Y) hP fP Ω_et
  let fTY := dmModulePullbackObj (SDM Y) hP fP TY
  let πJ := dmModulePullbackObj (SDM T) hP πP J
  let evY : Ω_et ⊗ TY ⟶ 𝟙_ (DifferentialStackModules (schemeStack Y)) := (ihom.ev Ω_et).app (𝟙_ _)

  ∀ (F : StackInGroupoids.Hom (ofAlgSpace X) (schemeStack Y))
      (κ : Cell(ofAlgSpace X, schemeStack Y; F, r.vcomp fP)),
    let G := inducedEtaleRingedToposMorphism F (SDM Y) hX
    let a := (etaleModuleTwoIso κ (SDM Y) hX).app Ω_et
    let b := (etaleModuleCompIso fP r (SDM Y) hP hX).app Ω_et
    let g := inducedEtaleRingedToposMorphism (r.vcomp fP) (SDM Y) hX
    let G₂ := modulePullback RY RX g
    letI := modulePullbackMonoidal RY RX g
    let D := G₂.obj TY
    let V := (modulePullback RY RX G).obj Ω_et
    let L := modulePullback RP RX φr
    let a₁ := (etaleModuleCompIso fP r (SDM Y) hP hX).inv.app TY
    ∀ {B : Modules (ofAlgSpace X)} (l : L.obj πJ ⟶ B)
      (pa : ExactPairing TY Ω_et), @ExactPairing.evaluation _ _ _ TY Ω_et pa = evY →
    letI := pa
    letI := G₂.mapExactPairing TY Ω_et
    letI : ExactPairing D V := exactPairingCongrRight a
    let c := Functor.OplaxMonoidal.δ L fTY πJ ≫ (a₁ ⊗ₘ l)
    ∀ (A U : Charts X) (h : U ⟶ A) (v : (L.obj (fTY ⊗ πJ)).val.obj (op A.object)),
    let gU := schemeChartToBase U (algebraicSpaceStackMap f)
    ∀ (W : Y.Opens) (hW : ⊤ ≤ gU ⁻¹ᵁ W)
      (p : (G.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack Y).toSchPseudofunctor) (Type (1))).obj
        (yoneda.obj (OpenAt Y W)))).obj.obj (op U.object))
      (x : Γ(Y,W)),
      let t := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
        (schemeStackMap y) (SDM S) (SDM Y)).structureMap).2.d
        (ringMapY.hom.app (op (opensY.functor.obj W)) (ULift.up x))
      let n := modulePullbackPointValue G Ω_et p t
      ∃ (eJ : J_X_et ≅ J_fixed) (z : (L.obj πJ).val.obj (op U.object)),
        isChartIdealRealization i hP πP X r π eπ eJ ∧
        derivationValue y (i ≫ b') X π f hf J_sch hJ_sch U
          (FModule.val.map h.op (coeffModule.hom.val.app (op A) v)) W hW x =
          (eJ.hom.val.app (op U) z).down ∧
        ((α_ V D B).inv ≫ ε_ D V ▷ B ≫ (λ_ B).hom).val.app (op U.object)
          ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf RX)) V (D ⊗ B)).app (op U.object)
            (n ⊗ₜ[RX.obj.obj (op U.object)] (D ⊗ B).val.map h.hom.op (c.val.app (op A.object) v))) =
          l.val.app (op U.object) z := by
  intro Ω TY J FModule coeff he hX RC Ω_sch hΩ_sch J_sch hJ_sch Ω_fixed J_fixed Ω_X_et J_X_et
    εY ringMapY opensY RY RP RX φf φr fΩ fTY πJ evY F κ G a b g G₂ D V L a₁ B l pa hpa c
    A U h v gU W hW p x t n
  letI := modulePullbackMonoidal RY RP φf
  letI := modulePullbackMonoidal RP RX φr
  letI := modulePullbackMonoidal RY RX g
  letI := pa
  letI := G₂.mapExactPairing TY Ω
  letI hvpair : ExactPairing D V := exactPairingCongrRight a
  have hm := etaleModuleCompIso_inv_isMonoidal fP r (SDM Y) hP hX
  letI : NatTrans.IsMonoidal (show modulePullback RY RP φf ⋙ L ⟶ G₂ from (etaleModuleCompIso fP r (SDM Y) hP hX).symm.hom) := hm
  let F₀ := modulePullback (structureSheafCommRing (ofAlgSpace (AlgSpace.ofScheme.obj Y)).toSchPseudofunctor) RP φf
  letI : F₀.Monoidal := modulePullbackMonoidal _ _ φf
  letI : NatTrans.IsMonoidal (show F₀ ⋙ L ⟶ G₂ from (etaleModuleCompIso fP r (SDM Y) hP hX).symm.hom) := hm
  have hv := traceKernel_evaluation_sections (R := RX) F₀ L G₂
    (etaleModuleCompIso fP r (SDM Y) hP hX).symm a l evY hpa h.hom v n

  refine (traceKernel_chart_evaluation y i b' hP fP πP X π f hf r ef eπ coeff he).elim
    fun eJ hs => ?_
  have hd := hs.2 F κ A U h v W hW p x
  dsimp only [dmModulePullbackObj] at hd
  dsimp only [F₀, dmModulePullbackObj, evY, Iso.symm_inv, L, G₂, g, φr, φf, RY, RP, RX, n, t, ringMapY, εY, opensY, G, TY, Ω, πJ, J, a, hX] at hv
  refine ⟨eJ, _, hs.1, ?_, hv⟩
  dsimp only [FModule, J_sch, hJ_sch, hX, dmModulePullbackObj]
  dsimp only [schemeStack, ofAlgSpace, AlgSpace.ofScheme, AlgSpace.toPresheaf, ObjectProperty.lift, ObjectProperty.ι, inducedFunctor_obj, Iso.app_hom, dmModulePullbackObj] at hd ⊢
  with_reducible_and_instances exact hd

end HodgeAtoms.Stack
