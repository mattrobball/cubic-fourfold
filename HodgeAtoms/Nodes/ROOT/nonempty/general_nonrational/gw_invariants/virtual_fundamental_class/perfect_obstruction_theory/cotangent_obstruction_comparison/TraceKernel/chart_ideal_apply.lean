module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_transport_apply
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.ideal_difference
public meta import HodgeAtoms.Blueprint.Attr
public noncomputable section

namespace HodgeAtoms.Stack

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
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
set_option backward.isDefEq.respectTransparency true

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


universe u
set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Nodes.«def».c.square_zero_thickening
attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
/-- The pointwise kernel equation on a lifted chart suffices to compute
the ideal value of the conjugated differential at any represented section. -/
theorem traceKernel_chart_ideal_apply
    {Z Z' P P' : Scheme.{u}} (i : Z' ⟶ P) [IsClosedImmersion i] (hi : IsSquareZeroThickening i) (X : AlgSpace.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (g' : X ⟶ AlgSpace.ofScheme.obj Z') {N : Z.Modules} (hN : N.IsQuasicoherent)
    {M M' : DifferentialStackModules (ofAlgSpace X)} (w : M ⟶ M')
    (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)) :
    let N' := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let hN' := Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf
    let hX := algebraicSpace_isDeligneMumford X
    let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
    let u := schemeChartToBase U (algebraicSpaceStackMap g)
    let u' := schemeChartToBase U (algebraicSpaceStackMap g')
    let H := modulePullback.{u+1} RX (structureSheafCommRing (ofAlgSpace (AlgSpace.ofScheme.obj U.U)).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (X := ofAlgSpace X) (X' := ofAlgSpace (AlgSpace.ofScheme.obj U.U)) U.toX hX (SDM U.U))
    let b : dmModulePullbackObj hX (SDM U.U) U.toX M ⟶
      dmModulePullbackObj hX (SDM U.U) U.toX M' := H.map w
    let L := restrictModuleToSchemeCharts X
    ∀ (e : L.obj M ≅ quasiCoherentPullback X Z g N hN)
      (e' : L.obj M' ≅ quasiCoherentPullback X Z' g' N' hN')
      (s : uliftModulePresheaf.{u+1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback u).obj N).val ≅ schemeEtaleZariskiModulePresheaf U.U (dmModulePullbackObj hX (SDM U.U) U.toX M))
      (s' : uliftModulePresheaf.{u+1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback u').obj N').val ≅ schemeEtaleZariskiModulePresheaf U.U (dmModulePullbackObj hX (SDM U.U) U.toX M')),
      isChartPullbackSectionAgreement X g N hN M e U s →
      isChartPullbackSectionAgreement X g' N' hN' M' e' U s' →
      ∀ (i' : U.U ⟶ P') (r : P' ⟶ P) [IsClosedImmersion i'] [Flat r]
        (sq : IsPullback i' u' r i) (hi' : IsSquareZeroThickening i'),
      let gh := inducedEtaleRingedToposMorphism (schemeStackMap u') (SDM Z') (SDM U.U)
      let gi := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM Z')
      let gi' := inducedEtaleRingedToposMorphism (schemeStackMap i') (SDM P') (SDM U.U)
      let Q := cotangentKernelInQuotientRing.{u+1} gi.structureMap
      let B := dmModulePullbackObj hX (SDM U.U) U.toX M'
      ∀ (model : uliftModulePresheaf.{u+1} Z'.ringCatSheaf.obj N'.val ≅
          schemeEtaleZariskiModulePresheaf Z' Q),
      traceKernel_chart_conormal_model i model →
      ∀ (n : (Sheaf.modulePullback.{u+1} _ _ gh).obj Q ⟶ B) [IsIso n],
      isChartModulePullbackMap u' N' Q B model s' n →
      ∀ (z₀ : Γ((Scheme.Modules.pullback u).obj N, ⊤)),
      ∀ x₀ : (dmModulePullbackObj hX (SDM U.U) U.toX M).val.obj (op (OpenAt U.U ⊤)),
      HEq (s.hom.app (op ⊤) (ULift.up z₀)) x₀ →
    let d := squareZeroEtaleCoefficientMap hi hi' sq.w.symm
    let I := i.ker.comap r
    let a := ((Scheme.Modules.pullbackComp u' i).app i.ker.sheaf).hom ≫
      ((Scheme.Modules.pullbackCongr sq.w.symm).app i.ker.sheaf).hom ≫
      ((Scheme.Modules.pullbackComp i' r).app i.ker.sheaf).inv ≫
      (Scheme.Modules.pullback i').map (i.ker.pullbackSheafHom r)
      ∀ (g₁ l : P' ⟶ Z) (W : Z.Opens) (hg : ⊤ ≤ g₁ ⁻¹ᵁ W) (hl : ⊤ ≤ l ⁻¹ᵁ W)
        (x : Γ(Z,W)) (z : Γ(I.sheaf,⊤)),
      l.appLE W ⊤ hl x = g₁.appLE W ⊤ hg x + (show Γ(P',⊤) from I.sheafι.app ⊤ z) →
      let j := (exists_chartPullbackPoint i' ⊤).choose
      let inclusion := (cotangentSquareZeroKernel_existsUnique gi'.structureMap
        (squareZeroEtaleQuotient i' hi').1 (squareZeroEtaleQuotient i' hi').2).exists.choose
    let G := inducedEtaleRingedToposMorphism (schemeStackMap g₁) (SDM Z) (SDM P')
    let K := inducedEtaleRingedToposMorphism (schemeStackMap l) (SDM Z) (SDM P')
    let b₀ := ((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism Z)).hom.app
      (op (AsSmall.equiv.functor.obj W))).hom (ULift.up x)
    let v := ((inv n ≫ d).val.app (op (OpenAt U.U ⊤))).hom
        ((b.val.app (op (OpenAt U.U ⊤))).hom x₀)
    (∀ (p : (G.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack Z).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj (OpenAt Z W)))).obj.obj (op (OpenAt P' ⊤)))
      (r : (K.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack Z).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj (OpenAt Z W)))).obj.obj (op (OpenAt P' ⊤))),
      (inclusion.val.app (op (OpenAt U.U ⊤))).hom v =
        cotangentPulledBackRingSections gi'.geometric (𝟙 _) j
          (cotangentPulledBackRingSections K.geometric K.structureMap r b₀) -
        cotangentPulledBackRingSections gi'.geometric (𝟙 _) j
          (cotangentPulledBackRingSections G.geometric G.structureMap p b₀)) →
    i'.pullbackSections I.sheaf ⊤ z = a.app ⊤
      ((e.inv ≫ L.map w ≫ e'.hom).val.app (op U) (ULift.up z₀)).down := by
  refine fun e e' s s' hs hs' i' r hiC hr sq hi' model hmodel n hn hp z₀ x₀ hx
    g₁ l W hg hl x z hz hv => ?_
  have ht := traceKernel_chart_transport_apply.{u,u+1} X g g' hN
    (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) w U e e' s s' hs hs' z₀ x₀ hx
  refine traceKernel_ideal_difference sq hi hi' model hmodel _ s' n hp _ g₁ l W hg hl x z hz ?_
  rw [ht]
  exact hv

end HodgeAtoms.Stack
