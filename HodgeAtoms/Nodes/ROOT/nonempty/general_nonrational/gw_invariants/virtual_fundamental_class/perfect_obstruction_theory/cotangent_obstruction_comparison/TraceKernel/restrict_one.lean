module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictModuleToSchemeCharts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_derivation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_derivation.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option quotPrecheck false

universe u

/-- A section pushed forward along a morphism of ringed sites takes one to the original section evaluated on one at the image object. -/
theorem dmTraceKernel_restrict_one
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F : C ⥤ D} [F.IsContinuous J K]
    {S : Sheaf J CommRingCat.{u}} {R : Sheaf K CommRingCat.{u}}
    (φ : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj (ringCatSheaf R))
    {M : SheafOfModules.{u} (ringCatSheaf R)}
    (σ : SheafOfModules.unit (ringCatSheaf R) ⟶ M) (U : Cᵒᵖ) :
    (Functor.LaxMonoidal.ε (SheafOfModules.pushforward φ) ≫
      (SheafOfModules.pushforward φ).map σ).val.app U
        (1 : (ringCatSheaf S).obj.obj U) =
      σ.val.app (F.op.obj U) (1 : (ringCatSheaf R).obj.obj (F.op.obj U)) := by
  rw [SheafOfModules.pushforward_ε]
  exact congrArg (σ.val.app (F.op.obj U)) (map_one (φ.hom.app U).hom)

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor

/-- At a scheme chart the restriction of a module section applied to one is the original section on the underlying étale object applied to one. -/
theorem dmTraceKernel_chart_restrict_one
    (X : AlgSpace.{u}) {M : DifferentialStackModules (ofAlgSpace X)}
    (σ : 𝟙_ (DifferentialStackModules (ofAlgSpace X)) ⟶ M)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)) :
    let SX := (ofAlgSpace X).toSchPseudofunctor
    let RX := structureSheafCommRing SX
    let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf SX,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let G := inducedFunctor (fun Q : SchemeChartEtaleObjectData SX => Q.object)
    let H : DifferentialStackModules (ofAlgSpace X) ⥤ SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      restrictModuleToSchemeCharts X
    letI := schemeChartsDense X
    letI : H.LaxMonoidal := SheafOfModules.pushforwardLaxMonoidal (F := G) (R := RX) (S := RC) _
    (Functor.LaxMonoidal.ε H ≫ H.map σ).val.app (op V) (1 : (ringCatSheaf RC).obj.obj (op V)) =
      σ.val.app (op V.object) (1 : (ringCatSheaf RX).obj.obj (op V.object)) := by
  intro SX RX RC G H
  let _ := schemeChartsDense X
  let e : RC ≅ (G.sheafPushforwardContinuous CommRingCat.{u + 1} (Et X) (etaleTopology SX)).obj RX :=
    sheafificationIso RC ≪≫
      (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility (Et X) (etaleTopology SX) G _).app
        (structurePresheaf SX)
  exact dmTraceKernel_restrict_one (F := G) (S := RC) (R := RX)
    ((sheafCompose (Et X) (forget₂ CommRingCat RingCat.{u + 1})).map e.hom) σ (op V)

open MonoidalClosed Functor.LaxMonoidal Functor.OplaxMonoidal
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)

/-- The chart derivation at one equals the ordinary coevaluation section pulled back to the underlying étale object and evaluated at one. -/
theorem dmTraceKernel_chart_derivation_one
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P Y) (πP : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (Ω : DifferentialStackModules Y) (J : DifferentialStackModules T)
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) Ω) :
    let hX := algebraicSpace_isDeligneMumford X
    let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y))
    let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let RY := structureSheafCommRing Y.toSchPseudofunctor
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
    let a := inducedEtaleRingedToposMorphism fP hY hP
    let b := inducedEtaleRingedToposMorphism r hP hX
    let F := modulePullback RY RP a
    let G := modulePullback RP RX b
    let H : DifferentialStackModules (ofAlgSpace X) ⥤ SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      restrictModuleToSchemeCharts X
    letI := modulePullbackMonoidal RY RP a
    letI := modulePullbackMonoidal RP RX b
    letI := schemeChartsDense X
    letI : H.LaxMonoidal := SheafOfModules.pushforwardLaxMonoidal
      (F := inducedFunctor (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor =>
        Q.object)) (R := RX) (S := RC) _
    ∀ (p : ExactPairing TY Ω), @ExactPairing.evaluation _ _ _ TY Ω p =
        (ihom.ev Ω).app (𝟙_ (DifferentialStackModules Y)) →
    ∀ (φ : dmModulePullbackObj hY hP fP Ω ⟶ dmModulePullbackObj hT hP πP J),
    ∀ (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)),
      let W := dmModulePullbackObj hY hP fP TY
      let N := dmModulePullbackObj hY hP fP Ω
      let u : 𝟙_ (DifferentialStackModules P) ⟶ W ⊗ N :=
        ε F ≫ F.map (@ExactPairing.coevaluation _ _ _ TY Ω p) ≫ δ F TY Ω
      let σ := u ≫ W ◁ φ
      let τ := dmTraceKernel_chart_derivation hY hT hP fP πP X r Ω J hΩ (H.map (G.map φ))
      τ.val.app (op V) (1 : (O X).obj.obj (op V)) =
        (ε G ≫ G.map σ).val.app (op V.object) (1 : (ringCatSheaf RX).obj.obj (op V.object)) := by
  refine fun p hp φ V => ?_
  dsimp only
  rw [← dmTraceKernel_chart_derivation_pullback hY hT hP fP πP X r Ω J hΩ p hp φ]
  exact dmTraceKernel_chart_restrict_one X _ V

end HodgeAtoms.Stack
