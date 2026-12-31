module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_derivation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Under a strong monoidal functor, contracting the transported coevaluation with a morphism on its second factor represents that morphism under the transported evaluation. -/
theorem traceKernel_section_eval
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] {V Ω : C} [ExactPairing V Ω] {J : D} (φ : F.obj Ω ⟶ J) :
    F.obj Ω ◁ ((ε F ≫ F.map (η_ V Ω) ≫ δ F V Ω) ≫ F.obj V ◁ φ) ≫
      (α_ (F.obj Ω) (F.obj V) J).inv ≫
      ((μ F Ω V ≫ F.map (ε_ V Ω) ≫ η F) ▷ J) ≫ (λ_ J).hom =
    (ρ_ (F.obj Ω)).hom ≫ φ := by
  rw [← Functor.mapExactPairing_coevaluation (F := F) V Ω, ← Functor.mapExactPairing_evaluation (F := F) V Ω]
  rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, leftUnitor_naturality, ExactPairing.coevaluation_evaluation_assoc,
    Iso.inv_hom_id_assoc]

/-- A lax monoidal functor sends a section realizing a morphism by contraction to a section realizing the image morphism under the induced evaluation. -/
theorem traceKernel_section_eval_map
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.LaxMonoidal] {Ω M J : C}
    (σ : 𝟙_ C ⟶ M) (e : Ω ⊗ M ⟶ J) (φ : Ω ⟶ J)
    (h : Ω ◁ σ ≫ e = (ρ_ Ω).hom ≫ φ) :
    F.obj Ω ◁ (ε F ≫ F.map σ) ≫ μ F Ω M ≫ F.map e =
      (ρ_ (F.obj Ω)).hom ≫ F.map φ := by
  rw [whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, ← F.map_comp, h,
    F.map_comp, Functor.LaxMonoidal.right_unitality F Ω]
  simp only [Category.assoc]

/-- After strong monoidal pullback of a dual pair, a second pullback and restriction by lax monoidal functors, the section constructed by coevaluation still contracts to the transported map. -/
theorem traceKernel_section_eval_three_step
    {C : Type*} [Category* C] [MonoidalCategory C]
    {D : Type*} [Category* D] [MonoidalCategory D]
    {E : Type*} [Category* E] [MonoidalCategory E]
    {B : Type*} [Category* B] [MonoidalCategory B]
    {F : C ⥤ D} {hF : F.Monoidal} {G : D ⥤ E} {hG : G.LaxMonoidal}
    {H : E ⥤ B} {hH : H.LaxMonoidal}
    {V Ω : C} {J : D} {p : ExactPairing V Ω}
    {ev : Ω ⊗ V ⟶ 𝟙_ C} (hp : @ExactPairing.evaluation _ _ _ V Ω p = ev)
    {φ : F.obj Ω ⟶ J} :
    letI := hF
    letI := hG
    letI := hH
    letI := p
    H.obj (G.obj (F.obj Ω)) ◁ (ε H ≫ H.map (ε G ≫ G.map
        ((ε F ≫ F.map (η_ V Ω) ≫ δ F V Ω) ≫ F.obj V ◁ φ))) ≫
      μ H _ _ ≫ H.map (μ G _ _ ≫ G.map
        ((α_ (F.obj Ω) (F.obj V) J).inv ≫ ((μ F Ω V ≫ F.map ev ≫ η F) ▷ J) ≫
          (λ_ J).hom)) =
      (ρ_ (H.obj (G.obj (F.obj Ω)))).hom ≫ H.map (G.map φ) := by
  let _ := hF
  let _ := hG
  let _ := hH
  let _ := p
  subst ev
  exact traceKernel_section_eval_map H _ _ _
    (traceKernel_section_eval_map G _ _ _ (traceKernel_section_eval F φ))

/-- For an ordinary map from pulled differentials to a pulled ideal, the chart derivation is the restriction of the pullback of its corresponding section obtained by coevaluation with the dual bundle. -/
theorem dmTraceKernel_chart_derivation_pullback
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
      let σ := (ε F ≫ F.map (@ExactPairing.coevaluation _ _ _ TY Ω p) ≫ δ F TY Ω) ≫
        F.obj TY ◁ φ
      ε H ≫ H.map (ε G ≫ G.map σ) =
        dmTraceKernel_chart_derivation hY hT hP fP πP X r Ω J hΩ (H.map (G.map φ)) := by
  refine fun p hp φ => ?_
  apply (dmTraceKernel_chart_derivation_spec hY hT hP fP πP X r Ω J hΩ _ _).2
  unfold dmTensorCoefficientEvaluation
  dsimp only
  exact traceKernel_section_eval_three_step hp

end HodgeAtoms.Stack
