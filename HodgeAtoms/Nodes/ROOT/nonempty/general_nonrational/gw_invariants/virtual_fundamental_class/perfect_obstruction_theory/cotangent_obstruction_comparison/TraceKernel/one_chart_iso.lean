module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.one_chart.api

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

/-- Transport the restricted extension along the prescribed coefficient
isomorphism while keeping the middle term and quotient unchanged. -/
theorem dmCohomClass_one_chart_iso (X : AlgSpace.{u}) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let J := schemeObjectSite S
    let K := etaleTopology S
    let r := inducedFunctor (fun Q : SchemeChartEtaleObjectData S => Q.object)
    letI := schemeChartsDense X
    letI : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    letI : HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    let R := r.sheafPushforwardContinuous AddCommGrpCat.{u + 1} J K
    letI : R.Additive := R.additive_of_preserves_binary_products
    ∀ (B : Sheaf K RingCat.{u + 1}) [HasDerivedCategory.{w} (SheafOfModules.{u+1} B)]
      [HasExt.{w} (SheafOfModules.{u+1} B)]
      {E : ShortComplex (SheafOfModules.{u+1} B)} (hE : E.ShortExact)
      (σ : SheafOfModules.unit B ⟶ E.X₃),
    let T := DerivedCategory.singleFunctor (SheafOfModules.{u+1} B) 0
    let t := ((DerivedCategory.singleFunctors (SheafOfModules.{u+1} B)).shiftIso
      (1 : ℤ) (-1) 0 (by decide)).hom.app E.X₁
    let E' := (E.map (SheafOfModules.toSheaf B)).map R
    ∀ {F : Sheaf J AddCommGrpCat.{u+1}} (e : E'.X₁ ≅ F),
    ∃ (h₀ : (e.inv ≫ E'.f) ≫ E'.g = 0)
      (hD : (ShortComplex.mk (e.inv ≫ E'.f) E'.g h₀).ShortExact) (q : Sheaf.H E'.X₃ 0),
      Sheaf.H.map e.hom 1 (restrictEtaleCohomologyToSchemeCharts X _ 1
        (moduleSheafCohomologyComparison B E.X₁ 1 ((T.map σ ≫ hE.singleδ) ≫ t))) =
        Sheaf.H.δ hD 0 1 rfl q ∧
      ∀ V : InducedCategory (AlgebraicSpaceEtaleObject S)
        (fun Q : SchemeChartEtaleObjectData S => Q.object),
        E'.X₃.ΓRes (op V) (HodgeAtoms.PseudoTorsor.hZeroEquivGamma.{u+1,u+1,u+1,u+1} E'.X₃ q) =
          σ.val.app (op V.object) (1 : B.obj.obj (op V.object)) := by
  intro S J K r R B hB he E hE σ T t E' F e
  letI := schemeChartsDense X
  letI : R.Additive := R.additive_of_preserves_binary_products
  have h₀ : (e.inv ≫ E'.f) ≫ E'.g = 0 := by rw [Category.assoc, E'.zero, comp_zero]
  let D := ShortComplex.mk (e.inv ≫ E'.f) E'.g h₀
  let φ : E' ≅ D := ShortComplex.isoMk e (Iso.refl _) (Iso.refl _)
    ((e.hom_inv_id_assoc E'.f).trans (Category.comp_id _).symm)
    ((Category.id_comp E'.g).trans (Category.comp_id _).symm)
  have hD := ShortComplex.shortExact_of_iso φ ((hE.map_of_exact (SheafOfModules.toSheaf B)).map_of_exact R)
  obtain ⟨q, hq, hv⟩ := dmCohomClass_one_chart X B hE hD φ.hom σ
  exact ⟨h₀, hD, q, hq, hv⟩

end HodgeAtoms.Stack
