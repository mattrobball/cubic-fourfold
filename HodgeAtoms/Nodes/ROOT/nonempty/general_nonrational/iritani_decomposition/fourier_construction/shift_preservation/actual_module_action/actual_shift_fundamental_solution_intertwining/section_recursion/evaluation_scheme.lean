module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.realization_restrict
public noncomputable section
open CategoryTheory AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The evaluation equation transports the inverse action on a summand
of the target cotangent to the restricted moduli cotangent. -/
theorem evaluationEigenTransport {C D : Type*} [Category* C] [Category* D]
    (T : C ⥤ D) {K V : C} {A M : D} (H : A ≅ T.obj V)
    (φ : A ⟶ A) (Φ : V ⟶ V) (l : K ⟶ V) (τ : K ⟶ K)
    (δ : A ⟶ M) (α : M ⟶ M)
    (hH : φ ≫ H.hom = H.hom ≫ T.map Φ) (hl : τ ≫ l ≫ Φ = l)
    (hδ : φ ≫ δ ≫ α = δ) :
    (T.map l ≫ H.inv ≫ δ) ≫ α = T.map τ ≫ T.map l ≫ H.inv ≫ δ := by
  have he : T.map Φ ≫ H.inv = H.inv ≫ φ := by
    rw [← cancel_mono H.hom, Category.assoc, Category.assoc, hH,
      Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
  have h := congrArg (fun x => T.map x ≫ H.inv ≫ δ ≫ α) hl
  simp only [Functor.map_comp, Category.assoc, reassoc_of% he, hδ] at h
  simpa only [Category.assoc] using h.symm

/-- Test an ordinary summand of the cotangent space at a fixed evaluation
using the chosen comparison from scheme to small étale differentials. -/
theorem fixedEvaluationSchemeTest
    (Y F : Scheme.{0}) (i : F ⟶ Y) (g : Y ⟶ Y) (ca : i = i ≫ g)
    (Ω : Y.Modules) (d : (Scheme.Modules.pullback g).obj Ω ⟶ Ω)
    (ΩY : DifferentialStackModules (schemeStack Y)) :
    let hY := schemeStack_isDeligneMumford Y
    let hF := schemeStack_isDeligneMumford F
    let i' := schemeStackMap i
    let a := schemeStackMap g
    let C := dmModulePullback i' hY hF
    ∀ (ha : i' = i'.vcomp a) (D : (dmModulePullback a hY hY).obj ΩY ≅ ΩY)
      (E : ΩY ≅ (normalChartEtaleModule Y).obj Ω),
      D.hom ≫ E.hom = (dmModulePullback a hY hY).map E.hom ≫
        (bigJFixed_pullback_comparison g).inv.app Ω ≫ (normalChartEtaleModule Y).map d →
      let V := (Scheme.Modules.pullback i).obj Ω
      let Φ : V ⟶ V :=
        (Scheme.Modules.pullbackCongr ca).hom.app Ω ≫
          (Scheme.Modules.pullbackComp i g).inv.app Ω ≫ (Scheme.Modules.pullback i).map d
      let φ : C.obj ΩY ⟶ C.obj ΩY :=
        (dmModulePullbackCongr hY hF ha).hom.app ΩY ≫
        (dmModulePullbackComp i' a hF hY hY).inv.app ΩY ≫ C.map D.hom
      let H : C.obj ΩY ≅ (normalChartEtaleModule F).obj V :=
        C.mapIso E ≪≫ ((bigJFixed_pullback_comparison i).app Ω).symm
      ∀ (K : F.Modules) (l : K ⟶ V) (τ : K ⟶ K), τ ≫ l ≫ Φ = l →
      ∀ (M : DifferentialStackModules (schemeStack F)) (δ : C.obj ΩY ⟶ M) (α : M ⟶ M),
        φ ≫ δ ≫ α = δ →
        ((normalChartEtaleModule F).map l ≫ H.inv ≫ δ) ≫ α =
          (normalChartEtaleModule F).map τ ≫ (normalChartEtaleModule F).map l ≫ H.inv ≫ δ := by
  intro hY hF i' a C ha D E he V Φ φ H K l τ hl M δ α hδ
  exact evaluationEigenTransport (normalChartEtaleModule F) H φ Φ l τ δ α
    (bigJFixed_realization_restrict Y F i g ca Ω d ΩY ha D E he) hl hδ

end HodgeAtoms
