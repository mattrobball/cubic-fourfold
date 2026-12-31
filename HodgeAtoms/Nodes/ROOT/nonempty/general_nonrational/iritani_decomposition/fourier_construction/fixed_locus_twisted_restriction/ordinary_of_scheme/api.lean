module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_bundle_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.realize_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_images
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.module_pullback

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.SchemeEtaleZariski
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- Lift the description of projected images on a scheme to ordinary weight data on its stack. -/
theorem bigJFixed_ordinary_of_scheme
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (D : SmoothProjectiveComplexVariety) {Y : Over (Spec (CommRingCat.of ℂ))} (i : D.over ⟶ Y)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (f : StackInGroupoids.Hom (OnBase F).X (schemeStack Y.left))
    (w : StackOver.Hom ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩ (OnBase F))
    (hw : w.left.IsFiberwiseEquiv)
    (hi : ∀ (U : Scheme.{0}) (k : U ⟶ D.scheme),
        (((w.left.vcomp f).app ⟨op U⟩).toFunctor.obj ⟨⟨k⟩⟩).down.as = k ≫ i.left)
    (a : Wt → Fin 1 →₀ ℤ) (ha : Function.Injective a) (hn : ∀ j, a j ≠ 0)
    (hc : ∀ j, Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
            (-(a j)) = (j : ℤ) • χ)
    {U : DifferentialStackModules (OnBase F).X} (P : (Fin 1 →₀ ℤ) → (U ⟶ U))
    (hp : ∀ b, P b ≫ P b = P b)
    {W : D.scheme.Modules} (Q : (Fin 1 →₀ ℤ) → (W ⟶ W))
    (hq : ∀ b, Q b ≫ Q b = Q b)
    (e : (dmModulePullback w.left hF.1 (schemeStack_isDeligneMumford D.scheme)).obj U ≅
      (normalChartEtaleModule D.scheme).obj W)
    (he : ∀ b, (dmModulePullback w.left hF.1 (schemeStack_isDeligneMumford D.scheme)).map
      (P b) ≫ e.hom = e.hom ≫ (normalChartEtaleModule D.scheme).map (Q b))
    (hm : ∀ j, Nonempty (Limits.image (Q (a j)) ≅
      SheafOfModules.dual (R := D.scheme.sheaf) (V j).obj))
    (hz : ∀ b, b ≠ 0 → b ∉ Set.range a → Limits.IsZero (Limits.image (Q b))) :
    bigJFixedOrdinaryGeometry F hF D i V χ f (fun b => Limits.image (P b)) := by
  choose C hv hr using fun j => bigJFixed_realize_bundle D.structureMap w hw (V j)
  let g : (schemeStack D.scheme).toSchPseudofunctor ⟶ (OnBase F).X.toSchPseudofunctor := w.left
  have hf : ∀ a, (g.app a).toFunctor.IsEquivalence := fun a =>
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hw a.as.unop
  let H := dmModulePullback w.left hF.1 (schemeStack_isDeligneMumford D.scheme)
  have : H.IsEquivalence := dmModulePullback_isEquivalence_of_bicategoryEquivalence
    (Q := schemeStack D.scheme) (V := (OnBase F).X) g.equivalenceOfIsEquivalence
    hF.1 (schemeStack_isDeligneMumford D.scheme)
  have : (nativeZariskiModuleLift D.scheme).Additive := nativeZariskiModuleLift_additive _
  have : (Sheaf.modulePullback.{1} _ _ (etaleZariskiRingedToposMorphism D.scheme)).Additive :=
    modulePullback_additive.{1} _ _ _
  have h (b) := bigJFixed_chart_images H (normalChartEtaleModule D.scheme)
    (P b) (hp b) (Q b) (hq b) e (he b)
  exact ⟨w, hw, hi, C, hv, hr, a, ha, hn, hc,
    fun j => (h (a j)).1 _ _ (bigJFixed_dual_bundle_eval w.left hF.1 (C j) (V j) (hv j)) (hm j),
    fun b h1 h2 => (h b).2 (hz b h1 h2)⟩

end HodgeAtoms
