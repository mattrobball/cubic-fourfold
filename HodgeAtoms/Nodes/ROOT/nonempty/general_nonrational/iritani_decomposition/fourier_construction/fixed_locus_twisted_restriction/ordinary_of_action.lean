module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_images
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.native_projector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eigen_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scalar_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_of_scheme.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.SchemeEtaleZariski
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

open MonoidalClosed MonoidalCategory
local notation "wt" => Fin 1 →₀ ℤ
local notation "sc" M:max p:max b:max => Scheme.Modules.globalSectionsSmul M
  ((p).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ ((b) 0))))

/-- Recover ordinary weight geometry from the action at two, its action on
the normal pairings, and the trivial action on the quotient. -/
theorem bigJFixed_ordinary_of_action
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
    (horth : ∀ b c, b ≠ c → P b ≫ P c = 0)
    {W : D.scheme.Modules} (hW : SheafOfModules.isFiniteLocallyFree D.scheme.ringCatSheaf W)
    (e : (dmModulePullback w.left hF.1 (schemeStack_isDeligneMumford D.scheme)).obj U ≅
      (normalChartEtaleModule D.scheme).obj W)
    (C : FiniteLocallyFreeSheaf D.scheme)
    (v : ∀ j, (V j).obj ⟶ (FiniteLocallyFreeSheaf.dual C).obj)
    (p : ∀ j, (FiniteLocallyFreeSheaf.dual C).obj ⟶ (V j).obj)
    (hs : ∀ j, v j ≫ p j = 𝟙 _) (ht : ∑ j, p j ≫ v j = 𝟙 _)
    (ho : ∀ j k, j ≠ k → v j ≫ p k = 0)
    {R : D.scheme.Modules} (z : C.obj ⟶ W) [Mono z] (q : W ⟶ R)
    (hz : z ≫ q = 0) (hex : (ShortComplex.mk z q hz).Exact)
    (L : W ⟶ W) (T : C.obj ⟶ C.obj) (hiL : z ≫ L = T ≫ z)
    (hl : L ≫ q = q)
    (hr : let r := fun j => (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
        (pre (v j)).app (𝟙_ D.scheme.Modules)
      ∀ j, T ≫ r j = r j ≫ sc (FiniteLocallyFreeSheaf.dual (V j)).obj D.structureMap (a j))
    (J : DifferentialStackModules (OnBase F).X ⥤ DifferentialStackModules (schemeStack D.scheme))
    [J.PreservesZeroMorphisms]
    (k : J ≅ dmModulePullback w.left hF.1 (schemeStack_isDeligneMumford D.scheme))
    (hdet : ∀ f g : J.obj U ⟶ J.obj U, (∀ b, f ≫ J.map (P b) = g ≫ J.map (P b)) → f = g)
    (α : J.obj U ⟶ J.obj U) (m : (wt) → (J.obj U ⟶ J.obj U))
    (hα : α ≫ (k.app U ≪≫ e).hom = (k.app U ≪≫ e).hom ≫ (normalChartEtaleModule D.scheme).map L)
    (hm : ∀ b, m b ≫ (k.app U ≪≫ e).hom = (k.app U ≪≫ e).hom ≫
      (normalChartEtaleModule D.scheme).map (sc W D.structureMap b))
    (he : ∀ b, J.map (P b) ≫ α = J.map (P b) ≫ m b) :
    bigJFixedOrdinaryGeometry F hF D i V χ f (fun b => Limits.image (P b)) := by
  let H := dmModulePullback w.left hF.1 (schemeStack_isDeligneMumford D.scheme)
  obtain ⟨Q, hq, hQ⟩ := bigJFixed_native_projector H P hp hW e
  let G := normalChartEtaleModule D.scheme
  have : (nativeZariskiModuleLift D.scheme).Additive := nativeZariskiModuleLift_additive _
  have : (Sheaf.modulePullback.{1} _ _ (etaleZariskiRingedToposMorphism D.scheme)).Additive :=
    modulePullback_additive.{1} _ _ _
  have hg := (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree D.scheme hW hW).1
  let E := k.app U ≪≫ e
  have hj (b) : J.map (P b) ≫ E.hom = E.hom ≫ G.map (Q b) := by
    change J.map (P b) ≫ k.hom.app U ≫ e.hom = (k.hom.app U ≫ e.hom) ≫ G.map (Q b)
    rw [← Category.assoc, k.hom.naturality, Category.assoc, Category.assoc]
    exact congrArg (k.hom.app U ≫ ·) (hQ b)
  obtain ⟨s, hv, h0, hd⟩ := bigJFixed_scalar_separation D.structureMap
  obtain ⟨hoQ, hdQ, heQ⟩ := bigJFixed_eigen_chart G hg E (fun b => J.map (P b)) Q hj
    (fun b c h => by rw [← J.map_comp, horth b c h, J.map_zero]) hdet α L hα m
    (fun b => (s b).app W) (fun b => by rw [hv]; exact hm b) he
  obtain ⟨h1, h2⟩ := bigJFixed_spectral_images C V v p hs ht ho z q hz hex a ha hn
    Q hq hoQ hdQ s hd L T hiL (by rw [h0, Category.comp_id, hl])
    (by intro r j; rw [hv]; exact hr j) heQ
  exact bigJFixed_ordinary_of_scheme F hF D i V χ f w hw hi a ha hn hc P hp Q hq e hQ h1 h2

end HodgeAtoms
