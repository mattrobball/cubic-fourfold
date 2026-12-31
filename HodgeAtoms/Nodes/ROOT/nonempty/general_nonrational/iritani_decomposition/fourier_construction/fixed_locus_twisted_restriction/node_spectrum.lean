module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_images
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.native_projector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eigen_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scalar_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_images
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.SchemeEtaleZariski
namespace HodgeAtoms.Stack
open MonoidalClosed MonoidalCategory
set_option quotPrecheck false
local notation "wt" => Fin 1 →₀ ℤ
local notation "sc" M:max p:max b:max => Scheme.Modules.globalSectionsSmul M
  ((p).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ ((b) 0))))
open CategoryTheory.Limits

/-- For a chart identified with a cotangent module, identify the images of the
projectors of the inverse differential by testing against the normal bundle. -/
theorem bigJFixed_node_spectrum (D : SmoothProjectiveComplexVariety)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (a : Wt → wt) (ha : Function.Injective a) (hn : ∀ j, a j ≠ 0)
    {W : D.scheme.Modules} (hW : SheafOfModules.isFiniteLocallyFree D.scheme.ringCatSheaf W)
    (C : FiniteLocallyFreeSheaf D.scheme)
    (v : ∀ j, (V j).obj ⟶ (FiniteLocallyFreeSheaf.dual C).obj)
    (p : ∀ j, (FiniteLocallyFreeSheaf.dual C).obj ⟶ (V j).obj)
    (hs : ∀ j, v j ≫ p j = 𝟙 _) (ht : ∑ j, p j ≫ v j = 𝟙 _)
    (ho : ∀ j k, j ≠ k → v j ≫ p k = 0)
    {R : D.scheme.Modules} (z : C.obj ⟶ W) [Mono z] (q : W ⟶ R)
    (hz : z ≫ q = 0) (hex : (ShortComplex.mk z q hz).Exact)
    (Φ : W ⟶ W) (T : C.obj ⟶ C.obj) (hi : T ≫ z ≫ Φ = z) (hl : Φ ≫ q = q)
    (hr : let r := fun j => (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
        (pre (v j)).app (𝟙_ D.scheme.Modules)
      ∀ j, T ≫ r j = r j ≫ sc (FiniteLocallyFreeSheaf.dual (V j)).obj D.structureMap (a j))
    {U : DifferentialStackModules (schemeStack D.scheme)}
    (α : U ≅ U) (e : U ≅ (normalChartEtaleModule D.scheme).obj W)
    (hΦ : α.inv ≫ e.hom = e.hom ≫ (normalChartEtaleModule D.scheme).map Φ)
    (P : wt → (U ⟶ U)) (hp : ∀ b, P b ≫ P b = P b)
    (hoP : ∀ b c, b ≠ c → P b ≫ P c = 0)
    (hdP : ∀ f g : U ⟶ U, (∀ b, f ≫ P b = g ≫ P b) → f = g)
    (he : ∀ b, (2 ^ (-b 0).toNat : ℕ) • (P b ≫ α.hom) = (2 ^ (b 0).toNat : ℕ) • P b) :
    (∀ j, Nonempty (Limits.image (P (a j)) ≅
      (normalChartEtaleModule D.scheme).obj (V j).dual.obj)) ∧
    ∀ b, b ≠ 0 → b ∉ Set.range a → Limits.IsZero (Limits.image (P b)) := by
  let G := normalChartEtaleModule D.scheme
  have : (nativeZariskiModuleLift D.scheme).Additive := nativeZariskiModuleLift_additive _
  have : (Sheaf.modulePullback.{1} _ _ (etaleZariskiRingedToposMorphism D.scheme)).Additive :=
    modulePullback_additive.{1} _ _ _
  have hg := normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree D.scheme hW hW
  obtain ⟨Q, hq, hQ⟩ := bigJFixed_native_projector (𝟭 _) P hp hW e
  obtain ⟨L, hΦL, hLΦ, heL⟩ := bigJFixed_node_iso G hg e α Φ hΦ P Q hQ he
  obtain ⟨hoQ, hdQ, -⟩ := bigJFixed_eigen_chart G hg.1 e P Q hQ hoP hdP α.inv Φ hΦ
    (fun _ => α.inv) (fun _ => Φ) (fun _ => hΦ) (fun _ => rfl)
  have hiL : z ≫ L = T ≫ z := by
    calc
      _ = (T ≫ z ≫ Φ) ≫ L := congrArg (· ≫ L) hi.symm
      _ = _ := by rw [Category.assoc, Category.assoc, hΦL, Category.comp_id]
  have hlq : L ≫ q = q := by
    calc
      _ = L ≫ Φ ≫ q := congrArg (L ≫ ·) hl.symm
      _ = q := by rw [← Category.assoc, hLΦ, Category.id_comp]
  obtain ⟨s, hv, h0, hd⟩ := bigJFixed_scalar_separation D.structureMap
  obtain ⟨h1, h2⟩ := bigJFixed_spectral_images C V v p hs ht ho z q hz hex a ha hn
    Q hq hoQ hdQ s hd L T hiL (by rw [h0, Category.comp_id, hlq])
    (by intro r j; rw [hv]; exact hr j)
    (fun b => by rw [hv]; exact bigJFixed_node_eigen D W b (Q b) L (heL b))
  have h (b) := bigJFixed_chart_images (𝟭 _) G (P b) (hp b) (Q b) (hq b) e (hQ b)
  exact ⟨fun j => (h (a j)).1 _ (V j).dual.obj ⟨Iso.refl _⟩ (h1 j),
    fun b h0 hba => (h b).2 (h2 b h0 hba)⟩
end HodgeAtoms.Stack
