module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_images
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.native_projector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eigen_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scalar_separation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_images
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_blocks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_map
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

/-- The moving spectral retracts of the actual cotangent chart. -/
theorem bigJFixed_node_blocks (D : SmoothProjectiveComplexVariety)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (a : Wt → wt) (ha : Function.Injective a) (hn : ∀ j, a j ≠ 0)
    {W : D.scheme.Modules} (hW : SheafOfModules.isFiniteLocallyFree D.scheme.ringCatSheaf W)
    (C : FiniteLocallyFreeSheaf D.scheme)
    (v : ∀ j, (V j).obj ⟶ (FiniteLocallyFreeSheaf.dual C).obj)
    (p : ∀ j, (FiniteLocallyFreeSheaf.dual C).obj ⟶ (V j).obj)
    (hs : ∀ j, v j ≫ p j = 𝟙 _) (ht : ∑ j, p j ≫ v j = 𝟙 _)
    (ho : ∀ j k, j ≠ k → v j ≫ p k = 0)
    {R : D.scheme.Modules} (z : C.obj ⟶ W) [Mono z] (q : W ⟶ R)
    (hz : z ≫ q = 0) (hex : (ShortComplex.mk z q hz).ShortExact)
    (Φ : W ⟶ W) (T : C.obj ⟶ C.obj) (hi : T ≫ z ≫ Φ = z) (hl : Φ ≫ q = q)
    (hr : let r := fun j => (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
        (pre (v j)).app (𝟙_ D.scheme.Modules)
      ∀ j, T ≫ r j = r j ≫ sc (FiniteLocallyFreeSheaf.dual (V j)).obj D.structureMap (a j))
    {U : DifferentialStackModules (schemeStack D.scheme)}
    (α : U ≅ U) (e : U ≅ (normalChartEtaleModule D.scheme).obj W)
    (hΦ : α.inv ≫ e.hom = e.hom ≫ (normalChartEtaleModule D.scheme).map Φ)
    (x : wt → (U ⟶ U))
    (hx : ∀ b, (2 ^ (-b 0).toNat : ℕ) • x b = (2 ^ (b 0).toNat : ℕ) • 𝟙 U) :
    (∀ j, ∃ P : Retract ((normalChartEtaleModule D.scheme).obj (V j).dual.obj) U,
      bigJFixed_spectral_retract (α.hom - x (a j)) P) ∧
    ∀ b, b ≠ 0 → b ∉ Set.range a → IsIso (α.hom - x b) := by
  let G := normalChartEtaleModule D.scheme
  have : (nativeZariskiModuleLift D.scheme).Additive := nativeZariskiModuleLift_additive _
  have : (Sheaf.modulePullback.{1} _ _ (etaleZariskiRingedToposMorphism D.scheme)).Additive :=
    modulePullback_additive.{1} _ _ _
  have hg := normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree D.scheme hW hW
  obtain ⟨L,hL⟩ := hg.2 (e.inv ≫ α.hom ≫ e.hom)
  have h : α.hom ≫ e.hom = e.hom ≫ G.map L := by rw [hL,Iso.hom_inv_id_assoc]
  have hΦL : Φ ≫ L = 𝟙 W := by
    apply hg.1
    apply (cancel_epi e.hom).mp
    rw [G.map_comp,G.map_id,← Category.assoc,← hΦ,Category.assoc,← h,
      Iso.inv_hom_id_assoc,Category.comp_id]
  have hLΦ : L ≫ Φ = 𝟙 W := by
    apply hg.1
    apply (cancel_epi e.hom).mp
    rw [G.map_comp,G.map_id,← Category.assoc,← h,Category.assoc,← hΦ,
      Iso.hom_inv_id_assoc,Category.comp_id]
  have hiL : z ≫ L = T ≫ z := by
    calc
      _ = (T ≫ z ≫ Φ) ≫ L := congrArg (· ≫ L) hi.symm
      _ = _ := by rw [Category.assoc, Category.assoc, hΦL, Category.comp_id]
  have hlq : L ≫ q = q := by
    calc
      _ = L ≫ Φ ≫ q := congrArg (L ≫ ·) hl.symm
      _ = q := by rw [← Category.assoc, hLΦ, Category.id_comp]
  obtain ⟨s, hv, h0, hd⟩ := bigJFixed_scalar_separation D.structureMap
  let r := fun j => (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫ (pre (v j)).app (𝟙_ D.scheme.Modules)
  obtain ⟨m,hm,htm,hom⟩ := bigJFixed_dual_splitting C V v p hs ht ho
  obtain ⟨h1,h2⟩ := bigJFixed_spectral_blocks z q hz hex (fun j => (V j).dual.obj) r m hm htm hom
    a ha hn s hd T L hiL (by intro j; rw [hv]; exact hr j) (by rw [h0,Category.comp_id,hlq])
  let y : wt → (W ⟶ W) := fun b => (s b).app W
  have eq (b) : α.hom - x b = e.hom ≫ G.map (L - y b) ≫ e.inv := by
    obtain ⟨u,hu⟩ := hg.2 (e.inv ≫ x b ≫ e.hom)
    have he : (2 ^ (-b 0).toNat : ℕ) • (𝟙 W ≫ u) = (2 ^ (b 0).toNat : ℕ) • 𝟙 W := by
      apply hg.1
      rw [Category.id_comp,G.map_nsmul,G.map_nsmul,hu,G.map_id,← Preadditive.comp_nsmul,
        ← Preadditive.nsmul_comp,hx,Preadditive.nsmul_comp,Category.id_comp,
        Preadditive.comp_nsmul,Iso.inv_hom_id]
    have hy : u = y b := by
      have ht := bigJFixed_node_eigen D W b (𝟙 W) u he
      rw [Category.id_comp,Category.id_comp] at ht
      exact ht.trans (hv b W).symm
    rw [← hy,G.map_sub,hL,hu,Preadditive.sub_comp,Preadditive.comp_sub]
    simp only [Category.assoc,Iso.hom_inv_id,Iso.hom_inv_id_assoc,Category.comp_id]
  constructor
  · intro j
    obtain ⟨P,hP⟩ := h1 j
    rw [eq]
    exact ⟨_,bigJFixed_spectral_transport _ e _ (bigJFixed_spectral_map G _ P hP)⟩
  · intro b hb hba
    have : IsIso (L - y b) := h2 b hb hba
    rw [eq]
    infer_instance
end HodgeAtoms.Stack
