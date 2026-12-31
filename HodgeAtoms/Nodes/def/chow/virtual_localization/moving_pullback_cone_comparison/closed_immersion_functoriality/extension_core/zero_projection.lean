module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.vertical_conormal
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_vistoli_cone_equivalence.biprod_projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.horizontal_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.project_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tower_parameter
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tower_atlas
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tower_arrows
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.embedding_chart_id
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pullback_id
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.section_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.section_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_vistoli_cone_equivalence.biprod_projection.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  {hM : IsSeparatedDMFiniteType M} {hB : SmoothAlgebraicStackOfDimension B b}
  {p : StackOver.Hom M B} {E : RelativePerfectObstructionTheory p.left hM.1 hB.1}
  {r₁ r₀ : ℕ} (H : BehrendFantechiConeWitness hM hB p E r₁ r₀)
  {F : StackOver (Spec (CommRingCat.of k))} {hF : IsSeparatedDMFiniteType F}
  {w : StackOver.Hom F M} {s : ℕ} {N : StackFiniteLocallyFreeModule F.X}
  (G : NormalConeEmbeddingInBundle w hF s (stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) N))

/-- The map on zero fibres intertwines the embedded cones and the horizontal projection. -/
theorem coneSpecialization_zeroProjection
    (ν : StackConormalSurjection w.left N)
    (hG : G.IsInducedBy (𝟙 M.X.toSchPseudofunctor)
      (λ_ (show F.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left) ≪≫
       (ρ_ (show F.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left)).symm) ν)
    (hstd :
      let N := stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) N
      ∀ {Y : StackInGroupoids.{0}}
      (f : Y.toSchPseudofunctor ⟶
        (cartesianBundleSectionStack F.X (bundleSectionSheaf F.X N)).1.toSchPseudofunctor)
      (y : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor),
      G.bundle.universal.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)) =
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf F.X N) f y).trans
            (congrArg (fun G => G.obj y)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f
                (cartesianBundleSectionStack F.X (bundleSectionSheaf F.X N)).2.1))).symm).op
          (cast (congrArg (fun P => (P ⋙ CategoryTheory.forget AddCommGrpCat).obj
              (op (cartesianBundleSectionStack_base (bundleSectionSheaf F.X N) f y)))
            (bundleSectionSheaf_obj F.X N))
            (cartesianBundleSectionStack_sec (bundleSectionSheaf F.X N) f y))) :
      let V := bundleTotalSpace hM.1 H.V₁
      let π := bundleProj hM.1 H.V₁
      let total := stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁)
        (stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) N)
      ∀ (z : StackOver.Hom F V) (hz : z.left = w.left.vcomp H.V₁.zero),
        ∀ (L : NormalConeEmbeddingInBundle z hF (r₁+s) total)
          (lam : StackConormalSurjection z.left total) (L' : NormalConeEmbeddingInBundle z hF (r₁+s)
          (stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) total))
          (_ : HEq L L') (_ : L'.IsInducedBy (𝟙 V.X.toSchPseudofunctor)
          (λ_ (show F.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from z.left) ≪≫
            (ρ_ (show F.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from z.left)).symm) lam)
          (ξ : StackConormalSurjection H.V₁.zero H.M₁) (_ : BundleVerticalConormal H.V₁ ξ)
          (_ :     ∀ (A : ClosedBaseChangeChart z.left) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
      let e : map z.left = map w.left ⋙ map H.V₁.zero :=
        (congrArg map hz).trans (Pseudofunctor.CoGrothendieck.map_comp_eq w.left H.V₁.zero)
      let m := eqToHom (Functor.congr_obj e A.u).symm ≫ A.arrow
      let n := eqToHom (Functor.congr_obj ((Pseudofunctor.CoGrothendieck.map_comp_eq H.V₁.zero H.V₁.proj).symm.trans
        ((congrArg map H.V₁.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))) ((map w.left).obj A.u)).symm ≫
        (map H.V₁.proj).map m
      let X := (stackFiniteLocallyFree_pullback w.left H.M₁).pullback A.u
      let Y := (stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) N).pullback A.u
      (∀ (C : ClosedBaseChangeChart H.V₁.zero) (hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
        (a : (map w.left).obj A.u ⟶ C.u) (b : schemePointObject A.t ⟶ schemePointObject C.t)
        (_ : (map H.V₁.zero).map a ≫ C.arrow = m ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ C.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans H.M₁ a)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.fst : X ⊞ Y ⟶ X).op).hom ≫ lam.map A hA =
          (Scheme.Modules.pullback a.base).map (ξ.map C hC) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq) ∧
      (∀ (B : ClosedBaseChangeChart w.left) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (a : A.u ⟶ B.u) (b : (map H.V₁.proj).obj (schemePointObject A.t) ⟶ schemePointObject B.t)
        (_ : (map w.left).map a ≫ B.arrow = n ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ B.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : X ⊞ Y ⟶ Y).op).hom ≫ lam.map A hA =
          (Scheme.Modules.pullback a.base).map (ν.map B hB) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq)),
          let pr := mixedConeSpecializationGysin_bundleProjection (H := H) G L.bundle
          ∀ (n : StackOver.Hom L.deformation.total G.deformation.total)
          (n₀ : StackOver.Hom (L.deformation.zero.toStackOver L.deformation.total)
            (G.deformation.zero.toStackOver G.deformation.total)),
          n.left.vcomp G.deformation.parameter = L.deformation.parameter →
          Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
            (F := L.deformation.total.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
            (n.left.vcomp G.deformation.projection.left)
            (L.deformation.projection.left.vcomp π.left)) →
          IsTwoCartesian n₀.left
            (L.deformation.zero.inclusionOver L.deformation.total).left
            (G.deformation.zero.inclusionOver G.deformation.total).left n.left →
          Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
            (F := (L.deformation.zero.toStackOver L.deformation.total).X.toSchPseudofunctor)
            (G := G.bundle.total.toSchPseudofunctor))
            (n₀.left.vcomp G.embed.left) (L.embed.left.vcomp pr.left)) := by
  intro V π total z hz L lam L' he hL ξ vert laws pr n n₀ hn hnπ h₀
  obtain ⟨μ⟩ := hnπ
  obtain ⟨η, -⟩ := exists_twoCartesianCell h₀
  obtain ⟨χ, hcomm, charts⟩ := exists_embedding_chart_id ν G G rfl HEq.rfl hG
  obtain ⟨χ₁, hcomm₁, charts₁⟩ := exists_embedding_chart_id lam L L'
    (stackFiniteLocallyFree_pullback_id_eq total).symm he hL
  have hw : z.left.vcomp H.V₁.proj = w.left := by
    rw [hz, strongTrans_vcomp_assoc, H.V₁.proj_zero]
    exact Category.comp_id (obj := StackInGroupoids.{0}) w.left
  obtain ⟨κ, hκ⟩ := coneSpecialization_towerCell (μ := μ) (η := η)
    G.deformation.centreClosed hw hcomm hcomm₁
  let ζ := L.deformation.zeroProjection.left
  let X := stackFiniteLocallyFree_pullback w.left H.M₁
  let Y := stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) N
  let e := n₀.left.vcomp G.embed.left
  let e' := L.embed.left.vcomp (sectionProductSnd (V₂ := G.bundle) (V₁₂ := L.bundle) hF).left
  obtain ⟨α, hα⟩ := universal_eq_of_comp hF.1 G.bundle G.embed.left G.deformation.zeroProjection.left
    χ n₀.left ζ κ
  obtain ⟨β, hβ⟩ := coneSpecialization_projectSection hF G.bundle L.bundle hstd L.embed.left ζ χ₁
  obtain ⟨u, hu, ku⟩ := exists_section_of_cell hF.1 G.bundle e ζ α
  obtain ⟨v, hv, kv⟩ := exists_section_of_cell hF.1 G.bundle e' ζ β
  suffices huv : ∀ y, u.1 (op y) = v.1 (op y) by
    let C := (L.deformation.zero.toStackOver L.deformation.total).X
    obtain ⟨γ⟩ := nonempty_iso_of_eq_sections hF.1 G.bundle (𝟙 C.toSchPseudofunctor)
      e e' ζ α β (fun y => u.1 (op y)) (fun y => v.1 (op y)) hu hv (fun y => huv _)
    have hp : pr.left = (sectionProductSnd (V₂ := G.bundle) (V₁₂ := L.bundle) hF).left :=
      coneSpecialization_towerProjection_eq H G L.bundle
    rw [hp]
    exact ⟨(λ_ (show C.toSchPseudofunctor ⟶ G.bundle.total.toSchPseudofunctor from e)).symm ≪≫ γ ≪≫
      (λ_ (show C.toSchPseudofunctor ⟶ G.bundle.total.toSchPseudofunctor from e'))⟩
  obtain ⟨B, A, j, j₁, et, sm, et₁, sm₁, je, js, hj, hj₁, ⟨b⟩⟩ :=
    coneSpecialization_towerAtlas hM H.V₁ G.deformation.centreClosed L.deformation.centreClosed
  have := A.closed
  have := B.closed
  obtain ⟨s, hs, d, cart, par, c, σ, θ, δ, hδ, r, hr, t, ht, htb, φ, term, hφ, val⟩ :=
    charts B et sm rfl j hj
  obtain ⟨s₁, hs₁, d₁, _, par₁, c₁, σ₁, θ₁, δ₁, hδ₁, r₁, hr₁, t₁, ht₁, htb₁, φ₁, term₁, hφ₁, val₁⟩ :=
    charts₁ A et₁ sm₁ rfl j₁ hj₁
  refine coneSpecialization_sectionExt ζ Y u v j₁ hj₁ je js t₁ term₁ ?_
  let Hπ := (congrArg map hw.symm).trans (Pseudofunctor.CoGrothendieck.map_comp_eq z.left H.V₁.proj)
  let J := eqToHom (Functor.congr_obj Hπ A.u)
  obtain ⟨a, hab, -⟩ := (terminal_arrow_iff B.arrow).1 B.cartesian A.u
    (J ≫ (map H.V₁.proj).map A.arrow ≫ b)
  have hJ : J.base = 𝟙 _ := by
    change (Pseudofunctor.CoGrothendieck.forget M.X.toSchPseudofunctor).map (eqToHom _) = _
    rw [eqToHom_map]
    rfl
  have sq : A.immersion ≫ b.base = a.base ≫ B.immersion := by
    have h : a.base ≫ B.immersion = J.base ≫ A.immersion ≫ b.base := congrArg (fun l => l.base) hab
    exact (h.trans ((congrArg (· ≫ _) hJ).trans (Category.id_comp _))).symm
  have hq := (laws A sm₁).2 B sm a b (by
    refine hab.trans ?_
    erw [Functor.map_comp, eqToHom_map, ← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans, Category.assoc]
    ) sq
  have rb : r.base = (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
      (𝔸(PUnit.{1}; B.T) ↘ B.T) := by
    rw [hr, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, coGrothendieckMapIso_hom_app,
      Pseudofunctor.CoGrothendieck.ι_map_base, evalArrow_base]
    exact Category.id_comp _
  have rb₁ : r₁.base = (Scheme.IdealSheafData.deformationSpace A.immersion.ker).hom ≫
      (𝔸(PUnit.{1}; A.T) ↘ A.T) := by
    rw [hr₁, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, coGrothendieckMapIso_hom_app,
      Pseudofunctor.CoGrothendieck.ι_map_base, evalArrow_base]
    exact Category.id_comp _
  have rt := isTerminal_deformationChart_arrow G.deformation B d cart par r rb
  obtain ⟨f, g, hf, hg, hfg⟩ := coneSpecialization_towerArrows (μ := μ) (η := η) hw hcomm hcomm₁ κ hκ
    B.arrow A.arrow a b hab δ δ₁ r r₁ t t₁ ht ht₁ rt term
  have ib {D R : SchPseudofunctor.{0}} {k l : D ⟶ R} (i : k ≅ l)
      (x : D.CoGrothendieck) : ((coGrothendieckMapIso i).hom.app x).base = 𝟙 _ :=
    (congrArg (fun a => a.base) (coGrothendieckMapIso_hom_app i x)).trans
      (Pseudofunctor.CoGrothendieck.ι_map_base _ _ _)
  have fp := coneSpecialization_towerParameter G.deformation.parameter L.deformation.parameter
    n.left hn par par₁ b.base f (by
      have h := congrArg (fun l => l.base) hf
      simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
        Pseudofunctor.CoGrothendieck.map_map_base, ib, rb, rb₁] at h
      exact h)
  have gs : g.base ≫ s = s₁ ≫ f.base := by
    have h := congrArg (fun l => l.base) hfg
    simp only [hδ, hδ₁, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.map_map_base, ib, evalArrow_base] at h
    exact h
  have gp : g.base ≫ B.immersion.normalConeToBase = t₁.base ≫ a.base := by
    have h := congrArg (fun l => l.base) hg
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.map_map_base, ib, htb] at h
    exact h
  have eφ : φ.left = (normalConeToTotalSpace B.immersion (Y.pullback B.u) (ν.map B sm)).left := by
    refine hφ.trans ?_
    exact congrArg (fun q => (normalConeToTotalSpace B.immersion (Y.pullback B.u) q).left)
      (Category.id_comp _)
  have eφ₁ : φ₁.left = (normalConeToTotalSpace A.immersion (total.pullback A.u) (lam.map A sm₁)).left := by
    refine hφ₁.trans ?_
    exact congrArg (fun q => (normalConeToTotalSpace A.immersion (total.pullback A.u) q).left)
      (Category.id_comp _)
  have hh := coneSpecialization_horizontalSection X N a sq f.base fp s hs s₁ hs₁ g.base gs
    t₁ htb₁ gp (ν.map B sm) (lam.map A sm₁) hq φ₁ eφ₁
  refine Eq.trans ?_ (kv _ _ (hβ _ _ val₁)).symm
  refine Eq.trans ?_ hh.symm
  apply ku
  exact hα _ _ g B.u t (t₁ ≫ a) hg.symm φ _ (congrArg (g.base ≫ ·) eφ.symm) val
end HodgeAtoms
