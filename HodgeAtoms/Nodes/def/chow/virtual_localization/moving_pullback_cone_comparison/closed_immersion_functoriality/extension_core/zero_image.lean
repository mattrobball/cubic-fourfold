module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_mark
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_image_descent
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
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.standard_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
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

/-- Every point of the sum bundle with second component in the original
embedded cone belongs to the composite embedded cone. -/
theorem coneSpecialization_zeroImage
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
          ∀ (T : Scheme.{0})
          (b : (G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor.obj ⟨op T⟩)
          (c : L.bundle.total.toSchPseudofunctor.obj ⟨op T⟩),
          Nonempty ((G.embed.left.app ⟨op T⟩).toFunctor.obj b ≅
            (pr.left.app ⟨op T⟩).toFunctor.obj c) →
          ∃ a : (L.deformation.zero.toStackOver L.deformation.total).X.toSchPseudofunctor.obj ⟨op T⟩,
            Nonempty ((L.embed.left.app ⟨op T⟩).toFunctor.obj a ≅ c) := by
  intro V π total z hz L lam L' he hL ξ hξ law pr
  apply coneSpecialization_zeroImageDescentChart H G z L
  intro T hT b c hbc B hB hu ht j hj σ hσ basis l
  let X := stackFiniteLocallyFree_pullback w.left H.M₁
  let Y := stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) N
  have sm := isRepresentableWith_smooth_of_etale ht
  obtain ⟨P,v,δ,hδ,term,et,chart⟩ := coneSpecialization_zeroChart H.V₁ hz ν ξ hξ lam law B ht sm basis
  let A : ClosedBaseChangeChart z.left := ⟨P,v,B.u,δ,hδ,term⟩
  have sm' := isRepresentableWith_smooth_of_etale et
  let y : L.bundle.total.toSchPseudofunctor.CoGrothendieck := ⟨T,c⟩
  let x := (map L.bundle.proj).obj y
  let t := L.bundle.universal.1 (op y)
  have : IsAffine x.base := hT
  have hp : pr.left = (sectionProductSnd (V₂ := G.bundle) (V₁₂ := L.bundle) hF).left :=
    coneSpecialization_towerProjection_eq H G L.bundle
  have hs : ∀ {Z : StackInGroupoids.{0}} (f : Z.toSchPseudofunctor ⟶ G.bundle.total.toSchPseudofunctor)
      (y : Z.toSchPseudofunctor.CoGrothendieck), HEq (G.bundle.universal.1 (op ((map f).obj y)))
        (cartesianBundleSectionStack_sec (bundleSectionSheaf F.X Y) f y) := by
    intro Z f y
    rw [hstd f y]
    exact (presheaf_map_eqToHom_heq (Y.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) _ _).trans
      (cast_heq _ _)
  let y' := (map pr.left).obj y
  have hx : (map G.bundle.proj).obj y' = x := by
    unfold y' x
    rw [← CategoryTheory.Functor.comp_obj, ← Pseudofunctor.CoGrothendieck.map_comp_eq, hp]
    exact congrArg (fun (a : StackInGroupoids.Hom L.bundle.total F.X) => (map a).obj y)
      (sectionProductSnd_proj (V₂ := G.bundle) (V₁₂ := L.bundle) hF)
  have hv : HEq (G.bundle.universal.1 (op y'))
      ((stackFiniteLocallyFree_biprod_snd X Y).val.app (op x) t) := by
    unfold y'
    rw [hp]
    exact universal_sectionProductSnd_heq hF G.bundle L.bundle hs y
  obtain ⟨f,d,hd⟩ := (coneSpecialization_zeroMark ν G G rfl HEq.rfl hG B ht sm rfl j hj T
    y'.fiber).1 b hbc l
  let m := normalConeToTotalSpace B.immersion (N.pullback B.u) (ν.map B sm)
  have tr {a a' : F.X.toSchPseudofunctor.CoGrothendieck} (e : a = a')
      {s : Y.carrier.val.obj (op a)} {s' : Y.carrier.val.obj (op a')} (h : HEq s s')
      (f : a ⟶ B.u) (d : Over.mk f.base ⟶ Over.mk B.immersion.normalConeToBase)
      (hs : s = bundleChartSection Y f (d ≫ m)) :
      ∃ (f : a' ⟶ B.u) (d : Over.mk f.base ⟶ Over.mk B.immersion.normalConeToBase),
        s' = bundleChartSection Y f (d ≫ m) := by
    subst a'
    exact ⟨f,d,(eq_of_heq h).symm.trans hs⟩
  obtain ⟨f',d',hd'⟩ := tr hx hv f d (by
    simpa only [eqToHom_refl,Category.id_comp] using! hd)
  obtain ⟨a,ha⟩ := chart sm' x f' d' t hd'
  apply (coneSpecialization_zeroMark lam L L' (stackFiniteLocallyFree_pullback_id_eq total).symm
    he hL A et sm' rfl j hj T c).2
  refine ⟨f',a,?_⟩
  simpa only [eqToHom_refl,Category.id_comp] using! ha.symm

end HodgeAtoms
