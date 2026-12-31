module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_conormal
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.tower_projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.tower_map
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

/-- The deformation and embedded-cone comparison tower for the zero section. -/
theorem coneSpecialization_zeroTower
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
        ∃ (L : NormalConeEmbeddingInBundle z hF (r₁+s) total)
          (n : StackOver.Hom L.deformation.total G.deformation.total)
          (n₀ : StackOver.Hom (L.deformation.zero.toStackOver L.deformation.total)
            (G.deformation.zero.toStackOver G.deformation.total))
          (pr : StackOver.Hom (bundleTotalSpace hF.1 L.bundle)
            (bundleTotalSpace hF.1 G.bundle)),
          (n.left.vcomp G.deformation.parameter = L.deformation.parameter ∧
          Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
            (F := L.deformation.total.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
            (n.left.vcomp G.deformation.projection.left)
            (L.deformation.projection.left.vcomp π.left)) ∧
          IsTwoCartesian n₀.left
            (L.deformation.zero.inclusionOver L.deformation.total).left
            (G.deformation.zero.inclusionOver G.deformation.total).left n.left ∧
          IsTwoCartesian n₀.left L.embed.left G.embed.left pr.left ∧
          IsFlatMorphismDMStacks n.left ∧
          IsPureRelativeDimensionDMStacks n.left r₁ ∧
          IsFlatMorphismDMStacks pr.left ∧
          IsPureRelativeDimensionDMStacks pr.left r₁ ∧
          Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
            (F := (bundleTotalSpace hF.1 L.bundle).X.toSchPseudofunctor)
            (G := F.X.toSchPseudofunctor))
            (pr.left.vcomp (bundleProj hF.1 G.bundle).left)
            (bundleProj hF.1 L.bundle).left)) ∧
        ∃ (lam : StackConormalSurjection z.left total) (L' : NormalConeEmbeddingInBundle z hF (r₁+s)
          (stackFiniteLocallyFree_pullback (𝟙 F.X.toSchPseudofunctor) total)),
        HEq L L' ∧ L'.IsInducedBy (𝟙 V.X.toSchPseudofunctor)
          (λ_ (show F.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from z.left) ≪≫
            (ρ_ (show F.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from z.left)).symm) lam ∧
        ∃ (ξ : StackConormalSurjection H.V₁.zero H.M₁), BundleVerticalConormal H.V₁ ξ ∧
    ∀ (A : ClosedBaseChangeChart z.left) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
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
          (Scheme.Modules.pullback a.base).map (ν.map B hB) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq) := by
  intro V π total z hz
  obtain ⟨lam, ξ, vert, laws⟩ :=
    coneSpecialization_zeroConormal H.V₁ w.left G.deformation.centreClosed ν z.left hz
  obtain ⟨L, L', eqL, hL⟩ := coneSpecialization_zeroEmbedding H G z hz lam
  obtain ⟨n, hn, hnπ, flat, dim⟩ := coneSpecialization_towerMap H G z hz L
  obtain ⟨n₀, h₀⟩ := exists_zero_fibre_map G.deformation L.deformation n hn
  let pr := mixedConeSpecializationGysin_bundleProjection (H := H) G L.bundle
  obtain ⟨ff, fd⟩ := coneSpecialization_towerProjection H G z L
  refine ⟨L, n, n₀, pr, ⟨hn, hnπ, h₀, ?_, flat, dim, ff, fd, ?_⟩, lam, L', eqL, hL, ξ, vert, laws⟩
  · exact coneSpecialization_zeroSquare H G ν hG hstd z hz L lam L' eqL hL ξ vert laws n n₀ hn hnπ h₀
  · exact ⟨eqToIso (mixedConeSpecializationGysin_bundleProjection_proj (H := H) G L.bundle)⟩
end HodgeAtoms
