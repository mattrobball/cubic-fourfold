module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.identity_point
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding.is_induced_by.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible.general.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.cone_chart
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.embedding_chart
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Compute the induced embedding on the specified Cartesian pair of charts,
keeping the marked deformation, terminal arrow and conormal pullback formula. -/
theorem coneSpecialization_prescribedChart {K : Type u} [Field K] {W Z : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {hW : IsSeparatedDMFiniteType W} {d : ℕ} {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} {N : StackFiniteLocallyFreeModule F}
    {pW : StackInGroupoids.Hom W.X F} {pZ : StackInGroupoids.Hom Z.X X}
    (G : NormalConeEmbeddingInBundle w hW d (stackFiniteLocallyFree_pullback pW N))
    (cell : (show W.X.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pZ))
    (ν : StackConormalSurjection f N) (hG : G.IsInducedBy pZ cell ν) :
    ∃ (χ : @Iso ((G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor ⟶
          W.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (G.embed.left.vcomp G.bundle.proj)
        G.deformation.zeroProjection.left),
      ∀ (B : ClosedBaseChangeChart w.left) (_ : IsRepresentableWith (HoldsViaSome @Etale) B.t)
        (j : StackInGroupoids.Hom (schemeStack B.u.base) W.X)
        (_ : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber)
        (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : (Pseudofunctor.CoGrothendieck.map pW).obj B.u ⟶ A.u)
        (b : (Pseudofunctor.CoGrothendieck.map pZ).obj (schemePointObject B.t) ⟶
          schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
          squareCellComponent pW f w.left pZ cell B.u ≫
            (Pseudofunctor.CoGrothendieck.map pZ).map B.arrow ≫ b)
        (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
          (show B.T ⟶ A.T from b.base) A.immersion),
        let E := (stackFiniteLocallyFree_pullback pW N).pullback B.u
        let eN : (FiniteLocallyFreeSheaf.pullback a.base).obj (N.pullback A.u) ≅ E :=
          stackFiniteLocallyFree_trans N a
        let q : E.dual.obj ⟶ B.immersion.conormal.obj :=
          (dualPullbackIsoOfIso a.base (N.pullback A.u) E eN).inv ≫
            (Scheme.Modules.pullback a.base).map (ν.map A hA) ≫
            @conormalCartesianMap A.u.base B.u.base A.T B.T A.immersion B.immersion a.base b.base
              A.closed B.closed sq
        ∃ (s : (Over.mk B.immersion.normalConeToBase).left ⟶
          (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
        (_ : IsCanonicalDeformationSpecialFibre B.immersion s)
        (dB : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace
          B.immersion.ker).left) G.deformation.total.X)
        (_ : IsTwoCartesian dB (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
          (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))) G.deformation.projection.left B.t)
        (_ : dB.vcomp G.deformation.parameter =
          schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
            AffineSpace.map PUnit.{u + 1} (show B.T ⟶ Spec (CommRingCat.of K) from
              Z.str ((B.t.app ⟨op B.T⟩).toFunctor.obj ⟨⟨𝟙 B.T⟩⟩))))
        (cB : StackInGroupoids.Hom (schemeStack (Over.mk B.immersion.normalConeToBase).left)
          (G.deformation.zero.toStackOver G.deformation.total).X)
        (_ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶
            G.deformation.total.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
          (cB.vcomp (G.deformation.zero.inclusionOver G.deformation.total).left)
          ((schemeStackMap s).vcomp dB))
        (n : (map G.deformation.zeroProjection.left).obj (schemePointObject cB) ⟶ B.u)
        (_ : (show (Over.mk B.immersion.normalConeToBase).left ⟶ B.u.base from n.base) =
          B.immersion.normalConeToBase)
        (φ : Over.mk n.base ⟶ (MorphismProperty.Over.forget _ _ B.u.base).obj
          ((totalSpaceScheme B.u.base).obj ((stackFiniteLocallyFree_pullback pW N).pullback B.u))),
        Nonempty (IsTerminal (CostructuredArrow.mk n)) ∧
        φ.left = (normalConeToTotalSpace B.immersion
          ((stackFiniteLocallyFree_pullback pW N).pullback B.u) q).left ∧
        G.bundle.universal.1 (op ((map G.embed.left).obj (schemePointObject cB))) =
          ((stackFiniteLocallyFree_pullback pW N).carrier.val.presheaf ⋙
            CategoryTheory.forget AddCommGrpCat).map
            ((coGrothendieckMapIso χ).hom.app (schemePointObject cB)).op
            (bundleChartSection (stackFiniteLocallyFree_pullback pW N) n φ) := by
  obtain ⟨χ, hcomm, hch⟩ := (G.isInducedBy_iff pZ cell ν).1 hG
  refine ⟨χ, fun B hB j hj A hA a b hab sq => ?_⟩
  let E := stackFiniteLocallyFree_pullback pW N
  let q : (E.pullback B.u).dual.obj ⟶ B.immersion.conormal.obj :=
    (dualPullbackIsoOfIso a.base (N.pullback A.u) (E.pullback B.u) (stackFiniteLocallyFree_trans N a)).inv ≫
      (Scheme.Modules.pullback a.base).map (ν.map A hA) ≫
      @conormalCartesianMap A.u.base B.u.base A.T B.T A.immersion B.immersion a.base b.base A.closed
        B.closed sq
  obtain ⟨cc, s, dB, cB, hs, hsg, hcart, hpar, -, m, hm, hmap, hcompat⟩ := hch B hB j hj A hA a b hab sq
  obtain ⟨σ, θ, δ, r, hδb, hrb, hδ, hr, heq⟩ :=
    chartClauseCompatible_exists_arrows χ hcomm B j hj s dB cB hsg cc m hm hcompat
  let y := schemePointObject cB
  let X₀ := (coGrothendieckMapIso χ).hom.app y
  let X₁ := (coGrothendieckMapIso χ).inv.app y
  let n : (map G.deformation.zeroProjection.left).obj y ⟶ B.u := X₁ ≫ m
  have hXn : X₀ ≫ n = m :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m)
      ((coGrothendieckMapIso χ).hom_inv_id_app y)).trans (Category.id_comp m))
  have hX₀ : X₀.base = 𝟙 _ :=
    (congrArg (fun k => k.base) (coGrothendieckMapIso_hom_app χ y)).trans
      (Pseudofunctor.CoGrothendieck.ι_map_base _ _ _)
  have hnb : n.base = m.base :=
    (Category.id_comp _).symm.trans ((congrArg (· ≫ n.base) hX₀).symm.trans
      (congrArg (fun k => k.base) hXn))
  have hn : (map w.left).map n ≫ B.arrow = (coGrothendieckMapIso hcomm).hom.app y ≫
      (map G.deformation.projection.left).map δ ≫ r := by
    refine (congrArg (· ≫ B.arrow) ((map w.left).map_comp X₁ m)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) heq).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (((map w.left).map_comp X₁ X₀).symm.trans
      ((congrArg (map w.left).map ((coGrothendieckMapIso χ).inv_hom_id_app y)).trans
        ((map w.left).map_id _)))).trans (Category.id_comp _)
  let ψ := normalConeToTotalSpace B.immersion (E.pullback B.u) q
  let φ : Over.mk n.base ⟶ (MorphismProperty.Over.forget _ _ B.u.base).obj
      ((totalSpaceScheme B.u.base).obj (E.pullback B.u)) :=
    Over.homMk ψ.left ((Over.w ψ).trans (hnb.trans hm).symm)
  refine ⟨s, hs, dB, hcart, hpar, cB, θ, n, hnb.trans hm, φ,
    isTerminal_zeroChart_arrow G.deformation B dB hcart hpar r hrb s hs hcomm δ hδb n hn, rfl, ?_⟩
  have h₁ := (bundleChartMorphism_eq_iff G.bundle m _).1 ((Iso.eq_inv_comp _).2 hmap)
  refine h₁.trans (Eq.trans ?_ (map_bundleChartSection E X₀ n φ).symm)
  refine bundleChartSection_congr E hXn.symm _ _ ?_
  exact congrArg (· ≫ ψ.left) hX₀.symm

end HodgeAtoms.Stack
