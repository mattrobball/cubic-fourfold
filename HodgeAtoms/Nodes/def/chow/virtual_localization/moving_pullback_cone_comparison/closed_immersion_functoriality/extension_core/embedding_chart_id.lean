module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.square_cell_compat

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.embedding_chart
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
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- On the identity square the embedding uses the specified conormal map on each chart. -/
theorem exists_embedding_chart_id {K : Type u} [Field K] {W Z : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {hW : IsSeparatedDMFiniteType W} {d : ℕ}
    {N P : StackFiniteLocallyFreeModule W.X} (ν : StackConormalSurjection w.left N)
    (G : NormalConeEmbeddingInBundle w hW d P)
    (G' : NormalConeEmbeddingInBundle w hW d (stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N))
    (hp : P = stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N)
    (he : HEq G G')
    (hG : G'.IsInducedBy (𝟙 Z.X.toSchPseudofunctor)
      (λ_ (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≪≫
       (ρ_ (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left)).symm) ν) :
    ∃ (χ : @Iso ((G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor ⟶
          W.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (G.embed.left.vcomp G.bundle.proj)
        G.deformation.zeroProjection.left)
      (hcomm : @Iso ((G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor ⟶
          Z.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (G.deformation.zeroProjection.left.vcomp w.left)
        ((G.deformation.zero.inclusionOver G.deformation.total).left.vcomp G.deformation.projection.left)),
      ∀ (B : ClosedBaseChangeChart w.left) (_ : IsRepresentableWith (HoldsViaSome @Etale) B.t)
        (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (e : (P.pullback B.u).dual.obj = (N.pullback B.u).dual.obj)
        (j : StackInGroupoids.Hom (schemeStack B.u.base) W.X)
        (_ : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber),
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
        (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace
            B.immersion.ker).left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (dB.vcomp G.deformation.projection.left)
          ((schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
            (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
        (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶
            G.deformation.total.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
          (cB.vcomp (G.deformation.zero.inclusionOver G.deformation.total).left)
          ((schemeStackMap s).vcomp dB))
        (δ : (map (G.deformation.zero.inclusionOver G.deformation.total).left).obj (schemePointObject cB) ⟶
          schemePointObject dB)
        (_ : δ = (coGrothendieckMapIso θ).hom.app
          ⟨(Over.mk B.immersion.normalConeToBase).left, homPoint (𝟙 _)⟩ ≫ evalArrow dB s)
        (r : (map G.deformation.projection.left).obj (schemePointObject dB) ⟶ schemePointObject B.t)
        (_ : r = (coGrothendieckMapIso σ).hom.app
            ⟨(Scheme.IdealSheafData.deformationSpace B.immersion.ker).left, homPoint (𝟙 _)⟩ ≫
          evalArrow B.t ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
            (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)))
        (n : (map G.deformation.zeroProjection.left).obj (schemePointObject cB) ⟶ B.u)
        (_ : (map w.left).map n ≫ B.arrow =
          (coGrothendieckMapIso hcomm).hom.app (schemePointObject cB) ≫
            (map G.deformation.projection.left).map δ ≫ r)
        (_ : (show (Over.mk B.immersion.normalConeToBase).left ⟶ B.u.base from n.base) =
          B.immersion.normalConeToBase)
        (φ : Over.mk n.base ⟶ (MorphismProperty.Over.forget _ _ B.u.base).obj
          ((totalSpaceScheme B.u.base).obj (P.pullback B.u))),
        Nonempty (IsTerminal (CostructuredArrow.mk n)) ∧
        φ.left = (normalConeToTotalSpace B.immersion
          (P.pullback B.u) (eqToHom e ≫ ν.map B hB)).left ∧
        G.bundle.universal.1 (op ((map G.embed.left).obj (schemePointObject cB))) =
          (P.carrier.val.presheaf ⋙
            CategoryTheory.forget AddCommGrpCat).map
            ((coGrothendieckMapIso χ).hom.app (schemePointObject cB)).op
            (bundleChartSection P n φ) := by
  subst P
  have hg : G' = G := (eq_of_heq he).symm
  subst G'
  let cell := λ_ (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≪≫
       (ρ_ (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left)).symm
  obtain ⟨χ, hcomm, hch⟩ := (G.isInducedBy_iff _ cell ν).1 hG
  refine ⟨χ, hcomm, fun B hB hA e j hj => ?_⟩
  have := B.closed
  let a := 𝟙 B.u
  let b := 𝟙 (schemePointObject B.t)
  have hab : (map w.left).map a ≫ B.arrow = B.arrow ≫ b := by
    simp [a, b]
  have hcell : squareCellComponent (𝟙 W.X.toSchPseudofunctor) w.left w.left
      (𝟙 Z.X.toSchPseudofunctor) cell B.u = 𝟙 ((map w.left).obj B.u) := by
    refine (squareCellComponent_eq_ι_map (𝟙 W.X.toSchPseudofunctor) w.left w.left
      (𝟙 Z.X.toSchPseudofunctor) cell B.u.base B.u.fiber).trans ?_
    let x := ((map w.left).obj B.u).fiber
    exact (congrArg (Pseudofunctor.CoGrothendieck.ι Z.X.toSchPseudofunctor B.u.base).map
      (Category.id_comp (𝟙 x))).trans (CategoryTheory.Functor.map_id _ _)
  have hab' : (map w.left).map a ≫ B.arrow = squareCellComponent (𝟙 W.X.toSchPseudofunctor)
      w.left w.left (𝟙 Z.X.toSchPseudofunctor) cell B.u ≫
      (map (𝟙 Z.X.toSchPseudofunctor)).map B.arrow ≫ b := by
    rw [hcell]
    exact hab.trans ((congrArg (· ≫ b) (Pseudofunctor.CoGrothendieck.map_id_map B.arrow).symm).trans
      (Category.id_comp _).symm)
  have sq : IsPullback B.immersion a.base b.base B.immersion := by
    change IsPullback B.immersion (𝟙 _) (𝟙 _) B.immersion
    exact IsPullback.of_vert_isIso ⟨by simp⟩
  let E := stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N
  let q := eqToHom e ≫ ν.map B hA
  have hq : (dualPullbackIsoOfIso a.base (N.pullback B.u) (E.pullback B.u) (stackFiniteLocallyFree_trans N a)).inv ≫
      (Scheme.Modules.pullback a.base).map (ν.map B hA) ≫
      @conormalCartesianMap B.u.base B.u.base B.T B.T B.immersion B.immersion a.base b.base B.closed
        B.closed sq = q := by
    rw [ν.naturality B B hA hA a b hab sq]
    exact (Iso.inv_hom_id_assoc (dualPullbackIsoOfIso a.base (N.pullback B.u) (N.pullback B.u)
      (stackFiniteLocallyFree_trans N a)) (ν.map B hA)).trans (Category.id_comp _).symm
  obtain ⟨cc, s, dB, cB, hs, hsg, hcart, hpar, -, m, hm, hmap, hcompat⟩ := hch B hB j hj B hA a b hab' sq
  rw [hq] at hmap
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
  refine ⟨s, hs, dB, hcart, hpar, cB, σ, θ, δ, hδ, r, hr, n, hn, hnb.trans hm, φ,
    isTerminal_zeroChart_arrow G.deformation B dB hcart hpar r hrb s hs hcomm δ hδb n hn, rfl, ?_⟩
  have h₁ := (bundleChartMorphism_eq_iff G.bundle m _).1 ((Iso.eq_inv_comp _).2 hmap)
  refine h₁.trans (Eq.trans ?_ (map_bundleChartSection E X₀ n φ).symm)
  refine bundleChartSection_congr E hXn.symm _ _ ?_
  exact congrArg (· ≫ ψ.left) hX₀.symm

end HodgeAtoms.Stack
