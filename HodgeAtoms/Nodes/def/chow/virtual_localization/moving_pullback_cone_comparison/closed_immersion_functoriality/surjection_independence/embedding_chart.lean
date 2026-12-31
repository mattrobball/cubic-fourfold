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
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso

/-!
# An embedding of the normal cone on an étale chart
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The section of a chart map depends only on the arrow and the underlying map of schemes. -/
theorem bundleChartSection_congr {X : StackInGroupoids.{u}} (N : StackFiniteLocallyFreeModule X)
    {x v : X.toSchPseudofunctor.CoGrothendieck} {a a' : x ⟶ v} (h : a = a')
    (φ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ v.base).obj
      ((totalSpaceScheme v.base).obj (N.pullback v)))
    (φ' : Over.mk a'.base ⟶ (MorphismProperty.Over.forget _ _ v.base).obj
      ((totalSpaceScheme v.base).obj (N.pullback v))) (hφ : φ.left = φ'.left) :
    bundleChartSection N a φ = bundleChartSection N a' φ' := by
  subst h
  exact congrArg _ (Over.OverMorphism.ext hφ)

/-- A chart for the value of the section of a map `e` to the total space at a test point `y₀` gives one at
every test point `y` with an arrow to `y₀`. -/
theorem universal_eq_of_arrow {W C : StackInGroupoids.{u}} (hW : IsDeligneMumford W) {r : ℕ}
    {N : StackFiniteLocallyFreeModule W} (V : AlgebraicVectorBundleTotalSpaceZeroSection W hW r N)
    (e : StackInGroupoids.Hom C V.total) (ζ : StackInGroupoids.Hom C W)
    (χ : @Iso (C.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e.vcomp V.proj) ζ)
    {y y₀ : C.toSchPseudofunctor.CoGrothendieck} (g : y ⟶ y₀) {v : W.toSchPseudofunctor.CoGrothendieck}
    (n : (map ζ).obj y₀ ⟶ v)
    (φ : Over.mk n.base ⟶ (MorphismProperty.Over.forget _ _ v.base).obj
      ((totalSpaceScheme v.base).obj (N.pullback v)))
    (h : V.universal.1 (op ((map e).obj y₀)) =
      (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((coGrothendieckMapIso χ).hom.app y₀).op (bundleChartSection N n φ)) :
    V.universal.1 (op ((map e).obj y)) =
      (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((coGrothendieckMapIso χ).hom.app y).op (bundleChartSection N ((map ζ).map g ≫ n)
          ((Over.homMk ((map ζ).map g).base rfl :
            Over.mk ((map ζ).map g ≫ n).base ⟶ Over.mk n.base) ≫ φ)) := by
  let F := N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  have hF : ∀ {a b c : W.toSchPseudofunctor.CoGrothendieck} (f : a ⟶ b) (f' : b ⟶ c) (t : F.obj (op c)),
      F.map f.op (F.map f'.op t) = F.map (f ≫ f').op t := by
    intro a b c f f' t
    rw [op_comp, Functor.map_comp]
    rfl
  have h₁ : F.map ((map V.proj).map ((map e).map g)).op (V.universal.1 (op ((map e).obj y₀))) =
      V.universal.1 (op ((map e).obj y)) := V.universal.2 ((map e).map g).op
  have h₂ : (map V.proj).map ((map e).map g) ≫ (coGrothendieckMapIso χ).hom.app y₀ =
      (coGrothendieckMapIso χ).hom.app y ≫ (map ζ).map g := by
    have aux : ∀ {A B : C.toSchPseudofunctor.CoGrothendieck ⥤ W.toSchPseudofunctor.CoGrothendieck}
        (_ : A = B), HEq (A.map g) (B.map g) := fun h => by subst h; rfl
    have hc : (map (e.vcomp V.proj)).map g = (map V.proj).map ((map e).map g) :=
      eq_of_heq (aux (Pseudofunctor.CoGrothendieck.map_comp_eq e V.proj))
    exact (congrArg (· ≫ _) hc.symm).trans ((coGrothendieckMapIso χ).hom.naturality g)
  rw [← h₁, h]
  refine (hF _ _ _).trans ?_
  refine (congrArg (fun k => F.map k.op (bundleChartSection N n φ)) h₂).trans ?_
  refine (hF _ _ _).symm.trans ?_
  exact congrArg _ (map_bundleChartSection N ((map ζ).map g) n φ)

/-- An étale chart of the source of a smooth morphism is a smooth chart of the target. -/
private theorem smooth_vcomp_of_etale {Z X : StackInGroupoids.{u}} (pZ : StackInGroupoids.Hom Z X)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ) {T : Scheme.{u}}
    (t₀ : StackInGroupoids.Hom (schemeStack T) Z) (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    (t : StackInGroupoids.Hom (schemeStack T) Z)
    (m : schemePointObject t₀ ⟶ schemePointObject t) (hm : m.base = 𝟙 _) :
    IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp pZ) := by
  obtain ⟨m', hm', -⟩ := StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid
    (𝟙 (schemePointObject t)) m (𝟙 _) ((congrArg (𝟙 _ ≫ ·) hm).trans (Category.id_comp _))
  obtain ⟨e⟩ := nonempty_iso_of_schemePointObject_arrow t t₀ m' (𝟙 T) hm'
  exact compositionRepresentableEtaleSmooth _ _ (isRepresentableWith_of_iso e
    (compositionRepresentableEtale _ _ (schemeStackMap_representableEtale (𝟙 T)) ht₀)) hpZ

/-- **An induced embedding on an étale chart.** Let the embedding `G` of the normal cone of a closed immersion
`w` in a bundle be induced by a surjection to the conormal sheaf. On every étale chart `B` of `w`, the
deformation space and its zero fibre restrict to those of the chart, and the section of the bundle
given by `G` is given by the map of the normal cone attached to a surjection `q` from the dual of the
bundle on `B` to the conormal sheaf of `B`. -/
theorem exists_embedding_chart {K : Type u} [Field K] {W Z : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {hW : IsSeparatedDMFiniteType W} {d : ℕ} {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} {N : StackFiniteLocallyFreeModule F}
    {pW : StackInGroupoids.Hom W.X F} {pZ : StackInGroupoids.Hom Z.X X}
    (G : NormalConeEmbeddingInBundle w hW d (stackFiniteLocallyFree_pullback pW N))
    (cell : (show W.X.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pZ))
    (hsq : IsTwoCartesian pW w.left f pZ) (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ)
    (hw : IsClosedImmersion w.left) (ν : StackConormalSurjection f N) (hG : G.IsInducedBy pZ cell ν) :
    ∃ (χ : @Iso ((G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor ⟶
          W.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (G.embed.left.vcomp G.bundle.proj)
        G.deformation.zeroProjection.left)
      (hcomm : @Iso ((G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor ⟶
          Z.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (G.deformation.zeroProjection.left.vcomp w.left)
        ((G.deformation.zero.inclusionOver G.deformation.total).left.vcomp G.deformation.projection.left)),
      ∀ (B : ClosedBaseChangeChart w.left) (_ : IsRepresentableWith (HoldsViaSome @Etale) B.t)
        (j : StackInGroupoids.Hom (schemeStack B.u.base) W.X)
        (_ : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber),
      ∃ (q : ((stackFiniteLocallyFree_pullback pW N).pullback B.u).dual.obj ⟶ B.immersion.conormal.obj)
        (_ : Epi q)
        (s : (Over.mk B.immersion.normalConeToBase).left ⟶
          (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
        (_ : IsCanonicalDeformationSpecialFibre B.immersion s)
        (dB : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace
          B.immersion.ker).left) G.deformation.total.X)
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
  refine ⟨χ, hcomm, fun B hB j hj => ?_⟩
  have := B.closed
  obtain ⟨A, hA, a, a', b, b', haa', hbb', hb'b, ha'a, hab⟩ :=
    exists_closedBaseChangeChart_of_square cell hsq hw (p := schemePointObject B.t) B.arrow B.cartesian
      (fun t m hm => smooth_vcomp_of_etale pZ hpZ B.t hB t m hm)
  have := A.closed
  have ha : IsIso (show B.u.base ⟶ A.u.base from a.base) :=
    ⟨a'.base, congrArg (fun k => k.base) haa', congrArg (fun k => k.base) ha'a⟩
  have hb : IsIso (show B.T ⟶ A.T from b.base) :=
    ⟨b'.base, congrArg (fun k => k.base) hbb', congrArg (fun k => k.base) hb'b⟩
  have hcb : B.immersion ≫ (show B.T ⟶ A.T from b.base) =
      (show B.u.base ⟶ A.u.base from a.base) ≫ A.immersion := by
    have h : a.base ≫ A.arrow.base = (squareCellComponent pW f w.left pZ cell B.u).base ≫
        B.arrow.base ≫ b.base := congrArg (fun k => k.base) hab
    rw [squareCellComponent_base] at h
    exact ((h.trans (Category.id_comp _))).symm
  have sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
      (show B.T ⟶ A.T from b.base) A.immersion := IsPullback.of_vert_isIso ⟨hcb⟩
  let E := stackFiniteLocallyFree_pullback pW N
  let q : (E.pullback B.u).dual.obj ⟶ B.immersion.conormal.obj :=
    (dualPullbackIsoOfIso a.base (N.pullback A.u) (E.pullback B.u) (stackFiniteLocallyFree_trans N a)).inv ≫
      (Scheme.Modules.pullback a.base).map (ν.map A hA) ≫
      @conormalCartesianMap A.u.base B.u.base A.T B.T A.immersion B.immersion a.base b.base A.closed
        B.closed sq
  have hq : Epi q := by
    have h₁ : Epi (ν.map A hA) := ν.epi A hA
    have h₂ : Epi ((Scheme.Modules.pullback a.base).map (ν.map A hA)) := inferInstance
    have hfl : Flat (show B.T ⟶ A.T from b.base) := inferInstance
    have h₃ : IsIso (@conormalCartesianMap A.u.base B.u.base A.T B.T A.immersion B.immersion
        a.base b.base A.closed B.closed sq) := relativeAmbientDifferenceFlatConormalIso sq
    have h₄ : Epi ((Scheme.Modules.pullback a.base).map (ν.map A hA) ≫
        @conormalCartesianMap A.u.base B.u.base A.T B.T A.immersion B.immersion
          a.base b.base A.closed B.closed sq) := epi_comp _ _
    exact epi_comp _ _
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
  refine ⟨q, hq, s, hs, dB, hpar, cB, σ, θ, δ, hδ, r, hr, n, hn, hnb.trans hm, φ,
    isTerminal_zeroChart_arrow G.deformation B dB hcart hpar r hrb s hs hcomm δ hδb n hn, rfl, ?_⟩
  have h₁ := (bundleChartMorphism_eq_iff G.bundle m _).1 ((Iso.eq_inv_comp _).2 hmap)
  refine h₁.trans (Eq.trans ?_ (map_bundleChartSection E X₀ n φ).symm)
  refine bundleChartSection_congr E hXn.symm _ _ ?_
  exact congrArg (· ≫ ψ.left) hX₀.symm

end HodgeAtoms.Stack
