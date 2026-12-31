module
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.atlas_cover
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.bundle_charts_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.cone_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.normal_cone_map_closed
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.chart_independence
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso

/-!
# The map of the zero fibre induced by a surjection to the conormal sheaf

Let `w : W ⟶ Z` be the base change of a closed immersion `f : F ⟶ X` along a smooth morphism `Z ⟶ X`. A
surjection from the dual of `N` to the conormal sheaf of `f` gives a map from the zero fibre of a
deformation space of `w` to the total space of the pullback of `N`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A test point which is étale over an étale chart of `Z` is smooth over the target of a smooth morphism
from `Z`. -/
private theorem smooth_vcomp_of_etale_arrow {Z X : StackInGroupoids.{u}} (pZ : StackInGroupoids.Hom Z X)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ) {T : Scheme.{u}}
    (t₀ : StackInGroupoids.Hom (schemeStack T) Z) (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    {p : Z.toSchPseudofunctor.CoGrothendieck} (r : p ⟶ schemePointObject t₀)
    (hr : Etale (show p.base ⟶ T from r.base)) (t : StackInGroupoids.Hom (schemeStack p.base) Z)
    (m : p ⟶ schemePointObject t) (hm : m.base = 𝟙 _) :
    IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp pZ) := by
  obtain ⟨m', hm', -⟩ := StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid
    (𝟙 (schemePointObject t)) m (𝟙 _) ((congrArg (𝟙 _ ≫ ·) hm).trans (Category.id_comp _))
  obtain ⟨e⟩ := nonempty_iso_of_schemePointObject_arrow t t₀ (m' ≫ r) (show p.base ⟶ T from r.base)
    ((congrArg (· ≫ r.base) hm').trans (Category.id_comp _))
  have ht : IsRepresentableWith (HoldsViaSome @Etale) t :=
    isRepresentableWith_of_iso e
      (compositionRepresentableEtale _ _ (schemeStackMap_representableEtale (show p.base ⟶ T from r.base)) ht₀)
  exact compositionRepresentableEtaleSmooth _ _ ht hpZ

section

variable {W F Z X : StackInGroupoids.{u}} {pW : StackInGroupoids.Hom W F}
  {f : StackInGroupoids.Hom F X} {w : StackInGroupoids.Hom W Z} {pZ : StackInGroupoids.Hom Z X}

/-- An étale chart `B` of `w` with a Cartesian map to a smooth chart `A` of `f`. -/
private structure SquareChart
    (cell : (show W.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from w) ≫
        (show Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pZ)) where
  B : ClosedBaseChangeChart w
  hB : IsRepresentableWith (HoldsViaSome @Etale) B.t
  j : StackInGroupoids.Hom (schemeStack B.u.base) W
  hj : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber
  A : ClosedBaseChangeChart f
  hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t
  a : (Pseudofunctor.CoGrothendieck.map pW).obj B.u ⟶ A.u
  b : (Pseudofunctor.CoGrothendieck.map pZ).obj (schemePointObject B.t) ⟶ schemePointObject A.t
  comm : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
    squareCellComponent pW f w pZ cell B.u ≫ (Pseudofunctor.CoGrothendieck.map pZ).map B.arrow ≫ b
  sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
    (show B.T ⟶ A.T from b.base) A.immersion

variable {cell : (show W.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from w) ≫
        (show Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pZ)}

/-- The linear map on an étale chart of `w` given by the value of `q` on a smooth chart of `f`. -/
private noncomputable def SquareChart.linearMap (c : SquareChart cell) {N : StackFiniteLocallyFreeModule F}
    (q : StackConormalSurjection f N) :
    ((stackFiniteLocallyFree_pullback pW N).pullback c.B.u).dual.obj ⟶ c.B.immersion.conormal.obj :=
  (dualPullbackIsoOfIso c.a.base (N.pullback c.A.u) ((stackFiniteLocallyFree_pullback pW N).pullback c.B.u)
      (stackFiniteLocallyFree_trans N c.a)).inv ≫
    (Scheme.Modules.pullback c.a.base).map (q.map c.A c.hA) ≫
      @conormalCartesianMap c.A.u.base c.B.u.base c.A.T c.B.T c.A.immersion c.B.immersion c.a.base
        c.b.base c.A.closed c.B.closed c.sq

/-- The linear map of a chart is surjective if the map of schemes is an isomorphism. -/
private theorem SquareChart.epi_linearMap (c : SquareChart cell) {N : StackFiniteLocallyFreeModule F}
    (q : StackConormalSurjection f N) (hb : IsIso (show c.B.T ⟶ c.A.T from c.b.base)) :
    Epi (c.linearMap q) := by
  have h₁ : Epi (q.map c.A c.hA) := q.epi c.A c.hA
  have h₂ : Epi ((Scheme.Modules.pullback c.a.base).map (q.map c.A c.hA)) := inferInstance
  have := c.A.closed
  have := c.B.closed
  have hfl : Flat (show c.B.T ⟶ c.A.T from c.b.base) := inferInstance
  have h₃ : IsIso (@conormalCartesianMap c.A.u.base c.B.u.base c.A.T c.B.T c.A.immersion c.B.immersion
      c.a.base c.b.base c.A.closed c.B.closed c.sq) := relativeAmbientDifferenceFlatConormalIso c.sq
  have h₄ : Epi ((Scheme.Modules.pullback c.a.base).map (q.map c.A c.hA) ≫
      @conormalCartesianMap c.A.u.base c.B.u.base c.A.T c.B.T c.A.immersion c.B.immersion
        c.a.base c.b.base c.A.closed c.B.closed c.sq) := epi_comp _ _
  exact epi_comp _ _

/-- The pullback of the linear map of a chart to a test point over the chart is the pullback of the value of
`q` along the composite map to the smooth chart of `f`. -/
private theorem SquareChart.pullback_linearMap (c : SquareChart cell) {N : StackFiniteLocallyFreeModule F}
    (q : StackConormalSurjection f N) {v : W.toSchPseudofunctor.CoGrothendieck}
    {p : Z.toSchPseudofunctor.CoGrothendieck} (i : (Pseudofunctor.CoGrothendieck.map w).obj v ⟶ p)
    [AlgebraicGeometry.IsClosedImmersion (show v.base ⟶ p.base from i.base)] (g : v ⟶ c.B.u)
    (r : p ⟶ schemePointObject c.B.t)
    (sq₁ : IsPullback (show v.base ⟶ p.base from i.base) g.base r.base c.B.immersion)
    (sq₂ : IsPullback (show v.base ⟶ p.base from i.base)
      (show v.base ⟶ c.A.u.base from ((Pseudofunctor.CoGrothendieck.map pW).map g ≫ c.a).base)
      (show p.base ⟶ c.A.T from ((Pseudofunctor.CoGrothendieck.map pZ).map r ≫ c.b).base)
      c.A.immersion) :
    (dualPullbackIsoOfIso g.base ((stackFiniteLocallyFree_pullback pW N).pullback c.B.u)
        ((stackFiniteLocallyFree_pullback pW N).pullback v)
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback pW N) g)).inv ≫
        (Scheme.Modules.pullback g.base).map (c.linearMap q) ≫ conormalCartesianMap sq₁ =
      (dualPullbackIsoOfIso ((Pseudofunctor.CoGrothendieck.map pW).map g ≫ c.a).base (N.pullback c.A.u)
          (N.pullback ((Pseudofunctor.CoGrothendieck.map pW).obj v))
          (stackFiniteLocallyFree_trans N ((Pseudofunctor.CoGrothendieck.map pW).map g ≫ c.a))).inv ≫
        (Scheme.Modules.pullback ((Pseudofunctor.CoGrothendieck.map pW).map g ≫ c.a).base).map
          (q.map c.A c.hA) ≫ conormalCartesianMap sq₂ := by
  rw [stackFiniteLocallyFree_trans_pullback pW N g]
  exact dual_to_conormal_pullback_comp N ((Pseudofunctor.CoGrothendieck.map pW).map g) c.a c.sq sq₁ _ rfl
    rfl sq₂ (q.map c.A c.hA)

/-- The composite of a map to an étale chart with the map to a smooth chart of `f` commutes with the arrows
of the two charts. -/
private theorem SquareChart.comp_comm (c : SquareChart cell) {v : W.toSchPseudofunctor.CoGrothendieck}
    {p : Z.toSchPseudofunctor.CoGrothendieck} (i : (Pseudofunctor.CoGrothendieck.map w).obj v ⟶ p)
    (g : v ⟶ c.B.u) (r : p ⟶ schemePointObject c.B.t)
    (h : (Pseudofunctor.CoGrothendieck.map w).map g ≫ c.B.arrow = i ≫ r) :
    (Pseudofunctor.CoGrothendieck.map f).map ((Pseudofunctor.CoGrothendieck.map pW).map g ≫ c.a) ≫
        c.A.arrow =
      squareCellComponent pW f w pZ cell v ≫ (Pseudofunctor.CoGrothendieck.map pZ).map i ≫
        (Pseudofunctor.CoGrothendieck.map pZ).map r ≫ c.b := by
  let PF := Pseudofunctor.CoGrothendieck.map f
  let PZ := Pseudofunctor.CoGrothendieck.map pZ
  let PW := Pseudofunctor.CoGrothendieck.map pW
  let Pw := Pseudofunctor.CoGrothendieck.map w
  calc PF.map (PW.map g ≫ c.a) ≫ c.A.arrow = PF.map (PW.map g) ≫ PF.map c.a ≫ c.A.arrow :=
        (congrArg (· ≫ c.A.arrow) (PF.map_comp _ _)).trans (Category.assoc _ _ _)
    _ = PF.map (PW.map g) ≫ squareCellComponent pW f w pZ cell c.B.u ≫ PZ.map c.B.arrow ≫ c.b :=
        congrArg (_ ≫ ·) c.comm
    _ = (squareCellComponent pW f w pZ cell v ≫ PZ.map (Pw.map g)) ≫ PZ.map c.B.arrow ≫ c.b :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ PZ.map c.B.arrow ≫ c.b) (squareCellComponent_naturality pW f w pZ cell g))
    _ = squareCellComponent pW f w pZ cell v ≫ PZ.map (Pw.map g ≫ c.B.arrow) ≫ c.b :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ c.b) (PZ.map_comp _ _).symm)))
    _ = squareCellComponent pW f w pZ cell v ≫ PZ.map i ≫ PZ.map r ≫ c.b :=
        congrArg (_ ≫ ·) ((congrArg (fun k => PZ.map k ≫ c.b) h).trans
          ((congrArg (· ≫ c.b) (PZ.map_comp _ _)).trans (Category.assoc _ _ _)))

/-- The linear maps of two charts agree on a common étale test point. -/
private theorem SquareChart.linearMap_agree (hsq : IsTwoCartesian pW w f pZ) (hw : IsClosedImmersion w)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ) {N : StackFiniteLocallyFreeModule F}
    (q : StackConormalSurjection f N) (c c₁ : SquareChart cell)
    {v : W.toSchPseudofunctor.CoGrothendieck}
    {p : Z.toSchPseudofunctor.CoGrothendieck} (r : p ⟶ schemePointObject c.B.t)
    (r₁ : p ⟶ schemePointObject c₁.B.t) (hr : Etale (show p.base ⟶ c.B.T from r.base))
    (i : (Pseudofunctor.CoGrothendieck.map w).obj v ⟶ p)
    [AlgebraicGeometry.IsClosedImmersion (show v.base ⟶ p.base from i.base)]
    (hi : Nonempty (IsTerminal (CostructuredArrow.mk i))) (g : v ⟶ c.B.u) (g₁ : v ⟶ c₁.B.u)
    (h : (Pseudofunctor.CoGrothendieck.map w).map g ≫ c.B.arrow = i ≫ r)
    (h₁ : (Pseudofunctor.CoGrothendieck.map w).map g₁ ≫ c₁.B.arrow = i ≫ r₁)
    (sq : IsPullback (show v.base ⟶ p.base from i.base) g.base r.base c.B.immersion)
    (sq₁ : IsPullback (show v.base ⟶ p.base from i.base) g₁.base r₁.base c₁.B.immersion) :
    (dualPullbackIsoOfIso g.base ((stackFiniteLocallyFree_pullback pW N).pullback c.B.u)
        ((stackFiniteLocallyFree_pullback pW N).pullback v)
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback pW N) g)).inv ≫
        (Scheme.Modules.pullback g.base).map (c.linearMap q) ≫ conormalCartesianMap sq =
      (dualPullbackIsoOfIso g₁.base ((stackFiniteLocallyFree_pullback pW N).pullback c₁.B.u)
        ((stackFiniteLocallyFree_pullback pW N).pullback v)
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback pW N) g₁)).inv ≫
        (Scheme.Modules.pullback g₁.base).map (c₁.linearMap q) ≫ conormalCartesianMap sq₁ := by
  obtain ⟨Q, hQ⟩ := q.exists_eq_pullback_of_square cell hsq hw i hi
    (fun t m hm => smooth_vcomp_of_etale_arrow pZ hpZ c.B.t c.hB r hr t m hm)
  exact ((c.pullback_linearMap q i g r sq (sq.paste_vert c.sq)).trans
      (hQ c.A c.hA _ _ (c.comp_comm i g r h) (sq.paste_vert c.sq))).trans
    ((c₁.pullback_linearMap q i g₁ r₁ sq₁ (sq₁.paste_vert c₁.sq)).trans
      (hQ c₁.A c₁.hA _ _ (c₁.comp_comm i g₁ r₁ h₁) (sq₁.paste_vert c₁.sq))).symm

/-- The charts with a map to a smooth chart of `f` cover `Z`. -/
private theorem SquareChart.exists_cover {S : Scheme.{u}} {Z' : StackOver S} (hZ : IsDeligneMumford Z'.X)
    {w : StackInGroupoids.Hom W Z'.X} {pZ : StackInGroupoids.Hom Z'.X X}
    (cell : (show W.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.toSchPseudofunctor ⟶ Z'.X.toSchPseudofunctor from w) ≫
        (show Z'.X.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pZ))
    (hsq : IsTwoCartesian pW w f pZ) (hw : IsClosedImmersion w)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ) (x : Z'.X.toSchPseudofunctor.CoGrothendieck) :
    ∃ (x' : Z'.X.toSchPseudofunctor.CoGrothendieck) (e : x' ⟶ x) (c : SquareChart cell),
      Etale e.base ∧ Surjective e.base ∧ Nonempty (x' ⟶ schemePointObject c.B.t) ∧
        IsIso (show c.B.T ⟶ c.A.T from c.b.base) := by
  obtain ⟨T, t₀, ht₀, hs₀⟩ := hZ.exists_etale_atlas
  obtain ⟨U, i, j, hi, hT⟩ := exists_scheme_closed_chart w hw t₀
  obtain ⟨c₀, hc₀, hc₀t⟩ := hT.exists_terminal_arrow
  have hcl : AlgebraicGeometry.IsClosedImmersion (show U ⟶ T from c₀.base) := hc₀ ▸ hi
  let B : ClosedBaseChangeChart w :=
    { T := T, t := t₀, u := schemePointObject j, arrow := c₀, closed := hcl, cartesian := hc₀t }
  obtain ⟨A, hA, a, a', b, b', haa', hbb', hb'b, ha'a, hab⟩ :=
    exists_closedBaseChangeChart_of_square cell hsq hw (p := schemePointObject t₀) B.arrow hc₀t
      (fun t m hm => smooth_vcomp_of_etale_arrow pZ hpZ t₀ ht₀ (𝟙 (schemePointObject t₀))
        (inferInstanceAs (Etale (𝟙 T))) t m hm)
  have ha : IsIso (show B.u.base ⟶ A.u.base from a.base) :=
    ⟨a'.base, congrArg (fun k => k.base) haa', congrArg (fun k => k.base) ha'a⟩
  have hb : IsIso (show B.T ⟶ A.T from b.base) :=
    ⟨b'.base, congrArg (fun k => k.base) hbb', congrArg (fun k => k.base) hb'b⟩
  have hcb : B.immersion ≫ (show B.T ⟶ A.T from b.base) =
      (show B.u.base ⟶ A.u.base from a.base) ≫ A.immersion := by
    have h : a.base ≫ A.arrow.base = (squareCellComponent pW f w pZ cell B.u).base ≫
        B.arrow.base ≫ b.base := congrArg (fun k => k.base) hab
    rw [squareCellComponent_base] at h
    exact ((h.trans (Category.id_comp _))).symm
  obtain ⟨x', e, he, hes, k⟩ := exists_etale_cover_to_atlas t₀ ht₀ hs₀ x
  exact ⟨x', e, ⟨B, ht₀, j, rfl, A, hA, a, b, hab, IsPullback.of_vert_isIso ⟨hcb⟩⟩, he, hes, k, hb⟩

/-- Every arrow into the image of a test point `x` under `w` which is étale and surjective, and whose source
maps to an étale chart of `w`, gives an étale surjective arrow into `x` whose source maps to the chart. -/
private theorem exists_etale_arrow_to_chart {Z : StackInGroupoids.{u}} {w : StackInGroupoids.Hom W Z}
    (B : ClosedBaseChangeChart w) (x : W.toSchPseudofunctor.CoGrothendieck)
    {z : Z.toSchPseudofunctor.CoGrothendieck} (e : z ⟶ (Pseudofunctor.CoGrothendieck.map w).obj x)
    (he : Etale e.base) (hs : Surjective e.base) (k : z ⟶ schemePointObject B.t) :
    ∃ (x' : W.toSchPseudofunctor.CoGrothendieck) (p : x' ⟶ x), Etale p.base ∧ Surjective p.base ∧
      Nonempty (x' ⟶ B.u) := by
  let e₀ : z.base ⟶ x.base := e.base
  let p := Pseudofunctor.CoGrothendieck.cartesianLift x.fiber e₀
  obtain ⟨g, -, -⟩ := StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid
    ((Pseudofunctor.CoGrothendieck.map w).map p) e (𝟙 _) (Category.id_comp _)
  obtain ⟨δ, -, -⟩ := (terminal_arrow_iff B.arrow).1 B.cartesian _ (g ≫ k)
  exact ⟨_, p, he, hs, ⟨δ⟩⟩

end

/-- The induced normal cone map exists for any prescribed total space of the pulled-back bundle whose universal section is the tautological section. -/
theorem exists_coneMap_inducedBy_for_bundle {S : Scheme.{u}} {W Z : StackOver S} {w : StackOver.Hom W Z}
    {F X : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F X} {pW : StackInGroupoids.Hom W.X F}
    {pZ : StackInGroupoids.Hom Z.X X} (hZ : IsDeligneMumford Z.X) (hW : IsDeligneMumford W.X)
    (cell : (show W.X.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pZ))
    (hsq : IsTwoCartesian pW w.left f pZ) (hw : IsClosedImmersion w.left)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ) (r : ℕ) (N : StackFiniteLocallyFreeModule F)
    (q : StackConormalSurjection f N) (D : StackDeformationSpace w)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW r (stackFiniteLocallyFree_pullback pW N))
    (hVsec : ∀ {Y : StackInGroupoids.{u}}
      (f : Y.toSchPseudofunctor ⟶
        (cartesianBundleSectionStack W.X (bundleSectionSheaf W.X (stackFiniteLocallyFree_pullback pW N))).1.toSchPseudofunctor)
      (y : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor),
      V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)) =
        ((stackFiniteLocallyFree_pullback pW N).carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf W.X (stackFiniteLocallyFree_pullback pW N)) f y).trans
            (congrArg (fun G => G.obj y)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f
                (cartesianBundleSectionStack W.X (bundleSectionSheaf W.X (stackFiniteLocallyFree_pullback pW N))).2.1))).symm).op
          (cast (congrArg (fun P => (P ⋙ CategoryTheory.forget AddCommGrpCat).obj
              (op (cartesianBundleSectionStack_base (bundleSectionSheaf W.X (stackFiniteLocallyFree_pullback pW N)) f y)))
            (bundleSectionSheaf_obj W.X (stackFiniteLocallyFree_pullback pW N)))
            (cartesianBundleSectionStack_sec (bundleSectionSheaf W.X (stackFiniteLocallyFree_pullback pW N)) f y))) :
    ∃ (embed : StackOver.Hom (D.zero.toStackOver D.total) (bundleTotalSpace hW V)),
      IsClosedImmersion embed.left ∧
      embed.left.vcomp (bundleProj hW V).left = D.zeroProjection.left ∧
      ∀ (B : ClosedBaseChangeChart w.left) (_ : IsRepresentableWith (HoldsViaSome @Etale) B.t)
        (j : StackInGroupoids.Hom (schemeStack B.u.base) W.X)
        (_ : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber)
        (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : (Pseudofunctor.CoGrothendieck.map pW).obj B.u ⟶ A.u)
        (b : (Pseudofunctor.CoGrothendieck.map pZ).obj (schemePointObject B.t) ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
          squareCellComponent pW f w.left pZ cell B.u ≫
            (Pseudofunctor.CoGrothendieck.map pZ).map B.arrow ≫ b)
        (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
          (show B.T ⟶ A.T from b.base) A.immersion),
        ∃ (s : (Over.mk B.immersion.normalConeToBase).left ⟶
            (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
          (dB : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace
            B.immersion.ker).left) D.total.X)
          (cB : StackInGroupoids.Hom (schemeStack (Over.mk B.immersion.normalConeToBase).left)
            (D.zero.toStackOver D.total).X),
          (IsCanonicalDeformationSpecialFibre B.immersion s ∧
          IsTwoCartesian dB (schemeStackMap ((Scheme.IdealSheafData.deformationSpace
            B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))) D.projection.left B.t ∧
          dB.vcomp D.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace
            B.immersion.ker).hom ≫ AffineSpace.map PUnit.{u + 1}
              (show B.T ⟶ S from Z.str ((B.t.app ⟨op B.T⟩).toFunctor.obj ⟨⟨𝟙 B.T⟩⟩))) ∧
          IsTwoCartesian cB (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom)
            D.zeroProjection.left j ∧
          Nonempty (@Iso ((schemeStack (Over.mk
              B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ D.total.X.toSchPseudofunctor)
            Pseudofunctor.StrongTrans.homCategory (cB.vcomp (D.zero.inclusionOver D.total).left)
            ((schemeStackMap s).vcomp dB))) ∧
          ∃ (m : (Pseudofunctor.CoGrothendieck.map V.proj).obj
              ((Pseudofunctor.CoGrothendieck.map embed.left).obj (schemePointObject cB)) ⟶ B.u)
            (hm : m.base = B.immersion.normalConeToBase),
            (Over.isoMk (Iso.refl (Over.mk B.immersion.normalConeToBase).left)
                ((Category.id_comp m.base).trans hm) :
              Over.mk B.immersion.normalConeToBase ≅ Over.mk m.base).hom ≫ bundleChartMorphism V m =
              normalConeToTotalSpace B.immersion ((stackFiniteLocallyFree_pullback pW N).pullback B.u)
                ((dualPullbackIsoOfIso a.base (N.pullback A.u)
                    ((stackFiniteLocallyFree_pullback pW N).pullback B.u)
                    (stackFiniteLocallyFree_trans N a)).inv ≫
                  (Scheme.Modules.pullback a.base).map (q.map A hA) ≫
                  @conormalCartesianMap A.u.base B.u.base A.T B.T A.immersion B.immersion a.base b.base
                    A.closed B.closed sq) ∧
            Nonempty (IsTerminal (CostructuredArrow.mk
              (show (Pseudofunctor.CoGrothendieck.map (embed.left.vcomp V.proj)).obj
                (schemePointObject cB) ⟶ B.u from m))) ∧
          ∃ (h : (Pseudofunctor.CoGrothendieck.map V.proj).obj
                ((Pseudofunctor.CoGrothendieck.map embed.left).obj (schemePointObject cB)) =
              (Pseudofunctor.CoGrothendieck.map D.zeroProjection.left).obj
                (schemePointObject cB))
            (δ : (Pseudofunctor.CoGrothendieck.map
                (D.zero.inclusionOver D.total).left).obj (schemePointObject cB) ⟶
                schemePointObject dB)
            (c : (Pseudofunctor.CoGrothendieck.map D.projection.left).obj
                (schemePointObject dB) ⟶ schemePointObject B.t),
            δ.base = s ∧ c.base = (Scheme.IdealSheafData.deformationSpace
              B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T) ∧
            (Pseudofunctor.CoGrothendieck.map w.left).map m ≫ B.arrow =
              (Pseudofunctor.CoGrothendieck.map w.left).map (eqToHom h) ≫
                (coGrothendieckMapIso (Classical.choice D.zeroProjection_comm)).hom.app
                  (schemePointObject cB) ≫
                (Pseudofunctor.CoGrothendieck.map D.projection.left).map δ ≫ c := by
  obtain ⟨embed, h₁, h₂⟩ := exists_coneMap_of_chart_maps_for_bundle D hZ hW r (stackFiniteLocallyFree_pullback pW N)
    V hVsec (fun c : SquareChart cell => c.B)
    (fun c => c.hB) (fun c => c.j) (fun c => c.hj) (fun c => c.linearMap q)
    (fun x => by
      obtain ⟨x', e, c, he, hs, k, -⟩ := SquareChart.exists_cover hZ cell hsq hw hpZ x
      exact ⟨x', e, c, he, hs, k⟩)
    (fun c c₁ p r₁ r₂ hr₁ _ v i _ hi g₁ g₂ hg₁ hg₂ sq₁ sq₂ =>
      SquareChart.linearMap_agree hsq hw hpZ q c c₁ r₁ r₂ hr₁ i hi g₁ g₂ hg₁ hg₂ sq₁ sq₂)
  refine ⟨embed, isClosedImmersion_of_bundle_charts V embed.left fun x => ?_, h₁, fun B hB j hj A hA a b h sq => ?_⟩
  · obtain ⟨z, e, c, he, hs, ⟨k⟩, hb⟩ :=
      SquareChart.exists_cover hZ cell hsq hw hpZ ((Pseudofunctor.CoGrothendieck.map w.left).obj x)
    obtain ⟨x', p, hp, hps, ⟨l⟩⟩ := exists_etale_arrow_to_chart c.B x e he hs k
    obtain ⟨-, -, cB, -, m, hm, hmap, hmt, -, -, -, -, -, -⟩ := h₂ c
    refine ⟨x', p, hp, hps, c.B.u, l, schemePointObject cB, m, hmt, bundleChartMorphism V m, ?_,
      (bundleChartMorphism_eq_iff V m _).1 rfl⟩
    have := c.B.closed
    have := c.epi_linearMap q hb
    have hcl := isClosedImmersion_normalConeToTotalSpace_left c.B.immersion
      ((stackFiniteLocallyFree_pullback pW N).pullback c.B.u) (c.linearMap q)
    have hleft := congrArg (fun k => k.left) hmap
    exact (congrArg (fun k => AlgebraicGeometry.IsClosedImmersion k)
      ((Category.id_comp _).symm.trans hleft)).mpr hcl
  · obtain ⟨s, dB, cB, hdata, m, hm, hbundle, ht, h, δ, c, hδ, hc, heq⟩ :=
      h₂ ⟨B, hB, j, hj, A, hA, a, b, h, sq⟩
    exact ⟨s, dB, cB, hdata, m, hm, hbundle, ht, h, δ, c, hδ, hc, heq⟩

/-- **The map of the zero fibre induced by a surjection to the conormal sheaf.** Let `w` be the base change
of a closed immersion `f` along a smooth morphism `pZ` from a Deligne–Mumford stack, let `N` be a bundle of
rank `r` on the source of `f` and `q` a surjection from its dual to the conormal sheaf of `f`. For every
deformation space of `w` there is a map from its zero fibre to the total space of the pullback of `N`
which, on every étale chart of `w` with a Cartesian map to a smooth chart of `f`, is the map from the
normal cone given by the pullback of `q`; it is a closed immersion. -/
theorem exists_coneMap_inducedBy {S : Scheme.{u}} {W Z : StackOver S} {w : StackOver.Hom W Z}
    {F X : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F X} {pW : StackInGroupoids.Hom W.X F}
    {pZ : StackInGroupoids.Hom Z.X X} (hZ : IsDeligneMumford Z.X) (hW : IsDeligneMumford W.X)
    (cell : (show W.X.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pZ))
    (hsq : IsTwoCartesian pW w.left f pZ) (hw : IsClosedImmersion w.left)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ) (r : ℕ) (N : StackFiniteLocallyFreeModule F)
    (hN : ∀ (x : F.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = r)
    (q : StackConormalSurjection f N) (D : StackDeformationSpace w) :
    ∃ (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW r (stackFiniteLocallyFree_pullback pW N))
      (embed : StackOver.Hom (D.zero.toStackOver D.total) (bundleTotalSpace hW V)),
      IsClosedImmersion embed.left ∧
      embed.left.vcomp (bundleProj hW V).left = D.zeroProjection.left ∧
      ∀ (B : ClosedBaseChangeChart w.left) (_ : IsRepresentableWith (HoldsViaSome @Etale) B.t)
        (j : StackInGroupoids.Hom (schemeStack B.u.base) W.X)
        (_ : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber)
        (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : (Pseudofunctor.CoGrothendieck.map pW).obj B.u ⟶ A.u)
        (b : (Pseudofunctor.CoGrothendieck.map pZ).obj (schemePointObject B.t) ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
          squareCellComponent pW f w.left pZ cell B.u ≫
            (Pseudofunctor.CoGrothendieck.map pZ).map B.arrow ≫ b)
        (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
          (show B.T ⟶ A.T from b.base) A.immersion),
        ∃ (s : (Over.mk B.immersion.normalConeToBase).left ⟶
            (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
          (dB : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace
            B.immersion.ker).left) D.total.X)
          (cB : StackInGroupoids.Hom (schemeStack (Over.mk B.immersion.normalConeToBase).left)
            (D.zero.toStackOver D.total).X),
          (IsCanonicalDeformationSpecialFibre B.immersion s ∧
          IsTwoCartesian dB (schemeStackMap ((Scheme.IdealSheafData.deformationSpace
            B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))) D.projection.left B.t ∧
          dB.vcomp D.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace
            B.immersion.ker).hom ≫ AffineSpace.map PUnit.{u + 1}
              (show B.T ⟶ S from Z.str ((B.t.app ⟨op B.T⟩).toFunctor.obj ⟨⟨𝟙 B.T⟩⟩))) ∧
          IsTwoCartesian cB (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom)
            D.zeroProjection.left j ∧
          Nonempty (@Iso ((schemeStack (Over.mk
              B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ D.total.X.toSchPseudofunctor)
            Pseudofunctor.StrongTrans.homCategory (cB.vcomp (D.zero.inclusionOver D.total).left)
            ((schemeStackMap s).vcomp dB))) ∧
          ∃ (m : (Pseudofunctor.CoGrothendieck.map V.proj).obj
              ((Pseudofunctor.CoGrothendieck.map embed.left).obj (schemePointObject cB)) ⟶ B.u)
            (hm : m.base = B.immersion.normalConeToBase),
            (Over.isoMk (Iso.refl (Over.mk B.immersion.normalConeToBase).left)
                ((Category.id_comp m.base).trans hm) :
              Over.mk B.immersion.normalConeToBase ≅ Over.mk m.base).hom ≫ bundleChartMorphism V m =
              normalConeToTotalSpace B.immersion ((stackFiniteLocallyFree_pullback pW N).pullback B.u)
                ((dualPullbackIsoOfIso a.base (N.pullback A.u)
                    ((stackFiniteLocallyFree_pullback pW N).pullback B.u)
                    (stackFiniteLocallyFree_trans N a)).inv ≫
                  (Scheme.Modules.pullback a.base).map (q.map A hA) ≫
                  @conormalCartesianMap A.u.base B.u.base A.T B.T A.immersion B.immersion a.base b.base
                    A.closed B.closed sq) ∧
            Nonempty (IsTerminal (CostructuredArrow.mk
              (show (Pseudofunctor.CoGrothendieck.map (embed.left.vcomp V.proj)).obj
                (schemePointObject cB) ⟶ B.u from m))) ∧
          ∃ (h : (Pseudofunctor.CoGrothendieck.map V.proj).obj
                ((Pseudofunctor.CoGrothendieck.map embed.left).obj (schemePointObject cB)) =
              (Pseudofunctor.CoGrothendieck.map D.zeroProjection.left).obj
                (schemePointObject cB))
            (δ : (Pseudofunctor.CoGrothendieck.map
                (D.zero.inclusionOver D.total).left).obj (schemePointObject cB) ⟶
                schemePointObject dB)
            (c : (Pseudofunctor.CoGrothendieck.map D.projection.left).obj
                (schemePointObject dB) ⟶ schemePointObject B.t),
            δ.base = s ∧ c.base = (Scheme.IdealSheafData.deformationSpace
              B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T) ∧
            (Pseudofunctor.CoGrothendieck.map w.left).map m ≫ B.arrow =
              (Pseudofunctor.CoGrothendieck.map w.left).map (eqToHom h) ≫
                (coGrothendieckMapIso (Classical.choice D.zeroProjection_comm)).hom.app
                  (schemePointObject cB) ≫
                (Pseudofunctor.CoGrothendieck.map D.projection.left).map δ ≫ c := by
  obtain ⟨V, hv⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec W.X hW r
    (stackFiniteLocallyFree_pullback pW N) (fun x t => hN ((Pseudofunctor.CoGrothendieck.map pW).obj x) t)
  exact ⟨V, exists_coneMap_inducedBy_for_bundle hZ hW cell hsq hw hpZ r N q D V hv⟩

end HodgeAtoms.Stack
