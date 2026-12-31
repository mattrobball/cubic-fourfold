module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
import HodgeAtoms.Nodes.«def».chow.deformation_space.flat_base_change
import HodgeAtoms.Nodes.«def».chow.deformation_space.zero_section
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.canonical_special_fibre
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.section_base_change

/-!
# Sections from two charts of the zero fibre of a deformation space agree

A point of the zero fibre of a deformation space of a closed immersion of stacks which lies in two étale
charts gives, through compatible linear maps to the conormal sheaves of the charts, the same section of
a bundle on the centre.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The deformation space of a flat base change of a closed immersion is the base change of the
deformation space. -/
private theorem exists_deformationSpace_base_change {U U' T T' : Scheme.{u}}
    {i : U ⟶ T} {i' : U' ⟶ T'} {g : U' ⟶ U} {r : T' ⟶ T}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i'] [Flat r]
    (sq : IsPullback i' g r i) :
    ∃ m : (Scheme.IdealSheafData.deformationSpace i'.ker).left ⟶
        (Scheme.IdealSheafData.deformationSpace i.ker).left,
      IsPullback m (Scheme.IdealSheafData.deformationSpace i'.ker).hom
        (Scheme.IdealSheafData.deformationSpace i.ker).hom (AffineSpace.map PUnit.{u + 1} r) := by
  have h := Scheme.IdealSheafData.exists_deformationSpace_comap_isPullback r i.ker
  rwa [← Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq] at h

/-- The coordinate of a morphism to the affine line does not change under maps of the base. -/
private theorem coord_comp_map {T T' E : Scheme.{u}} (y : E ⟶ 𝔸(PUnit.{u + 1}; T')) (r : T' ⟶ T)
    (k : PUnit.{u + 1}) :
    (y ≫ AffineSpace.map PUnit.{u + 1} r).appTop (AffineSpace.coord T k) =
      y.appTop (AffineSpace.coord T' k) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord]

/-- **The two charts agree.** A point of the zero fibre which lies in two charts and maps to a chart flat
over both gives the same section of `N` in both, if the linear maps agree on common charts. -/
theorem bundleChartSection_eq_of_common_chart {D₀ D W Z : StackInGroupoids.{u}}
    {ι : StackInGroupoids.Hom D₀ D} {pr : StackInGroupoids.Hom D Z} {ζ : StackInGroupoids.Hom D₀ W}
    {w : StackInGroupoids.Hom W Z} {B : Scheme.{u}}
    (θ : Pseudofunctor.CoGrothendieck.map ζ ⋙ Pseudofunctor.CoGrothendieck.map w ≅
      Pseudofunctor.CoGrothendieck.map ι ⋙ Pseudofunctor.CoGrothendieck.map pr)
    (hθ : ∀ z, (θ.hom.app z).base = 𝟙 _)
    (N : StackFiniteLocallyFreeModule W)
    -- the parameter
    (par : ∀ d : D.toSchPseudofunctor.CoGrothendieck, d.base ⟶ 𝔸(PUnit.{u + 1}; B))
    (hpar : ∀ {d d' : D.toSchPseudofunctor.CoGrothendieck} (f : d ⟶ d'), f.base ≫ par d' = par d)
    -- the first chart
    {t : Z.toSchPseudofunctor.CoGrothendieck} {u₁ : W.toSchPseudofunctor.CoGrothendieck}
    (i₁ : (Pseudofunctor.CoGrothendieck.map w).obj u₁ ⟶ t)
    [AlgebraicGeometry.IsClosedImmersion (show u₁.base ⟶ t.base from i₁.base)]
    (hi₁ : Nonempty (IsTerminal (CostructuredArrow.mk i₁)))
    {a₁ : D.toSchPseudofunctor.obj ⟨op (Scheme.IdealSheafData.deformationSpace
      (Scheme.Hom.ker (show u₁.base ⟶ t.base from i₁.base))).left⟩}
    (c₁ : (Pseudofunctor.CoGrothendieck.map pr).obj ⟨_, a₁⟩ ⟶ t)
    (hc₁b : c₁.base = (Scheme.IdealSheafData.deformationSpace
      (Scheme.Hom.ker (show u₁.base ⟶ t.base from i₁.base))).hom ≫ (𝔸(PUnit.{u + 1}; t.base) ↘ t.base))
    (hc₁ : Nonempty (IsTerminal (CostructuredArrow.mk c₁)))
    (b₁ : t.base ⟶ B) (hb₁ : par ⟨_, a₁⟩ = (Scheme.IdealSheafData.deformationSpace
      (Scheme.Hom.ker (show u₁.base ⟶ t.base from i₁.base))).hom ≫ AffineSpace.map PUnit.{u + 1} b₁)
    (s₁ : (Over.mk (Scheme.Hom.normalConeToBase (show u₁.base ⟶ t.base from i₁.base))).left ⟶
      (Scheme.IdealSheafData.deformationSpace
        (Scheme.Hom.ker (show u₁.base ⟶ t.base from i₁.base))).left)
    (hs₁ : IsCanonicalDeformationSpecialFibre (show u₁.base ⟶ t.base from i₁.base) s₁)
    (hsp₁ : IsPullback s₁ (Scheme.Hom.normalConeToBase (show u₁.base ⟶ t.base from i₁.base) ≫
        (show u₁.base ⟶ t.base from i₁.base))
      (Scheme.IdealSheafData.deformationSpace
        (Scheme.Hom.ker (show u₁.base ⟶ t.base from i₁.base))).hom
      (AffineSpace.homOfVector (𝟙 t.base) fun _ => 0))
    (q₁ : (N.pullback u₁).dual.obj ⟶
      (Scheme.Hom.conormal (show u₁.base ⟶ t.base from i₁.base)).obj)
    -- the second chart
    {t' : Z.toSchPseudofunctor.CoGrothendieck} {u₂ : W.toSchPseudofunctor.CoGrothendieck}
    (i₂ : (Pseudofunctor.CoGrothendieck.map w).obj u₂ ⟶ t')
    [AlgebraicGeometry.IsClosedImmersion (show u₂.base ⟶ t'.base from i₂.base)]
    (hi₂ : Nonempty (IsTerminal (CostructuredArrow.mk i₂)))
    {a₂ : D.toSchPseudofunctor.obj ⟨op (Scheme.IdealSheafData.deformationSpace
      (Scheme.Hom.ker (show u₂.base ⟶ t'.base from i₂.base))).left⟩}
    (c₂ : (Pseudofunctor.CoGrothendieck.map pr).obj ⟨_, a₂⟩ ⟶ t')
    (hc₂b : c₂.base = (Scheme.IdealSheafData.deformationSpace
      (Scheme.Hom.ker (show u₂.base ⟶ t'.base from i₂.base))).hom ≫
        (𝔸(PUnit.{u + 1}; t'.base) ↘ t'.base))
    (hc₂ : Nonempty (IsTerminal (CostructuredArrow.mk c₂)))
    (b₂ : t'.base ⟶ B) (hb₂ : par ⟨_, a₂⟩ = (Scheme.IdealSheafData.deformationSpace
      (Scheme.Hom.ker (show u₂.base ⟶ t'.base from i₂.base))).hom ≫ AffineSpace.map PUnit.{u + 1} b₂)
    (s₂ : (Over.mk (Scheme.Hom.normalConeToBase (show u₂.base ⟶ t'.base from i₂.base))).left ⟶
      (Scheme.IdealSheafData.deformationSpace
        (Scheme.Hom.ker (show u₂.base ⟶ t'.base from i₂.base))).left)
    (hs₂ : IsCanonicalDeformationSpecialFibre (show u₂.base ⟶ t'.base from i₂.base) s₂)
    (hsp₂ : IsPullback s₂ (Scheme.Hom.normalConeToBase (show u₂.base ⟶ t'.base from i₂.base) ≫
        (show u₂.base ⟶ t'.base from i₂.base))
      (Scheme.IdealSheafData.deformationSpace
        (Scheme.Hom.ker (show u₂.base ⟶ t'.base from i₂.base))).hom
      (AffineSpace.homOfVector (𝟙 t'.base) fun _ => 0))
    (q₂ : (N.pullback u₂).dual.obj ⟶
      (Scheme.Hom.conormal (show u₂.base ⟶ t'.base from i₂.base)).obj)
    -- the common chart
    {p : Z.toSchPseudofunctor.CoGrothendieck} (r₁ : p ⟶ t) (r₂ : p ⟶ t') [Flat r₁.base]
    [Flat r₂.base]
    (hq : ∀ (u' : W.toSchPseudofunctor.CoGrothendieck)
      (i' : (Pseudofunctor.CoGrothendieck.map w).obj u' ⟶ p)
      [AlgebraicGeometry.IsClosedImmersion (show u'.base ⟶ p.base from i'.base)]
      (_ : Nonempty (IsTerminal (CostructuredArrow.mk i')))
      (g₁ : u' ⟶ u₁) (g₂ : u' ⟶ u₂)
      (_ : (Pseudofunctor.CoGrothendieck.map w).map g₁ ≫ i₁ = i' ≫ r₁)
      (_ : (Pseudofunctor.CoGrothendieck.map w).map g₂ ≫ i₂ = i' ≫ r₂)
      (sq₁ : IsPullback (show u'.base ⟶ p.base from i'.base) g₁.base r₁.base
        (show u₁.base ⟶ t.base from i₁.base))
      (sq₂ : IsPullback (show u'.base ⟶ p.base from i'.base) g₂.base r₂.base
        (show u₂.base ⟶ t'.base from i₂.base)),
      (dualPullbackIsoOfIso g₁.base (N.pullback u₁) (N.pullback u')
          (stackFiniteLocallyFree_trans N g₁)).inv ≫
        (Scheme.Modules.pullback g₁.base).map q₁ ≫ conormalCartesianMap sq₁ =
      (dualPullbackIsoOfIso g₂.base (N.pullback u₂) (N.pullback u')
          (stackFiniteLocallyFree_trans N g₂)).inv ≫
        (Scheme.Modules.pullback g₂.base).map q₂ ≫ conormalCartesianMap sq₂)
    -- the point
    (z : D₀.toSchPseudofunctor.CoGrothendieck)
    (δ₁ : (Pseudofunctor.CoGrothendieck.map ι).obj z ⟶ ⟨_, a₁⟩)
    (δ₂ : (Pseudofunctor.CoGrothendieck.map ι).obj z ⟶ ⟨_, a₂⟩)
    (m₁ : (Pseudofunctor.CoGrothendieck.map ζ).obj z ⟶ u₁)
    (hm₁ : (Pseudofunctor.CoGrothendieck.map w).map m₁ ≫ i₁ =
      θ.hom.app z ≫ (Pseudofunctor.CoGrothendieck.map pr).map δ₁ ≫ c₁)
    (m₂ : (Pseudofunctor.CoGrothendieck.map ζ).obj z ⟶ u₂)
    (hm₂ : (Pseudofunctor.CoGrothendieck.map w).map m₂ ≫ i₂ =
      θ.hom.app z ≫ (Pseudofunctor.CoGrothendieck.map pr).map δ₂ ≫ c₂)
    (v₁ : z.base ⟶ (Over.mk (Scheme.Hom.normalConeToBase
      (show u₁.base ⟶ t.base from i₁.base))).left) (hv₁ : v₁ ≫ s₁ = δ₁.base)
    (hv₁' : v₁ ≫ Scheme.Hom.normalConeToBase (show u₁.base ⟶ t.base from i₁.base) = m₁.base)
    (v₂ : z.base ⟶ (Over.mk (Scheme.Hom.normalConeToBase
      (show u₂.base ⟶ t'.base from i₂.base))).left) (hv₂ : v₂ ≫ s₂ = δ₂.base)
    (hv₂' : v₂ ≫ Scheme.Hom.normalConeToBase (show u₂.base ⟶ t'.base from i₂.base) = m₂.base)
    (h : (Pseudofunctor.CoGrothendieck.map w).obj ((Pseudofunctor.CoGrothendieck.map ζ).obj z) ⟶ p)
    (hr₁ : h ≫ r₁ = θ.hom.app z ≫ (Pseudofunctor.CoGrothendieck.map pr).map δ₁ ≫ c₁)
    (hr₂ : h ≫ r₂ = θ.hom.app z ≫ (Pseudofunctor.CoGrothendieck.map pr).map δ₂ ≫ c₂) :
    bundleChartSection N m₁ ((Over.homMk v₁ hv₁' : Over.mk m₁.base ⟶ Over.mk (Scheme.Hom.normalConeToBase
        (show u₁.base ⟶ t.base from i₁.base))) ≫ normalConeToTotalSpace
          (show u₁.base ⟶ t.base from i₁.base) (N.pullback u₁) q₁) =
      bundleChartSection N m₂ ((Over.homMk v₂ hv₂' : Over.mk m₂.base ⟶
        Over.mk (Scheme.Hom.normalConeToBase (show u₂.base ⟶ t'.base from i₂.base))) ≫
          normalConeToTotalSpace (show u₂.base ⟶ t'.base from i₂.base) (N.pullback u₂) q₂) := by
  let ω := Pseudofunctor.CoGrothendieck.map w
  let π := Pseudofunctor.CoGrothendieck.map pr
  let j₁ : u₁.base ⟶ t.base := i₁.base
  let j₂ : u₂.base ⟶ t'.base := i₂.base
  -- the centre of the common chart
  have sqU : IsPullback (pullback.fst j₁ r₁.base) (pullback.snd j₁ r₁.base) j₁ r₁.base :=
    IsPullback.of_hasPullback _ _
  obtain ⟨u', g₁, i', hg₁b, hi'b, hi'r, hi'⟩ := exists_terminal_arrow_base_change i₁ hi₁ r₁ sqU
  let x' : W.toSchPseudofunctor.CoGrothendieck := ⟨pullback j₁ r₁.base, u'⟩
  let j' : x'.base ⟶ p.base := i'.base
  have hclosed : AlgebraicGeometry.IsClosedImmersion j' := by
    have : AlgebraicGeometry.IsClosedImmersion (pullback.snd j₁ r₁.base) := inferInstance
    exact (congrArg (fun k : pullback j₁ r₁.base ⟶ p.base =>
      AlgebraicGeometry.IsClosedImmersion k) hi'b).mpr this
  obtain ⟨g₂, hg₂, -⟩ := (terminal_arrow_iff i₂).1 hi₂ x' (i' ≫ r₂)
  have sq₁ : IsPullback j' g₁.base r₁.base j₁ :=
    (isPullback_of_terminal_arrows i₁ hi₁ i' hi' r₁ g₁ hi'r).flip
  have sq₂ : IsPullback j' g₂.base r₂.base j₂ :=
    (isPullback_of_terminal_arrows i₂ hi₂ i' hi' r₂ g₂ hg₂.symm).flip
  -- the deformation space of the common chart
  let D' := Scheme.IdealSheafData.deformationSpace j'.ker
  let E₁ := Scheme.IdealSheafData.deformationSpace j₁.ker
  let E₂ := Scheme.IdealSheafData.deformationSpace j₂.ker
  obtain ⟨n₁, hn₁⟩ := exists_deformationSpace_base_change sq₁
  have sqD : IsPullback n₁ (D'.hom ≫ (𝔸(PUnit.{u + 1}; p.base) ↘ p.base)) c₁.base r₁.base := by
    rw [hc₁b]
    exact hn₁.paste_vert (AffineSpace.isPullback_map (n := PUnit.{u + 1}) r₁.base)
  obtain ⟨d', μ₁, c', hμ₁b, hc'b, hc'r, hc'⟩ := exists_terminal_arrow_base_change c₁ hc₁ r₁ sqD
  let y' : D.toSchPseudofunctor.CoGrothendieck := ⟨D'.left, d'⟩
  obtain ⟨μ₂, hμ₂, -⟩ := (terminal_arrow_iff c₂).1 hc₂ y' (c' ≫ r₂)
  let n₂ : D'.left ⟶ E₂.left := μ₂.base
  have hcoord₁ : ∀ {E : Scheme.{u}} (y : E ⟶ D'.left) (k : PUnit.{u + 1}),
      (y ≫ D'.hom).appTop (AffineSpace.coord p.base k) =
        ((y ≫ n₁) ≫ E₁.hom).appTop (AffineSpace.coord t.base k) := by
    intro E y k
    have h₀ : (y ≫ n₁) ≫ E₁.hom = (y ≫ D'.hom) ≫ AffineSpace.map PUnit.{u + 1} r₁.base :=
      (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) hn₁.w).trans (Category.assoc _ _ _).symm)
    rw [h₀]
    exact (coord_comp_map _ _ _).symm
  have hn₂ : n₂ ≫ E₂.hom = D'.hom ≫ AffineSpace.map PUnit.{u + 1} r₂.base := by
    refine AffineSpace.hom_ext ?_ fun k => ?_
    · have h₀ : n₂ ≫ c₂.base = c'.base ≫ r₂.base := congrArg (fun f => f.base) hμ₂
      rw [hc₂b, hc'b] at h₀
      refine (Category.assoc _ _ _).trans (h₀.trans ?_)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (D'.hom ≫ ·) (AffineSpace.map_over (n := PUnit.{u + 1}) r₂.base).symm
    · have e₁ : n₁ ≫ E₁.hom ≫ AffineSpace.map PUnit.{u + 1} b₁ = par y' := by
        rw [← hb₁, ← hμ₁b]
        exact hpar μ₁
      have e₂ : n₂ ≫ E₂.hom ≫ AffineSpace.map PUnit.{u + 1} b₂ = par y' := by
        rw [← hb₂]
        exact hpar μ₂
      have e₃ := congrArg (fun f : D'.left ⟶ 𝔸(PUnit.{u + 1}; B) =>
        f.appTop (AffineSpace.coord B k)) ((Category.assoc _ _ _).trans (e₂.trans
          (e₁.symm.trans (Category.assoc _ _ _).symm)))
      have e₄ := (coord_comp_map (n₂ ≫ E₂.hom) b₂ k).symm.trans
        (e₃.trans (coord_comp_map (n₁ ≫ E₁.hom) b₁ k))
      have e₅ : D'.hom.appTop (AffineSpace.coord p.base k) =
          (n₁ ≫ E₁.hom).appTop (AffineSpace.coord t.base k) := by
        rw [hn₁.w]
        exact (coord_comp_map _ _ _).symm
      exact e₄.trans (e₅.symm.trans (coord_comp_map D'.hom r₂.base k).symm)
  -- the point of the common deformation space
  let ψ := θ.app z
  obtain ⟨ξ, hξ, -⟩ := (terminal_arrow_iff c').1 hc' _ (ψ.inv ≫ h)
  have hψ : ∀ {e : Z.toSchPseudofunctor.CoGrothendieck} (k : _ ⟶ e),
      ψ.inv ≫ θ.hom.app z ≫ k = k := fun k => ψ.inv_hom_id_assoc k
  have hξ₁ : ξ ≫ μ₁ = δ₁ := by
    refine ((terminal_arrow_iff c₁).1 hc₁ _ (π.map δ₁ ≫ c₁)).unique ?_ rfl
    calc π.map (ξ ≫ μ₁) ≫ c₁ = π.map ξ ≫ π.map μ₁ ≫ c₁ :=
          (congrArg (· ≫ c₁) (π.map_comp _ _)).trans (Category.assoc _ _ _)
      _ = (π.map ξ ≫ c') ≫ r₁ :=
          (congrArg (π.map ξ ≫ ·) hc'r.symm).trans (Category.assoc _ _ _).symm
      _ = ψ.inv ≫ h ≫ r₁ := (congrArg (· ≫ r₁) hξ).trans (Category.assoc _ _ _)
      _ = π.map δ₁ ≫ c₁ := (congrArg (ψ.inv ≫ ·) hr₁).trans (hψ _)
  have hξ₂ : ξ ≫ μ₂ = δ₂ := by
    refine ((terminal_arrow_iff c₂).1 hc₂ _ (π.map δ₂ ≫ c₂)).unique ?_ rfl
    calc π.map (ξ ≫ μ₂) ≫ c₂ = π.map ξ ≫ π.map μ₂ ≫ c₂ :=
          (congrArg (· ≫ c₂) (π.map_comp _ _)).trans (Category.assoc _ _ _)
      _ = (π.map ξ ≫ c') ≫ r₂ :=
          (congrArg (π.map ξ ≫ ·) hμ₂).trans (Category.assoc _ _ _).symm
      _ = ψ.inv ≫ h ≫ r₂ := (congrArg (· ≫ r₂) hξ).trans (Category.assoc _ _ _)
      _ = π.map δ₂ ≫ c₂ := (congrArg (ψ.inv ≫ ·) hr₂).trans (hψ _)
  let y : z.base ⟶ D'.left := ξ.base
  have hy₁ : y ≫ n₁ = v₁ ≫ s₁ := by
    rw [hv₁, ← hξ₁, ← hμ₁b]
    rfl
  have hy₂ : y ≫ n₂ = v₂ ≫ s₂ := by
    rw [hv₂, ← hξ₂]
    rfl
  -- it lies in the zero fibre
  obtain ⟨s', hs', hsp'⟩ := exists_isCanonicalDeformationSpecialFibre j'
  have hzero : y ≫ D'.hom = ((y ≫ D'.hom) ≫ (𝔸(PUnit.{u + 1}; p.base) ↘ p.base)) ≫
      AffineSpace.homOfVector (𝟙 p.base) fun _ => 0 := by
    refine eq_zeroSection_of_coord_eq_zero _ fun k => ?_
    rw [hcoord₁, hy₁]
    have h₀ : (v₁ ≫ s₁) ≫ E₁.hom = (v₁ ≫ j₁.normalConeToBase ≫ j₁) ≫
        AffineSpace.homOfVector (𝟙 t.base) fun _ => 0 :=
      (Category.assoc _ _ _).trans ((congrArg (v₁ ≫ ·) hsp₁.w).trans (Category.assoc _ _ _).symm)
    rw [h₀, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
      map_zero]
  let v' : z.base ⟶ (Over.mk j'.normalConeToBase).left := hsp'.lift _ _ hzero
  have hv's : v' ≫ s' = y := hsp'.lift_fst _ _ hzero
  have hv'π : v' ≫ j'.normalConeToBase ≫ j' =
      (y ≫ D'.hom) ≫ (𝔸(PUnit.{u + 1}; p.base) ↘ p.base) := hsp'.lift_snd _ _ hzero
  -- the point of the centre
  obtain ⟨f, hf, -⟩ := (terminal_arrow_iff i').1 hi' _ h
  have hfg₁ : m₁ = f ≫ g₁ := by
    refine ((terminal_arrow_iff i₁).1 hi₁ _ (h ≫ r₁)).unique (hm₁.trans hr₁.symm) ?_
    calc ω.map (f ≫ g₁) ≫ i₁ = ω.map f ≫ ω.map g₁ ≫ i₁ :=
          (congrArg (· ≫ i₁) (ω.map_comp _ _)).trans (Category.assoc _ _ _)
      _ = (ω.map f ≫ i') ≫ r₁ :=
          (congrArg (ω.map f ≫ ·) hi'r.symm).trans (Category.assoc _ _ _).symm
      _ = h ≫ r₁ := congrArg (· ≫ r₁) hf
  have hfg₂ : m₂ = f ≫ g₂ := by
    refine ((terminal_arrow_iff i₂).1 hi₂ _ (h ≫ r₂)).unique (hm₂.trans hr₂.symm) ?_
    calc ω.map (f ≫ g₂) ≫ i₂ = ω.map f ≫ ω.map g₂ ≫ i₂ :=
          (congrArg (· ≫ i₂) (ω.map_comp _ _)).trans (Category.assoc _ _ _)
      _ = (ω.map f ≫ i') ≫ r₂ :=
          (congrArg (ω.map f ≫ ·) hg₂).trans (Category.assoc _ _ _).symm
      _ = h ≫ r₂ := congrArg (· ≫ r₂) hf
  have hv'f : v' ≫ j'.normalConeToBase = f.base := by
    refine (cancel_mono j').1 ((Category.assoc _ _ _).trans (hv'π.trans ?_))
    have h₁ : f.base ≫ j' = h.base := congrArg (fun k => k.base) hf
    have h₂ : y ≫ c'.base = (ψ.inv ≫ h).base := congrArg (fun k => k.base) hξ
    have h₃ : ψ.inv.base = 𝟙 _ := by
      have h₄ : (θ.hom.app z).base ≫ ψ.inv.base = 𝟙 _ := congrArg (fun k => k.base) ψ.hom_inv_id
      rw [hθ z] at h₄
      exact (Category.id_comp _).symm.trans h₄
    have h₅ : (ψ.inv ≫ h).base = h.base := by
      change ψ.inv.base ≫ h.base = h.base
      rw [h₃]
      exact Category.id_comp _
    rw [hc'b] at h₂
    exact (Category.assoc _ _ _).trans (h₂.trans (h₅.trans h₁.symm))
  subst hfg₁ hfg₂
  have e₁ := bundleChartSection_normalCone_base_change N f g₁ sq₁ q₁ n₁ hn₁.w s₁ hs₁ hsp₁ s' hs'
    v₁ hv₁' v' hv'f ((congrArg (· ≫ n₁) hv's).trans hy₁)
  have e₂ := bundleChartSection_normalCone_base_change N f g₂ sq₂ q₂ n₂ hn₂ s₂ hs₂ hsp₂ s' hs'
    v₂ hv₂' v' hv'f ((congrArg (· ≫ n₂) hv's).trans hy₂)
  have hqq := hq x' i' hi' g₁ g₂ hi'r.symm hg₂ sq₁ sq₂
  rw [hqq] at e₁
  exact e₁.trans e₂.symm

end HodgeAtoms.Stack
