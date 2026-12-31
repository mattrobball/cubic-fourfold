module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
import HodgeAtoms.Nodes.«def».chow.deformation_space.zero_section
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.etale_covers
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.overlap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.section_of_charts
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

/-!
# The section on the zero fibre given by linear maps on étale charts

Compatible linear maps from the dual of a bundle `N` on the centre to the conormal sheaves of étale
charts give a section of `N` over the zero fibre of the deformation space.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A point of the deformation space of a chart whose parameter is zero lies in the normal cone. -/
theorem exists_factor_special_fibre {U T B E : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] (b : T ⟶ B)
    (s : (Over.mk i.normalConeToBase).left ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hsp : IsPullback s (i.normalConeToBase ≫ i) (Scheme.IdealSheafData.deformationSpace i.ker).hom
      (AffineSpace.homOfVector (𝟙 T) fun _ => 0))
    (x : E ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left) (g : E ⟶ B)
    (h : x ≫ (Scheme.IdealSheafData.deformationSpace i.ker).hom ≫ AffineSpace.map PUnit.{u + 1} b =
      g ≫ AffineSpace.homOfVector (𝟙 B) fun _ => 0) :
    ∃ v : E ⟶ (Over.mk i.normalConeToBase).left, v ≫ s = x := by
  let r : E ⟶ 𝔸(PUnit.{u + 1}; T) := x ≫ (Scheme.IdealSheafData.deformationSpace i.ker).hom
  have h' : r ≫ AffineSpace.map PUnit.{u + 1} b = g ≫ AffineSpace.homOfVector (𝟙 B) fun _ => 0 :=
    (Category.assoc _ _ _).trans h
  have hc : ∀ k, r.appTop (AffineSpace.coord T k) = 0 := fun k => by
    have h₁ : (r ≫ AffineSpace.map PUnit.{u + 1} b).appTop (AffineSpace.coord B k) =
        r.appTop (AffineSpace.coord T k) := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
    rw [← h₁, h', Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.homOfVector_appTop_coord, map_zero]
  exact ⟨hsp.lift _ _ (eq_zeroSection_of_coord_eq_zero r hc), hsp.lift_fst _ _ _⟩

/-- The arrow of the centre given by a chart of the zero fibre lies over the projection of the normal
cone. -/
theorem exists_coneChart_arrow {D₀ D W Z : StackInGroupoids.{u}}
    {ι : StackInGroupoids.Hom D₀ D} {pr : StackInGroupoids.Hom D Z} {ζ : StackInGroupoids.Hom D₀ W}
    {w : StackInGroupoids.Hom W Z}
    (θ : Pseudofunctor.CoGrothendieck.map ζ ⋙ Pseudofunctor.CoGrothendieck.map w ≅
      Pseudofunctor.CoGrothendieck.map ι ⋙ Pseudofunctor.CoGrothendieck.map pr)
    (hθ : ∀ z, (θ.hom.app z).base = 𝟙 _)
    {t : Z.toSchPseudofunctor.CoGrothendieck} {u₁ : W.toSchPseudofunctor.CoGrothendieck}
    (i₁ : (Pseudofunctor.CoGrothendieck.map w).obj u₁ ⟶ t)
    [AlgebraicGeometry.IsClosedImmersion (show u₁.base ⟶ t.base from i₁.base)]
    (hi₁ : Nonempty (IsTerminal (CostructuredArrow.mk i₁)))
    {d : D.toSchPseudofunctor.CoGrothendieck} (c : (Pseudofunctor.CoGrothendieck.map pr).obj d ⟶ t)
    {y : D₀.toSchPseudofunctor.CoGrothendieck}
    (δ : (Pseudofunctor.CoGrothendieck.map ι).obj y ⟶ d) (π : y.base ⟶ u₁.base)
    (hπ : π ≫ (show u₁.base ⟶ t.base from i₁.base) = δ.base ≫ c.base) :
    ∃ m : (Pseudofunctor.CoGrothendieck.map ζ).obj y ⟶ u₁,
      (Pseudofunctor.CoGrothendieck.map w).map m ≫ i₁ =
        θ.hom.app y ≫ (Pseudofunctor.CoGrothendieck.map pr).map δ ≫ c ∧ m.base = π := by
  obtain ⟨m, hm, -⟩ := (terminal_arrow_iff i₁).1 hi₁ _
    (θ.hom.app y ≫ (Pseudofunctor.CoGrothendieck.map pr).map δ ≫ c)
  refine ⟨m, hm, (cancel_mono (show u₁.base ⟶ t.base from i₁.base)).1 ?_⟩
  have h₁ : m.base ≫ i₁.base = (θ.hom.app y).base ≫ δ.base ≫ c.base :=
    congrArg (fun k => k.base) hm
  rw [hθ y] at h₁
  exact h₁.trans ((Category.id_comp _).trans hπ.symm)

/-- **The section on the zero fibre.** Let `D₀` be the zero fibre of a deformation space `D` of a closed
immersion `w : W ⟶ Z` into a Deligne–Mumford stack, and let `N` be a bundle on `W`. Linear maps from
the dual of `N` to the conormal sheaves of a covering family of étale charts of `w`, equal on common
étale charts, give a section of `N` over `D₀` which on each chart is the map of the normal cone to the
total space given by the linear map. -/
theorem exists_coneSection {D₀ D W Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
    {ι : StackInGroupoids.Hom D₀ D} {pr : StackInGroupoids.Hom D Z} {ζ : StackInGroupoids.Hom D₀ W}
    {w : StackInGroupoids.Hom W Z} {B : Scheme.{u}}
    (θ : Pseudofunctor.CoGrothendieck.map ζ ⋙ Pseudofunctor.CoGrothendieck.map w ≅
      Pseudofunctor.CoGrothendieck.map ι ⋙ Pseudofunctor.CoGrothendieck.map pr)
    (hθ : ∀ z, (θ.hom.app z).base = 𝟙 _)
    (hfull : ∀ {z z' : D₀.toSchPseudofunctor.CoGrothendieck}
      (k : (Pseudofunctor.CoGrothendieck.map ι).obj z ⟶ (Pseudofunctor.CoGrothendieck.map ι).obj z'),
      ∃ f : z ⟶ z', (Pseudofunctor.CoGrothendieck.map ι).map f = k)
    (N : StackFiniteLocallyFreeModule W)
    -- the parameter
    (par : ∀ d : D.toSchPseudofunctor.CoGrothendieck, d.base ⟶ 𝔸(PUnit.{u + 1}; B))
    (hpar : ∀ {d d' : D.toSchPseudofunctor.CoGrothendieck} (f : d ⟶ d'), f.base ≫ par d' = par d)
    (hzero : ∀ z : D₀.toSchPseudofunctor.CoGrothendieck, ∃ g : z.base ⟶ B,
      par ((Pseudofunctor.CoGrothendieck.map ι).obj z) =
        g ≫ AffineSpace.homOfVector (𝟙 B) fun _ => 0)
    -- the charts
    {I : Type*} {T : I → Scheme.{u}} (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) Z)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    {v : I → W.toSchPseudofunctor.CoGrothendieck}
    (a : ∀ i, (Pseudofunctor.CoGrothendieck.map w).obj (v i) ⟶ schemePointObject (t i))
    [ci : ∀ i, AlgebraicGeometry.IsClosedImmersion (show (v i).base ⟶ T i from (a i).base)]
    (ha : ∀ i, Nonempty (IsTerminal (CostructuredArrow.mk (a i))))
    (d : ∀ i, D.toSchPseudofunctor.obj ⟨op (Scheme.IdealSheafData.deformationSpace
      (Scheme.Hom.ker (show (v i).base ⟶ T i from (a i).base))).left⟩)
    (c : ∀ i, (Pseudofunctor.CoGrothendieck.map pr).obj ⟨_, d i⟩ ⟶ schemePointObject (t i))
    (hcb : ∀ i, (c i).base = (Scheme.IdealSheafData.deformationSpace
      (Scheme.Hom.ker (show (v i).base ⟶ T i from (a i).base))).hom ≫
        (𝔸(PUnit.{u + 1}; T i) ↘ T i))
    (hc : ∀ i, Nonempty (IsTerminal (CostructuredArrow.mk (c i))))
    (b : ∀ i, T i ⟶ B) (hb : ∀ i, par ⟨_, d i⟩ = (Scheme.IdealSheafData.deformationSpace
      (Scheme.Hom.ker (show (v i).base ⟶ T i from (a i).base))).hom ≫
        AffineSpace.map PUnit.{u + 1} (b i))
    (s : ∀ i, (Over.mk (Scheme.Hom.normalConeToBase (show (v i).base ⟶ T i from (a i).base))).left ⟶
      (Scheme.IdealSheafData.deformationSpace
        (Scheme.Hom.ker (show (v i).base ⟶ T i from (a i).base))).left)
    (hs : ∀ i, IsCanonicalDeformationSpecialFibre (show (v i).base ⟶ T i from (a i).base) (s i))
    (hsp : ∀ i, IsPullback (s i) (Scheme.Hom.normalConeToBase
        (show (v i).base ⟶ T i from (a i).base) ≫ (show (v i).base ⟶ T i from (a i).base))
      (Scheme.IdealSheafData.deformationSpace
        (Scheme.Hom.ker (show (v i).base ⟶ T i from (a i).base))).hom
      (AffineSpace.homOfVector (𝟙 (T i)) fun _ => 0))
    (y : ∀ i, D₀.toSchPseudofunctor.obj ⟨op (Over.mk (Scheme.Hom.normalConeToBase
      (show (v i).base ⟶ T i from (a i).base))).left⟩)
    (δ : ∀ i, (Pseudofunctor.CoGrothendieck.map ι).obj ⟨_, y i⟩ ⟶ ⟨_, d i⟩)
    (hδ : ∀ i, (δ i).base = s i)
    (m : ∀ i, (Pseudofunctor.CoGrothendieck.map ζ).obj ⟨_, y i⟩ ⟶ v i)
    (hm : ∀ i, (Pseudofunctor.CoGrothendieck.map w).map (m i) ≫ a i =
      θ.hom.app ⟨_, y i⟩ ≫ (Pseudofunctor.CoGrothendieck.map pr).map (δ i) ≫ c i)
    (hmb : ∀ i, 𝟙 _ ≫ Scheme.Hom.normalConeToBase (show (v i).base ⟶ T i from (a i).base) =
      (m i).base)
    (q : ∀ i, (N.pullback (v i)).dual.obj ⟶
      (Scheme.Hom.conormal (show (v i).base ⟶ T i from (a i).base)).obj)
    (hcov : ∀ x : Z.toSchPseudofunctor.CoGrothendieck, ∃ (x' : Z.toSchPseudofunctor.CoGrothendieck)
      (e : x' ⟶ x) (i : I), Etale e.base ∧ Surjective e.base ∧
        Nonempty (x' ⟶ schemePointObject (t i)))
    (hq : ∀ (i j : I) (p : Z.toSchPseudofunctor.CoGrothendieck) (r₁ : p ⟶ schemePointObject (t i))
      (r₂ : p ⟶ schemePointObject (t j)) (_ : Etale r₁.base) (_ : Etale r₂.base)
      (u' : W.toSchPseudofunctor.CoGrothendieck)
      (i' : (Pseudofunctor.CoGrothendieck.map w).obj u' ⟶ p)
      [AlgebraicGeometry.IsClosedImmersion (show u'.base ⟶ p.base from i'.base)]
      (_ : Nonempty (IsTerminal (CostructuredArrow.mk i')))
      (g₁ : u' ⟶ v i) (g₂ : u' ⟶ v j)
      (_ : (Pseudofunctor.CoGrothendieck.map w).map g₁ ≫ a i = i' ≫ r₁)
      (_ : (Pseudofunctor.CoGrothendieck.map w).map g₂ ≫ a j = i' ≫ r₂)
      (sq₁ : IsPullback (show u'.base ⟶ p.base from i'.base) g₁.base r₁.base
        (show (v i).base ⟶ T i from (a i).base))
      (sq₂ : IsPullback (show u'.base ⟶ p.base from i'.base) g₂.base r₂.base
        (show (v j).base ⟶ T j from (a j).base)),
      (dualPullbackIsoOfIso g₁.base (N.pullback (v i)) (N.pullback u')
          (stackFiniteLocallyFree_trans N g₁)).inv ≫
        (Scheme.Modules.pullback g₁.base).map (q i) ≫ conormalCartesianMap sq₁ =
      (dualPullbackIsoOfIso g₂.base (N.pullback (v j)) (N.pullback u')
          (stackFiniteLocallyFree_trans N g₂)).inv ≫
        (Scheme.Modules.pullback g₂.base).map (q j) ≫ conormalCartesianMap sq₂) :
    ∃ σ : ((Pseudofunctor.CoGrothendieck.map ζ).op ⋙ N.carrier.val.presheaf ⋙
        CategoryTheory.forget AddCommGrpCat).sections,
      ∀ i, σ.1 (op ⟨_, y i⟩) = bundleChartSection N (m i)
        ((Over.homMk (𝟙 _) (hmb i) : Over.mk (m i).base ⟶ Over.mk (Scheme.Hom.normalConeToBase
          (show (v i).base ⟶ T i from (a i).base))) ≫ normalConeToTotalSpace
            (show (v i).base ⟶ T i from (a i).base) (N.pullback (v i)) (q i)) := by
  let ω := Pseudofunctor.CoGrothendieck.map w
  let Pr := Pseudofunctor.CoGrothendieck.map pr
  let J := Pseudofunctor.CoGrothendieck.map ι
  let Zt := Pseudofunctor.CoGrothendieck.map ζ
  refine exists_bundle_section_of_charts ζ N (fun i => ⟨_, y i⟩) ?_ _ ?_
  · -- the charts cover the zero fibre
    refine coversTop_of_etale_surjective _ fun z => ?_
    obtain ⟨x', e, i, he, hes, ⟨k⟩⟩ := hcov (ω.obj (Zt.obj z))
    obtain ⟨z', f, g, hf, hfs, -⟩ := exists_arrow_over_image ζ w z e
    refine ⟨z', f, i, hf he, hfs hes, ?_⟩
    obtain ⟨ξ, -, -⟩ := (terminal_arrow_iff (c i)).1 (hc i) (J.obj z') ((θ.app z').inv ≫ g ≫ k)
    obtain ⟨g₀, hg₀⟩ := hzero z'
    obtain ⟨x, hx⟩ := exists_factor_special_fibre (show (v i).base ⟶ T i from (a i).base) (b i) (s i)
      (hsp i) ξ.base g₀ ((congrArg (ξ.base ≫ ·) (hb i).symm).trans ((hpar ξ).trans hg₀))
    obtain ⟨β, -, -⟩ := StackBigFlatSite.factor_over D.toSchPseudofunctor D.isGroupoid
      (Y := J.obj ⟨_, y i⟩) ξ (δ i) x ((congrArg (x ≫ ·) (hδ i)).trans hx)
    obtain ⟨φ, -⟩ := hfull β
    exact ⟨φ⟩
  · -- two charts give the same section
    intro z i j f g
    have harr : ∀ (l : I) {z₁ : D₀.toSchPseudofunctor.CoGrothendieck} (k : z₁ ⟶ ⟨_, y l⟩),
        ω.map (Zt.map k ≫ m l) ≫ a l = θ.hom.app z₁ ≫ Pr.map (J.map k ≫ δ l) ≫ c l := by
      intro l z₁ k
      have n₁ : ω.map (Zt.map k) ≫ θ.hom.app ⟨_, y l⟩ = θ.hom.app z₁ ≫ Pr.map (J.map k) :=
        θ.hom.naturality k
      calc ω.map (Zt.map k ≫ m l) ≫ a l = ω.map (Zt.map k) ≫ ω.map (m l) ≫ a l :=
            (congrArg (· ≫ a l) (ω.map_comp _ _)).trans (Category.assoc _ _ _)
        _ = ω.map (Zt.map k) ≫ θ.hom.app ⟨_, y l⟩ ≫ Pr.map (δ l) ≫ c l :=
            congrArg (ω.map (Zt.map k) ≫ ·) (hm l)
        _ = (θ.hom.app z₁ ≫ Pr.map (J.map k)) ≫ Pr.map (δ l) ≫ c l :=
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Pr.map (δ l) ≫ c l) n₁)
        _ = θ.hom.app z₁ ≫ (Pr.map (J.map k) ≫ Pr.map (δ l)) ≫ c l :=
            (Category.assoc _ _ _).trans (congrArg (θ.hom.app z₁ ≫ ·) (Category.assoc _ _ _).symm)
        _ = _ := congrArg (fun n => θ.hom.app z₁ ≫ n ≫ c l) (Pr.map_comp _ _).symm
    obtain ⟨p, r₁, r₂, z', f', h, hr₁, hr₂, hf', hfs, h₁, h₂⟩ :=
      exists_common_etale_refinement_over hZ ζ w (t i) (ht i) (t j) (ht j) z
        (ω.map (Zt.map f ≫ m i) ≫ a i) (ω.map (Zt.map g ≫ m j) ≫ a j)
    have hF : ∀ (l : I) (k : z ⟶ ⟨_, y l⟩),
        ω.map (Zt.map f') ≫ ω.map (Zt.map k ≫ m l) ≫ a l =
          ω.map (Zt.map (f' ≫ k) ≫ m l) ≫ a l := by
      intro l k
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a l) ?_)
      refine (ω.map_comp _ _).symm.trans (congrArg ω.map ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m l) (Zt.map_comp _ _).symm)
    refine bundle_section_ext_of_etale_surjective ζ N f' hf' hfs _ _ ?_
    have hres : ∀ (l : I) (k : z ⟶ ⟨_, y l⟩)
        (x : (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj
          (op (Zt.obj ⟨_, y l⟩))),
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (Zt.map f').op
          ((N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (Zt.map k).op x) =
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (Zt.map (f' ≫ k)).op x := by
      intro l k x
      have e₁ : (Zt.map (f' ≫ k)).op = (Zt.map k).op ≫ (Zt.map f').op :=
        congrArg Quiver.Hom.op (Zt.map_comp _ _)
      rw [e₁, Functor.map_comp]
      rfl
    have hloc : ∀ (l : I) (k : z' ⟶ ⟨_, y l⟩),
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (Zt.map k).op
          (bundleChartSection N (m l) ((Over.homMk (𝟙 _) (hmb l) : Over.mk (m l).base ⟶
            Over.mk (Scheme.Hom.normalConeToBase (show (v l).base ⟶ T l from (a l).base))) ≫
              normalConeToTotalSpace (show (v l).base ⟶ T l from (a l).base)
                (N.pullback (v l)) (q l))) =
        bundleChartSection N (Zt.map k ≫ m l) ((Over.homMk k.base
          ((congrArg (k.base ≫ ·) ((Category.id_comp _).symm.trans (hmb l))) :
            k.base ≫ _ = (Zt.map k ≫ m l).base) : Over.mk (Zt.map k ≫ m l).base ⟶
            Over.mk (Scheme.Hom.normalConeToBase (show (v l).base ⟶ T l from (a l).base))) ≫
              normalConeToTotalSpace (show (v l).base ⟶ T l from (a l).base)
                (N.pullback (v l)) (q l)) := by
      intro l k
      refine (map_bundleChartSection N (Zt.map k) (m l) _).trans ?_
      refine congrArg (bundleChartSection N (Zt.map k ≫ m l)) ?_
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      exact Over.OverMorphism.ext (Category.comp_id _)
    refine (hres i f _).trans (((hloc i (f' ≫ f)).trans ?_).trans ((hres j g _).trans
      (hloc j (f' ≫ g))).symm)
    have : Flat r₁.base := inferInstance
    have : Flat r₂.base := inferInstance
    have ci' : ∀ l, AlgebraicGeometry.IsClosedImmersion
      (show (v l).base ⟶ (schemePointObject (t l)).base from (a l).base) := ci
    have := ci' i
    have := ci' j
    exact bundleChartSection_eq_of_common_chart θ hθ N par hpar (a i) (ha i) (c i) (hcb i) (hc i)
      (b i) (hb i) (s i) (hs i) (hsp i) (q i) (a j) (ha j) (c j) (hcb j) (hc j) (b j) (hb j) (s j)
      (hs j) (hsp j) (q j) r₁ r₂ (fun u' i' _ hi' => hq i j p r₁ r₂ hr₁ hr₂ u' i' hi') z'
      (J.map (f' ≫ f) ≫ δ i) (J.map (f' ≫ g) ≫ δ j) _ (harr i _) _ (harr j _) _
      (congrArg ((f' ≫ f).base ≫ ·) (hδ i).symm) _ _ (congrArg ((f' ≫ g).base ≫ ·) (hδ j).symm) _ h
      (h₁.trans ((hF i f).trans (harr i _))) (h₂.trans ((hF j g).trans (harr j _)))

end HodgeAtoms.Stack
