module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_embedding.normalConeDegreeOneOfIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.bundle_charts_is_equivalence
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_regular_immersion
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.normal_cone_to_total_space_iso
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.atlas_cover
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.cone_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.AlgebraicGeometry.Stack.Yoneda

/-!
# Identification of the base normal bundle with the zero fibre of the base deformation

For a representable regular closed immersion `i : Y' ⟶ Y` of constant codimension `d` between
Deligne–Mumford stacks over a scheme `B`, a deformation space `D₀` of `i`, a rank-`d` bundle `N`
on `Y'` with a bundle total space `baseBundle` satisfying the canonical section formula, and an
isomorphic `StackConormalSurjection i.left N`, the zero fibre of `D₀` is canonically identified
with `baseBundle` over `Y'`, giving `baseNormalToCone`, `baseNormalIsCone`, and all `Y`-chart
compatibility witnesses required by `IsConormalChartCompatible`.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- An étale closed base change chart of `f : F ⟶ X` together with the scheme-stack morphism
classifying its source object. -/
private structure EtaleBaseChart {F X : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F X) where
  A : ClosedBaseChangeChart f
  hA : IsRepresentableWith (HoldsViaSome @Etale) A.t
  j : StackInGroupoids.Hom (schemeStack A.u.base) F
  hj : (j.app ⟨op A.u.base⟩).toFunctor.obj ⟨⟨𝟙 A.u.base⟩⟩ = A.u.fiber

private theorem isRepresentableWith_smooth_of_etale {F G : SchPseudofunctor.{u}} {m : F ⟶ G}
    (hm : IsRepresentableWith (HoldsViaSome @Etale) m) :
    IsRepresentableWith (HoldsViaSome @Smooth) m := by
  refine ⟨hm.1, hm.2.1, fun S s => ?_⟩
  obtain ⟨R, π, hπ⟩ := hm.2.2 S s
  have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
  exact ⟨R, π, inferInstance⟩

private theorem conormal_obj_of_eq {U P : Scheme.{u}} {f₁ f₂ : U ⟶ P}
    [AlgebraicGeometry.IsClosedImmersion f₁] [AlgebraicGeometry.IsClosedImmersion f₂]
    (hf : f₁ = f₂) : f₁.conormal.obj = f₂.conormal.obj := by
  subst hf
  rfl

private theorem conormalCartesianMap_of_eq {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} [AlgebraicGeometry.IsClosedImmersion i]
    {f₁ f₂ : U' ⟶ P'} [AlgebraicGeometry.IsClosedImmersion f₁]
    [AlgebraicGeometry.IsClosedImmersion f₂] (hf : f₁ = f₂)
    {g : U' ⟶ U} {b₁ b₂ : P' ⟶ P} (hb : b₁ = b₂)
    (s₁ : IsPullback f₁ g b₁ i) (s₂ : IsPullback f₂ g b₂ i) :
    conormalCartesianMap s₁ ≫ eqToHom (conormal_obj_of_eq hf) = conormalCartesianMap s₂ := by
  subst hf hb
  simp

private theorem etaleBaseChart_isTwoCartesian {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} (hf : IsClosedImmersion f) (c : EtaleBaseChart f) :
    IsTwoCartesian c.j (schemeStackMap c.A.immersion) f c.A.t := by
  rcases c with ⟨⟨T, t, ⟨U, fib⟩, arrow, closed, cartesian⟩, hA, j, hj⟩
  change StackInGroupoids.Hom (schemeStack U) F at j
  change (j.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩ = fib at hj
  obtain ⟨fib', hfib'⟩ : ∃ fib', fib' = (j.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩ := ⟨_, rfl⟩
  obtain rfl : fib' = fib := hfib'.trans hj
  subst hfib'
  exact isTwoCartesian_of_terminal_arrow hf t j arrow cartesian

/-- Every test point of a Deligne–Mumford stack `Y` over `B` has an étale surjective cover
factoring through an étale closed base change chart of a closed immersion `f : F ⟶ Y.X`. -/
private theorem etaleBaseChart_cover {B : Scheme.{u}} {F : StackInGroupoids.{u}} {Y : StackOver B}
    {f : StackInGroupoids.Hom F Y.X}
    (hY : IsDeligneMumford Y.X) (hf : IsClosedImmersion f)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    ∃ (x' : Y.X.toSchPseudofunctor.CoGrothendieck) (e : x' ⟶ x) (c : EtaleBaseChart f),
      Etale e.base ∧ Surjective e.base ∧ Nonempty (x' ⟶ schemePointObject c.A.t) := by
  obtain ⟨T, t₀, ht₀, hs₀⟩ := hY.exists_etale_atlas
  obtain ⟨U, i₀, j₀, hi₀, hT⟩ := exists_scheme_closed_chart f hf t₀
  obtain ⟨c₀, hc₀, hc₀t⟩ := hT.exists_terminal_arrow
  have hcl : AlgebraicGeometry.IsClosedImmersion (show U ⟶ T from c₀.base) := hc₀ ▸ hi₀
  let A : ClosedBaseChangeChart f :=
    { T := T, t := t₀, u := schemePointObject j₀, arrow := c₀, closed := hcl, cartesian := hc₀t }
  obtain ⟨x', e, he, hes, k⟩ := exists_etale_cover_to_atlas (Z := Y) t₀ ht₀ hs₀ x
  exact ⟨x', e, ⟨A, ht₀, j₀, rfl⟩, he, hes, k⟩

/-- Pulling back conormal maps given on étale charts from an étale chart `c` to a smooth chart
`Ap` with `Ap.arrow = i' ≫ eP` agrees with evaluating them at `Ap` followed by the equality
transport on conormal sheaves. -/
private theorem etaleBaseChart_overlap_side {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} {N : StackFiniteLocallyFreeModule F}
    (qe : ∀ (A : ClosedBaseChangeChart f),
      IsRepresentableWith (HoldsViaSome @Etale) A.t →
      ((N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj))
    (hqe_nat : ∀ (A' A : ClosedBaseChangeChart f)
      (hA' : IsRepresentableWith (HoldsViaSome @Etale) A'.t)
      (hA : IsRepresentableWith (HoldsViaSome @Etale) A.t)
      (a : A'.u ⟶ A.u) (b : schemePointObject A'.t ⟶ schemePointObject A.t)
      (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow = A'.arrow ≫ b)
      (sq : IsPullback A'.immersion a.base b.base A.immersion),
      (Scheme.Modules.pullback a.base).map (qe A hA) ≫ conormalCartesianMap sq =
        (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback A'.u)
          (stackFiniteLocallyFree_trans N a)).hom ≫ qe A' hA')
    (c : EtaleBaseChart f)
    {p : X.toSchPseudofunctor.CoGrothendieck} (r : p ⟶ schemePointObject c.A.t)
    {u' : F.toSchPseudofunctor.CoGrothendieck}
    {i' : (Pseudofunctor.CoGrothendieck.map f).obj u' ⟶ p}
    [AlgebraicGeometry.IsClosedImmersion (show u'.base ⟶ p.base from i'.base)]
    (tp : StackInGroupoids.Hom (schemeStack p.base) X)
    (htp_et : IsRepresentableWith (HoldsViaSome @Etale) tp)
    (eP : p ⟶ schemePointObject tp) (ePinv : schemePointObject tp ⟶ p)
    (heP_inv : eP ≫ ePinv = 𝟙 p) (hePinv_base : ePinv.base = 𝟙 p.base)
    (hbase_i' : (i' ≫ eP).base = i'.base)
    (hcl_Ap : AlgebraicGeometry.IsClosedImmersion (show u'.base ⟶ p.base from (i' ≫ eP).base))
    (hterm_Ap : Nonempty (IsTerminal (CostructuredArrow.mk (i' ≫ eP))))
    (g : u' ⟶ c.A.u)
    (hg : (Pseudofunctor.CoGrothendieck.map f).map g ≫ c.A.arrow = i' ≫ r)
    (sq : IsPullback (show u'.base ⟶ p.base from i'.base) g.base r.base c.A.immersion) :
    let Ap : ClosedBaseChangeChart f :=
      { T := p.base, t := tp, u := u', arrow := i' ≫ eP, closed := hcl_Ap, cartesian := hterm_Ap }
    (dualPullbackIsoOfIso g.base (N.pullback c.A.u) (N.pullback u')
        (stackFiniteLocallyFree_trans N g)).inv ≫
      (Scheme.Modules.pullback g.base).map (qe c.A c.hA) ≫
        conormalCartesianMap sq =
      qe Ap htp_et ≫
        eqToHom (conormal_obj_of_eq (f₁ := Ap.immersion)
          (f₂ := show u'.base ⟶ p.base from i'.base) hbase_i') := by
  intro Ap
  have hr_base : (ePinv ≫ r).base = r.base :=
    (congrArg (· ≫ (show p.base ⟶ c.A.T from r.base)) hePinv_base).trans (Category.id_comp _)
  have hcomm : (Pseudofunctor.CoGrothendieck.map f).map g ≫ c.A.arrow =
      Ap.arrow ≫ (ePinv ≫ r) := by
    rw [hg]
    simp only [Ap, Category.assoc]
    rw [← Category.assoc eP ePinv r, heP_inv, Category.id_comp]
  have sq' : IsPullback Ap.immersion g.base (ePinv ≫ r).base c.A.immersion := by
    simpa only [Ap, ClosedBaseChangeChart.immersion, hbase_i', hr_base] using sq
  have hn := hqe_nat Ap c.A htp_et c.hA g (ePinv ≫ r) hcomm sq'
  have hcm := conormalCartesianMap_of_eq (f₁ := Ap.immersion)
    (f₂ := show u'.base ⟶ p.base from i'.base) hbase_i' hr_base sq' sq
  have h1 : (Scheme.Modules.pullback g.base).map (qe c.A c.hA) ≫ conormalCartesianMap sq =
      ((Scheme.Modules.pullback g.base).map (qe c.A c.hA) ≫ conormalCartesianMap sq') ≫
        eqToHom (conormal_obj_of_eq (f₁ := Ap.immersion)
          (f₂ := show u'.base ⟶ p.base from i'.base) hbase_i') :=
    (congrArg ((Scheme.Modules.pullback g.base).map (qe c.A c.hA) ≫ ·) hcm.symm).trans
      (Category.assoc _ _ _).symm
  rw [h1, hn, Category.assoc, ← Category.assoc _ (dualPullbackIsoOfIso _ _ _ _).hom,
    Iso.inv_hom_id, Category.id_comp]

/-- Overlap agreement of conormal maps given on étale closed base change charts. -/
private theorem etaleBaseChart_overlap {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} {N : StackFiniteLocallyFreeModule F}
    (qe : ∀ (A : ClosedBaseChangeChart f),
      IsRepresentableWith (HoldsViaSome @Etale) A.t →
      ((N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj))
    (hqe_nat : ∀ (A' A : ClosedBaseChangeChart f)
      (hA' : IsRepresentableWith (HoldsViaSome @Etale) A'.t)
      (hA : IsRepresentableWith (HoldsViaSome @Etale) A.t)
      (a : A'.u ⟶ A.u) (b : schemePointObject A'.t ⟶ schemePointObject A.t)
      (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow = A'.arrow ≫ b)
      (sq : IsPullback A'.immersion a.base b.base A.immersion),
      (Scheme.Modules.pullback a.base).map (qe A hA) ≫ conormalCartesianMap sq =
        (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback A'.u)
          (stackFiniteLocallyFree_trans N a)).hom ≫ qe A' hA')
    (c₁ c₂ : EtaleBaseChart f)
    (p : X.toSchPseudofunctor.CoGrothendieck)
    (r₁ : p ⟶ schemePointObject c₁.A.t) (r₂ : p ⟶ schemePointObject c₂.A.t)
    (hr₁ : Etale r₁.base) (_ : Etale r₂.base) (u' : F.toSchPseudofunctor.CoGrothendieck)
    (i' : (Pseudofunctor.CoGrothendieck.map f).obj u' ⟶ p)
    [hci' : AlgebraicGeometry.IsClosedImmersion (show u'.base ⟶ p.base from i'.base)]
    (hi' : Nonempty (IsTerminal (CostructuredArrow.mk i')))
    (g₁ : u' ⟶ c₁.A.u) (g₂ : u' ⟶ c₂.A.u)
    (hg₁ : (Pseudofunctor.CoGrothendieck.map f).map g₁ ≫ c₁.A.arrow = i' ≫ r₁)
    (hg₂ : (Pseudofunctor.CoGrothendieck.map f).map g₂ ≫ c₂.A.arrow = i' ≫ r₂)
    (sq₁ : IsPullback (show u'.base ⟶ p.base from i'.base) g₁.base r₁.base c₁.A.immersion)
    (sq₂ : IsPullback (show u'.base ⟶ p.base from i'.base) g₂.base r₂.base c₂.A.immersion) :
    (dualPullbackIsoOfIso g₁.base (N.pullback c₁.A.u) (N.pullback u')
        (stackFiniteLocallyFree_trans N g₁)).inv ≫
      (Scheme.Modules.pullback g₁.base).map (qe c₁.A c₁.hA) ≫
        conormalCartesianMap sq₁ =
    (dualPullbackIsoOfIso g₂.base (N.pullback c₂.A.u) (N.pullback u')
        (stackFiniteLocallyFree_trans N g₂)).inv ≫
      (Scheme.Modules.pullback g₂.base).map (qe c₂.A c₂.hA) ≫
        conormalCartesianMap sq₂ := by
  let tp : StackInGroupoids.Hom (schemeStack p.base) X :=
    (StackInGroupoids.yonedaEquiv p.base X).inverse.obj p.fiber
  let isoP : (schemePointObject tp).fiber ≅ p.fiber :=
    (StackInGroupoids.yonedaEquiv p.base X).counitIso.app p.fiber
  let eP : p ⟶ schemePointObject tp :=
    (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor p.base).map isoP.inv
  let ePinv : schemePointObject tp ⟶ p :=
    (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor p.base).map isoP.hom
  have heP_inv : eP ≫ ePinv = 𝟙 p :=
    ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor p.base).map_comp _ _).symm.trans
      ((congrArg (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor p.base).map
        isoP.inv_hom_id).trans
        ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor p.base).map_id p.fiber))
  have htp_et : IsRepresentableWith (HoldsViaSome @Etale) tp := by
    obtain ⟨eIso⟩ := nonempty_iso_of_schemePointObject_arrow tp c₁.A.t (ePinv ≫ r₁) r₁.base
      (Category.id_comp _)
    have : Etale (show p.base ⟶ c₁.A.T from r₁.base) := hr₁
    exact isRepresentableWith_of_iso eIso
      (compositionRepresentableEtale _ _ (schemeStackMap_representableEtale r₁.base) c₁.hA)
  have hbase_i' : (i' ≫ eP).base = i'.base := Category.comp_id _
  have hcl_Ap : AlgebraicGeometry.IsClosedImmersion (show u'.base ⟶ p.base from (i' ≫ eP).base) :=
    hbase_i' ▸ hci'
  have hterm_Ap : Nonempty (IsTerminal (CostructuredArrow.mk (i' ≫ eP))) := by
    refine (terminal_arrow_iff (i' ≫ eP)).2 fun d γ => ?_
    obtain ⟨δ, hδ, hu⟩ := (terminal_arrow_iff i').1 hi' d (γ ≫ ePinv)
    refine ⟨δ, ?_, fun δ' hδ' => hu δ' ?_⟩
    · have h1 : ((Pseudofunctor.CoGrothendieck.map f).map δ ≫ i') ≫ eP = γ ≫ (ePinv ≫ eP) :=
        (congrArg (· ≫ eP) hδ).trans (Category.assoc _ _ _)
      have h2 : ePinv ≫ eP = 𝟙 (schemePointObject tp) :=
        ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor p.base).map_comp _ _).symm.trans
          ((congrArg (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor p.base).map
            isoP.hom_inv_id).trans
            ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor p.base).map_id
              (schemePointObject tp).fiber))
      rw [h2, Category.comp_id] at h1
      exact (Category.assoc _ _ _).symm.trans h1
    · calc (Pseudofunctor.CoGrothendieck.map f).map δ' ≫ i'
          = ((Pseudofunctor.CoGrothendieck.map f).map δ' ≫ i') ≫ (eP ≫ ePinv) := by
              rw [heP_inv, Category.comp_id]
        _ = ((Pseudofunctor.CoGrothendieck.map f).map δ' ≫ (i' ≫ eP)) ≫ ePinv := by
              simp only [Category.assoc]
        _ = γ ≫ ePinv := congrArg (· ≫ ePinv) hδ'
  have h1 := etaleBaseChart_overlap_side qe hqe_nat c₁ r₁ tp htp_et eP ePinv heP_inv rfl hbase_i'
    hcl_Ap hterm_Ap g₁ hg₁ sq₁
  have h2 := etaleBaseChart_overlap_side qe hqe_nat c₂ r₂ tp htp_et eP ePinv heP_inv rfl hbase_i'
    hcl_Ap hterm_Ap g₂ hg₂ sq₂
  exact h1.trans h2.symm

/-- Transport the `Y`-chart compatibility data across an equality of closed immersions `i₁ = i₂`. -/
private theorem chart_compat_of_eq {B : Scheme.{u}} {Y' Y : StackOver B}
    {i : StackOver.Hom Y' Y} {d : ℕ}
    (D₀ : StackDeformationSpace i) (hY' : IsDeligneMumford Y'.X)
    (N : StackFiniteLocallyFreeModule Y'.X)
    (baseBundle : AlgebraicVectorBundleTotalSpaceZeroSection Y'.X hY' d N)
    (baseNormalToCone : StackOver.Hom (bundleTotalSpace hY' baseBundle)
      (D₀.zero.toStackOver D₀.total))
    (T_Y : Over B) (t_Y : StackOver.Hom (schemeOverStack T_Y) Y)
    (U_Y : Scheme.{u}) {i₁ i₂ : U_Y ⟶ T_Y.left}
    [AlgebraicGeometry.IsClosedImmersion i₁] [AlgebraicGeometry.IsClosedImmersion i₂]
    (heq : i₁ = i₂)
    (j_Y : StackInGroupoids.Hom (schemeStack U_Y) Y'.X)
    (h1 :
      let u_Y : Pseudofunctor.CoGrothendieck Y'.X.toSchPseudofunctor :=
        ⟨U_Y, (j_Y.app ⟨op U_Y⟩).toFunctor.obj ⟨⟨𝟙 U_Y⟩⟩⟩
      let E₀_Y := N.pullback u_Y
      ∃ κ_Y : E₀_Y.dual.obj ≅ i₁.conormal.obj,
        let C₀_Y := (Over.mk i₁.normalConeToBase)
        let d_Y := Scheme.IdealSheafData.deformationSpace i₁.ker
        let deg1_Y : (Scheme.Modules.pullback C₀_Y.hom).obj i₁.conormal.obj ⟶
            (Scheme.Modules.pullback C₀_Y.hom).obj (𝟙_ U_Y.Modules) :=
          (normalConeDegreeOneOfIso i₁ (HodgeAtoms.normalConeAmbientGluingIso i₁)).app
            (op C₀_Y) (𝟙 C₀_Y)
        let φ_Y : C₀_Y ⟶
            (MorphismProperty.Over.forget _ _ U_Y).obj ((totalSpaceScheme U_Y).obj E₀_Y) :=
          (relativeSpecSymmetricAlgebraPullbackHomEquiv
            ((FiniteLocallyFreeSheaf.toQuasicoherent U_Y).obj E₀_Y.dual) C₀_Y).symm
            ((Scheme.Modules.pullback C₀_Y.hom).map κ_Y.hom ≫ deg1_Y ≫
              (Scheme.Modules.pullbackObjUnitIso C₀_Y.hom).hom)
        IsIso φ_Y ∧
        ∃ (s_Y : C₀_Y.left ⟶ d_Y.left)
          (a_Y : StackInGroupoids.Hom (schemeStack d_Y.left) D₀.total.X)
          (c_Y : StackInGroupoids.Hom (schemeStack C₀_Y.left)
            (D₀.zero.toStackOver D₀.total).X)
          (n_Y : StackInGroupoids.Hom (schemeStack C₀_Y.left) baseBundle.total),
          IsCanonicalDeformationSpecialFibre i₁ s_Y ∧
          IsTwoCartesian a_Y
            (schemeStackMap (d_Y.hom ≫ (𝔸(PUnit.{u + 1}; T_Y.left) ↘ T_Y.left)))
            D₀.projection.left t_Y.left ∧
          a_Y.vcomp D₀.parameter =
            schemeStackMap (d_Y.hom ≫ AffineSpace.map PUnit.{u + 1} T_Y.hom) ∧
          IsTwoCartesian c_Y (schemeStackMap C₀_Y.hom)
            D₀.zeroProjection.left j_Y ∧
          (let f : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
               D₀.total.X.toSchPseudofunctor :=
             c_Y.vcomp (D₀.zero.inclusionOver D₀.total).left
           let f' : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
               D₀.total.X.toSchPseudofunctor :=
             (schemeStackMap s_Y).vcomp a_Y
           Nonempty (f ≅ f')) ∧
          (let f : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
               (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor :=
             n_Y.vcomp baseNormalToCone.left
           let f' : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
               (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor :=
             c_Y
           Nonempty (f ≅ f')) ∧
          let y_Y : Pseudofunctor.CoGrothendieck baseBundle.total.toSchPseudofunctor :=
            ⟨C₀_Y.left, (n_Y.app ⟨op C₀_Y.left⟩).toFunctor.obj ⟨⟨𝟙 C₀_Y.left⟩⟩⟩
          ∃ (a_n : (Pseudofunctor.CoGrothendieck.map baseBundle.proj).obj y_Y ⟶ u_Y)
            (ha_n : a_n.base = C₀_Y.hom),
            (Over.isoMk (Iso.refl C₀_Y.left) ((Category.id_comp a_n.base).trans ha_n) :
              C₀_Y ≅ Over.mk a_n.base).hom ≫
              bundleChartMorphism baseBundle a_n = φ_Y) :
    let u_Y : Pseudofunctor.CoGrothendieck Y'.X.toSchPseudofunctor :=
      ⟨U_Y, (j_Y.app ⟨op U_Y⟩).toFunctor.obj ⟨⟨𝟙 U_Y⟩⟩⟩
    let E₀_Y := N.pullback u_Y
    ∃ κ_Y : E₀_Y.dual.obj ≅ i₂.conormal.obj,
      let C₀_Y := (Over.mk i₂.normalConeToBase)
      let d_Y := Scheme.IdealSheafData.deformationSpace i₂.ker
      let deg1_Y : (Scheme.Modules.pullback C₀_Y.hom).obj i₂.conormal.obj ⟶
          (Scheme.Modules.pullback C₀_Y.hom).obj (𝟙_ U_Y.Modules) :=
        (normalConeDegreeOneOfIso i₂ (HodgeAtoms.normalConeAmbientGluingIso i₂)).app
          (op C₀_Y) (𝟙 C₀_Y)
      let φ_Y : C₀_Y ⟶
          (MorphismProperty.Over.forget _ _ U_Y).obj ((totalSpaceScheme U_Y).obj E₀_Y) :=
        (relativeSpecSymmetricAlgebraPullbackHomEquiv
          ((FiniteLocallyFreeSheaf.toQuasicoherent U_Y).obj E₀_Y.dual) C₀_Y).symm
          ((Scheme.Modules.pullback C₀_Y.hom).map κ_Y.hom ≫ deg1_Y ≫
            (Scheme.Modules.pullbackObjUnitIso C₀_Y.hom).hom)
      IsIso φ_Y ∧
      ∃ (s_Y : C₀_Y.left ⟶ d_Y.left)
        (a_Y : StackInGroupoids.Hom (schemeStack d_Y.left) D₀.total.X)
        (c_Y : StackInGroupoids.Hom (schemeStack C₀_Y.left)
          (D₀.zero.toStackOver D₀.total).X)
        (n_Y : StackInGroupoids.Hom (schemeStack C₀_Y.left) baseBundle.total),
        IsCanonicalDeformationSpecialFibre i₂ s_Y ∧
        IsTwoCartesian a_Y
          (schemeStackMap (d_Y.hom ≫ (𝔸(PUnit.{u + 1}; T_Y.left) ↘ T_Y.left)))
          D₀.projection.left t_Y.left ∧
        a_Y.vcomp D₀.parameter =
          schemeStackMap (d_Y.hom ≫ AffineSpace.map PUnit.{u + 1} T_Y.hom) ∧
        IsTwoCartesian c_Y (schemeStackMap C₀_Y.hom)
          D₀.zeroProjection.left j_Y ∧
        (let f : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
             D₀.total.X.toSchPseudofunctor :=
           c_Y.vcomp (D₀.zero.inclusionOver D₀.total).left
         let f' : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
             D₀.total.X.toSchPseudofunctor :=
           (schemeStackMap s_Y).vcomp a_Y
         Nonempty (f ≅ f')) ∧
        (let f : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
             (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor :=
           n_Y.vcomp baseNormalToCone.left
         let f' : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
             (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor :=
           c_Y
         Nonempty (f ≅ f')) ∧
        let y_Y : Pseudofunctor.CoGrothendieck baseBundle.total.toSchPseudofunctor :=
          ⟨C₀_Y.left, (n_Y.app ⟨op C₀_Y.left⟩).toFunctor.obj ⟨⟨𝟙 C₀_Y.left⟩⟩⟩
        ∃ (a_n : (Pseudofunctor.CoGrothendieck.map baseBundle.proj).obj y_Y ⟶ u_Y)
          (ha_n : a_n.base = C₀_Y.hom),
          (Over.isoMk (Iso.refl C₀_Y.left) ((Category.id_comp a_n.base).trans ha_n) :
            C₀_Y ≅ Over.mk a_n.base).hom ≫
            bundleChartMorphism baseBundle a_n = φ_Y := by
  subst heq
  exact h1

/-- The structure map of the object classified by a morphism from a scheme over `B` into a stack
over `B` is the structure map of the scheme over `B`. -/
private theorem str_schemeOverStack_hom {B : Scheme.{u}} {Y : StackOver B}
    (T_Y : Over B) (t_Y : StackOver.Hom (schemeOverStack T_Y) Y) :
    Y.str ((t_Y.left.app ⟨op T_Y.left⟩).toFunctor.obj ⟨⟨𝟙 T_Y.left⟩⟩) = T_Y.hom := by
  have hw : t_Y.left.vcomp Y.toBase = schemeStackMap T_Y.hom := Over.w t_Y
  have happ := congrArg (fun k : (schemeStack T_Y.left).toSchPseudofunctor ⟶
      (schemeStack B).toSchPseudofunctor =>
      pt (yoneda.obj B) ((k.app ⟨op T_Y.left⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T_Y.left ⟶ T_Y.left)) from ⟨⟨𝟙 T_Y.left⟩⟩))) hw
  refine happ.trans ?_
  rw [schemeStackMap_def]
  exact Category.id_comp T_Y.hom

/-- When `i` is a regular closed immersion of codimension `d` and the conormal maps are
isomorphisms on every étale chart, a morphism `coneToBundle : D₀.zero ⟶ baseBundle` restricting
on every étale chart to `normalConeToTotalSpace` is a fibrewise equivalence of stacks. -/
private theorem coneToBundle_isEquivalence {B : Scheme.{u}} {Y' Y : StackOver B}
    (hY' : IsDeligneMumford Y'.X) (hY : IsDeligneMumford Y.X)
    {i : StackOver.Hom Y' Y} {d : ℕ}
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (D₀ : StackDeformationSpace i) (N : StackFiniteLocallyFreeModule Y'.X)
    (baseBundle : AlgebraicVectorBundleTotalSpaceZeroSection Y'.X hY' d N)
    (qe : ∀ c : EtaleBaseChart i.left,
      (N.pullback c.A.u).dual.obj ⟶ c.A.immersion.conormal.obj)
    (hqe_iso : ∀ c : EtaleBaseChart i.left, IsIso (qe c))
    (coneToBundle : StackOver.Hom (D₀.zero.toStackOver D₀.total) (bundleTotalSpace hY' baseBundle))
    (hcharts : ∀ c : EtaleBaseChart i.left,
      ∃ (cB : StackInGroupoids.Hom (schemeStack (Over.mk c.A.immersion.normalConeToBase).left)
          (D₀.zero.toStackOver D₀.total).X)
        (m : (Pseudofunctor.CoGrothendieck.map baseBundle.proj).obj
            ((Pseudofunctor.CoGrothendieck.map coneToBundle.left).obj (schemePointObject cB)) ⟶
            c.A.u)
        (hm : m.base = c.A.immersion.normalConeToBase),
        (Over.isoMk (Iso.refl (Over.mk c.A.immersion.normalConeToBase).left)
            ((Category.id_comp m.base).trans hm) :
          Over.mk c.A.immersion.normalConeToBase ≅ Over.mk m.base).hom ≫
          bundleChartMorphism baseBundle m =
            normalConeToTotalSpace c.A.immersion (N.pullback c.A.u)
              (qe c) ∧
        Nonempty (IsTerminal (CostructuredArrow.mk
          (show (Pseudofunctor.CoGrothendieck.map (coneToBundle.left.vcomp baseBundle.proj)).obj
            (schemePointObject cB) ⟶ c.A.u from m)))) :
    ∀ U : Scheme.{u}, (coneToBundle.left.app ⟨op U⟩).toFunctor.IsEquivalence := by
  refine isEquivalence_of_bundle_charts baseBundle coneToBundle.left fun x => ?_
  obtain ⟨z, e, c, he, hs, ⟨k⟩⟩ :=
    etaleBaseChart_cover hY D₀.centreClosed ((Pseudofunctor.CoGrothendieck.map i.left).obj x)
  let e₀ : z.base ⟶ x.base := e.base
  let p := Pseudofunctor.CoGrothendieck.cartesianLift x.fiber e₀
  obtain ⟨g, -, -⟩ := StackBigFlatSite.factor_over Y.X.toSchPseudofunctor Y.X.isGroupoid
    ((Pseudofunctor.CoGrothendieck.map i.left).map p) e (𝟙 _) (Category.id_comp _)
  obtain ⟨l, -, -⟩ := (terminal_arrow_iff c.A.arrow).1 c.A.cartesian _ (g ≫ k)
  obtain ⟨cB, m, hm, hmap, hmt⟩ := hcharts c
  refine ⟨_, p, he, hs, c.A.u, l, schemePointObject cB, m, hmt, bundleChartMorphism baseBundle m,
    ?_, (bundleChartMorphism_eq_iff baseBundle m _).1 rfl⟩
  have hsq_c : IsTwoCartesian c.j (schemeStackMap c.A.immersion) i.left c.A.t :=
    etaleBaseChart_isTwoCartesian D₀.centreClosed c
  have hreg_c : c.A.immersion.IsRegularImmersion d :=
    isRegularImmersion_of_isStackRegularClosedImmersionOfCodimension_etale hi c.A.t c.hA
      c.A.immersion c.j hsq_c
  have hq_c : IsIso (qe c) := hqe_iso c
  have hiso_nc : IsIso (normalConeToTotalSpace c.A.immersion (N.pullback c.A.u) (qe c)) :=
    isIso_normalConeToTotalSpace c.A.immersion hreg_c (N.pullback c.A.u) (qe c)
  have hleft : (bundleChartMorphism baseBundle m).left =
      (normalConeToTotalSpace c.A.immersion (N.pullback c.A.u) (qe c)).left := by
    have hl := congrArg Over.Hom.left hmap
    exact (Category.id_comp _).symm.trans hl
  rw [hleft]
  exact Functor.map_isIso (Over.forget c.A.u.base) _

/-- **Base normal-to-cone identification from étale-chart conormal data.** The same as
`exists_baseNormalToCone`, taking the conormal maps and their naturality only on étale charts. -/
theorem exists_baseNormalToCone_of_etale {B : Scheme.{u}} {Y' Y : StackOver B}
    (hY' : IsDeligneMumford Y'.X) (hY : IsDeligneMumford Y.X)
    (i : StackOver.Hom Y' Y) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (D₀ : StackDeformationSpace i)
    (N : StackFiniteLocallyFreeModule Y'.X)
    (baseBundle : AlgebraicVectorBundleTotalSpaceZeroSection Y'.X hY' d N)
    (hbaseSec : ∀ {S : StackInGroupoids.{u}}
      (f : S.toSchPseudofunctor ⟶
        (cartesianBundleSectionStack Y'.X (bundleSectionSheaf Y'.X N)).1.toSchPseudofunctor)
      (y : Pseudofunctor.CoGrothendieck S.toSchPseudofunctor),
      baseBundle.universal.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)) =
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf Y'.X N) f y).trans
            (congrArg (fun G => G.obj y)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f
                (cartesianBundleSectionStack Y'.X (bundleSectionSheaf Y'.X N)).2.1))).symm).op
          (cast (congrArg (fun P => (P ⋙ CategoryTheory.forget AddCommGrpCat).obj
              (op (cartesianBundleSectionStack_base (bundleSectionSheaf Y'.X N) f y)))
            (bundleSectionSheaf_obj Y'.X N))
            (cartesianBundleSectionStack_sec (bundleSectionSheaf Y'.X N) f y)))
    (qe : ∀ (A : ClosedBaseChangeChart i.left),
      IsRepresentableWith (HoldsViaSome @Etale) A.t →
      ((N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj))
    (hqe_iso : ∀ (A : ClosedBaseChangeChart i.left)
      (hA : IsRepresentableWith (HoldsViaSome @Etale) A.t), IsIso (qe A hA))
    (hqe_nat : ∀ (A' A : ClosedBaseChangeChart i.left)
      (hA' : IsRepresentableWith (HoldsViaSome @Etale) A'.t)
      (hA : IsRepresentableWith (HoldsViaSome @Etale) A.t)
      (a : A'.u ⟶ A.u) (b : schemePointObject A'.t ⟶ schemePointObject A.t)
      (_ : (Pseudofunctor.CoGrothendieck.map i.left).map a ≫ A.arrow = A'.arrow ≫ b)
      (sq : IsPullback A'.immersion a.base b.base A.immersion),
      (Scheme.Modules.pullback a.base).map (qe A hA) ≫ conormalCartesianMap sq =
        (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback A'.u)
          (stackFiniteLocallyFree_trans N a)).hom ≫ qe A' hA') :
    ∃ (baseNormalToCone : StackOver.Hom (bundleTotalSpace hY' baseBundle)
        (D₀.zero.toStackOver D₀.total))
      (coneToBundle : StackOver.Hom (D₀.zero.toStackOver D₀.total)
        (bundleTotalSpace hY' baseBundle)),
      coneToBundle.left.vcomp (bundleProj hY' baseBundle).left = D₀.zeroProjection.left ∧
      Nonempty (@Iso ((D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor ⟶
          (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (coneToBundle.left.vcomp baseNormalToCone.left)
        (Pseudofunctor.StrongTrans.id (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor)) ∧
      Nonempty (@Iso ((bundleTotalSpace hY' baseBundle).X.toSchPseudofunctor ⟶
          (bundleTotalSpace hY' baseBundle).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (baseNormalToCone.left.vcomp coneToBundle.left)
        (Pseudofunctor.StrongTrans.id (bundleTotalSpace hY' baseBundle).X.toSchPseudofunctor)) ∧
      IsTwoCartesian baseNormalToCone.left
        (bundleProj hY' baseBundle).left
        D₀.zeroProjection.left
        (Pseudofunctor.StrongTrans.id Y'.X.toSchPseudofunctor) ∧
      ∀ (T_Y : Over B) (t_Y : StackOver.Hom (schemeOverStack T_Y) Y)
        (_ : IsRepresentableWith (HoldsViaSome @Etale) t_Y.left)
        (U_Y : Scheme.{u}) (i_Y : U_Y ⟶ T_Y.left) [AlgebraicGeometry.IsClosedImmersion i_Y]
        (j_Y : StackInGroupoids.Hom (schemeStack U_Y) Y'.X)
        (_ : IsTwoCartesian j_Y (schemeStackMap i_Y) i.left t_Y.left),
        let u_Y : Pseudofunctor.CoGrothendieck Y'.X.toSchPseudofunctor :=
          ⟨U_Y, (j_Y.app ⟨op U_Y⟩).toFunctor.obj ⟨⟨𝟙 U_Y⟩⟩⟩
        let E₀_Y := N.pullback u_Y
        ∃ κ_Y : E₀_Y.dual.obj ≅ i_Y.conormal.obj,
          let C₀_Y := (Over.mk i_Y.normalConeToBase)
          let d_Y := Scheme.IdealSheafData.deformationSpace i_Y.ker
          let deg1_Y : (Scheme.Modules.pullback C₀_Y.hom).obj i_Y.conormal.obj ⟶
              (Scheme.Modules.pullback C₀_Y.hom).obj (𝟙_ U_Y.Modules) :=
            (normalConeDegreeOneOfIso i_Y (HodgeAtoms.normalConeAmbientGluingIso i_Y)).app
              (op C₀_Y) (𝟙 C₀_Y)
          let φ_Y : C₀_Y ⟶
              (MorphismProperty.Over.forget _ _ U_Y).obj ((totalSpaceScheme U_Y).obj E₀_Y) :=
            (relativeSpecSymmetricAlgebraPullbackHomEquiv
              ((FiniteLocallyFreeSheaf.toQuasicoherent U_Y).obj E₀_Y.dual) C₀_Y).symm
              ((Scheme.Modules.pullback C₀_Y.hom).map κ_Y.hom ≫ deg1_Y ≫
                (Scheme.Modules.pullbackObjUnitIso C₀_Y.hom).hom)
          IsIso φ_Y ∧
          ∃ (s_Y : C₀_Y.left ⟶ d_Y.left)
            (a_Y : StackInGroupoids.Hom (schemeStack d_Y.left) D₀.total.X)
            (c_Y : StackInGroupoids.Hom (schemeStack C₀_Y.left)
              (D₀.zero.toStackOver D₀.total).X)
            (n_Y : StackInGroupoids.Hom (schemeStack C₀_Y.left) baseBundle.total),
            IsCanonicalDeformationSpecialFibre i_Y s_Y ∧
            IsTwoCartesian a_Y
              (schemeStackMap (d_Y.hom ≫ (𝔸(PUnit.{u + 1}; T_Y.left) ↘ T_Y.left)))
              D₀.projection.left t_Y.left ∧
            a_Y.vcomp D₀.parameter =
              schemeStackMap (d_Y.hom ≫ AffineSpace.map PUnit.{u + 1} T_Y.hom) ∧
            IsTwoCartesian c_Y (schemeStackMap C₀_Y.hom)
              D₀.zeroProjection.left j_Y ∧
            (let f : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
                 D₀.total.X.toSchPseudofunctor :=
               c_Y.vcomp (D₀.zero.inclusionOver D₀.total).left
             let f' : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
                 D₀.total.X.toSchPseudofunctor :=
               (schemeStackMap s_Y).vcomp a_Y
             Nonempty (f ≅ f')) ∧
            (let f : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
                 (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor :=
               n_Y.vcomp baseNormalToCone.left
             let f' : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
                 (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor :=
               c_Y
             Nonempty (f ≅ f')) ∧
            let y_Y : Pseudofunctor.CoGrothendieck baseBundle.total.toSchPseudofunctor :=
              ⟨C₀_Y.left, (n_Y.app ⟨op C₀_Y.left⟩).toFunctor.obj ⟨⟨𝟙 C₀_Y.left⟩⟩⟩
            ∃ (a_n : (Pseudofunctor.CoGrothendieck.map baseBundle.proj).obj y_Y ⟶ u_Y)
              (ha_n : a_n.base = C₀_Y.hom),
              (Over.isoMk (Iso.refl C₀_Y.left) ((Category.id_comp a_n.base).trans ha_n) :
                C₀_Y ≅ Over.mk a_n.base).hom ≫
                bundleChartMorphism baseBundle a_n = φ_Y := by
  obtain ⟨coneToBundle, hproj, hcharts⟩ :=
    exists_coneMap_of_chart_maps_for_bundle D₀ hY hY' d N baseBundle hbaseSec
      (fun c : EtaleBaseChart i.left => c.A) (fun c => c.hA) (fun c => c.j) (fun c => c.hj)
      (fun c => qe c.A c.hA)
      (etaleBaseChart_cover hY D₀.centreClosed)
      (etaleBaseChart_overlap qe hqe_nat)
  have hEq : ∀ U : Scheme.{u}, (coneToBundle.left.app ⟨op U⟩).toFunctor.IsEquivalence :=
    coneToBundle_isEquivalence hY' hY hi D₀ N baseBundle
      (fun c : EtaleBaseChart i.left => qe c.A c.hA)
      (fun c => hqe_iso c.A c.hA) coneToBundle fun c => by
      obtain ⟨-, -, cB, -, m, hm, hmap, hmt, -⟩ := hcharts c
      exact ⟨cB, m, hm, hmap, hmt⟩
  obtain ⟨baseNormalToCone, ⟨hef⟩, ⟨hfe⟩, hcart⟩ :=
    exists_quasiInverse_over_isTwoCartesian D₀.zeroProjection (bundleProj hY' baseBundle)
      coneToBundle hproj hEq
  refine ⟨baseNormalToCone, coneToBundle, hproj, ⟨hef⟩, ⟨hfe⟩, hcart, ?_⟩
  intro T_Y t_Y ht_Y U_Y i_Y hi_Y j_Y hcart_Y
  obtain ⟨c_arr, hc_arr, hc_term⟩ := hcart_Y.exists_terminal_arrow
  have hcl_c : AlgebraicGeometry.IsClosedImmersion (show U_Y ⟶ T_Y.left from c_arr.base) :=
    hc_arr ▸ hi_Y
  let A_Y : ClosedBaseChangeChart i.left :=
    { T := T_Y.left, t := t_Y.left, u := schemePointObject j_Y, arrow := c_arr,
      closed := hcl_c, cartesian := hc_term }
  let chart_Y : EtaleBaseChart i.left := ⟨A_Y, ht_Y, j_Y, rfl⟩
  refine chart_compat_of_eq D₀ hY' N baseBundle baseNormalToCone T_Y t_Y U_Y hc_arr j_Y ?_
  dsimp only
  have hq_Y : IsIso (qe A_Y ht_Y) :=
    hqe_iso A_Y ht_Y
  let κ_Y : (N.pullback (schemePointObject j_Y)).dual.obj ≅ A_Y.immersion.conormal.obj :=
    asIso (qe A_Y ht_Y)
  have hreg_Y : A_Y.immersion.IsRegularImmersion d := by
    have hsq_A : IsTwoCartesian j_Y (schemeStackMap A_Y.immersion) i.left t_Y.left := by
      simpa only [A_Y, ClosedBaseChangeChart.immersion, hc_arr] using hcart_Y
    exact isRegularImmersion_of_isStackRegularClosedImmersionOfCodimension_etale hi t_Y.left ht_Y
      A_Y.immersion j_Y hsq_A
  have hφ_eq := normalConeToTotalSpace_eq_degreeOneOfIso A_Y.immersion
    (N.pullback (schemePointObject j_Y)) κ_Y.hom
  refine ⟨κ_Y, ?_, ?_⟩
  · exact hφ_eq.symm ▸ isIso_normalConeToTotalSpace A_Y.immersion hreg_Y
      (N.pullback (schemePointObject j_Y)) κ_Y.hom
  · obtain ⟨s_Y, a_Y, c_Y, ⟨hs_can, ha_cart, ha_param, hc_cart, hc_incl⟩, m_Y, hm_Y, hm_eq, -, -⟩ :=
      hcharts chart_Y
    let n_Y : StackInGroupoids.Hom (schemeStack (Over.mk A_Y.immersion.normalConeToBase).left)
        baseBundle.total :=
      c_Y.vcomp coneToBundle.left
    refine ⟨s_Y, a_Y, c_Y, n_Y, hs_can, ha_cart, ?_, hc_cart, hc_incl, ?_, m_Y, hm_Y, ?_⟩
    · rw [ha_param, str_schemeOverStack_hom T_Y t_Y]
      rfl
    · let c₀ : (schemeStack (Over.mk A_Y.immersion.normalConeToBase).left).toSchPseudofunctor ⟶
          (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor := c_Y
      let e₀ : (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor ⟶
          baseBundle.total.toSchPseudofunctor := coneToBundle.left
      let f₀ : baseBundle.total.toSchPseudofunctor ⟶
          (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor := baseNormalToCone.left
      exact ⟨(α_ c₀ e₀ f₀) ≪≫ Bicategory.whiskerLeftIso c₀ hef ≪≫ Bicategory.rightUnitor c₀⟩
    · exact hm_eq.trans hφ_eq.symm
/-- **Base normal-to-cone identification.** For a regular closed immersion `i : Y' ⟶ Y` of constant
codimension `d` between Deligne–Mumford stacks over `B`, a deformation space `D₀` of `i`, a rank-`d`
bundle `N` on `Y'` with total space `baseBundle` satisfying the canonical section formula, and an
isomorphic conormal comparison `q : StackConormalSurjection i.left N`, there exists an equivalence
`baseNormalToCone : baseBundle ⟶ D₀.zero` over `Y'` (sitting in a 2-Cartesian square over `id Y'`)
together with its quasi-inverse `coneToBundle : D₀.zero ⟶ baseBundle` over `Y'` and all `Y`-chart
compatibility witnesses of `IsConormalChartCompatible`. -/
theorem exists_baseNormalToCone {B : Scheme.{u}} {Y' Y : StackOver B}
    (hY' : IsDeligneMumford Y'.X) (hY : IsDeligneMumford Y.X)
    (i : StackOver.Hom Y' Y) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (D₀ : StackDeformationSpace i)
    (N : StackFiniteLocallyFreeModule Y'.X)
    (baseBundle : AlgebraicVectorBundleTotalSpaceZeroSection Y'.X hY' d N)
    (hbaseSec : ∀ {S : StackInGroupoids.{u}}
      (f : S.toSchPseudofunctor ⟶
        (cartesianBundleSectionStack Y'.X (bundleSectionSheaf Y'.X N)).1.toSchPseudofunctor)
      (y : Pseudofunctor.CoGrothendieck S.toSchPseudofunctor),
      baseBundle.universal.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)) =
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf Y'.X N) f y).trans
            (congrArg (fun G => G.obj y)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f
                (cartesianBundleSectionStack Y'.X (bundleSectionSheaf Y'.X N)).2.1))).symm).op
          (cast (congrArg (fun P => (P ⋙ CategoryTheory.forget AddCommGrpCat).obj
              (op (cartesianBundleSectionStack_base (bundleSectionSheaf Y'.X N) f y)))
            (bundleSectionSheaf_obj Y'.X N))
            (cartesianBundleSectionStack_sec (bundleSectionSheaf Y'.X N) f y)))
    (q : StackConormalSurjection i.left N)
    (hq_iso : ∀ (A : ClosedBaseChangeChart i.left)
      (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t), IsIso (q.map A hA)) :
    ∃ (baseNormalToCone : StackOver.Hom (bundleTotalSpace hY' baseBundle)
        (D₀.zero.toStackOver D₀.total))
      (coneToBundle : StackOver.Hom (D₀.zero.toStackOver D₀.total)
        (bundleTotalSpace hY' baseBundle)),
      coneToBundle.left.vcomp (bundleProj hY' baseBundle).left = D₀.zeroProjection.left ∧
      Nonempty (@Iso ((D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor ⟶
          (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (coneToBundle.left.vcomp baseNormalToCone.left)
        (Pseudofunctor.StrongTrans.id (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor)) ∧
      Nonempty (@Iso ((bundleTotalSpace hY' baseBundle).X.toSchPseudofunctor ⟶
          (bundleTotalSpace hY' baseBundle).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (baseNormalToCone.left.vcomp coneToBundle.left)
        (Pseudofunctor.StrongTrans.id (bundleTotalSpace hY' baseBundle).X.toSchPseudofunctor)) ∧
      IsTwoCartesian baseNormalToCone.left
        (bundleProj hY' baseBundle).left
        D₀.zeroProjection.left
        (Pseudofunctor.StrongTrans.id Y'.X.toSchPseudofunctor) ∧
      ∀ (T_Y : Over B) (t_Y : StackOver.Hom (schemeOverStack T_Y) Y)
        (_ : IsRepresentableWith (HoldsViaSome @Etale) t_Y.left)
        (U_Y : Scheme.{u}) (i_Y : U_Y ⟶ T_Y.left) [AlgebraicGeometry.IsClosedImmersion i_Y]
        (j_Y : StackInGroupoids.Hom (schemeStack U_Y) Y'.X)
        (_ : IsTwoCartesian j_Y (schemeStackMap i_Y) i.left t_Y.left),
        let u_Y : Pseudofunctor.CoGrothendieck Y'.X.toSchPseudofunctor :=
          ⟨U_Y, (j_Y.app ⟨op U_Y⟩).toFunctor.obj ⟨⟨𝟙 U_Y⟩⟩⟩
        let E₀_Y := N.pullback u_Y
        ∃ κ_Y : E₀_Y.dual.obj ≅ i_Y.conormal.obj,
          let C₀_Y := (Over.mk i_Y.normalConeToBase)
          let d_Y := Scheme.IdealSheafData.deformationSpace i_Y.ker
          let deg1_Y : (Scheme.Modules.pullback C₀_Y.hom).obj i_Y.conormal.obj ⟶
              (Scheme.Modules.pullback C₀_Y.hom).obj (𝟙_ U_Y.Modules) :=
            (normalConeDegreeOneOfIso i_Y (HodgeAtoms.normalConeAmbientGluingIso i_Y)).app
              (op C₀_Y) (𝟙 C₀_Y)
          let φ_Y : C₀_Y ⟶
              (MorphismProperty.Over.forget _ _ U_Y).obj ((totalSpaceScheme U_Y).obj E₀_Y) :=
            (relativeSpecSymmetricAlgebraPullbackHomEquiv
              ((FiniteLocallyFreeSheaf.toQuasicoherent U_Y).obj E₀_Y.dual) C₀_Y).symm
              ((Scheme.Modules.pullback C₀_Y.hom).map κ_Y.hom ≫ deg1_Y ≫
                (Scheme.Modules.pullbackObjUnitIso C₀_Y.hom).hom)
          IsIso φ_Y ∧
          ∃ (s_Y : C₀_Y.left ⟶ d_Y.left)
            (a_Y : StackInGroupoids.Hom (schemeStack d_Y.left) D₀.total.X)
            (c_Y : StackInGroupoids.Hom (schemeStack C₀_Y.left)
              (D₀.zero.toStackOver D₀.total).X)
            (n_Y : StackInGroupoids.Hom (schemeStack C₀_Y.left) baseBundle.total),
            IsCanonicalDeformationSpecialFibre i_Y s_Y ∧
            IsTwoCartesian a_Y
              (schemeStackMap (d_Y.hom ≫ (𝔸(PUnit.{u + 1}; T_Y.left) ↘ T_Y.left)))
              D₀.projection.left t_Y.left ∧
            a_Y.vcomp D₀.parameter =
              schemeStackMap (d_Y.hom ≫ AffineSpace.map PUnit.{u + 1} T_Y.hom) ∧
            IsTwoCartesian c_Y (schemeStackMap C₀_Y.hom)
              D₀.zeroProjection.left j_Y ∧
            (let f : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
                 D₀.total.X.toSchPseudofunctor :=
               c_Y.vcomp (D₀.zero.inclusionOver D₀.total).left
             let f' : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
                 D₀.total.X.toSchPseudofunctor :=
               (schemeStackMap s_Y).vcomp a_Y
             Nonempty (f ≅ f')) ∧
            (let f : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
                 (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor :=
               n_Y.vcomp baseNormalToCone.left
             let f' : (schemeStack C₀_Y.left).toSchPseudofunctor ⟶
                 (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor :=
               c_Y
             Nonempty (f ≅ f')) ∧
            let y_Y : Pseudofunctor.CoGrothendieck baseBundle.total.toSchPseudofunctor :=
              ⟨C₀_Y.left, (n_Y.app ⟨op C₀_Y.left⟩).toFunctor.obj ⟨⟨𝟙 C₀_Y.left⟩⟩⟩
            ∃ (a_n : (Pseudofunctor.CoGrothendieck.map baseBundle.proj).obj y_Y ⟶ u_Y)
              (ha_n : a_n.base = C₀_Y.hom),
              (Over.isoMk (Iso.refl C₀_Y.left) ((Category.id_comp a_n.base).trans ha_n) :
                C₀_Y ≅ Over.mk a_n.base).hom ≫
                bundleChartMorphism baseBundle a_n = φ_Y :=
  exists_baseNormalToCone_of_etale hY' hY i d hi D₀ N baseBundle hbaseSec
    (fun A hA => q.map A (isRepresentableWith_smooth_of_etale hA))
    (fun A hA => hq_iso A (isRepresentableWith_smooth_of_etale hA))
    (fun A' A hA' hA a b hcomm sq =>
      q.naturality A' A (isRepresentableWith_smooth_of_etale hA')
        (isRepresentableWith_smooth_of_etale hA) a b hcomm sq)

end HodgeAtoms.Stack
