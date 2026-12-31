module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.small_chart_family
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_qcoh_finite_refine
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_site_point_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck

/-!
# Adapted affine square cover over a cover of the target algebraic space

Given a morphism `c : X₁ ⟶ X₂` of algebraic spaces and a covering family `U₂` of the small étale
scheme-chart site of `X₂`, construct a `u`-small family of squares `W : ι₁ → Sq(c)` together with
an index map `τ : ι₁ → ι₂` and site morphisms `t k : p₂(W k) ⟶ U₂ (τ k)` such that the source
charts `p₁(W k)` are affine and cover the small étale scheme-chart site of `X₁`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u w

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory
  (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)

/-- Given a morphism `c : X₁ ⟶ X₂` of algebraic spaces and a covering family `U₂` of the
small étale scheme-chart site of `X₂`, there exist a `u`-small family of squares `W` in the
square category of `c`, an index map `τ`, and site morphisms `t k : p₂(W k) ⟶ U₂ (τ k)`
such that the source charts `p₁(W k)` are affine and cover the small étale scheme-chart
site of `X₁`. -/
theorem exists_adapted_affine_square_cover
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {ι₂ : Type w} (U₂ : ι₂ → Charts X₂)
    (hU₂ : (Et X₂).CoversTop U₂) :
    ∃ (ι₁ : Type u)
      (W : ι₁ → (inverseImageSquareCategory X₁ X₂ c).1)
      (τ : ι₁ → ι₂)
      (_ : ∀ k, (inverseImageSquareCategory X₁ X₂ c).2.2.obj (W k) ⟶ U₂ (τ k)),
      (Et X₁).CoversTop (fun k => (inverseImageSquareCategory X₁ X₂ c).2.1.obj (W k)) ∧
      ∀ k, IsAffine ((inverseImageSquareCategory X₁ X₂ c).2.1.obj (W k)).U := by
  classical
  have hDM₁ : IsDeligneMumford (ofAlgSpace X₁) := algebraicSpace_isDeligneMumford X₁
  have hDM₂ : IsDeligneMumford (ofAlgSpace X₂) := algebraicSpace_isDeligneMumford X₂
  have hetale_v : ∀ {X : AlgSpace.{u}} {A B : Charts X} (h : A ⟶ B),
      (EtaleSiteHom.φ h.hom).hom ≫ homOfStrongTrans B.object.v =
        homOfStrongTrans A.object.v := by
    intro X A B h
    have h1 := homOfStrongTrans_functorial.2.2 h.hom.iso
    have h2 := homOfStrongTrans_functorial.2.1
      (Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ h.hom).hom) B.object.v
    have h3 : homOfStrongTrans (Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ h.hom).hom) =
        (EtaleSiteHom.φ h.hom).hom := by
      ext S x
      rfl
    exact (congrArg (· ≫ homOfStrongTrans B.object.v) h3.symm).trans (h2.symm.trans h1.symm)
  -- Step 1: Fix an étale atlas `S₁ → X₁`, giving a single chart `B₀` that covers top.
  obtain ⟨S₁, a₁, ha₁⟩ := X₁.property.exists_etaleAtlas
  obtain ⟨hEt₁, hSurj₁⟩ := atlas_isRepresentable_public X₁ a₁ ha₁
  let p₀ : (ofAlgSpace (AlgSpace.ofScheme.obj S₁)).toSchPseudofunctor ⟶
      (ofAlgSpace X₁).toSchPseudofunctor :=
    show StackInGroupoids.Hom (schemeStack S₁) (ofAlgSpace X₁) from ofPresheafHom a₁
  let B₀ : Charts X₁ :=
    { object := ⟨AlgSpace.ofScheme.obj S₁, p₀, hEt₁⟩
      U := S₁
      chart := Iso.refl _ }
  have hB₀_top : ∀ Q : Charts X₁, Sieve.ofObjects (fun _ : Unit => B₀) Q ∈ (Et X₁) Q := by
    intro Q
    have hmem : (Sieve.ofObjects (fun _ : Unit => B₀) Q).arrows ∈
        Precoverage.comap
          (inducedFunctor (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor =>
            A.object))
          (etalePrecoverage (ofAlgSpace X₁).toSchPseudofunctor) Q := by
      rw [Precoverage.mem_comap_iff, etalePrecoverage_mem_iff]
      refine ⟨?_, fun x => ?_⟩
      · rintro W f -
        exact etaleSiteHom_isEtale (ofAlgSpace X₁) hDM₁ f
      · obtain ⟨Z, fZ, gZ, z, hz⟩ :=
          atlasOpenChart_site_point_lift (Y := ofAlgSpace X₁) B₀.object hSurj₁ Q.object x
        obtain ⟨Ua, aZ, haZ⟩ := Z.V.property.exists_etaleAtlas
        obtain ⟨ua, hua⟩ := etaleAtlas_points_surjective aZ haZ z
        let φZ : AlgSpace.ofScheme.obj Ua ⟶ Z.V := ObjectProperty.homMk aZ
        have hφZ : IsEtaleSpaceHom φZ := isEtaleSpaceHom_of_etaleAtlas φZ haZ
        let Zsch : Charts X₁ :=
          { object := etaleRestrict Z φZ hφZ
            U := Ua
            chart := Iso.refl _ }
        let rZ : Zsch.object ⟶ Z := etaleRestrictHom Z φZ hφZ
        let f' : Zsch ⟶ Q := InducedCategory.homMk (rZ ≫ fZ)
        let g' : Zsch ⟶ B₀ := InducedCategory.homMk (rZ ≫ gZ)
        have hR : (Sieve.ofObjects (fun _ : Unit => B₀) Q).arrows f' := ⟨(), ⟨g'⟩⟩
        refine ⟨_, (inducedFunctor _).map f', Presieve.map.of hR, schemePoint Ua ua, ?_⟩
        have hφ : (EtaleSiteHom.φ f'.hom).hom = aZ ≫ (EtaleSiteHom.φ fZ).hom := by
          change (EtaleSiteHom.φ rZ).hom ≫ (EtaleSiteHom.φ fZ).hom = _
          rw [etaleRestrictHom_φ]
          rfl
        change Points.map (EtaleSiteHom.φ f'.hom).hom (schemePoint Ua ua) = x
        rw [hφ]
        exact (pointsMap_comp aZ (EtaleSiteHom.φ fZ).hom (schemePoint Ua ua)).trans
          ((congrArg (Points.map (EtaleSiteHom.φ fZ).hom) hua).trans hz)
    have hgen := Precoverage.generate_mem_toGrothendieck hmem
    rw [Sieve.generate_sieve] at hgen
    exact hgen
  -- Step 2: Lift `B₀` along `c` using `exists_schemeChart_cover_over`.
  obtain ⟨B', V, fB, sB, hsB, hptsB⟩ := exists_schemeChart_cover_over X₁ X₂ c B₀
  have hB'_covers_B₀ : Sieve.ofObjects (fun _ : Unit => B') B₀ ∈ (Et X₁) B₀ := by
    have hmem : (Sieve.ofObjects (fun _ : Unit => B') B₀).arrows ∈
        Precoverage.comap
          (inducedFunctor (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor =>
            A.object))
          (etalePrecoverage (ofAlgSpace X₁).toSchPseudofunctor) B₀ := by
      rw [Precoverage.mem_comap_iff, etalePrecoverage_mem_iff]
      refine ⟨?_, fun x => ?_⟩
      · rintro W f -
        exact etaleSiteHom_isEtale (ofAlgSpace X₁) hDM₁ f
      · obtain ⟨y, hy⟩ := hptsB x
        have hR : (Sieve.ofObjects (fun _ : Unit => B') B₀).arrows fB :=
          ⟨(), ⟨𝟙 B'⟩⟩
        exact ⟨_, (inducedFunctor _).map fB, Presieve.map.of hR, y, hy⟩
    have hgen := Precoverage.generate_mem_toGrothendieck hmem
    rw [Sieve.generate_sieve] at hgen
    exact hgen
  -- Step 3: For each scheme point `x' : B'.U`, pull back a covering arrow into `V` from `U₂`
  -- along `s_sch : B'.U ⟶ V.U` and take an affine open neighbourhood of the lifted point.
  let s_sch : B'.U ⟶ V.U :=
    AlgSpace.ofScheme.preimage (B'.chart.inv ≫ sB ≫ V.chart.hom)
  have hs_sch : AlgSpace.ofScheme.map s_sch = B'.chart.inv ≫ sB ≫ V.chart.hom :=
    AlgSpace.ofScheme.map_preimage _
  have hB'chart : EtaleAtlas B'.chart.inv.hom :=
    @EtaleAtlas.of_isIso _ _ B'.chart.inv.hom
      (Functor.map_isIso (ObjectProperty.ι _) B'.chart.inv)
  have hB'chartEt : IsEtaleSpaceHom B'.chart.inv := iso_isEtaleSpaceHom B'.chart.symm
  have hVchartEt : IsEtaleSpaceHom V.chart.hom := iso_isEtaleSpaceHom V.chart
  have hpush : (Sieve.ofObjects U₂ V).functorPushforward
      (inducedFunctor (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor =>
        A.object)) ∈
      etaleTopology (ofAlgSpace X₂).toSchPseudofunctor V.object :=
    schemeObjectSite_pushforward X₂ (hU₂ V)
  have hpoint : ∀ x' : B'.U,
      ∃ (w : (inverseImageSquareCategory X₁ X₂ c).1) (i : ι₂)
        (_ : (inverseImageSquareCategory X₁ X₂ c).2.2.obj w ⟶ U₂ i)
        (α : (inverseImageSquareCategory X₁ X₂ c).2.1.obj w ⟶ B'),
        IsAffine ((inverseImageSquareCategory X₁ X₂ c).2.1.obj w).U ∧
        ∃ y : Points ((inverseImageSquareCategory X₁ X₂ c).2.1.obj w).object.V.obj,
          Points.map (EtaleSiteHom.φ α.hom).hom y =
            Points.map B'.chart.inv.hom (schemePoint B'.U x') := by
    intro x'
    let yV : Points V.object.V.obj :=
      Points.map V.chart.inv.hom (schemePoint V.U (s_sch x'))
    obtain ⟨Z₀, g₀, hg₀, z₀, hz₀⟩ := etaleTopology_pointSurj_gen hpush yV
    obtain ⟨Z, h, k, hh, hfac⟩ := hg₀
    obtain ⟨i, ⟨u⟩⟩ := hh
    have hZchart : EtaleAtlas Z.chart.inv.hom :=
      @EtaleAtlas.of_isIso _ _ Z.chart.inv.hom
        (Functor.map_isIso (ObjectProperty.ι _) Z.chart.inv)
    obtain ⟨zZ, hzZ⟩ := etaleAtlas_points_surjective Z.chart.inv.hom hZchart
      (Points.map (EtaleSiteHom.φ k).hom z₀)
    dsimp only at hzZ
    let h_sch : Z.U ⟶ V.U :=
      AlgSpace.ofScheme.preimage (Z.chart.inv ≫ EtaleSiteHom.φ h.hom ≫ V.chart.hom)
    have hh_sch : AlgSpace.ofScheme.map h_sch =
        Z.chart.inv ≫ EtaleSiteHom.φ h.hom ≫ V.chart.hom :=
      AlgSpace.ofScheme.map_preimage _
    have hh_sch_et : Etale h_sch :=
      (schemeYoneda_morphism_isEtale_iff V.U Z.U h_sch).2 (by
        rw [hh_sch]
        exact isEtaleSpaceHom_comp _ _
          (iso_isEtaleSpaceHom Z.chart.symm)
          (isEtaleSpaceHom_comp _ _
            (etaleSiteHom_isEtale (ofAlgSpace X₂) hDM₂ h.hom) hVchartEt))
    have hpt_eq : h_sch zZ = s_sch x' := by
      apply schemePoint_injective V.U
      rw [← schemePoint_map h_sch zZ]
      have h1 : yoneda.map h_sch =
          Z.chart.inv.hom ≫ (EtaleSiteHom.φ h.hom).hom ≫ V.chart.hom.hom := by
        rw [← AlgSpace.ofScheme_map_hom, hh_sch]
        rfl
      have h2 : (EtaleSiteHom.φ k).hom ≫ (EtaleSiteHom.φ h.hom).hom =
          (EtaleSiteHom.φ g₀).hom := by
        rw [hfac]
        rfl
      have hVinv : V.chart.inv.hom ≫ V.chart.hom.hom = 𝟙 (yoneda.obj V.U) :=
        ObjectProperty.isoInv_hom_id_hom V.chart
      rw [h1]
      exact (pointsMap_comp Z.chart.inv.hom ((EtaleSiteHom.φ h.hom).hom ≫ V.chart.hom.hom)
          (schemePoint Z.U zZ)).trans <|
        (congrArg (Points.map ((EtaleSiteHom.φ h.hom).hom ≫ V.chart.hom.hom)) hzZ).trans <|
        (pointsMap_comp (EtaleSiteHom.φ h.hom).hom V.chart.hom.hom _).trans <|
        (congrArg (Points.map V.chart.hom.hom)
          ((pointsMap_comp (EtaleSiteHom.φ k).hom (EtaleSiteHom.φ h.hom).hom z₀).symm.trans
            (by rw [h2]; exact hz₀))).trans <|
        (pointsMap_comp V.chart.inv.hom V.chart.hom.hom (schemePoint V.U (s_sch x'))).symm.trans <|
        (by rw [hVinv]; exact pointsMap_id (yoneda.obj V.U) (schemePoint V.U (s_sch x')))
    obtain ⟨p, hp1, -⟩ := Scheme.Pullback.exists_preimage_pullback x' zZ hpt_eq.symm
    let 𝒰 := (pullback s_sch h_sch).affineOpenCover
    let j := 𝒰.openCover.idx p
    obtain ⟨d, hd⟩ := 𝒰.openCover.covers p
    let ιj : Spec (𝒰.X j) ⟶ pullback s_sch h_sch := 𝒰.f j
    let e₁ : Spec (𝒰.X j) ⟶ B'.U := ιj ≫ pullback.fst s_sch h_sch
    let e₂ : Spec (𝒰.X j) ⟶ Z.U := ιj ≫ pullback.snd s_sch h_sch
    have hfst_et : Etale (pullback.fst s_sch h_sch) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback s_sch h_sch).flip hh_sch_et
    have hιj_open : IsOpenImmersion ιj := 𝒰.openCover.map_prop j
    have hιj_et : Etale ιj := @Etale.instOfIsOpenImmersion _ _ ιj hιj_open
    have he₁_et : Etale e₁ :=
      @AlgebraicGeometry.Etale.etale_comp _ _ ιj _ (pullback.fst s_sch h_sch) hιj_et hfst_et
    let ψ₁ : AlgSpace.ofScheme.obj (Spec (𝒰.X j)) ⟶ B'.object.V :=
      AlgSpace.ofScheme.map e₁ ≫ B'.chart.inv
    have hψ₁ : IsEtaleSpaceHom ψ₁ :=
      isEtaleSpaceHom_comp _ _
        ((schemeYoneda_morphism_isEtale_iff B'.U _ e₁).1 he₁_et) hB'chartEt
    let A : Charts X₁ :=
      { object := etaleRestrict B'.object ψ₁ hψ₁
        U := Spec (𝒰.X j)
        chart := Iso.refl _ }
    let α : A ⟶ B' := InducedCategory.homMk (etaleRestrictHom B'.object ψ₁ hψ₁)
    let sA : A.object.V ⟶ (U₂ i).object.V :=
      AlgSpace.ofScheme.map e₂ ≫ Z.chart.inv ≫ EtaleSiteHom.φ u.hom
    have hA_v : homOfStrongTrans A.object.v = ψ₁.hom ≫ homOfStrongTrans B'.object.v := by
      have h2 := homOfStrongTrans_functorial.2.1
        (Pseudofunctor.ofPresheafMap ψ₁.hom) B'.object.v
      have h3 : homOfStrongTrans (Pseudofunctor.ofPresheafMap ψ₁.hom) = ψ₁.hom := by
        ext S x
        rfl
      exact h2.trans (congrArg (· ≫ homOfStrongTrans B'.object.v) h3)
    have hcomm_alg : AlgSpace.ofScheme.map e₂ ≫ Z.chart.inv ≫ EtaleSiteHom.φ h.hom = ψ₁ ≫ sB := by
      calc
        AlgSpace.ofScheme.map e₂ ≫ Z.chart.inv ≫ EtaleSiteHom.φ h.hom
            = AlgSpace.ofScheme.map e₂ ≫
                (Z.chart.inv ≫ EtaleSiteHom.φ h.hom ≫ V.chart.hom) ≫ V.chart.inv := by
              simp [Category.assoc]
        _ = AlgSpace.ofScheme.map e₂ ≫ AlgSpace.ofScheme.map h_sch ≫ V.chart.inv := by
              rw [hh_sch]
        _ = AlgSpace.ofScheme.map (e₂ ≫ h_sch) ≫ V.chart.inv := by
              rw [← Category.assoc, ← Functor.map_comp]
        _ = AlgSpace.ofScheme.map (e₁ ≫ s_sch) ≫ V.chart.inv := by
              have hcond : e₂ ≫ h_sch = e₁ ≫ s_sch := by
                dsimp only [e₁, e₂]
                rw [Category.assoc, Category.assoc, pullback.condition]
              rw [hcond]
        _ = AlgSpace.ofScheme.map e₁ ≫ AlgSpace.ofScheme.map s_sch ≫ V.chart.inv := by
              rw [Functor.map_comp, Category.assoc]
        _ = AlgSpace.ofScheme.map e₁ ≫ (B'.chart.inv ≫ sB ≫ V.chart.hom) ≫ V.chart.inv := by
              rw [hs_sch]
        _ = ψ₁ ≫ sB := by
              simp [ψ₁, Category.assoc]
    have hsA : sA.hom ≫ homOfStrongTrans (U₂ i).object.v = homOfStrongTrans A.object.v ≫ c.hom := by
      have hu := hetale_v u
      have hh' := hetale_v h
      have hcomm_hom :
          (AlgSpace.ofScheme.map e₂ ≫ Z.chart.inv).hom ≫ (EtaleSiteHom.φ h.hom).hom =
            ψ₁.hom ≫ sB.hom := by
        have h' := congrArg (fun f : AlgSpace.ofScheme.obj (Spec (𝒰.X j)) ⟶ V.object.V => f.hom)
          hcomm_alg
        change ((AlgSpace.ofScheme.map e₂).hom ≫ Z.chart.inv.hom) ≫ (EtaleSiteHom.φ h.hom).hom =
          ψ₁.hom ≫ sB.hom
        rw [Category.assoc]
        exact h'
      calc
        sA.hom ≫ homOfStrongTrans (U₂ i).object.v
            = (AlgSpace.ofScheme.map e₂ ≫ Z.chart.inv).hom ≫
                ((EtaleSiteHom.φ u.hom).hom ≫ homOfStrongTrans (U₂ i).object.v) := by
              change ((AlgSpace.ofScheme.map e₂).hom ≫ Z.chart.inv.hom ≫
                  (EtaleSiteHom.φ u.hom).hom) ≫ homOfStrongTrans (U₂ i).object.v =
                ((AlgSpace.ofScheme.map e₂).hom ≫ Z.chart.inv.hom) ≫
                  ((EtaleSiteHom.φ u.hom).hom ≫ homOfStrongTrans (U₂ i).object.v)
              simp only [Category.assoc]
        _ = (AlgSpace.ofScheme.map e₂ ≫ Z.chart.inv).hom ≫ homOfStrongTrans Z.object.v := by
              rw [hu]
        _ = ((AlgSpace.ofScheme.map e₂ ≫ Z.chart.inv).hom ≫ (EtaleSiteHom.φ h.hom).hom) ≫
              homOfStrongTrans V.object.v := by
              rw [← hh', Category.assoc]
        _ = (ψ₁.hom ≫ sB.hom) ≫ homOfStrongTrans V.object.v := by
              rw [hcomm_hom]
        _ = ψ₁.hom ≫ (sB.hom ≫ homOfStrongTrans V.object.v) := Category.assoc _ _ _
        _ = ψ₁.hom ≫ (homOfStrongTrans B'.object.v ≫ c.hom) := by rw [hsB]
        _ = (ψ₁.hom ≫ homOfStrongTrans B'.object.v) ≫ c.hom := (Category.assoc _ _ _).symm
        _ = homOfStrongTrans A.object.v ≫ c.hom := by rw [hA_v]
    let w : (inverseImageSquareCategory X₁ X₂ c).1 :=
      inverseImageSquareMk c A (U₂ i) sA hsA
    have hwfst : (inverseImageSquareCategory X₁ X₂ c).2.1.obj w = A :=
      inverseImageSquareMk_fst c A (U₂ i) sA hsA
    have hwsnd : (inverseImageSquareCategory X₁ X₂ c).2.2.obj w = U₂ i :=
      inverseImageSquareMk_snd c A (U₂ i) sA hsA
    refine ⟨w, i, eqToHom hwsnd, eqToHom hwfst ≫ α, ?_, ?_⟩
    · rw [hwfst]
      dsimp only [A]
      infer_instance
    · have hpt_transport : ∀ (B : Charts X₁) (hB : B = A),
          ∃ y : Points B.object.V.obj,
            Points.map (EtaleSiteHom.φ (eqToHom hB ≫ α).hom).hom y =
              Points.map B'.chart.inv.hom (schemePoint B'.U x') := by
        rintro _ rfl
        refine ⟨schemePoint (Spec (𝒰.X j)) d, ?_⟩
        rw [eqToHom_refl, Category.id_comp]
        have hφα : (EtaleSiteHom.φ α.hom).hom = yoneda.map e₁ ≫ B'.chart.inv.hom := by
          change (EtaleSiteHom.φ (etaleRestrictHom B'.object ψ₁ hψ₁)).hom = _
          rw [etaleRestrictHom_φ]
          change (AlgSpace.ofScheme.map e₁).hom ≫ B'.chart.inv.hom = _
          rw [AlgSpace.ofScheme_map_hom]
          rfl
        have he₁d : e₁ d = x' := by
          change (𝒰.openCover.f j ≫ pullback.fst s_sch h_sch) d = x'
          rw [Scheme.Hom.comp_apply, hd, hp1]
        rw [hφα]
        exact (pointsMap_comp (yoneda.map e₁) B'.chart.inv.hom (schemePoint (Spec (𝒰.X j)) d)).trans
          (congrArg (Points.map B'.chart.inv.hom)
            ((schemePoint_map e₁ d).trans (congrArg (schemePoint B'.U) he₁d)))
      exact hpt_transport _ hwfst
  -- Step 4: Choose one square per point of `B'.U` (a `u`-small type) and deduce `CoversTop`.
  choose W τ t α haff hhit using hpoint
  have hW_covers_B' : Sieve.ofObjects (fun x' =>
      (inverseImageSquareCategory X₁ X₂ c).2.1.obj (W x')) B' ∈ (Et X₁) B' := by
    have hmem : (Sieve.ofObjects (fun x' =>
          (inverseImageSquareCategory X₁ X₂ c).2.1.obj (W x')) B').arrows ∈
        Precoverage.comap
          (inducedFunctor (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor =>
            A.object))
          (etalePrecoverage (ofAlgSpace X₁).toSchPseudofunctor) B' := by
      rw [Precoverage.mem_comap_iff, etalePrecoverage_mem_iff]
      refine ⟨?_, fun p => ?_⟩
      · rintro Z f -
        exact etaleSiteHom_isEtale (ofAlgSpace X₁) hDM₁ f
      · obtain ⟨x', hx'⟩ := etaleAtlas_points_surjective B'.chart.inv.hom hB'chart p
        obtain ⟨y, hy⟩ := hhit x'
        have hR : (Sieve.ofObjects (fun k =>
            (inverseImageSquareCategory X₁ X₂ c).2.1.obj (W k)) B').arrows (α x') :=
          ⟨x', ⟨𝟙 _⟩⟩
        exact ⟨_, (inducedFunctor _).map (α x'), Presieve.map.of hR, y, hy.trans hx'⟩
    have hgen := Precoverage.generate_mem_toGrothendieck hmem
    rw [Sieve.generate_sieve] at hgen
    exact hgen
  have sieve_ofObjects_trans : ∀ {A C : Charts X₁},
      Sieve.ofObjects (fun _ : Unit => A) C ∈ (Et X₁) C →
      Sieve.ofObjects (fun x' =>
        (inverseImageSquareCategory X₁ X₂ c).2.1.obj (W x')) A ∈ (Et X₁) A →
      Sieve.ofObjects (fun x' =>
        (inverseImageSquareCategory X₁ X₂ c).2.1.obj (W x')) C ∈ (Et X₁) C := by
    intro A C hAC hWA
    refine (Et X₁).transitive hAC _ fun Z h hh => ?_
    obtain ⟨_, ⟨r⟩⟩ := hh
    refine (Et X₁).superset_covering ?_ ((Et X₁).pullback_stable r hWA)
    intro T g hg
    exact hg
  have hW_covers_B₀ := sieve_ofObjects_trans hB'_covers_B₀ hW_covers_B'
  refine ⟨↥B'.U, W, τ, t, fun Q => sieve_ofObjects_trans (hB₀_top Q) hW_covers_B₀, haff⟩

end HodgeAtoms.Stack
