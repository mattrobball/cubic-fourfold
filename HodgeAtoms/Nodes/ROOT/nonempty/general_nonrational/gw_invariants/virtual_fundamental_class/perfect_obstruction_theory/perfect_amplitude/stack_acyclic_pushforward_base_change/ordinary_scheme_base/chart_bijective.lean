module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.chart_fibre_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_square_mate_sections
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.chart_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.native_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.chart_kappa
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.base_change_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.section_data_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.section_pair_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.cartesian_elements
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.composite_pair_scheme_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.restriction_map.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.counit_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.representing_space_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.module_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.chart_pairs
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_chart_scheme_stack_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.relative_quotient

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
local notation "Φ(" h ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism h hX hY

/-- For a proper family over a scheme base whose fibres over the chart have no higher cohomology,
the base change map of modules along a morphism of schemes is bijective on the sections over an
affine chart which lies over an affine open of an étale chart of the base. -/
theorem bijective_etaleSquareMate_app_of_cover_chart
    {C : StackOver ℂₛ} {S0 Z0 : Scheme.{0}}
    (tb : StackInGroupoids.Hom (schemeStack S0) (schemeStack ℂₛ))
    (π : StackOver.Hom C ⟨schemeStack S0, tb⟩)
    (hC : IsDeligneMumford C.X) (hS : IsDeligneMumford (schemeStack S0))
    (hProper : IsProperStack π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) (schemeStack S0)),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (F : ModEt[C.X]) (hF : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) F)
    (hFV : StackFibreAcyclic π hC hS F)
    (f : StackInGroupoids.Hom C.X (schemeStack S0)) (hf : f = π.left)
    (hfM : ((moduleDirectImage Φ(f, hS, hC)).obj F).IsQuasicoherent)
    {U : Scheme.{0}} {p0 : StackInGroupoids.Hom (schemeStack U) (schemeStack S0)}
    (hp0 : IsRepresentableWith (HoldsViaSome @Etale) p0)
    (R0 : SpaceRep π.left p0)
    {X0 : Scheme.{0}} (w : X0 ⟶ U) [Etale w] {Z : Scheme.{0}} (z : Z ⟶ X0)
    (b : yoneda.obj Z ⟶ R0.space)
    (hb : IsPullback b (yoneda.map z) R0.toBase (yoneda.map w))
    [IsProper z] [Flat z] [LocallyOfFinitePresentation z]
    (Vop : X0.Opens) [IsAffine Vop.toScheme]
    (zz : StackInGroupoids.Hom (schemeStack Z0) (schemeStack S0))
    (hZ : IsDeligneMumford (schemeStack Z0))
    (hP : IsDeligneMumford (twoFibreProductStack f zz))
    (p : StackInGroupoids.Hom (twoFibreProductStack f zz) C.X)
    (q : StackInGroupoids.Hom (twoFibreProductStack f zz) (schemeStack Z0))
    (hp : p = TauCeti.Stack.twoFiberProduct.fst.{1, 0} f zz)
    (hq : q = TauCeti.Stack.twoFiberProduct.snd.{1, 0} f zz)
    (γ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (twoFibreProductStack f zz).toSchPseudofunctor)
        (G := (schemeStack S0).toSchPseudofunctor))
      (p.vcomp f) (q.vcomp zz))
    {A : Scheme.{0}} [IsAffine A] (a : A ⟶ Vop.toScheme)
    (t : StackInGroupoids.Hom (schemeStack A) (schemeStack Z0))
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (heq : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor) (G := (schemeStack S0).toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.schemeStackMap a)
        ((HodgeAtoms.schemeStackMap (Vop.ι ≫ w)).vcomp p0))
      (Pseudofunctor.StrongTrans.vcomp t zz)) :
    Function.Bijective (((etaleSquareMate f zz p q hC hS hZ hP γ).app F).val.app
      (op (⟨AlgSpace.ofScheme.obj A, t, ht⟩ :
        AlgebraicSpaceEtaleObject (schemeStack Z0).toSchPseudofunctor))) := by
  subst hf hp hq
  let p : StackInGroupoids.Hom (twoFibreProductStack π.left zz) C.X :=
    TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left zz
  let q : StackInGroupoids.Hom (twoFibreProductStack π.left zz) (schemeStack Z0) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} π.left zz
  let v : StackInGroupoids.Hom (schemeStack Vop.toScheme) (schemeStack S0) :=
    (HodgeAtoms.schemeStackMap (Vop.ι ≫ w)).vcomp p0
  have hv : IsRepresentableWith (HoldsViaSome @Etale) v :=
    compositionRepresentableEtale (HodgeAtoms.schemeStackMap (Vop.ι ≫ w)) p0
      (schemeStackMap_representableEtale (Vop.ι ≫ w)) hp0
  let V' : AlgebraicSpaceEtaleObject (schemeStack S0).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj Vop.toScheme, v, hv⟩
  let V : AlgebraicSpaceEtaleObject (schemeStack Z0).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj A, t, ht⟩
  obtain ⟨vY, hvY, sY, hcartY, hsY1, ⟨eY⟩⟩ :=
    exists_chartMap_cartesianPair π hC hS R0 w z b hb Vop hv
  let zV : pullback z Vop.ι ⟶ Vop.toScheme := pullback.snd z Vop.ι
  have : IsProper zV := MorphismProperty.pullback_snd _ _ inferInstance
  have : Flat zV := MorphismProperty.pullback_snd _ _ inferInstance
  have : LocallyOfFinitePresentation zV := MorphismProperty.pullback_snd _ _ inferInstance
  obtain ⟨E, hE, ⟨eE⟩, hvan⟩ := chartFibreVanishing π hC hS hFibre R0 w z b hb inferInstance
    F hF hFV Vop
  have eE' := eE ≪≫ (etaleModuleTwoIso eY.symm hC
    (schemeStack_isDeligneMumford (pullback z Vop.ι))).app F
  -- representing spaces over the two charts of the bases
  have hrep := (IsProperStack.iff_representable _).mp hProper
  obtain ⟨R, -⟩ := hrep.2.2 Vop.toScheme v
  obtain ⟨R0', -⟩ := hrep.2.2 A (t.vcomp zz)
  obtain ⟨R', -⟩ := dmPullbackProjectionSpaceRep π.left zz t R0'
  obtain ⟨g, hpb, ⟨θ⟩⟩ := exists_isPullback_spaceRep_snd π.left zz v t a heq R R'
  obtain ⟨hvR, cR, hcartR⟩ :=
    stackProperDirectImageSpaceRepChartPair_projection hC hS π.left v hv R
  obtain ⟨hvq, cq, hcartq⟩ := stackProperDirectImageSpaceRepChartPair_projection hP hZ q t ht R'
  let UR : AlgebraicSpaceEtaleObject C.X.toSchPseudofunctor :=
    ⟨⟨R.space, R.isAlgebraicSpace⟩,
      R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left v), hvR⟩
  let sR : (sectionPairPresheaf π.left V' hS hC).obj (op UR) := ⟨ObjectProperty.homMk R.toBase, cR⟩
  let W0 : AlgebraicSpaceEtaleObject (twoFibreProductStack π.left zz).toSchPseudofunctor :=
    ⟨⟨R'.space, R'.isAlgebraicSpace⟩,
      R'.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q t), hvq⟩
  let sq0 : (sectionPairPresheaf q V hZ hP).obj (op W0) := ⟨ObjectProperty.homMk R'.toBase, cq⟩
  let sa : (sectionPairPresheaf zz V' hS hZ).obj (op V) :=
    ⟨ObjectProperty.homMk (yoneda.map a), heq⟩
  -- the two cartesian charts over the affine chart of the base agree
  let UY : AlgebraicSpaceEtaleObject C.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (pullback z Vop.ι), vY, hvY⟩
  obtain ⟨e, he⟩ := HodgeAtoms.exists_iso_of_bijective_presheaf_map
    (sectionPairPresheaf π.left V' hS hC) (U := UY) (V := UR) sY sR hcartY hcartR
  let α : UY ⟶ UR := e.hom
  let β : UR ⟶ UY := e.inv
  have hα : (sectionPairPresheaf π.left V' hS hC).map α.op sR = sY := he
  have hαβφ : α.φ.hom ≫ β.φ.hom = 𝟙 (yoneda.obj (pullback z Vop.ι)) :=
    congrArg (fun k : UY ⟶ UY => k.φ.hom) e.hom_inv_id
  have hβαφ : β.φ.hom ≫ α.φ.hom = 𝟙 R.space :=
    congrArg (fun k : UR ⟶ UR => k.φ.hom) e.inv_hom_id
  have hαbase : α.φ.hom ≫ R.toBase = yoneda.map zV := by
    have h' : α.φ ≫ sR.1 = sY.1 := by
      rw [← sectionPairPresheaf_map_fst π.left hS hC V' α sR, hα]
    rw [hsY1] at h'
    exact congrArg (fun k => k.hom) h'
  -- the upper chart is represented by the fibre product of schemes
  let eRY : R.space ≅ yoneda.obj (pullback z Vop.ι) := ⟨β.φ.hom, α.φ.hom, hβαφ, hαβφ⟩
  have hpb' : IsPullback (g ≫ β.φ.hom) R'.toBase (yoneda.map zV) (yoneda.map a) := by
    refine hpb.of_iso (Iso.refl _) eRY (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [eRY]
    · simp
    · simp [eRY, ← hαbase, reassoc_of% hβαφ]
      exact (Category.id_comp _).symm
    · simp
  have hsch : IsPullback (yoneda.map (pullback.snd a zV)) (yoneda.map (pullback.fst a zV))
      (yoneda.map zV) (yoneda.map a) := ((IsPullback.of_hasPullback a zV).flip).map yoneda
  let ι : yoneda.obj (pullback a zV) ≅ R'.space := hsch.isoIsPullback _ _ hpb'
  have hι1 : ι.hom ≫ g ≫ β.φ.hom = yoneda.map (pullback.snd a zV) :=
    hsch.isoIsPullback_hom_fst _ _ hpb'
  have hι2 : ι.hom ≫ R'.toBase = yoneda.map (pullback.fst a zV) :=
    hsch.isoIsPullback_hom_snd _ _ hpb'
  let ψ : AlgSpace.ofScheme.obj (pullback a zV) ≅
      (⟨R'.space, R'.isAlgebraicSpace⟩ : AlgSpace.{0}) := ObjectProperty.isoMk _ ι
  let u' : StackInGroupoids.Hom (schemeStack (pullback a zV)) (twoFibreProductStack π.left zz) :=
    (HodgeAtoms.Stack.ofPresheafHom ι.hom).vcomp W0.v
  have hu' : IsRepresentableWith (HoldsViaSome @Etale) u' :=
    compositionRepresentableEtale (HodgeAtoms.Stack.ofPresheafHom ι.hom) W0.v
      (isRepresentableWithEtale_ofPresheafMap_iso ψ) hvq
  let W : AlgebraicSpaceEtaleObject (twoFibreProductStack π.left zz).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (pullback a zV), u', hu'⟩
  let γW : W ⟶ W0 := ⟨ψ.hom, Iso.refl _⟩
  have : IsIso γW := by
    have : IsIso γW.φ := inferInstanceAs (IsIso ψ.hom)
    exact etaleSiteHom_isIso_of_underlying_isIso γW
  -- the site functors of the two charts
  let m : pullback a zV ⟶ pullback z Vop.ι := pullback.snd a zV
  have : IsAffineHom m :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback a zV)
      inferInstance
  let FF := zariskiRestrictionSiteFunctor C.X.toSchPseudofunctor (pullback z Vop.ι) vY hvY
  let GG := zariskiRestrictionSiteFunctor (twoFibreProductStack π.left zz).toSchPseudofunctor
    (pullback a zV) u' hu'
  obtain ⟨eU, heU, heUiso⟩ := exists_zariskiRestrictionSiteFunctor_hom C.X.toSchPseudofunctor
    (pullback z Vop.ι) vY hvY ⊤
  have := heUiso rfl
  obtain ⟨eW, heW, heWiso⟩ := exists_zariskiRestrictionSiteFunctor_hom
    (twoFibreProductStack π.left zz).toSchPseudofunctor (pullback a zV) u' hu' (m ⁻¹ᵁ ⊤)
  have := heWiso rfl
  let sf : (sectionPairPresheaf π.left V' hS hC).obj (op (FF.obj ⊤)) :=
    (sectionPairPresheaf π.left V' hS hC).map eU.op sY
  let sqT : (sectionPairPresheaf q V hZ hP).obj (op (GG.obj (m ⁻¹ᵁ ⊤))) :=
    (sectionPairPresheaf q V hZ hP).map (eW ≫ γW).op sq0
  -- the upper section pairs
  let k : FF.obj ⊤ ⟶ UR := eU ≫ α
  let s : ∀ O : (pullback z Vop.ι).Opens, (GG.obj (m ⁻¹ᵁ O)).V ⟶ (FF.obj O).V :=
    fun O => AlgSpace.ofScheme.map (m ∣_ O)
  let p1 : (sectionPairPresheaf p UR hC hP).obj (op (GG.obj (m ⁻¹ᵁ ⊤))) :=
    (sectionPairPresheaf p UR hC hP).map (eW ≫ γW).op ⟨ObjectProperty.homMk g, θ⟩
  have htop : s ⊤ ≫ k.φ = p1.1 := by
    have h1 : p1.1 = (eW.φ ≫ γW.φ) ≫ ObjectProperty.homMk g :=
      sectionPairPresheaf_map_fst p hC hP UR (eW ≫ γW) _
    rw [h1, heW]
    change AlgSpace.ofScheme.map (m ∣_ ⊤) ≫ eU.φ ≫ α.φ = _
    rw [heU]
    apply ObjectProperty.hom_ext
    change yoneda.map (m ∣_ ⊤) ≫ yoneda.map (⊤ : (pullback z Vop.ι).Opens).ι ≫ α.φ.hom =
      (yoneda.map (m ⁻¹ᵁ ⊤).ι ≫ ι.hom) ≫ g
    have h2 : (yoneda.map (m ⁻¹ᵁ ⊤).ι ≫ ι.hom ≫ g) ≫ β.φ.hom =
        yoneda.map (m ∣_ ⊤) ≫ yoneda.map (⊤ : (pullback z Vop.ι).Opens).ι := by
      simp only [Category.assoc, hι1]
      rw [← yoneda.map_comp, ← yoneda.map_comp, morphismRestrict_ι]
    rw [← Category.assoc, ← h2]
    simp only [Category.assoc, hβαφ, Category.comp_id]
  obtain ⟨top, htop1, -⟩ := (sectionPair_uniqueLift p hC hP k (GG.obj (m ⁻¹ᵁ ⊤)) p1 (s ⊤)
    htop).exists
  have hFFφ : ∀ {O' O : (pullback z Vop.ι).Opens} (i : O' ⟶ O),
      (FF.map i).φ = AlgSpace.ofScheme.map ((pullback z Vop.ι).homOfLE i.le) := fun i =>
    zariskiRestrictionSiteFunctor_map_φ _ _ _ _ i
  have hGGφ : ∀ {O' O : (pullback a zV).Opens} (i : O' ⟶ O),
      (GG.map i).φ = AlgSpace.ofScheme.map ((pullback a zV).homOfLE i.le) := fun i =>
    zariskiRestrictionSiteFunctor_map_φ _ _ _ _ i
  have hsn : ∀ {O' O : (pullback z Vop.ι).Opens} (i : O' ⟶ O),
      (GG.map ((TopologicalSpace.Opens.map m.base).map i)).φ ≫ s O = s O' ≫ (FF.map i).φ := by
    intro O' O i
    rw [hGGφ, hFFφ]
    change AlgSpace.ofScheme.map _ ≫ AlgSpace.ofScheme.map (m ∣_ O) =
      AlgSpace.ofScheme.map (m ∣_ O') ≫ AlgSpace.ofScheme.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [← cancel_mono O.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      Scheme.homOfLE_ι, Scheme.homOfLE_ι_assoc, morphismRestrict_ι]
  have hs : ∀ O : (pullback z Vop.ι).Opens, s O ≫ (FF.map (homOfLE (le_top : O ≤ ⊤))).φ =
      (GG.map ((TopologicalSpace.Opens.map m.base).map (homOfLE (le_top : O ≤ ⊤)))).φ ≫ top.1 := by
    intro O
    rw [htop1]
    exact (hsn _).symm
  obtain ⟨tt, htt1, httn⟩ := exists_natural_sectionPairs p hC hP m FF GG top s hs hsn
  -- the pasted section pairs agree
  have hsf1 : sf.1 = eU.φ ≫ sY.1 := sectionPairPresheaf_map_fst π.left hS hC V' eU sY
  have hsqT1 : sqT.1 = (eW.φ ≫ γW.φ) ≫ ObjectProperty.homMk R'.toBase :=
    sectionPairPresheaf_map_fst q hZ hP V (eW ≫ γW) sq0
  have hsqhom : sqT.1.hom = yoneda.map ((m ⁻¹ᵁ ⊤).ι ≫ pullback.fst a zV) := by
    rw [hsqT1, heW, yoneda.map_comp, ← hι2]
    exact Category.assoc _ _ _
  have hsfhom : sf.1.hom = yoneda.map ((⊤ : (pullback z Vop.ι).Opens).ι ≫ zV) := by
    rw [hsf1, heU, hsY1, yoneda.map_comp]
    rfl
  have hw : (tt ⊤).1 ≫ sf.1 = sqT.1 ≫ sa.1 := by
    apply ObjectProperty.hom_ext
    change (tt ⊤).1.hom ≫ sf.1.hom = sqT.1.hom ≫ yoneda.map a
    rw [htt1, hsfhom, hsqhom]
    change yoneda.map (m ∣_ ⊤) ≫ _ = _
    rw [← yoneda.map_comp, ← yoneda.map_comp]
    congr 1
    rw [morphismRestrict_ι_assoc, Category.assoc, pullback.condition]
  have hk := etaleCompositeSectionPair_eq_of_schemeStack_base π.left zz p q hC hS hZ hP γ V'
    (FF.obj ⊤) V (GG.obj (m ⁻¹ᵁ ⊤)) sf sa (tt ⊤) sqT hw
  -- cartesian squares
  have hcartf : ∀ T : AlgebraicSpaceEtaleObject C.X.toSchPseudofunctor,
      Function.Bijective (fun x : T ⟶ FF.obj ⊤ =>
        (sectionPairPresheaf π.left V' hS hC).map x.op sf) := by
    intro T
    exact HodgeAtoms.bijective_presheaf_map_of_isIso
      (sectionPairPresheaf π.left V' hS hC) (U := UY) sY hcartY eU T
  have hcartg : ∀ T : AlgebraicSpaceEtaleObject (twoFibreProductStack π.left zz).toSchPseudofunctor,
      Function.Bijective (fun x : T ⟶ GG.obj (m ⁻¹ᵁ ⊤) =>
        (sectionPairPresheaf q V hZ hP).map x.op sqT) := by
    intro T
    exact HodgeAtoms.bijective_presheaf_map_of_isIso
      (sectionPairPresheaf q V hZ hP) (U := W0) sq0 hcartq (eW ≫ γW) T
  obtain ⟨evf, hevf⟩ := exists_counit_evaluation π.left hS hC V' (FF.obj ⊤) sf hcartf F
  obtain ⟨evq, hevq⟩ := exists_counit_evaluation q hZ hP V (GG.obj (m ⁻¹ᵁ ⊤)) sqT hcartg
    ((modulePullback _ _ Φ(p, hC, hP)).obj F)
  let mm := (etaleSquareMate π.left zz p q hC hS hZ hP γ).app F
  have hmain : ∀ y, evq (mm.val.app (op V) (etaleSectionPullbackPub zz hS hZ
        ((moduleDirectImage Φ(π.left, hS, hC)).obj F) V' V sa y)) =
      etaleSectionPullbackPub p hC hP F (FF.obj ⊤) (GG.obj (m ⁻¹ᵁ ⊤)) (tt ⊤) (evf y) := fun y => by
    rw [hevq, hevf]
    exact moduleMate_counit_sectionPullback π.left zz p q hC hS hZ hP γ F V V' (FF.obj ⊤) (GG.obj (m ⁻¹ᵁ ⊤)) sa sqT sf
      (tt ⊤) hk y
  -- sections of the two modules over the schemes
  have hFq : F.IsQuasicoherent := by
    have := hF.1
    infer_instance
  have hF' := chartModulePullbackFiniteLocallyFree (RingEt[C.X])
    (RingEt[twoFibreProductStack π.left zz]) Φ(p, hC, hP) hF
  have hF'' := chartModulePullbackFiniteLocallyFree (RingEt[twoFibreProductStack π.left zz])
    (RingEt[schemeStack (pullback a zV)])
    Φ(u', hP, schemeStack_isDeligneMumford (pullback a zV)) hF'
  obtain ⟨E', hE', ⟨eN⟩⟩ := exists_nativeModel_of_etaleFiniteLocallyFree _ hF''
  obtain ⟨σ, hσs, hσr⟩ := exists_nativeSections hC vY hvY F E hE eE'
  obtain ⟨σ', hσ's, hσ'r⟩ := exists_nativeSections hP u' hu'
    ((modulePullback _ _ Φ(p, hC, hP)).obj F) E' hE' eN
  let θY : ∀ O : (pullback z Vop.ι).Opens, Γ(pullback z Vop.ι, O) ≃+* globalFunctions (FF.obj O).V.obj :=
    fun O => ((pullback z Vop.ι).restrictFunctorΓ.app (op O)).symm.commRingCatIsoToRingEquiv.trans
      (representedGlobalSectionsEvaluation O.toScheme).symm
  let θZ : ∀ O : (pullback a zV).Opens, Γ(pullback a zV, O) ≃+* globalFunctions (GG.obj O).V.obj :=
    fun O => ((pullback a zV).restrictFunctorΓ.app (op O)).symm.commRingCatIsoToRingEquiv.trans
      (representedGlobalSectionsEvaluation O.toScheme).symm
  have hgf : ∀ {T T' : Scheme.{0}} (n : T' ⟶ T) (r : Γ(T, ⊤)),
      globalFunctionsMap (yoneda.map n) ((representedGlobalSectionsEvaluation T).symm r) =
        (representedGlobalSectionsEvaluation T').symm (n.appTop r) := by
    intro T T' n r
    have h := globalFunctionsMap_evaluation_symm_natural (Iso.refl (yoneda.obj T))
      (Iso.refl (yoneda.obj T')) (yoneda.map n) n (by simp) r
    simpa only [Iso.refl_hom, globalFunctionsMap_id, RingHom.id_apply] using h
  have htθ : ∀ (O : (pullback z Vop.ι).Opens) (r : Γ(pullback z Vop.ι, O)),
      globalFunctionsMap (tt O).1.hom (θY O r) = θZ (m ⁻¹ᵁ O) (m.app O r) := by
    intro O r
    rw [htt1]
    change globalFunctionsMap (yoneda.map (m ∣_ O))
      ((representedGlobalSectionsEvaluation O.toScheme).symm (O.topIso.inv r)) =
      (representedGlobalSectionsEvaluation (m ⁻¹ᵁ O).toScheme).symm ((m ⁻¹ᵁ O).topIso.inv (m.app O r))
    rw [hgf, HodgeAtoms.morphismRestrict_appTop_topIso_inv]
  obtain ⟨κ, hκs, hκ⟩ := exists_kappa_of_sectionPairs p hC hP F hFq m E E' FF GG θY θZ σ σ'
    hσs hσ's (fun i x => hσr i.le x) (fun i x => hσ'r i.le x) tt httn htθ
    (fun O hO => ⟨O.toScheme, hO, ⟨Iso.refl _⟩⟩)
    (fun O hO => ⟨(m ⁻¹ᵁ O).toScheme, hO.preimage m, ⟨Iso.refl _⟩⟩)
  -- the four charts
  let θS : Γ(Vop.toScheme, ⊤) ≃+* globalFunctions V'.V.obj :=
    (representedGlobalSectionsEvaluation Vop.toScheme).symm
  let θA : Γ(A, ⊤) ≃+* globalFunctions V.V.obj := (representedGlobalSectionsEvaluation A).symm
  let θC : Γ(Vop.toScheme, ⊤) →+* globalFunctions (FF.obj ⊤).V.obj :=
    (globalFunctionsMap sf.1.hom).comp θS.toRingHom
  let θD : Γ(A, ⊤) →+* globalFunctions (GG.obj (m ⁻¹ᵁ ⊤)).V.obj :=
    (globalFunctionsMap sqT.1.hom).comp θA.toRingHom
  have h1 : ∀ r, globalFunctionsMap sa.1.hom (θS r) = θA (a.appTop r) := fun r => hgf a r
  have h3 : ∀ r, globalFunctionsMap (tt ⊤).1.hom (θC r) = θD (a.appTop r) := fun r => by
    change globalFunctionsMap (tt ⊤).1.hom (globalFunctionsMap sf.1.hom (θS r)) =
      globalFunctionsMap sqT.1.hom (θA (a.appTop r))
    rw [← h1]
    have hw' : (tt ⊤).1.hom ≫ sf.1.hom = sqT.1.hom ≫ sa.1.hom :=
      congrArg (fun x => x.hom) hw
    change ((globalFunctionsMap (tt ⊤).1.hom).comp (globalFunctionsMap sf.1.hom)) (θS r) =
      ((globalFunctionsMap sqT.1.hom).comp (globalFunctionsMap sa.1.hom)) (θS r)
    rw [globalFunctionsMap_comp, globalFunctionsMap_comp, hw']
  have hpush : IsPushout (CommRingCat.ofHom (RingHom.id Γ(Vop.toScheme, ⊤)))
      (CommRingCat.ofHom a.appTop.hom) (CommRingCat.ofHom a.appTop.hom)
      (CommRingCat.ofHom (RingHom.id Γ(A, ⊤))) := by
    have : IsIso (CommRingCat.ofHom (RingHom.id Γ(Vop.toScheme, ⊤))) := by
      change IsIso (𝟙 (CommRingCat.of Γ(Vop.toScheme, ⊤)))
      infer_instance
    have : IsIso (CommRingCat.ofHom (RingHom.id Γ(A, ⊤))) := by
      change IsIso (𝟙 (CommRingCat.of Γ(A, ⊤)))
      infer_instance
    exact IsPushout.of_horiz_isIso ⟨rfl⟩
  have hθC : ∀ c : Γ(Vop.toScheme, ⊤), θC c = θY ⊤ (zV.appTop c) := fun c => by
    change globalFunctionsMap sf.1.hom ((representedGlobalSectionsEvaluation Vop.toScheme).symm c) = _
    rw [hsfhom]
    exact hgf ((⊤ : (pullback z Vop.ι).Opens).ι ≫ zV) c
  have hθD : ∀ r : Γ(A, ⊤), θD r = θZ (m ⁻¹ᵁ ⊤) ((pullback.fst a zV).appTop r) := fun r => by
    change globalFunctionsMap sqT.1.hom ((representedGlobalSectionsEvaluation A).symm r) = _
    rw [hsqhom]
    exact hgf ((m ⁻¹ᵁ ⊤).ι ≫ pullback.fst a zV) r
  refine bijective_app_of_upper_universal π.left zz p q hC hS hZ hP F hfM V' V (FF.obj ⊤)
    (GG.obj (m ⁻¹ᵁ ⊤)) ⟨Vop.toScheme, inferInstance, ⟨Iso.refl _⟩⟩
    ⟨A, inferInstance, ⟨Iso.refl _⟩⟩ sf sa (tt ⊤) sqT θS θA θC θD a.appTop.hom
    (RingHom.id _) (RingHom.id _) a.appTop.hom hpush h1 (fun r => rfl) h3 (fun r => rfl) ?_ evf hevf
    evq hevq mm hmain
  intro T _ _ g0 g0add g0smul
  let σt : Γ(E', (⊤ : (pullback a zV).Opens)) ≃+
      ((modulePullback _ _ Φ(p, hC, hP)).obj F).val.obj (op (GG.obj (m ⁻¹ᵁ ⊤))) :=
    σ' (m ⁻¹ᵁ ⊤)
  have hσt : ∀ (r : Γ(pullback a zV, ⊤)) (x : Γ(E', (⊤ : (pullback a zV).Opens))),
      σt (r • x) =
        chartRingSection (twoFibreProductStack π.left zz) (GG.obj (m ⁻¹ᵁ ⊤))
          (θZ (m ⁻¹ᵁ ⊤) r) • σt x := fun r x => hσ's (m ⁻¹ᵁ ⊤) r x
  refine HodgeAtoms.existsUnique_semilinear_of_addEquiv (σ ⊤) σt
    (fun (c : Γ(Vop.toScheme, ⊤)) (x : Γ(E, (⊤ : (pullback z Vop.ι).Opens))) =>
      zV.appTop c • x)
    (fun c n => chartRingSection C.X (FF.obj ⊤) (θC c) • n)
    (fun c x => by
      rw [hθC]
      exact hσs ⊤ (zV.appTop c) x)
    (fun (r : Γ(A, ⊤)) (x : Γ(E', (⊤ : (pullback a zV).Opens))) =>
      (pullback.fst a zV).appTop r • x)
    (fun r w => chartRingSection (twoFibreProductStack π.left zz) (GG.obj (m ⁻¹ᵁ ⊤)) (θD r) • w)
    (fun r x => by
      rw [hθD]
      exact hσt _ x)
    (fun c => a.appTop c) (fun x => κ.app ⊤ x)
    (etaleSectionPullbackPub p hC hP F (FF.obj ⊤) (GG.obj (m ⁻¹ᵁ ⊤)) (tt ⊤))
    (fun x => hκs ⊤ x) T (fun r t => r • t)
    (fun g gadd gsmul => existsUnique_appTop_of_affine_baseChange a zV E hE hvan E' κ hκ T g
      gadd gsmul)
    g0 g0add g0smul

end HodgeAtoms.Stack
