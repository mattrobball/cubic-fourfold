module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import StacksFrontier.Cotangent.SheavesOfRings.CotangentComplex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.site_cotangent_acyclicity_transfer
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_dense_subsite_public.schemeEtaleComparison_denseSubsite
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.Smooth
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.StalksTestMaps
import StacksFrontier.AlgebraicGeometry.SheafifyCommRing.Basic
import StacksFrontier.CategoryTheory.Sites.Topos.ToposReplacement
import StacksFrontier.CategoryTheory.Sites.Point.UniverseChange
import StacksFrontier.AlgebraicGeometry.Topologies.Etale.ConstantSheaf
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.RingTheory.RingHom.Etale

/-!
# Vanishing of higher cotangent homology for smooth morphisms over affine schemes

For a smooth morphism `g : V ⟶ U` of schemes with `U` affine, and its induced étale ringed-topos
morphism `φ : (Sh((h_V)_ét), O_V) ⟶ (Sh((h_U)_ét), O_U)`, the StacksFrontier sheaf-level cotangent
complex `L_{O_V / φ⁻¹ O_U}` has vanishing cohomology in every nonzero degree `i ≠ 0`.

The proof works directly on the project's small étale sites `(h_U)_ét` and `(h_V)_ét`:
1. Form the constant sheaf `Λ_U` of `Λ = Γ(h_U)` on `(h_U)_ét` with the canonical map
   `σ_U : Λ_U ⟶ O_U`. On every affine étale chart of `U`, `Λ → O_U(A)` is étale, so `L_{O_U/Λ_U}`
   is acyclic.
2. Pull back along `φ.geometric`: `low = φ⁻¹(σ_U) : φ⁻¹ Λ_U ⟶ φ⁻¹ O_U` is cotangent-acyclic at
   every point of `(h_V)_ét`.
3. Push forward the conservative family of geometric points of `V.smallEtaleTopology` along the
   dense subsite `V.Etale ⥤ (h_V)_ét`.
4. Identify `φ⁻¹ Λ_U ≅ Λ_V` and verify that on every affine étale chart `w : A ⟶ V`, the composite
   `Λ → (φ⁻¹ Λ_U)(A) → O_V(A)` corresponds to `(w ≫ g).appTop.hom : Γ(U, ⊤) →+* Γ(A, ⊤)`, which is
   smooth since `w` is étale and `g` is smooth.
5. Apply local smooth vanishing to `low ≫ φ.structureMap` and tower descent to conclude
   `H^i(L_{O_V / φ⁻¹ O_U}) = 0` for `i ≠ 0`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

private noncomputable def schemeEtaleFullFunctor (S : Scheme.{u}) :
    S.Etale ⥤ AlgebraicSpaceEtaleObject (schemeStack S).toSchPseudofunctor :=
  schemeEtaleComparisonFunctor S ⋙
    inducedFunctor (fun Q : SchemeChartEtaleObjectData (schemeStack S).toSchPseudofunctor => Q.object)

private theorem schemeEtaleFullFunctor_isDenseSubsite (S : Scheme.{u}) :
    (schemeEtaleFullFunctor S).IsDenseSubsite S.smallEtaleTopology
      (etaleTopology (schemeStack S).toSchPseudofunctor) := by
  have : (schemeEtaleComparisonFunctor S).IsDenseSubsite S.smallEtaleTopology
      (schemeObjectSite (schemeStack S).toSchPseudofunctor) :=
    schemeEtaleComparison_denseSubsite S
  have : (inducedFunctor
      (fun Q : SchemeChartEtaleObjectData (schemeStack S).toSchPseudofunctor => Q.object)).IsDenseSubsite
      (schemeObjectSite (schemeStack S).toSchPseudofunctor)
      (etaleTopology (schemeStack S).toSchPseudofunctor) :=
    schemeChartsDense (AlgSpace.ofScheme.obj S)
  exact Stacks.CategoryTheory.Functor.isDenseSubsite_comp S.smallEtaleTopology
    (schemeObjectSite (schemeStack S).toSchPseudofunctor)
    (etaleTopology (schemeStack S).toSchPseudofunctor)
    (schemeEtaleComparisonFunctor S)
    (inducedFunctor (fun Q : SchemeChartEtaleObjectData (schemeStack S).toSchPseudofunctor => Q.object))

private theorem exists_affine_etale_cover (S : Scheme.{u})
    (T : AlgebraicSpaceEtaleObject (schemeStack S).toSchPseudofunctor) :
    ∃ (RP : Presieve T), Sieve.generate RP ∈ etaleTopology (schemeStack S).toSchPseudofunctor T ∧
      ∀ ⦃W : AlgebraicSpaceEtaleObject (schemeStack S).toSchPseudofunctor⦄ (h : W ⟶ T), RP h →
        ∃ (A : Scheme.{u}) (_ : IsAffine A) (a : A ⟶ S) (_ : Etale a), W = schemeEtaleObj S a := by
  let J := etaleTopology (schemeStack S).toSchPseudofunctor
  let F := schemeEtaleFullFunctor S
  have hDense : F.IsDenseSubsite S.smallEtaleTopology J := schemeEtaleFullFunctor_isDenseSubsite S
  let RP : Presieve T := fun W _ =>
    ∃ (A : Scheme.{u}) (_ : IsAffine A) (a : A ⟶ S) (_ : Etale a), W = schemeEtaleObj S a
  refine ⟨RP, ?_, fun W h hh => hh⟩
  have hS₁ : Sieve.coverByImage F T ∈ J T := hDense.isCoverDense.is_cover T
  refine J.transitive hS₁ _ fun W₁ h₁ hh₁ => ?_
  obtain ⟨E, k, g₁, rfl⟩ := hh₁
  have hE : (Sieve.generate RP).pullback g₁ ∈ J (F.obj E) := by
    let RE : Presieve E := fun E' _ => IsAffine E'.left
    have hRE : Sieve.generate RE ∈ S.smallEtaleTopology E := by
      rw [AlgebraicGeometry.Scheme.mem_smallEtaleTopology_iff]
      intro x
      let i := E.left.affineCover.idx x
      let Ai := E.left.affineCover.X i
      let fi : Ai ⟶ E.left := E.left.affineCover.f i
      have : Etale fi := inferInstance
      have : Etale (fi ≫ E.hom) := inferInstance
      let Ei : S.Etale := Scheme.Etale.mk (fi ≫ E.hom)
      let hi : Ei ⟶ E := MorphismProperty.Over.homMk fi rfl
      obtain ⟨y, hy⟩ := E.left.affineCover.covers x
      exact ⟨Ei, hi, y, Sieve.le_generate RE _ hi (inferInstance : IsAffine Ai), hy⟩
    have hPush : (Sieve.generate RE).functorPushforward F ∈ J (F.obj E) :=
      hDense.functorPushforward_mem_iff.mpr hRE
    refine J.superset_covering ?_ hPush
    intro Z u hu
    obtain ⟨E', r, q, hr, rfl⟩ := hu
    obtain ⟨E₀, r₁, r₂, hAff, rfl⟩ := hr
    have hR : RP (F.map r₂ ≫ g₁) := ⟨E₀.left, hAff, E₀.hom, E₀.prop, rfl⟩
    change (Sieve.generate RP).arrows ((q ≫ F.map (r₁ ≫ r₂)) ≫ g₁)
    rw [F.map_comp, Category.assoc, Category.assoc]
    exact ⟨F.obj E₀, q ≫ F.map r₁, F.map r₂ ≫ g₁, hR, by simp [Category.assoc]⟩
  simpa [Sieve.pullback_comp] using J.pullback_stable k hE

private theorem ringHom_etale_of_ringEquiv {R S : Type u} {R' S' : Type (u + 1)}
    [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    {f : R →+* S} {f' : R' →+* S'} (eR : R ≃+* R') (eS : S ≃+* S')
    (hcomm : ∀ r, f' (eR r) = eS (f r)) (hf : f.Etale) : f'.Etale := by
  have heq : f' = eS.toRingHom.comp (f.comp eR.symm.toRingHom) := by
    ext x
    have := hcomm (eR.symm x)
    simpa [RingHom.comp_apply] using this
  rw [heq]
  exact (RingHom.Etale.of_bijective eS.bijective).comp
    (hf.comp (RingHom.Etale.of_bijective eR.symm.bijective))

private theorem ringHom_smooth_of_ringEquiv {R S : Type u} {R' S' : Type (u + 1)}
    [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    {f : R →+* S} {f' : R' →+* S'} (eR : R ≃+* R') (eS : S ≃+* S')
    (hcomm : ∀ r, f' (eR r) = eS (f r)) (hf : f.Smooth) : f'.Smooth := by
  have heq : f' = eS.toRingHom.comp (f.comp eR.symm.toRingHom) := by
    ext x
    have := hcomm (eR.symm x)
    simpa [RingHom.comp_apply] using this
  rw [heq]
  exact ((RingHom.Smooth.of_bijective eR.symm.bijective).comp hf).comp
    (RingHom.Smooth.of_bijective eS.bijective)

private noncomputable def constantToStructurePresheaf (U : Scheme.{u}) :
    (Functor.const (AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor)ᵒᵖ).obj
        (CommRingCat.of (globalFunctions (yoneda.obj U))) ⟶
      structurePresheaf (schemeStack U).toSchPseudofunctor where
  app W := CommRingCat.ofHom (globalFunctionsMap (homOfStrongTrans W.unop.v))
  naturality {W₁ W₂} f := by
    apply CommRingCat.hom_ext
    have hmap : homOfStrongTrans W₂.unop.v = f.unop.φ.hom ≫ homOfStrongTrans W₁.unop.v := by
      ext T x
      exact Pseudofunctor.ofPresheaf.eq_of_hom (f.unop.α T x).hom
    change globalFunctionsMap (homOfStrongTrans W₂.unop.v) =
      (globalFunctionsMap f.unop.φ.hom).comp (globalFunctionsMap (homOfStrongTrans W₁.unop.v))
    rw [hmap, globalFunctionsMap_comp]

private theorem constantToStructurePresheaf_schemeEtaleObj (U : Scheme.{u})
    {A : Scheme.{u}} (w : A ⟶ U) [Etale w] (s : globalFunctions (yoneda.obj U)) :
    ((constantToStructurePresheaf U).app (op (schemeEtaleObj U w))).hom s =
      globalFunctionsMap (yoneda.map w) s := by
  have hv : homOfStrongTrans (schemeEtaleObj U w).v = yoneda.map w := by
    ext T x
    rfl
  change globalFunctionsMap (homOfStrongTrans (schemeEtaleObj U w).v) s = _
  rw [hv]
  rfl

private theorem etalePointsConservativeUlift (V : Scheme.{u}) :
    (ObjectProperty.ofObj (fun s : V =>
      (Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1, u}
        (Stacks.AlgebraicGeometry.Scheme.algClosedPoint V s).toPoint :
          V.smallEtaleTopology.Point.{u + 1}))).IsConservativeFamilyOfPoints := by
  have i0 : Small.{u} V := inferInstance
  have i1 : LocallySmall.{u} V.Etale := inferInstance
  have i2 : HasSheafify V.smallEtaleTopology (Type u) := inferInstance
  have i3 : V.smallEtaleTopology.WEqualsLocallyBijective (Type u) := inferInstance
  have i4 : LocallySmall.{u + 1} V.Etale := inferInstance
  have i5 : HasSheafify V.smallEtaleTopology (Type (u + 1)) :=
    Stacks.AlgebraicGeometry.hasSheafify_type_max.{u, 0} V.smallEtaleTopology
  have h := @Stacks.CategoryTheory.ObjectProperty.IsConservativeFamilyOfPoints.ofObj_ulift.{u + 1, u, u, u + 1, u}
    V.Etale _ V.smallEtaleTopology V i0
    (fun s : V => (Stacks.AlgebraicGeometry.Scheme.algClosedPoint V s).toPoint) i1 i2 i3 i4 i5
    (Stacks.AlgebraicGeometry.GeometricPoint.isConservativeFamilyOfPoints V)
  exact h

/-- For a smooth morphism `g : V ⟶ U` of schemes with `U` affine, the StacksFrontier sheaf-level
cotangent complex of the induced étale ringed-topos morphism `φ : (h_V)_ét ⟶ (h_U)_ét` has
vanishing homology in every nonzero degree `i ≠ 0`. -/
public theorem isZero_homology_stacksCotangentComplex_smooth_affine
    {U V : Scheme.{u}} [IsAffine U] (g : V ⟶ U) [Smooth g]
    (hUdm : IsDeligneMumford (schemeStack U)) (hVdm : IsDeligneMumford (schemeStack V))
    (i : ℤ) (hi : i ≠ 0) :
    IsZero ((Stacks.CategoryTheory.Sheaf.cotangentComplex.{u + 1, u + 1, u + 1}
      (etaleTopology (schemeStack V).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap g) hUdm hVdm).structureMap).homology i) := by
  let YU := (schemeStack U).toSchPseudofunctor
  let YV := (schemeStack V).toSchPseudofunctor
  let JU := etaleTopology YU
  let JV := etaleTopology YV
  have : HasSheafify JU CommRingCat.{u + 1} :=
    Stacks.SheafifyCommRing.hasSheafifyCommRingCat.{u + 1, u + 1, u + 1} JU
  have : HasWeakSheafify JU CommRingCat.{u + 1} :=
    CategoryTheory.instHasWeakSheafifyOfHasSheafify JU CommRingCat.{u + 1}
  have : HasSheafify JV CommRingCat.{u + 1} :=
    Stacks.SheafifyCommRing.hasSheafifyCommRingCat.{u + 1, u + 1, u + 1} JV
  have : HasWeakSheafify JV CommRingCat.{u + 1} :=
    CategoryTheory.instHasWeakSheafifyOfHasSheafify JV CommRingCat.{u + 1}
  let φ := inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap g) hUdm hVdm
  let Λ : CommRingCat.{u + 1} := CommRingCat.of (globalFunctions (yoneda.obj U))
  let cU := (Functor.const (AlgebraicSpaceEtaleObject YU)ᵒᵖ).obj Λ
  let cV := (Functor.const (AlgebraicSpaceEtaleObject YV)ᵒᵖ).obj Λ
  let ΛU : Sheaf JU CommRingCat.{u + 1} := (presheafToSheaf JU CommRingCat.{u + 1}).obj cU
  let ΛV : Sheaf JV CommRingCat.{u + 1} := (presheafToSheaf JV CommRingCat.{u + 1}).obj cV
  let σU : ΛU ⟶ structureSheafCommRing YU :=
    (presheafToSheaf JU CommRingCat.{u + 1}).map (constantToStructurePresheaf U)
  -- Step 1: `L_{O_U / Λ_U}` is acyclic because `σU` is locally étale on affine étale charts of `U`.
  have hAcycU : (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u + 1, u + 1, u + 1} JU σU).Acyclic := by
    refine acyclic_cotangentComplex_of_locally_etale JU σU (toSheafify JU cU)
      (GrothendieckTopology.W_toSheafify JU cU) fun T => ?_
    obtain ⟨RP, hRP, hChart⟩ := exists_affine_etale_cover U T
    refine ⟨RP, hRP, fun W h hh => ?_⟩
    obtain ⟨A, hAff, w, hEt, rfl⟩ := hChart h hh
    have hAppTopEt : w.appTop.hom.Etale := HasRingHomProperty.appTop @Etale w hEt
    refine ringHom_etale_of_ringEquiv
      (representedGlobalSectionsEvaluation U).symm (schemeEtaleRingEquiv U w) ?_ hAppTopEt
    intro r
    have hnat : (σU.hom.app (op (schemeEtaleObj U w))).hom
        (((toSheafify JU cU).app (op (schemeEtaleObj U w))).hom
          ((representedGlobalSectionsEvaluation U).symm r)) =
        ((toSheafify JU (structurePresheaf YU)).app (op (schemeEtaleObj U w))).hom
          (((constantToStructurePresheaf U).app (op (schemeEtaleObj U w))).hom
            ((representedGlobalSectionsEvaluation U).symm r)) :=
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (toSheafify_naturality JU (constantToStructurePresheaf U))
          (op (schemeEtaleObj U w)))
        ((representedGlobalSectionsEvaluation U).symm r)).symm
    change ((σU.hom.app (op (schemeEtaleObj U w))).hom
        (((toSheafify JU cU).app (op (schemeEtaleObj U w))).hom
          ((representedGlobalSectionsEvaluation U).symm r))) = _
    rw [hnat, constantToStructurePresheaf_schemeEtaleObj,
      representedGlobalSectionsEvaluation_transport, ← schemeEtaleRingEquiv_apply]
  -- Step 2: Conservative family of points on `JV` via the dense subsite `V.Etale ⥤ (h_V)_ét`.
  have : (schemeEtaleFullFunctor V).IsDenseSubsite V.smallEtaleTopology JV :=
    schemeEtaleFullFunctor_isDenseSubsite V
  let pts1 : V → V.smallEtaleTopology.Point.{u + 1} :=
    fun s => Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1, u}
      (Stacks.AlgebraicGeometry.Scheme.algClosedPoint V s).toPoint
  have hP1 : (ObjectProperty.ofObj pts1).IsConservativeFamilyOfPoints :=
    etalePointsConservativeUlift V
  let ptsV : V → JV.Point.{u + 1} := fun s => (pts1 s).map (schemeEtaleFullFunctor V) JV
  have hPV : (ObjectProperty.ofObj ptsV).IsConservativeFamilyOfPoints :=
    isConservativeFamilyOfPoints_denseSubsite (schemeEtaleFullFunctor V) pts1 hP1
  -- Step 3: Pull back `σU` along `φ.geometric`; `low` is cotangent-acyclic at every point of `JV`.
  let low : (Sheaf.ringedInverseImage φ.geometric).obj ΛU ⟶
      (Sheaf.ringedInverseImage φ.geometric).obj (structureSheafCommRing YU) :=
    (Sheaf.ringedInverseImage φ.geometric).map σU
  have hLowAcyc : ∀ Φ : JV.Point.{u + 1}, ObjectProperty.ofObj ptsV Φ →
      Stacks.CategoryTheory.Sheaf.IsCotangentAcyclicAt.{u + 1, u + 1, u + 1} low Φ :=
    fun Φ _ => isCotangentAcyclicAt_ringedInverseImage_of_acyclic φ.geometric σU hAcycU Φ
  -- Step 4: Identify `φ⁻¹ Λ_U ≅ Λ_V` and prove `H^i(L_{O_V / φ⁻¹ Λ_U}) = 0` by local smoothness.
  let eΛ : (Sheaf.ringedInverseImage φ.geometric).obj ΛU ≅ ΛV :=
    constantRingPullbackIso φ.geometric Λ hPV
  let aV : cV ⟶ ((Sheaf.ringedInverseImage φ.geometric).obj ΛU).obj :=
    toSheafify JV cV ≫ eΛ.inv.hom
  have haV : JV.W aV :=
    JV.W.comp_mem _ _ (GrothendieckTopology.W_toSheafify JV cV)
      ((GrothendieckTopology.W_sheafToPresheaf_map_iff_isIso (J := JV) eΛ.inv).2 inferInstance)
  have hCompZero : IsZero ((Stacks.CategoryTheory.Sheaf.cotangentComplex.{u + 1, u + 1, u + 1}
      JV (low ≫ φ.structureMap)).homology i) := by
    refine isZero_homology_cotangentComplex_of_locally_smooth JV (low ≫ φ.structureMap) aV haV
      (fun T => ?_) i hi
    obtain ⟨RP, hRP, hChart⟩ := exists_affine_etale_cover V T
    refine ⟨RP, hRP, fun W h hh => ?_⟩
    obtain ⟨A, hAff, w, hEt, rfl⟩ := hChart h hh
    have : Smooth (w ≫ g) := inferInstance
    have hAppTopSm : (w ≫ g).appTop.hom.Smooth := HasRingHomProperty.appTop @Smooth (w ≫ g) inferInstance
    refine ringHom_smooth_of_ringEquiv
      (representedGlobalSectionsEvaluation U).symm (schemeEtaleRingEquiv V w) ?_ hAppTopSm
    intro r
    let s : Λ := (representedGlobalSectionsEvaluation U).symm r
    let ψ : ΛV ⟶ structureSheafCommRing YV := eΛ.inv ≫ low ≫ φ.structureMap
    have heψ : eΛ.hom ≫ ψ = low ≫ φ.structureMap := by
      simp [ψ]
    let Uid : AlgebraicSpaceEtaleObject YU := schemeEtaleObj U (𝟙 U)
    let tDef : (sectionPairFunctor (HodgeAtoms.schemeStackMap g) hUdm hVdm).obj Uid ⟶
        ⊤_ (Sheaf JV (Type (u + 1))) :=
      Limits.terminal.from _
    have hTrans := constantRingPullbackIso_transpose_forget φ.geometric Λ hPV ψ (op Uid) s tDef
    rw [heψ] at hTrans
    -- Evaluate LHS of `hTrans` using `structureSheafRingMap_toSheafify_app`.
    have hAdjL : (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv _ _
        (low ≫ φ.structureMap) = σU ≫ structureSheafRingMap (HodgeAtoms.schemeStackMap g) hUdm hVdm := by
      rw [Adjunction.homEquiv_naturality_left]
      congr 1
      dsimp only [φ, inducedEtaleRingedToposMorphism]
      exact (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv _ _
        |>.apply_symm_apply _
    have hLHS : ((sheafCompose JU (forget CommRingCat.{u + 1})).map
        ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv _ _
          (low ≫ φ.structureMap))).hom.app (op Uid)
        (((toSheafify JU cU).app (op Uid)).hom s) =
        sectionwiseValue (HodgeAtoms.schemeStackMap g) hUdm hVdm Uid s := by
      rw [hAdjL]
      have hnat : (σU.hom.app (op Uid)).hom (((toSheafify JU cU).app (op Uid)).hom s) =
          ((toSheafify JU (structurePresheaf YU)).app (op Uid)).hom
            (((constantToStructurePresheaf U).app (op Uid)).hom s) :=
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (toSheafify_naturality JU (constantToStructurePresheaf U))
            (op Uid)) s).symm
      have hconst : ((constantToStructurePresheaf U).app (op Uid)).hom s = s := by
        rw [constantToStructurePresheaf_schemeEtaleObj]
        change globalFunctionsMap (yoneda.map (𝟙 U)) s = s
        rw [CategoryTheory.Functor.map_id]
        exact congrFun (congrArg DFunLike.coe (globalFunctionsMap_id (yoneda.obj U))) s
      change ((structureSheafRingMap (HodgeAtoms.schemeStackMap g) hUdm hVdm).hom.app (op Uid)).hom
          (((σU.hom.app (op Uid)).hom (((toSheafify JU cU).app (op Uid)).hom s))) = _
      refine (congrArg (fun x => ((structureSheafRingMap (HodgeAtoms.schemeStackMap g) hUdm
        hVdm).hom.app (op Uid)).hom x) hnat).trans ?_
      refine Eq.trans (congrArg (fun x => ((structureSheafRingMap (HodgeAtoms.schemeStackMap g)
        hUdm hVdm).hom.app (op Uid)).hom
          (((toSheafify JU (structurePresheaf YU)).app (op Uid)).hom x)) hconst) ?_
      exact structureSheafRingMap_toSheafify_app (HodgeAtoms.schemeStackMap g) hUdm hVdm Uid s
    -- Evaluate RHS of `hTrans` using `inducedEtaleGeometricMorphism_R_map_app`.
    have hRHS : (φ.geometric.R.map
        (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom JV Λ s ≫
          (sheafCompose JV (forget CommRingCat.{u + 1})).map ψ)).hom.app (op Uid) tDef =
        tDef ≫ (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom JV Λ s ≫
          (sheafCompose JV (forget CommRingCat.{u + 1})).map ψ) :=
      inducedEtaleGeometricMorphism_R_map_app (HodgeAtoms.schemeStackMap g) hUdm hVdm _ Uid tDef
    have hEqMorph :
        sectionwiseValue (HodgeAtoms.schemeStackMap g) hUdm hVdm Uid s =
        tDef ≫ (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom JV Λ s ≫
          (sheafCompose JV (forget CommRingCat.{u + 1})).map ψ) :=
      hLHS.symm.trans (hTrans.trans hRHS)
    -- Construct the canonical section pair `p_w` at `schemeEtaleObj V w` over `Uid`.
    have h2eq : Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (w ≫ g)).hom) Uid.v =
        Pseudofunctor.StrongTrans.vcomp (schemeEtaleObj V w).v (HodgeAtoms.schemeStackMap g) := by
      apply strongTrans_ofPresheaf_ext
      intro T x
      change (x.down.as ≫ (w ≫ g)) ≫ 𝟙 U = (x.down.as ≫ w) ≫ g
      first
        | (simp; done)
        | rfl
        | (simp only [Category.comp_id]; exact (Category.assoc _ _ _).symm)
    let pw : ((sectionPairFunctor (HodgeAtoms.schemeStackMap g) hUdm hVdm).obj Uid).obj.obj
        (op (schemeEtaleObj V w)) :=
      ⟨AlgSpace.ofScheme.map (w ≫ g),
        @eqToIso ((ofAlgSpace (schemeEtaleObj V w).V).toSchPseudofunctor ⟶
            (schemeStack U).toSchPseudofunctor)
          (Pseudofunctor.StrongTrans.homCategory
            (F := (ofAlgSpace (schemeEtaleObj V w).V).toSchPseudofunctor)
            (G := (schemeStack U).toSchPseudofunctor)) _ _ h2eq⟩
    have hEval := congrArg (fun m => m.hom.app (op (schemeEtaleObj V w)) pw) hEqMorph
    have hEvalR : (tDef ≫ (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom JV Λ s ≫
        (sheafCompose JV (forget CommRingCat.{u + 1})).map ψ)).hom.app
        (op (schemeEtaleObj V w)) pw =
        ((aV ≫ (low ≫ φ.structureMap).hom).app (op (schemeEtaleObj V w))).hom s := by
      change (ψ.hom.app (op (schemeEtaleObj V w))).hom
          (Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom JV Λ
            (op (schemeEtaleObj V w)) s) = _
      rw [Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom_apply]
      rfl
    have hEvalL : (sectionwiseValue (HodgeAtoms.schemeStackMap g) hUdm hVdm Uid s).hom.app
        (op (schemeEtaleObj V w)) pw =
        schemeEtaleRingEquiv V w ((w ≫ g).appTop.hom r) := by
      rw [schemeEtaleRingEquiv_apply, ← representedGlobalSectionsEvaluation_transport U A (w ≫ g) r]
      rfl
    exact hEvalR.symm.trans (hEval.symm.trans hEvalL)
  -- Step 5: Tower descent yields `H^i(L_{O_V / φ⁻¹ O_U}) = 0`.
  exact isZero_homology_cotangentComplex_of_tower_acyclic JV low φ.structureMap hPV hLowAcyc i hCompZero

end HodgeAtoms.Stack
