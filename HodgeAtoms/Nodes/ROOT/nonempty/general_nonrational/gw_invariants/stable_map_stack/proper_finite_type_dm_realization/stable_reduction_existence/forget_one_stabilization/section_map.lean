module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveCompletionChern.MulTMono
import Hironaka.Algebra.SymmetricAlgebra.Away
import Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.invertible_sheaf_projective_bundle_pi_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  HomogeneousLocalization SymmetricAlgebra Opposite TopologicalSpace

namespace HodgeAtoms

/-- A morphism `f` that reads `Spec k` followed by an open immersion `τ` on an affine open `V`
pulls the function `q` of the chart back to `k q`. -/
private theorem appLE_of_fromSpec_comp {X P : Scheme.{u}} (f : X ⟶ P) {V : X.Opens}
    (hV : IsAffineOpen V) {A : CommRingCat.{u}} (τ : Spec A ⟶ P) [IsOpenImmersion τ]
    (k : A ⟶ Γ(X, V)) (h : hV.fromSpec ≫ f = Spec.map k ≫ τ) (e : V ≤ f ⁻¹ᵁ τ ''ᵁ ⊤) (q : A) :
    f.appLE (τ ''ᵁ ⊤) V e ((τ.appIso ⊤).inv ((Scheme.ΓSpecIso A).inv q)) = k q := by
  have h1 : (Scheme.ΓSpecIso A).inv ≫ (τ.appIso ⊤).inv ≫ f.appLE (τ ''ᵁ ⊤) V e = k := by
    have e₁ : (⊤ : (Spec Γ(X, V)).Opens) ≤ hV.fromSpec ⁻¹ᵁ V := hV.fromSpec_preimage_self.ge
    have e₂ : hV.fromSpec.appLE V ⊤ e₁ = (Scheme.ΓSpecIso Γ(X, V)).inv := by
      rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
      convert Category.comp_id _
      exact (Spec Γ(X, V)).presheaf.map_id _
    have e₃ : f.appLE (τ ''ᵁ ⊤) V e ≫ hV.fromSpec.appLE V ⊤ e₁ =
        (Spec.map k ≫ τ).appLE (τ ''ᵁ ⊤) ⊤ (by rw [← h]; exact (hV.fromSpec.preimage_mono e).trans' e₁) := by
      rw [Scheme.Hom.appLE_comp_appLE]
      simp only [h]
    rw [← cancel_mono (Scheme.ΓSpecIso Γ(X, V)).inv, ← e₂, Category.assoc, Category.assoc, e₃,
      Scheme.Hom.comp_appLE, Scheme.Hom.appIso_inv_app_assoc, e₂]
    erw [Scheme.Hom.map_appLE]
    exact (Scheme.ΓSpecIso_inv_naturality k).symm
  exact ConcreteCategory.congr_hom h1 q

/-- In the chart `(Sym N)_(a)`, a relation `c • b = d • a` in `N` says `c · (b / a) = d`. -/
private theorem toAway_mul_ratio {B N : Type u} [CommRing B] [AddCommGroup N] [Module B N]
    (s : SymmetricAlgebra B N) (hs : s ∈ grading B N 1) (t : SymmetricAlgebra B N)
    (ht : t ∈ grading B N (1 • 1)) (c d : B)
    (h : algebraMap B (SymmetricAlgebra B N) c * t = algebraMap B (SymmetricAlgebra B N) d * s) :
    toAway s c * Away.mk (grading B N) hs 1 t ht = toAway s d := by
  have hc : ∀ c : B, (toAway s c).val =
      algebraMap (SymmetricAlgebra B N) (Localization.Away s)
        (algebraMap B (SymmetricAlgebra B N) c) := fun c => by
    rw [← Localization.mk_one_eq_algebraMap]
    rfl
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, Away.val_mk, hc, hc, Localization.mk_eq_mk',
    IsLocalization.mul_mk'_eq_mk'_of_mul, h]
  exact IsLocalization.mk'_eq_iff_eq_mul.2 (by simp [map_mul, pow_one])

/-- The chart of the map to `P(π_* L)` over an affine open `V` of the source. -/
private theorem sectionMap_chart {C S : Scheme.{u}} (π : C ⟶ S) (L : InvertibleSheaf C)
    [((Scheme.Modules.pushforward π).obj L.obj).IsQuasicoherent]
    [Epi ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj)]
    [IsIso L.obj.projectiveBundleπ]
    (U : S.affineOpens) (V : C.Opens) (hV : IsAffineOpen V) (hVU : V ≤ π ⁻¹ᵁ (U : S.Opens)) :
    ∃ (m : Γ((Scheme.Modules.pushforward π).obj L.obj, (U : S.Opens)) →ₛₗ[
          (C.presheaf.map (homOfLE hVU).op).hom.comp (π.app (U : S.Opens)).hom] Γ(L.obj, V))
      (hm : Submodule.span Γ(C, V) (Set.range m) = ⊤)
      (σ : V.toScheme ⟶ affineProjectiveBundle Γ(C, V) Γ(L.obj, V)),
      (∀ x : Γ(L.obj, π ⁻¹ᵁ (U : S.Opens)), m x = L.obj.presheaf.map (homOfLE hVU).op x) ∧
      σ ≫ affineProjectiveBundle.π Γ(C, V) Γ(L.obj, V) = hV.isoSpec.hom ∧
      V.ι ≫ inv L.obj.projectiveBundleπ ≫
          Scheme.Modules.projectiveBundleMap π ((Scheme.Modules.pushforward π).obj L.obj) L.obj
            ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj) =
        σ ≫ affineProjectiveBundle.mapHom
            (CommRingCat.ofHom ((C.presheaf.map (homOfLE hVU).op).hom.comp (π.app (U : S.Opens)).hom))
            m hm ≫
          colimit.ι (projectiveBundleGluingData ((Scheme.Modules.pushforward π).obj L.obj)).functor U := by
  let E := (Scheme.Modules.pushforward π).obj L.obj
  let φ := (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj
  obtain ⟨m, hm, hspan, hchart⟩ :=
    Scheme.Modules.projectiveBundleMap_chart π E L.obj φ U ⟨V, hV⟩ hVU
  let a : affineProjectiveBundle Γ(C, V) Γ(L.obj, V) ⟶ V.toScheme :=
    affineProjectiveBundle.π Γ(C, V) Γ(L.obj, V) ≫ hV.isoSpec.inv
  let ι' : affineProjectiveBundle Γ(C, V) Γ(L.obj, V) ⟶ L.obj.projectiveBundle :=
    colimit.ι (projectiveBundleGluingData L.obj).functor ⟨V, hV⟩
  have hp : IsPullback a ι' V.ι L.obj.projectiveBundleπ :=
    (projectiveBundleGluingData L.obj).isPullback_natTrans_ι_toBase ⟨V, hV⟩
  have : IsIso a := hp.isIso_fst_of_isIso
  let σ : V.toScheme ⟶ affineProjectiveBundle Γ(C, V) Γ(L.obj, V) := inv a
  have hσ1 : σ ≫ affineProjectiveBundle.π Γ(C, V) Γ(L.obj, V) = hV.isoSpec.hom := by
    have h1 : σ ≫ affineProjectiveBundle.π Γ(C, V) Γ(L.obj, V) ≫ hV.isoSpec.inv = 𝟙 _ :=
      IsIso.inv_hom_id a
    rw [← Category.assoc, Iso.comp_inv_eq, Category.id_comp] at h1
    exact h1
  have hσ2 : σ ≫ ι' = V.ι ≫ inv L.obj.projectiveBundleπ := by
    rw [IsIso.eq_comp_inv, Category.assoc, ← hp.w]
    exact IsIso.inv_hom_id_assoc a _
  refine ⟨m, hspan, σ, fun x => ?_, hσ1, ?_⟩
  · refine (hm x).trans ?_
    refine (congrArg (φ.app V) (Scheme.Hom.pullbackSectionsLE_apply π E (U : S.Opens) V hVU x)).trans ?_
    have h1 := ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE hVU).op)
      (π.pullbackSections E (U : S.Opens) x)
    refine h1.trans ?_
    have h2 := (Scheme.Modules.pullbackPushforwardAdjunction π).right_triangle_components L.obj
    have h3 := ConcreteCategory.congr_hom
      (congrArg (fun α => Scheme.Modules.Hom.app α (U : S.Opens)) h2) x
    refine congrArg (L.obj.presheaf.map (homOfLE hVU).op) ?_
    exact (congrArg (φ.app (π ⁻¹ᵁ (U : S.Opens)))
      (Scheme.Hom.pullbackSections_apply π E (U : S.Opens) x)).trans h3
  · rw [← Category.assoc, ← hσ2, Category.assoc]
    exact congrArg (σ ≫ ·) hchart

/-- **The map to `P(π_* L)`.** If `π^* π_* L → L` is onto, the sections of the invertible sheaf `L`
define an `S`-morphism `j : C → P(π_* L)`. Over an affine open `U` of `S`, each section `x` of `L`
over `π⁻¹ U` has a standard affine open `W x` of `P(π_* L)` with functions `t x y = y / x`. The
preimage of `W x` is the locus where `x` does not vanish, and there `j^* (y / x) • x = y`. -/
@[blueprint "HodgeAtoms.exists_sectionMap"]
theorem exists_sectionMap {C S : Scheme.{u}} (π : C ⟶ S) (L : InvertibleSheaf C)
    [((Scheme.Modules.pushforward π).obj L.obj).IsQuasicoherent]
    [Epi ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj)] :
    ∃ j : C ⟶ ((Scheme.Modules.pushforward π).obj L.obj).projectiveBundle,
      j ≫ ((Scheme.Modules.pushforward π).obj L.obj).projectiveBundleπ = π ∧
      ∀ U : S.affineOpens,
        ∃ (W : Γ((Scheme.Modules.pushforward π).obj L.obj, (U : S.Opens)) →
              ((Scheme.Modules.pushforward π).obj L.obj).projectiveBundle.Opens)
          (t : ∀ x, Γ((Scheme.Modules.pushforward π).obj L.obj, (U : S.Opens)) →
              Γ(((Scheme.Modules.pushforward π).obj L.obj).projectiveBundle, W x)),
          (∀ x, IsAffineOpen (W x)) ∧
          ⨆ x, W x = ((Scheme.Modules.pushforward π).obj L.obj).projectiveBundleπ ⁻¹ᵁ (U : S.Opens) ∧
          (∀ x (V : C.Opens), IsAffineOpen V → ∀ (hV : V ≤ π ⁻¹ᵁ (U : S.Opens)) (e : Γ(L.obj, V)),
              Function.Bijective (fun c : Γ(C, V) => c • e) → ∀ f : Γ(C, V),
              L.obj.presheaf.map (homOfLE hV).op x = f • e → V ⊓ j ⁻¹ᵁ W x = C.basicOpen f) ∧
          (∀ x y (Z : C.Opens) (hZ : Z ≤ j ⁻¹ᵁ W x) (hZU : Z ≤ π ⁻¹ᵁ (U : S.Opens)),
              j.appLE (W x) Z hZ (t x y) • L.obj.presheaf.map (homOfLE hZU).op x =
                L.obj.presheaf.map (homOfLE hZU).op y) := by
  have : IsIso L.obj.projectiveBundleπ := invertibleSheaf_projectiveBundleπ_isIso L
  let E := (Scheme.Modules.pushforward π).obj L.obj
  let j : C ⟶ E.projectiveBundle := inv L.obj.projectiveBundleπ ≫
    Scheme.Modules.projectiveBundleMap π E L.obj
      ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj)
  have hj : j ≫ E.projectiveBundleπ = π := by
    simp only [j, Category.assoc,
      Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ, IsIso.inv_hom_id_assoc]
  refine ⟨j, hj, fun U => ?_⟩
  let ιU : affineProjectiveBundle Γ(S, (U : S.Opens)) Γ(E, (U : S.Opens)) ⟶ E.projectiveBundle :=
    colimit.ι (projectiveBundleGluingData E).functor U
  have hιU : IsOpenImmersion ιU :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      ((projectiveBundleGluingData E).isPullback_natTrans_ι_toBase U)
      (inferInstanceAs (IsOpenImmersion (U : S.Opens).ι))
  have hrange : ιU ''ᵁ ⊤ = E.projectiveBundleπ ⁻¹ᵁ (U : S.Opens) := by
    have hp := ((projectiveBundleGluingData E).isPullback_natTrans_ι_toBase U).flip
    have h1 : hp.isoPullback.hom ≫ pullback.fst (projectiveBundleGluingData E).toBase
        (U : S.Opens).ι = ιU := hp.isoPullback_hom_fst
    rw [Scheme.Hom.image_top_eq_opensRange]
    apply TopologicalSpace.Opens.ext
    change Set.range ιU =
      (projectiveBundleGluingData E).toBase ⁻¹' ((U : S.Opens) : Set S)
    have h2 : Set.range ιU = Set.range (pullback.fst (projectiveBundleGluingData E).toBase
        (U : S.Opens).ι) := by
      rw [← h1]
      apply Set.Subset.antisymm
      · rintro _ ⟨y, rfl⟩
        exact ⟨hp.isoPullback.hom y, rfl⟩
      · rintro _ ⟨y, rfl⟩
        refine ⟨hp.isoPullback.inv y, ?_⟩
        change (hp.isoPullback.inv ≫ hp.isoPullback.hom ≫
          pullback.fst (projectiveBundleGluingData E).toBase (U : S.Opens).ι) y = _
        exact congrArg (fun k : pullback (projectiveBundleGluingData E).toBase (U : S.Opens).ι ⟶
          (projectiveBundleGluingData E).glued => k y) (hp.isoPullback.inv_hom_id_assoc _)
    rw [h2, Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
  let τ : ∀ x : Γ(E, (U : S.Opens)),
      Spec (.of (Away (grading Γ(S, (U : S.Opens)) Γ(E, (U : S.Opens))) (ι _ _ x))) ⟶
        E.projectiveBundle := fun x =>
    Proj.awayι (grading Γ(S, (U : S.Opens)) Γ(E, (U : S.Opens))) (ι _ _ x)
      (ι_mem_grading_one x) one_pos ≫ ιU
  have hτ : ∀ x, IsOpenImmersion (τ x) := fun x => by
    change IsOpenImmersion (Proj.awayι (grading Γ(S, (U : S.Opens)) Γ(E, (U : S.Opens))) (ι _ _ x)
      (ι_mem_grading_one x) one_pos ≫ ιU)
    infer_instance
  let q : ∀ x y : Γ(E, (U : S.Opens)),
      Away (grading Γ(S, (U : S.Opens)) Γ(E, (U : S.Opens))) (ι _ _ x) := fun x y =>
    Away.mk _ (ι_mem_grading_one x) 1 (ι _ _ y) (by simpa using ι_mem_grading_one y)
  have hτW : ∀ x, τ x ''ᵁ ⊤ = ιU ''ᵁ Proj.basicOpen _ (ι _ _ x) := fun x => by
    rw [← Proj.opensRange_awayι (grading Γ(S, (U : S.Opens)) Γ(E, (U : S.Opens))) (ι _ _ x)
      (ι_mem_grading_one x) one_pos, ← Scheme.Hom.image_top_eq_opensRange,
      ← Scheme.Hom.comp_image]
  have hpre : ∀ (V : C.Opens) (hVU : V ≤ π ⁻¹ᵁ (U : S.Opens))
      (m : Γ(E, (U : S.Opens)) →ₛₗ[
        (C.presheaf.map (homOfLE hVU).op).hom.comp (π.app (U : S.Opens)).hom] Γ(L.obj, V))
      (hm : Submodule.span Γ(C, V) (Set.range m) = ⊤)
      (σ : V.toScheme ⟶ affineProjectiveBundle Γ(C, V) Γ(L.obj, V)),
      V.ι ≫ j = σ ≫ affineProjectiveBundle.mapHom
          (CommRingCat.ofHom ((C.presheaf.map (homOfLE hVU).op).hom.comp (π.app (U : S.Opens)).hom))
          m hm ≫ ιU →
      ∀ x, (V.ι ≫ j) ⁻¹ᵁ (τ x ''ᵁ ⊤) = σ ⁻¹ᵁ Proj.basicOpen _ (ι _ _ (m x)) := by
    intro V hVU m hm σ hchart x
    rw [hchart, hτW, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
      Scheme.Hom.preimage_image_eq]
    congr 1
    rw [← gradedMap_ι
      ((C.presheaf.map (homOfLE hVU).op).hom.comp (π.app (U : S.Opens)).hom) m x]
    rfl
  refine ⟨fun x => τ x ''ᵁ ⊤, fun x y => ((τ x).appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (q x y)),
    ?_, ?_, ?_, ?_⟩
  · intro x
    exact (isAffineOpen_top _).image_of_isOpenImmersion (τ x)
  · simp only [hτW]
    rw [← Scheme.Hom.image_iSup, Proj.iSup_basicOpen_eq_top _ _ irrelevant_le_span_ι, hrange]
  · intro x V hV hVU e he f hf
    obtain ⟨m, hm, σ, hmx, hσ, hchart⟩ := sectionMap_chart π L U V hV hVU
    have hchart' : V.ι ≫ j = σ ≫ affineProjectiveBundle.mapHom
        (CommRingCat.ofHom ((C.presheaf.map (homOfLE hVU).op).hom.comp (π.app (U : S.Opens)).hom))
        m hm ≫ ιU := hchart
    have hpre' := hpre V hVU m hm σ hchart' x
    have hD : Proj.basicOpen (grading Γ(C, V) Γ(L.obj, V)) (ι _ _ (m x)) =
        affineProjectiveBundle.π Γ(C, V) Γ(L.obj, V) ⁻¹ᵁ PrimeSpectrum.basicOpen f := by
      have hmul : ι Γ(C, V) Γ(L.obj, V) (m x) =
          algebraMap Γ(C, V) (SymmetricAlgebra Γ(C, V) Γ(L.obj, V)) f * ι _ _ e := by
        rw [hmx, hf, map_smul, Algebra.smul_def]
      have hetop : Proj.basicOpen (grading Γ(C, V) Γ(L.obj, V)) (ι _ _ e) = ⊤ := by
        have h1 : ⨆ _ : Unit, Proj.basicOpen (grading Γ(C, V) Γ(L.obj, V)) (ι _ _ e) = ⊤ := by
          refine Proj.iSup_basicOpen_eq_top _ _ (irrelevant_le_span_ι.trans
            (Ideal.span_le.mpr ?_))
          rintro _ ⟨n, rfl⟩
          obtain ⟨c, rfl⟩ := he.2 n
          rw [map_smul, Algebra.smul_def]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(), rfl⟩)
        rwa [iSup_const] at h1
      rw [hmul, Proj.basicOpen_mul, hetop, inf_top_eq]
      exact (Proj.toSpecZero_preimage_basicOpen _ (gradingZeroEquiv _ _ f)).symm
    have hfinal : (V.ι ≫ j) ⁻¹ᵁ (τ x ''ᵁ ⊤) = V.ι ⁻¹ᵁ C.basicOpen f := by
      rw [hpre', hD]
      change (σ ≫ affineProjectiveBundle.π Γ(C, V) Γ(L.obj, V)) ⁻¹ᵁ PrimeSpectrum.basicOpen f = _
      rw [hσ, hV.isoSpec_hom]
      exact Scheme.Opens.toSpecΓ_preimage_basicOpen _ _
    have h1 := congrArg (fun Y => V.ι ''ᵁ Y) hfinal
    simp only [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι] at h1
    rw [h1]
    exact inf_eq_right.2 (C.basicOpen_le f)
  · intro x y Z hZ hZU
    have hloc : ∀ z : Z, ∃ (V : C.Opens) (hVZ : V ≤ Z), (z : C) ∈ V ∧ IsAffineOpen V ∧
        ∃ e : Γ(L.obj, V), Function.Bijective (fun c : Γ(C, V) => c • e) := by
      intro z
      obtain ⟨W₀, hz₀, a, ha⟩ := Stacks.Divisors.exists_bijective_smul_of_isInvertible L.obj
        (BlowupCoefficientRings.invertibleSheafStacksIsInvertible L) (z : C)
      obtain ⟨V, hV, hzV, hVle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 C.isBasis_affineOpens
        (show (z : C) ∈ Z ⊓ W₀ from ⟨z.2, hz₀⟩)
      exact ⟨V, hVle.trans inf_le_left, hzV, hV, _, ha V (hVle.trans inf_le_right)⟩
    choose V hVZ hzV hV e he using hloc
    have hlocal : ∀ z : Z,
        j.appLE (τ x ''ᵁ ⊤) (V z) ((hVZ z).trans hZ)
            (((τ x).appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (q x y))) •
          L.obj.presheaf.map (homOfLE ((hVZ z).trans hZU)).op x =
            L.obj.presheaf.map (homOfLE ((hVZ z).trans hZU)).op y := by
      intro z
      have hVU : V z ≤ π ⁻¹ᵁ (U : S.Opens) := (hVZ z).trans hZU
      obtain ⟨m, hm, σ, hmx, hσ, hchart⟩ := sectionMap_chart π L U (V z) (hV z) hVU
      let g := hironakaGradedMap
        ((C.presheaf.map (homOfLE hVU).op).hom.comp (π.app (U : S.Opens)).hom) m
      have hgx : g (ι _ _ x) = ι _ _ (m x) := gradedMap_ι _ _ x
      have hgy : g (ι _ _ y) = ι _ _ (m y) := gradedMap_ι _ _ y
      have hsx : g (ι _ _ x) ∈ grading Γ(C, V z) Γ(L.obj, V z) 1 := g.map_mem (ι_mem_grading_one x)
      -- the point of `V z` lands in the chart `D₊(a)`
      have hrng : Set.range σ ⊆
          Set.range (Proj.awayι (grading Γ(C, V z) Γ(L.obj, V z)) (g (ι _ _ x)) hsx one_pos) := by
        have htop : (V z).ι ≫ j = σ ≫ affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((C.presheaf.map (homOfLE hVU).op).hom.comp (π.app (U : S.Opens)).hom))
            m hm ≫ ιU := hchart
        have h1 := hpre (V z) hVU m hm σ htop x
        have h2 : ((V z).ι ≫ j) ⁻¹ᵁ (τ x ''ᵁ ⊤) = ⊤ := by
          rw [eq_top_iff]
          intro v _
          exact (hVZ z).trans hZ v.2
        rw [h2, ← hgx] at h1
        rintro _ ⟨v, rfl⟩
        rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
        have hv : v ∈ σ ⁻¹ᵁ Proj.basicOpen (grading Γ(C, V z) Γ(L.obj, V z)) (g (ι _ _ x)) := by
          rw [← h1]; trivial
        exact hv
      let h := IsOpenImmersion.lift
        (Proj.awayι (grading Γ(C, V z) Γ(L.obj, V z)) (g (ι _ _ x)) hsx one_pos) σ hrng
      have hh : h ≫ Proj.awayι (grading Γ(C, V z) Γ(L.obj, V z)) (g (ι _ _ x)) hsx one_pos = σ :=
        IsOpenImmersion.lift_fac _ _ _
      let κ := Spec.preimage ((hV z).isoSpec.inv ≫ h)
      have hκ : (hV z).isoSpec.hom ≫ Spec.map κ = h := by
        simp only [κ, Spec.map_preimage, Iso.hom_inv_id_assoc]
      have hκc : ∀ c : Γ(C, V z), κ (toAway (g (ι _ _ x)) c) = c := by
        have h1 : h ≫ Spec.map (CommRingCat.ofHom (toAway (g (ι _ _ x)))) = (hV z).isoSpec.hom := by
          rw [← affineProjectiveBundle.awayι_π (g (ι _ _ x)) hsx, ← Category.assoc, hh, hσ]
        have h2 : Spec.map (CommRingCat.ofHom (toAway (g (ι _ _ x))) ≫ κ) = 𝟙 _ := by
          rw [← cancel_epi (hV z).isoSpec.hom, Category.comp_id, Spec.map_comp,
            ← Category.assoc, hκ, h1]
        rw [← Spec.map_id] at h2
        exact fun c => ConcreteCategory.congr_hom (Spec.map_injective h2) c
      have hfact : (hV z).fromSpec ≫ j =
          Spec.map (CommRingCat.ofHom (Away.map g (ι _ _ x)) ≫ κ) ≫ τ x := by
        have h1 : (V z).ι ≫ j = σ ≫ Proj.map g (irrelevant_le_map_gradedMap _ m hm) ≫ ιU := hchart
        have h2 : Proj.awayι (grading Γ(C, V z) Γ(L.obj, V z)) (g (ι _ _ x)) hsx one_pos ≫
            Proj.map g (irrelevant_le_map_gradedMap _ m hm) =
              Spec.map (CommRingCat.ofHom (Away.map g (ι _ _ x))) ≫
                Proj.awayι _ (ι _ _ x) (ι_mem_grading_one x) one_pos :=
          Proj.awayι_comp_map _ _ one_pos (ι _ _ x) (ι_mem_grading_one x)
        rw [← (hV z).isoSpec_inv_ι, Category.assoc, h1, ← hh, ← hκ, Spec.map_comp]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [reassoc_of% h2]
      have happ := appLE_of_fromSpec_comp j (hV z) (τ x)
        (CommRingCat.ofHom (Away.map g (ι _ _ x)) ≫ κ) hfact ((hVZ z).trans hZ) (q x y)
      rw [happ]
      obtain ⟨f, hf⟩ := (he z).2 (m x)
      obtain ⟨f', hf'⟩ := (he z).2 (m y)
      have hrel : toAway (g (ι _ _ x)) f * Away.map g (ι _ _ x) (q x y) =
          toAway (g (ι _ _ x)) f' := by
        have h1 : Away.map g (ι _ _ x) (q x y) =
            Away.mk (grading Γ(C, V z) Γ(L.obj, V z)) hsx 1 (g (ι _ _ y))
              (by rw [one_smul]; exact g.map_mem (ι_mem_grading_one y)) :=
          Away.map_mk _ _ _ _ _ _
        rw [h1]
        refine toAway_mul_ratio _ _ _ _ _ _ ?_
        have hf1 : f • e z = m x := hf
        have hf2 : f' • e z = m y := hf'
        rw [hgx, hgy, ← hf1, ← hf2, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
        ring
      have hmul : f * (CommRingCat.ofHom (Away.map g (ι _ _ x)) ≫ κ) (q x y) = f' := by
        have := congrArg κ hrel
        rw [map_mul, hκc, hκc] at this
        exact this
      rw [← hmx x, ← hmx y, ← hf, ← hf']
      change _ • (f • e z) = f' • e z
      rw [smul_smul, mul_comm, hmul]
    let F : TopCat.Sheaf Ab C := ⟨L.obj.presheaf, L.obj.isSheaf⟩
    refine F.eq_of_locally_eq' V Z (fun z => homOfLE (hVZ z))
      (fun c hc => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨c, hc⟩, hzV ⟨c, hc⟩⟩) _ _ fun z => ?_
    have key : ∀ w : Γ(L.obj, π ⁻¹ᵁ (U : S.Opens)),
        L.obj.presheaf.map (homOfLE (hVZ z)).op (L.obj.presheaf.map (homOfLE hZU).op w) =
          L.obj.presheaf.map (homOfLE ((hVZ z).trans hZU)).op w := fun w => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    have hr : ∀ r : Γ(E.projectiveBundle, τ x ''ᵁ ⊤),
        C.presheaf.map (homOfLE (hVZ z)).op (j.appLE (τ x ''ᵁ ⊤) Z hZ r) =
          j.appLE (τ x ''ᵁ ⊤) (V z) ((hVZ z).trans hZ) r := fun r => by
      rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]
    refine (Scheme.Modules.map_smul L.obj _ _ _).trans ?_
    exact (congrArg₂ (· • ·) (hr _) (key x)).trans ((hlocal z).trans (key y).symm)

end HodgeAtoms
