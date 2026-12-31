module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_monomial_span
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_chart_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_of_pullback_id
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonObj

namespace HodgeAtoms

/-- The basic open `D_T(s)` of the projective bundle of `E`: the image in `P(E)` of the
`Proj` basic open at the homogeneous section `s` of the symmetric algebra of the sections of
`E` over the affine open `T`. -/
noncomputable def chartBasicOpen {X : Scheme} (E : X.Modules) [E.IsQuasicoherent] (T : X.affineOpens)
    (s : SymmetricAlgebra Γ(X, T) Γ(E, T)) : E.projectiveBundle.Opens :=
  letI : IsOpenImmersion ((projectiveBundleGluingData E).cover.f T) :=
    (projectiveBundleGluingData E).cover.map_prop T
  ((projectiveBundleGluingData E).cover.f T).opensFunctor.obj
    (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)

/-- A point of `P(E)` lies in `D_T(s)` exactly when some chart point over `T` mapping to it
lies in the `Proj` basic open at `s`. -/
theorem mem_chartBasicOpen_iff {X : Scheme} (E : X.Modules) [E.IsQuasicoherent]
    (T : X.affineOpens) (s : SymmetricAlgebra Γ(X, T) Γ(E, T)) (pt : E.projectiveBundle) :
    pt ∈ chartBasicOpen E T s ↔
      ∃ q : affineProjectiveBundle Γ(X, T) Γ(E, T),
        (projectiveBundleGluingData E).cover.f T q = pt ∧
          s ∉ q.asHomogeneousIdeal.toIdeal := by
  constructor
  · intro hpt
    obtain ⟨q, hq, hqq⟩ := hpt
    exact ⟨q, hqq, (Proj.mem_basicOpen _ s q).mp hq⟩
  · rintro ⟨q, hqq, hq⟩
    exact ⟨q, (Proj.mem_basicOpen _ s q).mpr hq, hqq⟩

/-- The chart basic open `D_T(s)` is an affine open of `P(E)` when `s` is homogeneous of
positive degree. -/
theorem isAffineOpen_chartBasicOpen {X : Scheme} (E : X.Modules) [E.IsQuasicoherent]
    (T : X.affineOpens) {d : ℕ} (hd : 0 < d)
    (s : SymmetricAlgebra Γ(X, T) Γ(E, T))
    (hs : s ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, T) Γ(E, T) d) :
    IsAffineOpen (chartBasicOpen E T s) := by
  have hs' : s ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) d := hs
  have hinst : IsOpenImmersion ((projectiveBundleGluingData E).cover.f T) :=
    (projectiveBundleGluingData E).cover.map_prop T
  have hU := Proj.isAffineOpen_basicOpen _ s hs' hd
  exact @IsAffineOpen.image_of_isOpenImmersion _ _ _ hU _ hinst

/-- The chart basic open `D_T(s)` lies over the affine open `T`. -/
theorem chartBasicOpen_le {X : Scheme} (E : X.Modules) [E.IsQuasicoherent]
    (T : X.affineOpens) (s : SymmetricAlgebra Γ(X, T) Γ(E, T)) :
    chartBasicOpen E T s ≤ E.projectiveBundleπ ⁻¹ᵁ (T : X.Opens) := by
  intro pt hpt
  obtain ⟨q, hq, -⟩ := (mem_chartBasicOpen_iff E T s pt).mp hpt
  rw [← hq]
  have h := (projectiveBundleGluingData E).preimage_toBase_eq_range_ι T
  have hmem : (projectiveBundleGluingData E).cover.f T q ∈
      Set.range (colimit.ι (projectiveBundleGluingData E).functor T) :=
    ⟨q, congrFun (congrArg (fun f => f.base) ((projectiveBundleGluingData E).cover_f T)) q⟩
  have hmem' := h.symm ▸ hmem
  obtain ⟨y, hy⟩ := hmem'
  rw [AlgebraicGeometry.Scheme.directedAffineCover_f] at hy
  have hπ : E.projectiveBundleπ ((projectiveBundleGluingData E).cover.f T q) =
      (projectiveBundleGluingData E).toBase
        ((projectiveBundleGluingData E).cover.f T q) := rfl
  show E.projectiveBundleπ ((projectiveBundleGluingData E).cover.f T q) ∈ (T : X.Opens)
  rw [hπ, ← hy]
  exact y.property

/-- Restriction of sections of `E` to a smaller affine open, as a semilinear map over the
restriction ring map of the base. -/
noncomputable def restrictSectionsSemilinear {X : Scheme} (E : X.Modules) {T' T : X.affineOpens}
    (h : (T' : X.Opens) ≤ (T : X.Opens)) :
    Γ(E, T) →ₛₗ[(X.presheaf.map (homOfLE h).op).hom] Γ(E, T') where
  toFun := E.presheaf.map (homOfLE h).op
  map_add' := fun x y => by rw [map_add]
  map_smul' := fun c x => by
    simp [Scheme.Modules.map_smul]

/-- Restricting to a smaller affine open `T' ≤ T`, the part of `D_T(s)` over `T'` is the
chart basic open at the restricted section `s|T'`. -/
theorem chartBasicOpen_inter_preimage {X : Scheme} (E : X.Modules) [E.IsQuasicoherent]
    {T' T : X.affineOpens} (h : (T' : X.Opens) ≤ (T : X.Opens))
    (s : SymmetricAlgebra Γ(X, T) Γ(E, T)) :
    chartBasicOpen E T s ⊓ E.projectiveBundleπ ⁻¹ᵁ (T' : X.Opens) =
      chartBasicOpen E T'
        (SymmetricAlgebra.hironakaGradedMap (X.presheaf.map (homOfLE h).op).hom
          (restrictSectionsSemilinear E h) s) := by
  haveI : Epi ((Scheme.Modules.pullbackId X).hom.app E) :=
    (projectiveBundleMap_of_pullbackId E).1
  have hPMapId : Scheme.Modules.projectiveBundleMap (𝟙 X) E E
      ((Scheme.Modules.pullbackId X).hom.app E) = 𝟙 E.projectiveBundle :=
    (projectiveBundleMap_of_pullbackId E).2
  have hVU : (T' : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (T : X.Opens) := h
  obtain ⟨m, hm0, hs, hcheq⟩ := Scheme.Modules.projectiveBundleMap_chart (𝟙 X) E E
    ((Scheme.Modules.pullbackId X).hom.app E) T T' hVU
  have happ_restrict : ∀ {F G : X.Modules} (φ : F ⟶ G) {V U' : X.Opens} (hh : V ≤ U')
      (t : Γ(F, U')),
      Scheme.Modules.Hom.app φ V (F.presheaf.map (homOfLE hh).op t) =
        G.presheaf.map (homOfLE hh).op (Scheme.Modules.Hom.app φ U' t) := by
    intro F G φ V U' hh t
    have hnat := φ.mapPresheaf.naturality (homOfLE hh).op
    exact congr($hnat t)
  have hm : ∀ t, m t = E.presheaf.map (homOfLE h).op t := by
    intro t
    have hid : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId X).hom.app E)
          ((𝟙 X) ⁻¹ᵁ (T : X.Opens))
          (Scheme.Hom.pullbackSections (𝟙 X) E (T : X.Opens) t) = t :=
      Scheme.Hom.pullbackSections_id E (T : X.Opens) t
    rw [hm0 t, Scheme.Hom.pullbackSectionsLE_apply,
      happ_restrict ((Scheme.Modules.pullbackId X).hom.app E) hVU, hid]
    rfl
  have hψ : (X.presheaf.map (homOfLE hVU).op).hom.comp (Scheme.Hom.app (𝟙 X) (T : X.Opens)).hom =
      (X.presheaf.map (homOfLE h).op).hom := by
    ext r
    rfl
  have hgraded_gen : ∀ {ψ1 ψ2 : Γ(X, T) →+* Γ(X, T')} (hψ : ψ1 = ψ2)
      {m1 : Γ(E, T) →ₛₗ[ψ1] Γ(E, T')} {m2 : Γ(E, T) →ₛₗ[ψ2] Γ(E, T')},
      (∀ t, m1 t = m2 t) →
        SymmetricAlgebra.hironakaGradedMap ψ1 m1 s =
          SymmetricAlgebra.hironakaGradedMap ψ2 m2 s := by
    intro ψ1 ψ2 hψ m1 m2 hmm
    subst hψ
    rw [LinearMap.ext hmm]
  have hgraded : SymmetricAlgebra.hironakaGradedMap
        ((X.presheaf.map (homOfLE hVU).op).hom.comp (Scheme.Hom.app (𝟙 X) (T : X.Opens)).hom) m s =
      SymmetricAlgebra.hironakaGradedMap (X.presheaf.map (homOfLE h).op).hom
        (restrictSectionsSemilinear E h) s :=
    hgraded_gen hψ hm
  have hmem_aff : ∀ (qbb : affineProjectiveBundle Γ(X, T') Γ(E, T'))
      (a : SymmetricAlgebra Γ(X, T) Γ(E, T)),
      a ∈ ((affineProjectiveBundle.mapHom
          (CommRingCat.ofHom
            ((X.presheaf.map (homOfLE hVU).op).hom.comp (Scheme.Hom.app (𝟙 X) (T : X.Opens)).hom))
          m hs) qbb).asHomogeneousIdeal.toIdeal ↔
        (SymmetricAlgebra.hironakaGradedMap
          ((X.presheaf.map (homOfLE hVU).op).hom.comp (Scheme.Hom.app (𝟙 X) (T : X.Opens)).hom)
          m) a ∈ qbb.asHomogeneousIdeal.toIdeal := by
    intro qbb a
    have hcar := AlgebraicGeometry.Proj.sheafedSpaceMap_hom_base_hom_apply_asHomogeneousIdeal_carrier
      (SymmetricAlgebra.hironakaGradedMap
        ((X.presheaf.map (homOfLE hVU).op).hom.comp (Scheme.Hom.app (𝟙 X) (T : X.Opens)).hom) m)
      (SymmetricAlgebra.irrelevant_le_map_gradedMap _ m hs) qbb
    constructor
    · intro ha
      have ha' : a ∈ ((TopCat.Hom.hom (AlgebraicGeometry.Proj.sheafedSpaceMap
          (SymmetricAlgebra.hironakaGradedMap
            ((X.presheaf.map (homOfLE hVU).op).hom.comp (Scheme.Hom.app (𝟙 X) (T : X.Opens)).hom) m)
            (SymmetricAlgebra.irrelevant_le_map_gradedMap _ m hs)).hom.base) qbb).asHomogeneousIdeal :=
        ha
      have ha'' : a ∈ ⇑(SymmetricAlgebra.hironakaGradedMap
          ((X.presheaf.map (homOfLE hVU).op).hom.comp (Scheme.Hom.app (𝟙 X) (T : X.Opens)).hom)
          m) ⁻¹' ↑qbb.asHomogeneousIdeal :=
        hcar ▸ ha'
      exact ha''
    · intro ha
      have ha' : a ∈ ⇑(SymmetricAlgebra.hironakaGradedMap
          ((X.presheaf.map (homOfLE hVU).op).hom.comp (Scheme.Hom.app (𝟙 X) (T : X.Opens)).hom)
          m) ⁻¹' ↑qbb.asHomogeneousIdeal := ha
      have ha'' := hcar.symm ▸ ha'
      exact ha''
  have hrep : ∀ (U : X.affineOpens) (pt : E.projectiveBundle),
      E.projectiveBundleπ pt ∈ (U : X.Opens) →
        ∃ q : affineProjectiveBundle Γ(X, U) Γ(E, U),
          (projectiveBundleGluingData E).cover.f U q = pt := by
    intro U pt hpt
    have hh := (projectiveBundleGluingData E).preimage_toBase_eq_range_ι U
    have hbase : (projectiveBundleGluingData E).toBase pt ∈
        Set.range (X.directedAffineCover.f U) :=
      ⟨⟨E.projectiveBundleπ pt, hpt⟩, rfl⟩
    obtain ⟨q, hq⟩ := (Set.ext_iff.mp hh pt).mp hbase
    exact ⟨q, hq⟩
  have hmappt : ∀ q' : affineProjectiveBundle Γ(X, T') Γ(E, T'),
      (projectiveBundleGluingData E).cover.f T
          (affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((X.presheaf.map (homOfLE hVU).op).hom.comp (Scheme.Hom.app (𝟙 X) (T : X.Opens)).hom))
            m hs q') =
        (projectiveBundleGluingData E).cover.f T' q' := by
    intro q'
    have h1 := congrFun (congrArg (fun f => f.base) hcheq) q'
    rw [← (projectiveBundleGluingData E).cover_f T',
      ← (projectiveBundleGluingData E).cover_f T] at h1
    have h2 : Scheme.Modules.projectiveBundleMap (𝟙 X) E E
        ((Scheme.Modules.pullbackId X).hom.app E)
        ((projectiveBundleGluingData E).cover.f T' q') =
        (projectiveBundleGluingData E).cover.f T' q' := by
      rw [hPMapId]
      rfl
    have h1' : Scheme.Modules.projectiveBundleMap (𝟙 X) E E
        ((Scheme.Modules.pullbackId X).hom.app E)
        ((projectiveBundleGluingData E).cover.f T' q') =
        (projectiveBundleGluingData E).cover.f T
          (affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((X.presheaf.map (homOfLE hVU).op).hom.comp
                (Scheme.Hom.app (𝟙 X) (T : X.Opens)).hom)) m hs q') := h1
    rw [h2] at h1'
    exact h1'.symm
  ext pt
  constructor
  · intro hpt
    obtain ⟨hpt1, hpt2⟩ := hpt
    obtain ⟨q, hq, hsnot⟩ := (mem_chartBasicOpen_iff E T s pt).mp hpt1
    have hπ : E.projectiveBundleπ pt ∈ (T' : X.Opens) := hpt2
    obtain ⟨q', hq'⟩ := hrep T' pt hπ
    refine (mem_chartBasicOpen_iff E T'
      (SymmetricAlgebra.hironakaGradedMap (X.presheaf.map (homOfLE h).op).hom
        (restrictSectionsSemilinear E h) s) pt).mpr ⟨q', hq', ?_⟩
    rw [← hgraded]
    intro hmem
    apply hsnot
    have hqq : affineProjectiveBundle.mapHom
        (CommRingCat.ofHom
          ((X.presheaf.map (homOfLE hVU).op).hom.comp (Scheme.Hom.app (𝟙 X) (T : X.Opens)).hom))
        m hs q' = q := by
      haveI : IsOpenImmersion ((projectiveBundleGluingData E).cover.f T) :=
        (projectiveBundleGluingData E).cover.map_prop T
      apply ((projectiveBundleGluingData E).cover.f T).isOpenEmbedding.injective
      rw [hmappt q', hq', hq]
    rw [← hqq]
    exact (hmem_aff q' s).mpr hmem
  · intro hpt
    obtain ⟨q', hq', hsnot⟩ := (mem_chartBasicOpen_iff E T'
      (SymmetricAlgebra.hironakaGradedMap (X.presheaf.map (homOfLE h).op).hom
        (restrictSectionsSemilinear E h) s) pt).mp hpt
    have hπ : E.projectiveBundleπ pt ∈ (T' : X.Opens) := by
      have hle := chartBasicOpen_le E T'
        (SymmetricAlgebra.hironakaGradedMap (X.presheaf.map (homOfLE h).op).hom
          (restrictSectionsSemilinear E h) s) hpt
      exact hle
    refine ⟨?_, hπ⟩
    rw [← hgraded] at hsnot
    refine (mem_chartBasicOpen_iff E T s pt).mpr
      ⟨affineProjectiveBundle.mapHom
        (CommRingCat.ofHom
          ((X.presheaf.map (homOfLE hVU).op).hom.comp (Scheme.Hom.app (𝟙 X) (T : X.Opens)).hom))
        m hs q', by rw [hmappt q', hq'], ?_⟩
    intro hmem
    apply hsnot
    exact (hmem_aff q' s).mp hmem

/-- The chart basic open `D_T(s)` is the image of the `Proj` basic open at `s` under the
chart inclusion. -/
theorem chartBasicOpen_eq_image {X : Scheme} (E : X.Modules) [E.IsQuasicoherent]
    (T : X.affineOpens)
    [IsOpenImmersion ((projectiveBundleGluingData E).cover.f T)]
    (s : SymmetricAlgebra Γ(X, T) Γ(E, T)) :
    chartBasicOpen E T s =
      ((projectiveBundleGluingData E).cover.f T) ''ᵁ
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s) := by
  haveI : IsOpenImmersion ((projectiveBundleGluingData E).cover.f T) :=
    (projectiveBundleGluingData E).cover.map_prop T
  rfl

/-- The ratio function `t ^ d / s ^ e` on the chart basic open `D_T(s)` of `P(E)`, for `s`
homogeneous of degree `d` and `t` homogeneous of degree `e`: the image of the homogeneous
localization fraction under `Proj.awayToSection`, transported from the affine chart to `P(E)`
along the chart open immersion. -/
noncomputable def chartRatioSection {X : Scheme} (E : X.Modules) [E.IsQuasicoherent]
    (T : X.affineOpens) {d e : ℕ} (_hd : 0 < d)
    (s t : SymmetricAlgebra Γ(X, T) Γ(E, T))
    (hs : s ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) d)
    (ht : t ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) e) :
    Γ(E.projectiveBundle, chartBasicOpen E T s) :=
  letI : IsOpenImmersion ((projectiveBundleGluingData E).cover.f T) :=
    (projectiveBundleGluingData E).cover.map_prop T
  ((projectiveBundleGluingData E).cover.f T).appIso
      (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s) |>.inv.hom
    (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
      (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs e
        (t ^ d) (by
          rw [smul_eq_mul, mul_comm, ← smul_eq_mul]
          exact SetLike.pow_mem_graded d ht)))

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the ratio function to the affine chart over `T` recovers the homogeneous
localization fraction `t ^ d / s ^ e` as a section of the chart. -/
theorem appLE_chartRatioSection {X : Scheme} (E : X.Modules) [E.IsQuasicoherent]
    (T : X.affineOpens) {d e : ℕ} (hd : 0 < d)
    (s t : SymmetricAlgebra Γ(X, T) Γ(E, T))
    (hs : s ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) d)
    (ht : t ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) e) :
    ((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T s)
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
        (by intro q hq; exact ⟨q, hq, rfl⟩)
        (chartRatioSection E T hd s t hs ht) =
      Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
        (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs e
          (t ^ d) (by
            rw [smul_eq_mul, mul_comm, ← smul_eq_mul]
            exact SetLike.pow_mem_graded d ht)) := by
  haveI : IsOpenImmersion ((projectiveBundleGluingData E).cover.f T) :=
    (projectiveBundleGluingData E).cover.map_prop T
  have happ : ((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T s)
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
        (by intro q hq; exact ⟨q, hq, rfl⟩) =
      (Scheme.Hom.appIso ((projectiveBundleGluingData E).cover.f T)
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)).hom := by
    rw [Scheme.Hom.appIso_hom']
    rfl
  calc ((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T s)
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
        (by intro q hq; exact ⟨q, hq, rfl⟩) (chartRatioSection E T hd s t hs ht)
      = (Scheme.Hom.appIso ((projectiveBundleGluingData E).cover.f T)
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)).hom
          (chartRatioSection E T hd s t hs ht) :=
        DFunLike.congr_fun (congrArg ConcreteCategory.hom happ) _
    _ = _ := Iso.inv_hom_id_apply _ _

set_option backward.isDefEq.respectTransparency false in
/-- On the intersection `D_T(s) ⊓ D_T(t)`, the ratio `t ^ d / s ^ e` times the reciprocal
ratio `s ^ e / t ^ d` is `1`. -/
theorem chartRatioSection_mul {X : Scheme} (E : X.Modules) [E.IsQuasicoherent]
    (T : X.affineOpens) {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (s t : SymmetricAlgebra Γ(X, T) Γ(E, T))
    (hs : s ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) d)
    (ht : t ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) e) :
    E.projectiveBundle.presheaf.map
        (homOfLE (inf_le_left : chartBasicOpen E T s ⊓ chartBasicOpen E T t ≤
          chartBasicOpen E T s)).op
        (chartRatioSection E T hd s t hs ht) *
      E.projectiveBundle.presheaf.map
        (homOfLE (inf_le_right : chartBasicOpen E T s ⊓ chartBasicOpen E T t ≤
          chartBasicOpen E T t)).op
        (chartRatioSection E T he t s ht hs) = 1 := by
  haveI : IsOpenImmersion ((projectiveBundleGluingData E).cover.f T) :=
    (projectiveBundleGluingData E).cover.map_prop T
  have htd : t ^ d ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) (e • d) := by
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul]
    exact SetLike.pow_mem_graded d ht
  have hse : s ^ e ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) (d • e) := by
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul]
    exact SetLike.pow_mem_graded e hs
  have hst : s * t ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) (d + e) :=
    SetLike.mul_mem_graded hs ht
  have h1mem : t ^ d * t ^ e ∈
      SymmetricAlgebra.grading Γ(X, T) Γ(E, T) (e • (d + e)) := by
    rw [smul_eq_mul, mul_comm e (d + e), ← smul_eq_mul, ← pow_add]
    exact SetLike.pow_mem_graded (d + e) ht
  have h2mem : s ^ e * s ^ d ∈
      SymmetricAlgebra.grading Γ(X, T) Γ(E, T) (d • (d + e)) := by
    rw [smul_eq_mul, mul_comm d (d + e), ← smul_eq_mul, ← pow_add, add_comm e d]
    exact SetLike.pow_mem_graded (d + e) hs
  have hEqinf : chartBasicOpen E T s ⊓ chartBasicOpen E T t =
      ((projectiveBundleGluingData E).cover.f T) ''ᵁ
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
          Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t) := by
    ext pt
    constructor
    · intro hpt
      obtain ⟨h1, h2⟩ := hpt
      obtain ⟨q, hq, hsnot⟩ := (mem_chartBasicOpen_iff E T s pt).mp h1
      obtain ⟨q2, hq2, htnot⟩ := (mem_chartBasicOpen_iff E T t pt).mp h2
      have hqq : q2 = q :=
        ((projectiveBundleGluingData E).cover.f T).isOpenEmbedding.injective (hq2.trans hq.symm)
      rw [hqq] at htnot
      exact ⟨q, ⟨(Proj.mem_basicOpen _ s q).mpr hsnot,
        (Proj.mem_basicOpen _ t q).mpr htnot⟩, hq⟩
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      exact ⟨(mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp h1⟩,
        (mem_chartBasicOpen_iff E T t _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ t q).mp h2⟩⟩
  have hEq2 : Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
        Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t =
      Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) (s * t) :=
    (Proj.basicOpen_mul _ s t).symm
  have hres_s : (affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.map
        (homOfLE (inf_le_left :
          Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
            Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t ≤
            Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)).op
        (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs e
            (t ^ d) htd)) =
      (affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.map (eqToHom hEq2).op
        (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) (s * t)
          (HomogeneousLocalization.Away.mk
            (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hst e (t ^ d * t ^ e) h1mem)) := by
    have hfact : (homOfLE (inf_le_left :
          Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
            Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t ≤
            Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)).op =
        (homOfLE (Proj.basicOpen_mono (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s (s * t)
          ⟨t, rfl⟩)).op ≫ (eqToHom hEq2).op := Subsingleton.elim _ _
    rw [hfact]
    simp only [Functor.map_comp, CategoryTheory.ConcreteCategory.comp_apply]
    congr 1
    have h := DFunLike.congr_fun (congrArg ConcreteCategory.hom
      (Proj.awayMap_awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) ht
        (x := s * t) rfl))
      (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs e
        (t ^ d) htd)
    simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at h
    rw [HomogeneousLocalization.awayMap_mk] at h
    exact h.symm
  have hst' : s * t ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) (e + d) :=
    mul_comm s t ▸ SetLike.mul_mem_graded ht hs
  have h2mem' : s ^ e * s ^ d ∈
      SymmetricAlgebra.grading Γ(X, T) Γ(E, T) (d • (e + d)) := by
    rw [smul_eq_mul, mul_comm d (e + d), ← smul_eq_mul, ← pow_add, add_comm e d]
    exact SetLike.pow_mem_graded (d + e) hs
  have hres_t : (affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.map
        (homOfLE (inf_le_right :
          Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
            Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t ≤
            Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t)).op
        (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t
          (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) ht d
            (s ^ e) hse)) =
      (affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.map (eqToHom hEq2).op
        (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) (s * t)
          (HomogeneousLocalization.Away.mk
            (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hst' d (s ^ e * s ^ d) h2mem')) := by
    have hfact : (homOfLE (inf_le_right :
          Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
            Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t ≤
            Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t)).op =
        (homOfLE (Proj.basicOpen_mono (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t (s * t)
          ⟨s, mul_comm s t⟩)).op ≫ (eqToHom hEq2).op := Subsingleton.elim _ _
    rw [hfact]
    simp only [Functor.map_comp, CategoryTheory.ConcreteCategory.comp_apply]
    congr 1
    have h := DFunLike.congr_fun (congrArg ConcreteCategory.hom
      (Proj.awayMap_awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs
        (x := s * t) (mul_comm s t)))
      (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) ht d
        (s ^ e) hse)
    simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at h
    rw [HomogeneousLocalization.awayMap_mk] at h
    exact h.symm
  have hprodAway : HomogeneousLocalization.Away.mk
        (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hst e (t ^ d * t ^ e) h1mem *
      HomogeneousLocalization.Away.mk
        (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hst' d (s ^ e * s ^ d) h2mem' = 1 := by
    rw [HomogeneousLocalization.ext_iff_val]
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.val_one, Localization.mk_mul]
    have hX : (t ^ d * t ^ e) * (s ^ e * s ^ d) = (s * t) ^ (d + e) := by
      simp only [← pow_add, add_comm e d, ← mul_pow, mul_comm t s]
    rw [hX, ← Localization.mk_self
      (⟨(s * t) ^ (d + e), ⟨d + e, rfl⟩⟩ : Submonoid.powers (s * t))]
    congr 1
    exact Subtype.ext (by simp [← pow_add, add_comm e d])
  have e_inf : Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
        Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t ≤
      ((projectiveBundleGluingData E).cover.f T) ⁻¹ᵁ
        (chartBasicOpen E T s ⊓ chartBasicOpen E T t) := by
    intro q hq
    exact ⟨(mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq.1⟩,
      (mem_chartBasicOpen_iff E T t _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ t q).mp hq.2⟩⟩
  have hinj : Function.Injective
      (ConcreteCategory.hom (((projectiveBundleGluingData E).cover.f T).appLE
        (chartBasicOpen E T s ⊓ chartBasicOpen E T t)
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
          Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t) e_inf)) := by
    have hcomp : ∀ σ0 : Γ(E.projectiveBundle, chartBasicOpen E T s ⊓ chartBasicOpen E T t),
        ((projectiveBundleGluingData E).cover.f T).appLE
            (chartBasicOpen E T s ⊓ chartBasicOpen E T t)
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
              Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t) e_inf σ0 =
          (Scheme.Hom.appIso ((projectiveBundleGluingData E).cover.f T)
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
              Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t)).hom
            ((projectiveBundleGluingData E).glued.presheaf.map (eqToHom hEqinf.symm).op σ0) := by
      intro σ0
      rw [Scheme.Hom.appIso_hom']
      have hmor := Scheme.Hom.map_appLE ((projectiveBundleGluingData E).cover.f T) e_inf
        (eqToHom hEqinf).op
      have h := DFunLike.congr_fun (congrArg ConcreteCategory.hom hmor)
        ((projectiveBundleGluingData E).glued.presheaf.map (eqToHom hEqinf.symm).op σ0)
      simp only [ConcreteCategory.comp_apply] at h
      have hid : ((projectiveBundleGluingData E).glued.presheaf.map (eqToHom hEqinf).op)
            (((projectiveBundleGluingData E).glued.presheaf.map (eqToHom hEqinf.symm).op) σ0) = σ0 := by
        simp
      rw [hid] at h
      exact h
    intro a b hab
    rw [hcomp a, hcomp b] at hab
    have h1 : Function.Injective
        ⇑((projectiveBundleGluingData E).glued.presheaf.map (eqToHom hEqinf.symm).op) := by
      intro a b hab
      have h := congrArg
        ((asIso ((projectiveBundleGluingData E).glued.presheaf.map
          (eqToHom hEqinf.symm).op)).inv.hom) hab
      simpa using h
    have h2 : Function.Injective
        ⇑((Scheme.Hom.appIso ((projectiveBundleGluingData E).cover.f T)
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
            Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t)).hom) := by
      intro a b hab
      have h := congrArg
        ((Scheme.Hom.appIso ((projectiveBundleGluingData E).cover.f T)
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
            Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t)).inv.hom) hab
      simpa using h
    exact h1 (h2 hab)
  apply_fun (ConcreteCategory.hom (((projectiveBundleGluingData E).cover.f T).appLE
      (chartBasicOpen E T s ⊓ chartBasicOpen E T t)
      (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
        Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t) e_inf)) using hinj
  simp only [map_mul, map_one]
  have hnat_s : ((projectiveBundleGluingData E).cover.f T).appLE
        (chartBasicOpen E T s ⊓ chartBasicOpen E T t)
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
          Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t) e_inf
        (E.projectiveBundle.presheaf.map (homOfLE inf_le_left).op
          (chartRatioSection E T hd s t hs ht)) =
      ((projectiveBundleGluingData E).cover.X T).presheaf.map (homOfLE inf_le_left).op
        (((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T s)
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
          (by intro q hq; exact (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq⟩)
          (chartRatioSection E T hd s t hs ht)) := by
    have hmor : E.projectiveBundle.presheaf.map (homOfLE inf_le_left).op ≫
          ((projectiveBundleGluingData E).cover.f T).appLE
            (chartBasicOpen E T s ⊓ chartBasicOpen E T t)
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
              Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t) e_inf =
        ((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T s)
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
            (by intro q hq; exact (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq⟩) ≫
          ((projectiveBundleGluingData E).cover.X T).presheaf.map (homOfLE inf_le_left).op := by
      dsimp only [Scheme.Hom.appLE]
      calc E.projectiveBundle.presheaf.map (homOfLE inf_le_left).op ≫
            Scheme.Hom.app ((projectiveBundleGluingData E).cover.f T) (chartBasicOpen E T s ⊓ chartBasicOpen E T t) ≫
            ((projectiveBundleGluingData E).cover.X T).presheaf.map (homOfLE e_inf).op
          = (E.projectiveBundle.presheaf.map (homOfLE inf_le_left).op ≫
              Scheme.Hom.app ((projectiveBundleGluingData E).cover.f T) (chartBasicOpen E T s ⊓ chartBasicOpen E T t)) ≫
              ((projectiveBundleGluingData E).cover.X T).presheaf.map (homOfLE e_inf).op :=
            (CategoryTheory.Category.assoc _ _ _).symm
        _ = (Scheme.Hom.app ((projectiveBundleGluingData E).cover.f T) (chartBasicOpen E T s) ≫
              ((projectiveBundleGluingData E).cover.X T).presheaf.map
                ((TopologicalSpace.Opens.map ((projectiveBundleGluingData E).cover.f T).base).map (homOfLE inf_le_left)).op) ≫
              ((projectiveBundleGluingData E).cover.X T).presheaf.map (homOfLE e_inf).op :=
            congrArg (· ≫ _) (Scheme.Hom.naturality _ _)
        _ = Scheme.Hom.app ((projectiveBundleGluingData E).cover.f T) (chartBasicOpen E T s) ≫
              ((projectiveBundleGluingData E).cover.X T).presheaf.map
                (((TopologicalSpace.Opens.map ((projectiveBundleGluingData E).cover.f T).base).map (homOfLE inf_le_left)).op ≫ (homOfLE e_inf).op) := by
            rw [CategoryTheory.Category.assoc, ← Functor.map_comp]
        _ = Scheme.Hom.app ((projectiveBundleGluingData E).cover.f T) (chartBasicOpen E T s) ≫
              ((projectiveBundleGluingData E).cover.X T).presheaf.map
                ((homOfLE (by intro q hq; exact (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq⟩)).op ≫ (homOfLE inf_le_left).op) := by
            congr 2
        _ = (Scheme.Hom.app ((projectiveBundleGluingData E).cover.f T) (chartBasicOpen E T s) ≫
              ((projectiveBundleGluingData E).cover.X T).presheaf.map
                (homOfLE (by intro q hq; exact (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq⟩)).op) ≫
              ((projectiveBundleGluingData E).cover.X T).presheaf.map (homOfLE inf_le_left).op := by
            rw [Functor.map_comp, CategoryTheory.Category.assoc]
    exact DFunLike.congr_fun (congrArg ConcreteCategory.hom hmor) _
  have hnat_t : ((projectiveBundleGluingData E).cover.f T).appLE
        (chartBasicOpen E T s ⊓ chartBasicOpen E T t)
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
          Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t) e_inf
        (E.projectiveBundle.presheaf.map (homOfLE inf_le_right).op
          (chartRatioSection E T he t s ht hs)) =
      ((projectiveBundleGluingData E).cover.X T).presheaf.map (homOfLE inf_le_right).op
        (((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T t)
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t)
          (by intro q hq; exact (mem_chartBasicOpen_iff E T t _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ t q).mp hq⟩)
          (chartRatioSection E T he t s ht hs)) := by
    have hmor : E.projectiveBundle.presheaf.map (homOfLE inf_le_right).op ≫
          ((projectiveBundleGluingData E).cover.f T).appLE
            (chartBasicOpen E T s ⊓ chartBasicOpen E T t)
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ⊓
              Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t) e_inf =
        ((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T t)
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t)
            (by intro q hq; exact (mem_chartBasicOpen_iff E T t _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ t q).mp hq⟩) ≫
          ((projectiveBundleGluingData E).cover.X T).presheaf.map (homOfLE inf_le_right).op := by
      dsimp only [Scheme.Hom.appLE]
      calc E.projectiveBundle.presheaf.map (homOfLE inf_le_right).op ≫
            Scheme.Hom.app ((projectiveBundleGluingData E).cover.f T) (chartBasicOpen E T s ⊓ chartBasicOpen E T t) ≫
            ((projectiveBundleGluingData E).cover.X T).presheaf.map (homOfLE e_inf).op
          = (E.projectiveBundle.presheaf.map (homOfLE inf_le_right).op ≫
              Scheme.Hom.app ((projectiveBundleGluingData E).cover.f T) (chartBasicOpen E T s ⊓ chartBasicOpen E T t)) ≫
              ((projectiveBundleGluingData E).cover.X T).presheaf.map (homOfLE e_inf).op :=
            (CategoryTheory.Category.assoc _ _ _).symm
        _ = (Scheme.Hom.app ((projectiveBundleGluingData E).cover.f T) (chartBasicOpen E T t) ≫
              ((projectiveBundleGluingData E).cover.X T).presheaf.map
                ((TopologicalSpace.Opens.map ((projectiveBundleGluingData E).cover.f T).base).map (homOfLE inf_le_right)).op) ≫
              ((projectiveBundleGluingData E).cover.X T).presheaf.map (homOfLE e_inf).op :=
            congrArg (· ≫ _) (Scheme.Hom.naturality _ _)
        _ = Scheme.Hom.app ((projectiveBundleGluingData E).cover.f T) (chartBasicOpen E T t) ≫
              ((projectiveBundleGluingData E).cover.X T).presheaf.map
                (((TopologicalSpace.Opens.map ((projectiveBundleGluingData E).cover.f T).base).map (homOfLE inf_le_right)).op ≫ (homOfLE e_inf).op) := by
            rw [CategoryTheory.Category.assoc, ← Functor.map_comp]
        _ = Scheme.Hom.app ((projectiveBundleGluingData E).cover.f T) (chartBasicOpen E T t) ≫
              ((projectiveBundleGluingData E).cover.X T).presheaf.map
                ((homOfLE (by intro q hq; exact (mem_chartBasicOpen_iff E T t _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ t q).mp hq⟩)).op ≫ (homOfLE inf_le_right).op) := by
            congr 2
        _ = (Scheme.Hom.app ((projectiveBundleGluingData E).cover.f T) (chartBasicOpen E T t) ≫
              ((projectiveBundleGluingData E).cover.X T).presheaf.map
                (homOfLE (by intro q hq; exact (mem_chartBasicOpen_iff E T t _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ t q).mp hq⟩)).op) ≫
              ((projectiveBundleGluingData E).cover.X T).presheaf.map (homOfLE inf_le_right).op := by
            rw [Functor.map_comp, CategoryTheory.Category.assoc]
    exact DFunLike.congr_fun (congrArg ConcreteCategory.hom hmor) _
  rw [hnat_s, hnat_t, appLE_chartRatioSection E T hd s t hs ht,
    appLE_chartRatioSection E T he t s ht hs]
  show (affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.map (homOfLE inf_le_left).op
        (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs e
            (t ^ d) htd)) *
      (affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.map (homOfLE inf_le_right).op
        (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) t
          (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) ht d
            (s ^ e) hse)) = 1
  rw [hres_s, hres_t, ← map_mul, ← map_mul, hprodAway, map_one, map_one]

end HodgeAtoms
