module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_fan_support_simplicial
import Mathlib.Geometry.Convex.Cone.Face.Basic
import TauCeti.Geometry.Convex.Cone.Face.Finite

/-!
# Star subdivision of a cobordism: face compatibility

The face-compatibility step of star_preserves_cobordism: restriction to a face subspace
commutes with the simultaneous star subdivision over the cofaces of the minimal
supporting cell. Step (1) of the parent sketch, for the face-compatibility field only.
-/

public section

namespace HodgeAtoms

open Filter Topology PointedCone

universe u

/-- Face compatibility of a rational star subdivision of a cobordism: for every face
`d` of a cell `c`, the cones of the subdivided fan over `d` are the images under
restriction of coordinates of the cones of the subdivided fan over `c` lying over `d`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_face_compat"]
theorem ConeComplex.Cobordism.star_face_compat {K : ConeComplex.{u}} {B : K.Cobordism}
    {B' : ∀ c : K.Cell, TauCeti.Toric.Fan (K.heightLattice c)}
    {c₀ : K.Cell} {δ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    {v : (K.rays c₀ → ℝ) × ℝ}
    (hsub : B.IsRationalStarSubdivisionAt B' c₀ δ v)
    (hδ : δ ∈ (B.fan c₀).cones)
    (hv_mem : v ∈ δ)
    (hv_rel : ∀ τ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ), τ.IsFaceOf δ → τ ≠ δ → v ∉ τ)
    (hv_ne : v ≠ 0) :
    ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      (B' d).cones =
        (fun σ => σ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)) ''
          {σ | σ ∈ (B' c).cones ∧ ∀ w ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → w.1 r = 0} := by
  classical
  obtain ⟨hmin, hcof, hunch⟩ :=
    ConeComplex.Cobordism.isRationalStarSubdivisionAt_iff.mp hsub
  have hcoord_sum : ∀ (a : K.Cell) (η : ((K.rays a → ℝ) × ℝ) →₀ ℝ) (r : K.rays a),
      (η.sum fun m s => s • m).1 r = ∑ y ∈ η.support, η y * y.1 r := by
    intro a η r
    simp [Finsupp.sum, Finset.sum_apply, smul_eq_mul, Prod.fst_sum]
  have hgen_nonneg : ∀ (a : K.Cell) (κ : PointedCone ℝ ((K.rays a → ℝ) × ℝ)),
      κ ∈ (B.fan a).cones → ∀ w ∈ κ, ∀ r : K.rays a, 0 ≤ w.1 r := by
    intro a κ hκ w hw r
    have hwsupp : w ∈ (B.fan a).support :=
      (B.fan a).mem_support.mpr ⟨κ, hκ, hw⟩
    have hmem : w.1 ∈ (PointedCone.positive ℝ (K.rays a → ℝ) : Set _) := by
      rw [← B.image_support a]
      exact ⟨w, hwsupp, rfl⟩
    exact Pi.le_def.mp ((PointedCone.mem_positive ℝ _).mp hmem) r
  have hEρ_gen : ∀ (d c : K.Cell) (h : K.rays d ⊆ K.rays c)
      (z : (K.rays c → ℝ) × ℝ),
      (∀ r : K.rays c, r.1 ∉ K.rays d → z.1 r = 0) →
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id)
        (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) z) = z := by
    intro d c h z hzH
    refine Prod.ext (funext fun r => ?_) rfl
    by_cases hr : r.1 ∈ K.rays d
    · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : K.rays d, Set.inclusion h r₀ = r :=
        ⟨⟨r.1, hr⟩, Subtype.ext rfl⟩
      rw [← hr₀]
      simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
        Function.ExtendByZero.linearMap_apply]
      rw [Function.Injective.extend_apply (Set.inclusion_injective h)]
      simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
        LinearMap.funLeft_apply]
    · have hnot : ¬ ∃ r₀ : K.rays d, Set.inclusion h r₀ = r := by
        rintro ⟨r₀, hr₀⟩
        apply hr
        have hval : r₀.1 = r.1 := congrArg Subtype.val hr₀
        rw [← hval]
        exact r₀.2
      have h0 : (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id)
          (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) z)).1 r = 0 := by
        simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
          Function.ExtendByZero.linearMap_apply]
        simp [hnot]
      rw [h0, hzH r hr]
  have hmap_mono : ∀ (d c : K.Cell) (h : K.rays d ⊆ K.rays c)
      (σ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)), σ ≤ τ →
      σ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤
        τ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) := by
    intro d c h σ τ hστ x hx
    obtain ⟨z, hzτ, hzx⟩ := PointedCone.mem_map.mp hx
    rw [← hzx]
    exact PointedCone.mem_map.mpr ⟨z, hστ hzτ, rfl⟩
  have hle_of_ρle : ∀ (d c : K.Cell) (h : K.rays d ⊆ K.rays c)
      (σ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      (∀ w ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → w.1 r = 0) →
      (∀ w ∈ τ, ∀ r : K.rays c, r.1 ∉ K.rays d → w.1 r = 0) →
      σ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤
        τ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) →
      σ ≤ τ := by
    intro d c h σ τ hσsupp hτsupp hle x hx
    have hρx : ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) x ∈
        σ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) :=
      PointedCone.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨t, htτ, htρ⟩ := PointedCone.mem_map.mp (hle hρx)
    have hxE := hEρ_gen d c h x (hσsupp x hx)
    have htE := hEρ_gen d c h t (hτsupp t htτ)
    rw [← hxE, ← htρ, htE]
    exact htτ
  have hrays_subset : ∀ a b : K.Cell, K.faceLE a b → K.rays a ⊆ K.rays b :=
    fun a b hab =>
      (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.1 _ _ hab
  have htrans : ∀ a b c : K.Cell, K.faceLE a b → K.faceLE b c → K.faceLE a c :=
    fun a b c hab hbc =>
      (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.1 _ _ _ hab hbc
  have hfaceLE_of_rays : ∀ (a d c : K.Cell), K.faceLE a c → K.faceLE d c →
      K.rays a ⊆ K.rays d → K.faceLE a d := by
    intro a d c hac hdc hsub
    have huniq_c := (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.2.1
      c (K.rays a) (hrays_subset a c hac)
    have huniq_d := (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.2.1
      d (K.rays a) hsub
    obtain ⟨e, ⟨hed, herays⟩, -⟩ := huniq_d
    have hec : K.faceLE e c := htrans e d c hed hdc
    have heq : e = a := huniq_c.unique ⟨hec, herays⟩ ⟨hac, rfl⟩
    rw [← heq]
    exact hed
  have hE_ne : ∀ (a : K.Cell) (h : K.rays c₀ ⊆ K.rays a),
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) v ≠ 0 := by
    intro a h h0
    apply hv_ne
    have h1 : (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)) v.1 = 0 := by
      simpa using congrArg Prod.fst h0
    have h2 : v.2 = 0 := by
      simpa using congrArg Prod.snd h0
    refine Prod.ext ?_ h2
    funext r
    have hr := congrFun h1 (Set.inclusion h r)
    simp only [Function.ExtendByZero.linearMap_apply] at hr
    rw [(Set.inclusion_injective h).extend_apply v.1 0 r] at hr
    simpa using hr
  have hv_pos : ∀ r : K.rays c₀, 0 < v.1 r := by
    intro r
    obtain ⟨s, hsfin, hsli, hδeq⟩ := B.isSimplicial c₀ δ hδ
    have hvδ' : v ∈ PointedCone.hull ℝ s := by
      rw [hδeq]
      exact hv_mem
    obtain ⟨α, hαsupp, hαpos, hαsum⟩ := mem_hull_set.mp hvδ'
    have hαpos' : ∀ u ∈ s, 0 < α u := by
      intro u hu
      by_contra hnot
      have hαu : α u = 0 := le_antisymm (le_of_not_gt hnot) (hαpos u)
      have hface0 : (PointedCone.hull ℝ (s \ {u})).IsFaceOf δ := by
        have h1 := isFaceOf_hull_of_subset (t := s \ {u}) hsli Set.sdiff_subset
        rwa [hδeq] at h1
      have hvγ₀ : v ∈ PointedCone.hull ℝ (s \ {u}) := by
        rw [mem_hull_set]
        refine ⟨α, ?_, hαpos, hαsum⟩
        intro w hw
        have hwne : α w ≠ 0 := Finsupp.mem_support_iff.mp hw
        refine ⟨hαsupp hw, ?_⟩
        rw [Set.mem_singleton_iff]
        intro hwu
        subst hwu
        exact hwne hαu
      have hne0 : PointedCone.hull ℝ (s \ {u}) ≠ δ := by
        intro heq0
        have huδ : u ∈ δ := by
          have h1 : u ∈ PointedCone.hull ℝ s := subset_hull hu
          rwa [hδeq] at h1
        have huγ₀ : u ∈ PointedCone.hull ℝ (s \ {u}) := by
          rw [heq0]
          exact huδ
        obtain ⟨d, hdsupp, -, hdsum⟩ := mem_hull_set.mp huγ₀
        have hsingle : Finsupp.single u (1 : ℝ) = d := by
          apply eq_of_sum_eq_of_linearIndepOn hsli
          · intro w hw
            have hwne : (Finsupp.single u (1 : ℝ)) w ≠ 0 :=
              Finsupp.mem_support_iff.mp hw
            have hwu : w = u := by
              by_contra hne
              apply hwne
              rw [Finsupp.single_apply, if_neg (Ne.symm hne)]
            subst hwu
            exact hu
          · exact fun w hw => (hdsupp hw).1
          · rw [hdsum, Finsupp.sum_single_index (by simp), one_smul]
        have hdu : d u = 0 := Finsupp.notMem_support_iff.mp
          fun hw => (hdsupp hw).2 (Set.mem_singleton_iff.mpr rfl)
        have hcoord := congrFun (congrArg DFunLike.coe hsingle) u
        rw [Finsupp.single_eq_same, hdu] at hcoord
        exact one_ne_zero hcoord
      exact hv_rel _ hface0 hne0 hvγ₀
    obtain ⟨w, hwδ, hwr⟩ := hmin r
    have hw' : w ∈ PointedCone.hull ℝ s := by
      rw [hδeq]
      exact hwδ
    obtain ⟨β, hβsupp, hβpos, hβsum⟩ := mem_hull_set.mp hw'
    have hwr_eq : w.1 r = ∑ y ∈ β.support, β y * y.1 r := by
      rw [← hβsum]
      exact hcoord_sum c₀ β r
    obtain ⟨u, huβ, huy⟩ : ∃ u ∈ β.support, 0 < u.1 r := by
      by_contra hcon
      push_neg at hcon
      have h0 : (∑ y ∈ β.support, β y * y.1 r) = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        have hy0 : y.1 r = 0 := le_antisymm (hcon y hy)
          (hgen_nonneg c₀ δ hδ y
            (by rw [← hδeq]; exact subset_hull (hβsupp (Finset.mem_coe.mpr hy))) r)
        rw [hy0, mul_zero]
      rw [hwr_eq, h0] at hwr
      exact lt_irrefl 0 hwr
    have hv_eq : v.1 r = ∑ y ∈ α.support, α y * y.1 r := by
      rw [← hαsum]
      exact hcoord_sum c₀ α r
    have hus : u ∈ s := hβsupp (Finset.mem_coe.mpr huβ)
    have huα : u ∈ α.support :=
      Finsupp.mem_support_iff.mpr (ne_of_gt (hαpos' u hus))
    have hle : α u * u.1 r ≤ v.1 r := by
      rw [hv_eq]
      exact Finset.single_le_sum
        (fun y hy => mul_nonneg (hαpos y)
          (hgen_nonneg c₀ δ hδ y
            (by rw [← hδeq]; exact subset_hull (hαsupp (Finset.mem_coe.mpr hy))) r)) huα
    exact lt_of_lt_of_le (mul_pos (hαpos' u hus) huy) hle
  intro c d h hle
  by_cases hdc : K.faceLE c₀ d
  · have hc0c : K.faceLE c₀ c := htrans c₀ d c hdc hle
    have hraysc : K.rays c₀ ⊆ K.rays c := hrays_subset c₀ c hc0c
    have hraysd : K.rays c₀ ⊆ K.rays d := hrays_subset c₀ d hdc
    have hfan_c := hcof c hraysc hc0c
    have hfan_d := hcof d hraysd hdc
    obtain ⟨hσcmem, hwσc, hwrelc, -, -, hconesc⟩ :=
      isFanRationalStarSubdivision_iff.mp hfan_c
    obtain ⟨hσdmem, hwσd, hwreld, -, -, hconesd⟩ :=
      isFanRationalStarSubdivision_iff.mp hfan_d
    have hρE2 : ∀ z : (K.rays c₀ → ℝ) × ℝ,
        ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
          (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
            LinearMap.id) z)
        = ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysd)).prodMap
            LinearMap.id) z := by
      intro z
      refine Prod.ext (funext fun r => ?_) rfl
      simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
        Function.ExtendByZero.linearMap_apply, LinearMap.funLeft_apply]
      by_cases hr : r.1 ∈ K.rays c₀
      · obtain ⟨r₁, hr₁⟩ : ∃ r₁ : K.rays c₀,
            Set.inclusion hraysc r₁ = Set.inclusion h r :=
          ⟨⟨r.1, hr⟩, Subtype.ext rfl⟩
        obtain ⟨r₂, hr₂⟩ : ∃ r₂ : K.rays c₀, Set.inclusion hraysd r₂ = r :=
          ⟨⟨r.1, hr⟩, Subtype.ext rfl⟩
        rw [← hr₁, ← hr₂,
          Function.Injective.extend_apply (Set.inclusion_injective hraysc),
          Function.Injective.extend_apply (Set.inclusion_injective hraysd)]
        have e1 : r₁.1 = r.1 := congrArg Subtype.val hr₁
        have e2 : r₂.1 = r.1 := congrArg Subtype.val hr₂
        have e12 : r₁ = r₂ := Subtype.ext (e1.trans e2.symm)
        rw [e12]
      · have hnr1 : ¬ ∃ r₁ : K.rays c₀,
            Set.inclusion hraysc r₁ = Set.inclusion h r := by
          rintro ⟨r₁, hr₁⟩
          apply hr
          have hval : r₁.1 = r.1 := congrArg Subtype.val hr₁
          rw [← hval]
          exact r₁.2
        have hnr2 : ¬ ∃ r₂ : K.rays c₀, Set.inclusion hraysd r₂ = r := by
          rintro ⟨r₂, hr₂⟩
          apply hr
          have hval : r₂.1 = r.1 := congrArg Subtype.val hr₂
          rw [← hval]
          exact r₂.2
        rw [Function.extend_apply' _ _ _ hnr1,
          Function.extend_apply' _ _ _ hnr2]
        simp only [Pi.zero_apply]
    have hδmap_eq : (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
        (Set.inclusion hraysc)).prodMap LinearMap.id)).map
        ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) =
        δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
          (Set.inclusion hraysd)).prodMap LinearMap.id) := by
      ext x
      constructor
      · intro hx
        obtain ⟨z, hzδc, hzx⟩ := PointedCone.mem_map.mp hx
        obtain ⟨z₀, hz₀δ, hz₀x⟩ := PointedCone.mem_map.mp hzδc
        rw [← hzx, ← hz₀x, hρE2]
        exact PointedCone.mem_map.mpr ⟨z₀, hz₀δ, rfl⟩
      · intro hx
        obtain ⟨z₀, hz₀δ, hz₀x⟩ := PointedCone.mem_map.mp hx
        rw [← hz₀x]
        exact PointedCone.mem_map.mpr
          ⟨((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
              LinearMap.id) z₀,
            PointedCone.mem_map.mpr ⟨z₀, hz₀δ, rfl⟩, hρE2 z₀⟩
    have hδcsupp : ∀ w ∈ δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
        (Set.inclusion hraysc)).prodMap LinearMap.id),
        ∀ r : K.rays c, r.1 ∉ K.rays d → w.1 r = 0 := by
      intro w hw r hr
      obtain ⟨z, hzδ, hzw⟩ := PointedCone.mem_map.mp hw
      rw [← hzw]
      simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
        Function.ExtendByZero.linearMap_apply]
      rw [Function.extend_apply' _ _ _ (by
        rintro ⟨r₁, hr₁⟩
        apply hr
        have hval : r₁.1 = r.1 := congrArg Subtype.val hr₁
        rw [← hval]
        exact hraysd r₁.2)]
      simp only [Pi.zero_apply]
    have hvcsupp : ∀ r : K.rays c, r.1 ∉ K.rays d →
        (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
          LinearMap.id) v).1 r = 0 :=
      fun r hr => hδcsupp _ (PointedCone.mem_map.mpr ⟨v, hv_mem, rfl⟩) r hr
    have hmapsup : ∀ (τ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        τ ∈ (B.fan c).cones → γ.IsFaceOf τ →
        (γ ⊔ PointedCone.hull ℝ
          {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
            LinearMap.id) v}).map
          ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) =
        γ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ⊔
          PointedCone.hull ℝ
            {((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
              (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
                LinearMap.id) v)} := by
      intro τ γ hτBc hγface
      obtain ⟨s', hs'fin, hs'li, hs'τeq⟩ := B.isSimplicial c τ hτBc
      have hγeq : γ = PointedCone.hull ℝ (s' ∩ ↑γ) :=
        hγface.eq_hull_inter_of_eq_hull hs'τeq.symm
      have hκeq : γ ⊔ PointedCone.hull ℝ
          {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
            LinearMap.id) v} =
          PointedCone.hull ℝ ((s' ∩ ↑γ) ∪
            {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
              LinearMap.id) v}) := by
        conv_lhs => rw [hγeq]
        exact (Submodule.span_union _ _).symm
      apply le_antisymm
      · intro x hx
        obtain ⟨z, hzκ, hzx⟩ := PointedCone.mem_map.mp hx
        obtain ⟨η, hηsupp, hηpos, hηsum⟩ := mem_hull_set.mp
          (show z ∈ PointedCone.hull ℝ ((s' ∩ ↑γ) ∪
              {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
                LinearMap.id) v}) from by rwa [hκeq] at hzκ)
        rw [← hzx, ← hηsum]
        have hρz : ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id) (η.sum fun m s => s • m) = ∑ y ∈ η.support, η y •
              (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id) y) := by
          simp only [Finsupp.sum, map_sum, map_smul]
        rw [hρz]
        apply sum_mem
        intro y hy
        have hyT : y ∈ (s' ∩ ↑γ) ∪
            {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
              LinearMap.id) v} := hηsupp (Finset.mem_coe.mpr hy)
        rcases hyT with hyγ | hyw
        · have hle1 : γ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id) ≤ γ.map
              ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ⊔
              PointedCone.hull ℝ
                {((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
                  (((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hraysc)).prodMap LinearMap.id) v)} := le_sup_left
          exact hle1 ((γ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id)).smul_mem (hηpos y)
            (PointedCone.mem_map.mpr ⟨y, by rw [hγeq]; exact subset_hull hyγ, rfl⟩))
        · obtain rfl : y = ((Function.ExtendByZero.linearMap ℝ ℝ
            (Set.inclusion hraysc)).prodMap LinearMap.id) v :=
            Set.mem_singleton_iff.mp hyw
          have hle2 : PointedCone.hull ℝ
              {((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
                (((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hraysc)).prodMap LinearMap.id) v)} ≤
              γ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ⊔
              PointedCone.hull ℝ
                {((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
                  (((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hraysc)).prodMap LinearMap.id) v)} := le_sup_right
          exact hle2 ((PointedCone.hull ℝ
            {((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
              (((Function.ExtendByZero.linearMap ℝ ℝ
                (Set.inclusion hraysc)).prodMap LinearMap.id) v)}).smul_mem
            (hηpos _) (subset_hull (Set.mem_singleton_iff.mpr rfl)))
      · apply sup_le
        · exact hmap_mono d c h _ _ le_sup_left
        · apply Submodule.span_le.mpr
          rw [Set.singleton_subset_iff]
          have hle2 : PointedCone.hull ℝ
              {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
                LinearMap.id) v} ≤ γ ⊔ PointedCone.hull ℝ
              {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
                LinearMap.id) v} := le_sup_right
          exact PointedCone.mem_map.mpr
            ⟨((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
                LinearMap.id) v,
              hle2 (subset_hull (Set.mem_singleton_iff.mpr rfl)), rfl⟩
    have hτ₀ : ∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
        τ ∈ (B.fan c).cones →
        δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
          LinearMap.id) ≤ τ →
        ∃ τ₀ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
          τ₀ ∈ (B.fan c).cones ∧ τ₀.IsFaceOf τ ∧
          δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
            LinearMap.id) ≤ τ₀ ∧
          (∀ w ∈ τ₀, ∀ r : K.rays c, r.1 ∉ K.rays d → w.1 r = 0) ∧
          (∀ x ∈ τ, (∀ r : K.rays c, r.1 ∉ K.rays d → x.1 r = 0) → x ∈ τ₀) := by
      intro τ hτBc hδcτ
      obtain ⟨s', hs'fin, hs'li, hs'τeq⟩ := B.isSimplicial c τ hτBc
      set T' := {y ∈ s' | ∀ r : K.rays c, r.1 ∉ K.rays d → y.1 r = 0} with hT'def
      have hT'sub : T' ⊆ s' := fun y hy => hy.1
      have hface : (PointedCone.hull ℝ T').IsFaceOf τ := by
        rw [← hs'τeq]
        exact isFaceOf_hull_of_subset hs'li hT'sub
      have hmem : ∀ x ∈ τ, (∀ r : K.rays c, r.1 ∉ K.rays d → x.1 r = 0) →
          x ∈ PointedCone.hull ℝ T' := by
        intro x hxτ hxsupp
        have hx' : x ∈ PointedCone.hull ℝ s' := by
          rw [hs'τeq]
          exact hxτ
        obtain ⟨ξ, hξsupp, hξpos, hξsum⟩ := mem_hull_set.mp hx'
        rw [mem_hull_set]
        refine ⟨ξ, ?_, hξpos, hξsum⟩
        intro w hw
        have hwne : ξ w ≠ 0 := Finsupp.mem_support_iff.mp hw
        have hws : w ∈ s' := hξsupp hw
        refine ⟨hws, ?_⟩
        intro r hr
        have hsum0 : (∑ y ∈ ξ.support, ξ y * y.1 r) = 0 := by
          rw [← hcoord_sum c ξ r, hξsum]
          exact hxsupp r hr
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg
          (fun y hy => mul_nonneg (hξpos y)
            (hgen_nonneg c τ hτBc y
              (by rw [← hs'τeq]; exact subset_hull (hξsupp (Finset.mem_coe.mpr hy))) r))).mp
          hsum0 w (Finset.mem_coe.mp hw)
        rcases mul_eq_zero.mp hterm with h0 | h0
        · exact absurd h0 hwne
        · exact h0
      refine ⟨PointedCone.hull ℝ T',
        (B.fan c).mem_of_isFaceOf hτBc hface, hface,
        fun x hx => hmem x (hδcτ hx) (hδcsupp x hx), ?_, hmem⟩
      intro w hw r hr
      obtain ⟨η, hηsupp, hηpos, hηsum⟩ := mem_hull_set.mp hw
      rw [← hηsum, hcoord_sum c η r]
      apply Finset.sum_eq_zero
      intro y hy
      have hyT : y ∈ T' := hηsupp (Finset.mem_coe.mpr hy)
      rw [hyT.2 r hr, mul_zero]
    ext κd
    constructor
    · intro hκd
      rw [hconesd (hE_ne d hraysd)] at hκd
      rcases hκd with ⟨hκdBd, hσdκ⟩ |
        ⟨τd, hτdBd, hδdτ, γd, hγdface, hσdγ, rfl⟩
      · have hfc := B.face_compat c d h hle
        rw [hfc] at hκdBd
        obtain ⟨σ, ⟨hσBc, hσsupp⟩, rfl⟩ := hκdBd
        refine ⟨σ, ⟨?_, hσsupp⟩, rfl⟩
        rw [hconesc (hE_ne c hraysc)]
        refine Set.mem_union_left _ ⟨hσBc, ?_⟩
        intro hδcσ
        apply hσdκ
        rw [← hδmap_eq]
        exact hmap_mono d c h _ _ hδcσ
      · have hγdBd : γd ∈ (B.fan d).cones :=
          (B.fan d).mem_of_isFaceOf hτdBd hγdface
        obtain ⟨γ, ⟨hγBc, hγsupp⟩, hγeq2⟩ :
            ∃ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
              (γ ∈ (B.fan c).cones ∧
                ∀ w ∈ γ, ∀ r : K.rays c, r.1 ∉ K.rays d → w.1 r = 0) ∧
              γ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id) = γd := by
          rw [B.face_compat c d h hle] at hγdBd
          exact hγdBd
        obtain ⟨τ, ⟨hτBc, hτsupp⟩, hτeq2⟩ :
            ∃ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
              (τ ∈ (B.fan c).cones ∧
                ∀ w ∈ τ, ∀ r : K.rays c, r.1 ∉ K.rays d → w.1 r = 0) ∧
              τ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id) = τd := by
          rw [B.face_compat c d h hle] at hτdBd
          exact hτdBd
        have hγτ : γ ≤ τ := hle_of_ρle d c h γ τ hγsupp hτsupp
          (by rw [hγeq2, hτeq2]; exact hγdface.le)
        have hγface : γ.IsFaceOf τ := (B.fan c).isFaceOf_of_le hτBc hγBc hγτ
        have hδcτ : δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
            (Set.inclusion hraysc)).prodMap LinearMap.id) ≤ τ :=
          hle_of_ρle d c h _ _ hδcsupp hτsupp
            (by rw [hδmap_eq, hτeq2]; exact hδdτ)
        have hδcγ : ¬ δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
            (Set.inclusion hraysc)).prodMap LinearMap.id) ≤ γ :=
          fun hle2 => hσdγ (by
            rw [← hδmap_eq, ← hγeq2]; exact hmap_mono d c h _ _ hle2)
        refine ⟨γ ⊔ PointedCone.hull ℝ
          {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
            LinearMap.id) v}, ⟨?_, ?_⟩, ?_⟩
        · rw [hconesc (hE_ne c hraysc)]
          exact Set.mem_union_right _ ⟨τ, hτBc, hδcτ, γ, hγface, hδcγ, rfl⟩
        · intro w hw r hr
          obtain ⟨s', hs'fin, hs'li, hs'τeq⟩ := B.isSimplicial c τ hτBc
          have hγeq : γ = PointedCone.hull ℝ (s' ∩ ↑γ) :=
            hγface.eq_hull_inter_of_eq_hull hs'τeq.symm
          have hκeq : γ ⊔ PointedCone.hull ℝ
              {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
                LinearMap.id) v} =
              PointedCone.hull ℝ ((s' ∩ ↑γ) ∪
                {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
                  LinearMap.id) v}) := by
            conv_lhs => rw [hγeq]
            exact (Submodule.span_union _ _).symm
          obtain ⟨η, hηsupp, hηpos, hηsum⟩ := mem_hull_set.mp
            (show w ∈ PointedCone.hull ℝ ((s' ∩ ↑γ) ∪
                {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
                  LinearMap.id) v}) from by rwa [hκeq] at hw)
          rw [← hηsum, hcoord_sum c η r]
          apply Finset.sum_eq_zero
          intro y hy
          have hyT : y ∈ (s' ∩ ↑γ) ∪
              {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
                LinearMap.id) v} := hηsupp (Finset.mem_coe.mpr hy)
          rcases hyT with hyγ | hyw
          · have hyγmem : y ∈ γ := by
              rw [hγeq]
              exact subset_hull hyγ
            rw [hγsupp y hyγmem r hr, mul_zero]
          · rw [Set.mem_singleton_iff.mp hyw, hvcsupp r hr, mul_zero]
        · beta_reduce
          rw [hmapsup τ γ hτBc hγface, hγeq2, hρE2]
    · intro hκd
      obtain ⟨κ, ⟨hκB'c, hκsupp⟩, rfl⟩ := hκd
      rw [hconesc (hE_ne c hraysc)] at hκB'c
      rcases hκB'c with ⟨hσBc, hσδc⟩ |
        ⟨τ, hτBc, hδcτ, γ, hγface, hδcγ, rfl⟩
      · rw [hconesd (hE_ne d hraysd)]
        refine Set.mem_union_left _ ⟨?_, ?_⟩
        · rw [B.face_compat c d h hle]
          exact ⟨κ, ⟨hσBc, hκsupp⟩, rfl⟩
        · intro hδdκ
          apply hσδc
          exact hle_of_ρle d c h _ _ hδcsupp hκsupp
            (by rw [hδmap_eq]; exact hδdκ)
      · obtain ⟨τ₀, hτ₀Bc, hτ₀face, hδcτ₀, hτ₀supp, hτ₀mem⟩ :=
          hτ₀ τ hτBc hδcτ
        have hle1γ : γ ≤ γ ⊔ PointedCone.hull ℝ
            {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
              LinearMap.id) v} := le_sup_left
        have hγτ₀ : γ ≤ τ₀ := fun x hx =>
          hτ₀mem x (hγface.le hx) (hκsupp x (hle1γ hx))
        have hγface₀ : γ.IsFaceOf τ₀ :=
          (hγface.isFaceOf_iff_le hτ₀face).mpr hγτ₀
        have hγdface : (γ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id)).IsFaceOf
            (τ₀.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id)) := by
          refine ⟨hmap_mono d c h _ _ hγτ₀, ?_⟩
          intro x y a hx hy ha hmem
          obtain ⟨t1, ht1τ₀, hxt1⟩ := PointedCone.mem_map.mp hx
          obtain ⟨t2, ht2τ₀, hyt2⟩ := PointedCone.mem_map.mp hy
          rw [← hxt1, ← hyt2, ← map_smul, ← map_add] at hmem
          obtain ⟨g, hgγ, hg⟩ := PointedCone.mem_map.mp hmem
          have hsumτ₀ : a • t1 + t2 ∈ τ₀ :=
            add_mem (τ₀.smul_mem ha.le ht1τ₀) ht2τ₀
          have hsumE : a • t1 + t2 = g := by
            have h1 := hEρ_gen d c h (a • t1 + t2) (fun r hr => by
              simp [hτ₀supp t1 ht1τ₀ r hr, hτ₀supp t2 ht2τ₀ r hr])
            have h2 := hEρ_gen d c h g (hκsupp g (hle1γ hgγ))
            rw [← h1, ← hg, h2]
          have ht1γ : t1 ∈ γ :=
            hγface₀.mem_of_smul_add_mem ht1τ₀ ht2τ₀ ha
              (by rw [hsumE]; exact hgγ)
          rw [← hxt1]
          exact PointedCone.mem_map.mpr ⟨t1, ht1γ, rfl⟩
        have hδdτd : δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
            (Set.inclusion hraysd)).prodMap LinearMap.id) ≤
            τ₀.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id) := by
          rw [← hδmap_eq]
          exact hmap_mono d c h _ _ hδcτ₀
        have hδdγd : ¬ δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
            (Set.inclusion hraysd)).prodMap LinearMap.id) ≤
            γ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id) :=
          fun hle2 => hδcγ (hle_of_ρle d c h _ _ hδcsupp
            (fun w hw r hr => hκsupp w (hle1γ hw) r hr)
            (by rw [hδmap_eq]; exact hle2))
        rw [hconesd (hE_ne d hraysd)]
        refine Set.mem_union_right _
          ⟨τ₀.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id), ?_, hδdτd,
            γ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id), hγdface, hδdγd, ?_⟩
        · rw [B.face_compat c d h hle]
          exact ⟨τ₀, ⟨hτ₀Bc, hτ₀supp⟩, rfl⟩
        · beta_reduce
          rw [hmapsup τ γ hτBc hγface, hρE2]
  · by_cases hc0c : K.faceLE c₀ c
    · have hraysc : K.rays c₀ ⊆ K.rays c := hrays_subset c₀ c hc0c
      obtain ⟨r₀, hr₀d⟩ : ∃ r₀ : K.rays c₀, r₀.1 ∉ K.rays d := by
        by_contra hcon
        push_neg at hcon
        exact hdc (hfaceLE_of_rays c₀ d c hc0c hle (fun x hx => hcon ⟨x, hx⟩))
      have hfc := B.face_compat c d h hle
      have h' : B' d = B.fan d := hunch d hdc
      obtain ⟨-, -, -, -, -, hconesc⟩ :=
        isFanRationalStarSubdivision_iff.mp (hcof c hraysc hc0c)
      ext κd
      constructor
      · intro hκd
        rw [h'] at hκd
        rw [hfc] at hκd
        obtain ⟨σ, ⟨hσBc, hσsupp⟩, rfl⟩ := hκd
        refine ⟨σ, ⟨?_, hσsupp⟩, rfl⟩
        rw [hconesc (hE_ne c hraysc)]
        refine Set.mem_union_left _ ⟨hσBc, ?_⟩
        intro hδcσ
        obtain ⟨z, hzδ, hzr⟩ := hmin r₀
        have hmem1 : ((Function.ExtendByZero.linearMap ℝ ℝ
            (Set.inclusion hraysc)).prodMap LinearMap.id) z ∈ σ :=
          hδcσ (PointedCone.mem_map.mpr ⟨z, hzδ, rfl⟩)
        have hcoord := hσsupp _ hmem1 (Set.inclusion hraysc r₀) hr₀d
        simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
          Function.ExtendByZero.linearMap_apply] at hcoord
        rw [Function.Injective.extend_apply (Set.inclusion_injective hraysc)]
          at hcoord
        exact absurd hcoord (ne_of_gt hzr)
      · intro hκd
        obtain ⟨κ, ⟨hκB'c, hκsupp⟩, rfl⟩ := hκd
        rw [h']
        rw [hfc]
        rw [hconesc (hE_ne c hraysc)] at hκB'c
        rcases hκB'c with ⟨hσBc, -⟩ |
          ⟨τ, hτBc, hδcτ, γ, hγface, hδcγ, rfl⟩
        · exact ⟨κ, ⟨hσBc, hκsupp⟩, rfl⟩
        · exfalso
          have hle2 : PointedCone.hull ℝ
              {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
                LinearMap.id) v} ≤ γ ⊔ PointedCone.hull ℝ
              {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
                LinearMap.id) v} := le_sup_right
          have hmemv : ((Function.ExtendByZero.linearMap ℝ ℝ
              (Set.inclusion hraysc)).prodMap LinearMap.id) v ∈
              γ ⊔ PointedCone.hull ℝ
              {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hraysc)).prodMap
                LinearMap.id) v} :=
            hle2 (subset_hull (Set.mem_singleton_iff.mpr rfl))
          have hcoord := hκsupp _ hmemv (Set.inclusion hraysc r₀) hr₀d
          simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
            Function.ExtendByZero.linearMap_apply] at hcoord
          rw [Function.Injective.extend_apply (Set.inclusion_injective hraysc)]
            at hcoord
          exact absurd hcoord (ne_of_gt (hv_pos r₀))
    · rw [hunch c hc0c, hunch d hdc]
      exact B.face_compat c d h hle

end HodgeAtoms
