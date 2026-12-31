module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_fan_support_simplicial
import Mathlib.Geometry.Convex.Cone.Face.Basic

/-!
# Star subdivision of a cobordism: boundaries fixed off the boundary

Clause (3) of star_preserves_cobordism: when the center cone lies in neither boundary,
both boundary cone families are unchanged by the subdivision, in every cell.
-/

public section

namespace HodgeAtoms

open Filter Topology PointedCone

universe u

/-- If the center cone `δ` lies in neither boundary of `B` over `c₀`, then the lower
and upper boundary cones are unchanged in every cell by the rational star subdivision. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_boundary_unchanged"]
theorem ConeComplex.Cobordism.star_boundary_unchanged {K : ConeComplex.{u}} {B : K.Cobordism}
    {B' : ∀ c : K.Cell, TauCeti.Toric.Fan (K.heightLattice c)}
    {c₀ : K.Cell} {δ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    {v : (K.rays c₀ → ℝ) × ℝ}
    (hsub : B.IsRationalStarSubdivisionAt B' c₀ δ v)
    (hδ : δ ∈ (B.fan c₀).cones)
    (hv_mem : v ∈ δ)
    (hv_rel : ∀ τ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ), τ.IsFaceOf δ → τ ≠ δ → v ∉ τ)
    (hv_ne : v ≠ 0)
    (hbound : δ ∉ fanBoundaryCones (B.fan c₀) (0, -1) ∧
      δ ∉ fanBoundaryCones (B.fan c₀) (0, 1)) :
    ∀ c, fanBoundaryCones (B' c) (0, -1) = fanBoundaryCones (B.fan c) (0, -1) ∧
      fanBoundaryCones (B' c) (0, 1) = fanBoundaryCones (B.fan c) (0, 1) := by
  classical
  obtain ⟨hmin, hcof, hunch⟩ :=
    ConeComplex.Cobordism.isRationalStarSubdivisionAt_iff.mp hsub
  have hE_inj : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c),
      Function.Injective
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) := by
    intro c h x y hxy
    have h2 : x.2 = y.2 := by
      have h3 := congrArg Prod.snd hxy
      simpa using h3
    refine Prod.ext ?_ h2
    funext r
    have h1 := congrFun (congrArg Prod.fst hxy) (Set.inclusion h r)
    simp only [LinearMap.prodMap_apply, Function.ExtendByZero.linearMap_apply] at h1
    rwa [(Set.inclusion_injective h).extend_apply x.1 0 r,
      (Set.inclusion_injective h).extend_apply y.1 0 r] at h1
  have hρE : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c)
      (z : (K.rays c₀ → ℝ) × ℝ),
      ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
        (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) z) = z := by
    intro c h z
    refine Prod.ext (funext fun r => ?_) rfl
    simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
      Function.ExtendByZero.linearMap_apply, LinearMap.funLeft_apply]
    exact (Set.inclusion_injective h).extend_apply z.1 0 r
  have hEρ : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c)
      (z : (K.rays c → ℝ) × ℝ),
      (∀ r : K.rays c, r.1 ∉ K.rays c₀ → z.1 r = 0) →
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id)
        (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) z) = z := by
    intro c h z hzH
    refine Prod.ext (funext fun r => ?_) rfl
    by_cases hr : r.1 ∈ K.rays c₀
    · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : K.rays c₀, Set.inclusion h r₀ = r :=
        ⟨⟨r.1, hr⟩, Subtype.ext rfl⟩
      rw [← hr₀]
      simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
        Function.ExtendByZero.linearMap_apply]
      rw [Function.Injective.extend_apply (Set.inclusion_injective h)]
      simp only [LinearMap.prodMap_apply, LinearMap.id_apply,
        LinearMap.funLeft_apply]
    · have hnot : ¬ ∃ r₀ : K.rays c₀, Set.inclusion h r₀ = r := by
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
  have hcoord_sum : ∀ (c : K.Cell) (η : ((K.rays c → ℝ) × ℝ) →₀ ℝ) (r : K.rays c),
      (η.sum fun m s => s • m).1 r = ∑ y ∈ η.support, η y * y.1 r := by
    intro c η r
    simp [Finsupp.sum, Finset.sum_apply, smul_eq_mul, Prod.fst_sum]
  have hgen_nonneg : ∀ (c : K.Cell) (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      κ ∈ (B.fan c).cones → ∀ w ∈ κ, ∀ r : K.rays c, 0 ≤ w.1 r := by
    intro c κ hκ w hw r
    have hwsupp : w ∈ (B.fan c).support :=
      (B.fan c).mem_support.mpr ⟨κ, hκ, hw⟩
    have hmem : w.1 ∈ (PointedCone.positive ℝ (K.rays c → ℝ) : Set _) := by
      rw [← B.image_support c]
      exact ⟨w, hwsupp, rfl⟩
    exact Pi.le_def.mp ((PointedCone.mem_positive ℝ _).mp hmem) r
  have hsuppE : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c), K.faceLE c₀ c →
      ∀ z₀ ∈ (B.fan c₀).support,
      (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) z₀) ∈ (B.fan c).support := by
    intro c h hc z₀ hz₀
    obtain ⟨κ₀, hκ₀, hz₀κ₀⟩ := (B.fan c₀).mem_support.mp hz₀
    have hfc := B.face_compat c c₀ h hc
    rw [hfc] at hκ₀
    obtain ⟨κ, ⟨hκ, hκsupp⟩, rfl⟩ := hκ₀
    obtain ⟨z, hzκ, hzρ⟩ := PointedCone.mem_map.mp hz₀κ₀
    refine (B.fan c).mem_support.mpr ⟨κ, hκ, ?_⟩
    have hEρz := hEρ c h z (hκsupp z hzκ)
    rw [← hzρ, hEρz]
    exact hzκ
  have hsuppH : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c), K.faceLE c₀ c →
      ∀ z ∈ (B.fan c).support,
      (∀ r : K.rays c, r.1 ∉ K.rays c₀ → z.1 r = 0) →
      (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) z) ∈
        (B.fan c₀).support := by
    intro c h hc z hz hzH
    obtain ⟨κ, hκ, hzκ⟩ := (B.fan c).mem_support.mp hz
    obtain ⟨s, hsfin, hsli, hκeq⟩ := B.isSimplicial c κ hκ
    have hzκ' : z ∈ PointedCone.hull ℝ s := by
      rw [hκeq]
      exact hzκ
    obtain ⟨ξ, hξsupp, hξpos, hξsum⟩ := mem_hull_set.mp hzκ'
    have hgen : ∀ w ∈ s, ∀ r : K.rays c, 0 ≤ w.1 r := fun w hw r =>
      hgen_nonneg c κ hκ w (by rw [← hκeq]; exact subset_hull hw) r
    set T := {y ∈ s | ∀ r : K.rays c, r.1 ∉ K.rays c₀ → y.1 r = 0} with hTdef
    have hTsub : T ⊆ s := fun y hy => hy.1
    have hFface : (PointedCone.hull ℝ T).IsFaceOf κ := by
      rw [← hκeq]
      exact isFaceOf_hull_of_subset hsli hTsub
    have hzF : z ∈ PointedCone.hull ℝ T := by
      rw [mem_hull_set]
      refine ⟨ξ, ?_, hξpos, hξsum⟩
      intro w hw
      have hwne : ξ w ≠ 0 := Finsupp.mem_support_iff.mp hw
      have hws : w ∈ s := hξsupp hw
      refine ⟨hws, ?_⟩
      intro r hr
      have hsum0 : (∑ y ∈ ξ.support, ξ y * y.1 r) = 0 := by
        rw [← hcoord_sum c ξ r, hξsum]
        exact hzH r hr
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun y hy => mul_nonneg (hξpos y)
          (hgen y (hξsupp (Finset.mem_coe.mp hy)) r))).mp hsum0 w
        (Finset.mem_coe.mp hw)
      rcases mul_eq_zero.mp hterm with h0 | h0
      · exact absurd h0 hwne
      · exact h0
    have hFmem : PointedCone.hull ℝ T ∈ (B.fan c).cones :=
      (B.fan c).mem_of_isFaceOf hκ hFface
    have hFsupp : ∀ v ∈ PointedCone.hull ℝ T, ∀ r : K.rays c,
        r.1 ∉ K.rays c₀ → v.1 r = 0 := by
      intro v hv r hr
      obtain ⟨η, hηsupp, hηpos, hηsum⟩ := mem_hull_set.mp hv
      rw [← hηsum, hcoord_sum c η r]
      apply Finset.sum_eq_zero
      intro y hy
      have hyT : y ∈ T := hηsupp (Finset.mem_coe.mpr hy)
      rw [hyT.2 r hr, mul_zero]
    have hρFmem : ((PointedCone.hull ℝ T).map
        ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)) ∈
        (B.fan c₀).cones := by
      rw [B.face_compat c c₀ h hc]
      exact ⟨PointedCone.hull ℝ T, ⟨hFmem, hFsupp⟩, rfl⟩
    exact (B.fan c₀).mem_support.mpr ⟨_, hρFmem, PointedCone.mem_map.mpr ⟨z, hzF, rfl⟩⟩
  have htransfer : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c), K.faceLE c₀ c →
      ∀ t : ℝ,
      (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id)) ∈ fanBoundaryCones (B.fan c) (0, t) →
      δ ∈ fanBoundaryCones (B.fan c₀) (0, t) := by
    intro c h hc t hσbd
    rw [mem_fanBoundaryCones] at hσbd
    obtain ⟨hσmem, q', hq'σ, hq'rel, hq'exit⟩ := hσbd
    obtain ⟨q₀, hq₀δ, hq₀eq⟩ := PointedCone.mem_map.mp hq'σ
    have hq₀rel : ∀ τ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ),
        τ.IsFaceOf δ → τ ≠ δ → q₀ ∉ τ := by
      intro τ hτface hτne hq₀τ
      apply hq'rel (τ.map ((Function.ExtendByZero.linearMap ℝ ℝ
        (Set.inclusion h)).prodMap LinearMap.id))
        (hτface.map _ (hE_inj c h)) ?_ ?_
      · intro heq
        apply hτne
        ext x
        constructor
        · intro hx
          have hmem : ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id) x ∈ δ.map
              ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id) := by
            rw [← heq]
            exact PointedCone.mem_map.mpr ⟨x, hx, rfl⟩
          obtain ⟨y, hyδ, hyx⟩ := PointedCone.mem_map.mp hmem
          have hyx' : y = x := hE_inj c h hyx
          rwa [hyx'] at hyδ
        · intro hx
          have hmem : ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
              LinearMap.id) x ∈ δ.map
              ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id) :=
            PointedCone.mem_map.mpr ⟨x, hx, rfl⟩
          rw [← heq] at hmem
          obtain ⟨y, hyτ, hyx⟩ := PointedCone.mem_map.mp hmem
          have hyx' : y = x := hE_inj c h hyx
          rwa [hyx'] at hyτ
      · rw [← hq₀eq]
        exact PointedCone.mem_map.mpr ⟨q₀, hq₀τ, rfl⟩
    refine mem_fanBoundaryCones.mpr ⟨hδ, q₀, hq₀δ, hq₀rel, ?_⟩
    refine hq'exit.mono fun ε hεout hεin => hεout ?_
    have hEq : q' + ε • (0, t) =
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) (q₀ + ε • (0, t)) := by
      rw [map_add, map_smul, hq₀eq]
      simp [LinearMap.prodMap_apply]
    rw [hEq]
    exact hsuppE c h hc _ hεin
  intro c
  by_cases hc : K.faceLE c₀ c
  · have hrays : K.rays c₀ ⊆ K.rays c :=
      (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.1 _ _ hc
    have heq_t : ∀ (t : ℝ) (hmem : ∀ κ ∈ fanBoundaryCones (B.fan c) (0, t),
        ∀ τ, τ.IsFaceOf κ → τ ∈ fanBoundaryCones (B.fan c) (0, t))
        (htb : δ ∉ fanBoundaryCones (B.fan c₀) (0, t)),
        fanBoundaryCones (B' c) (0, t) = fanBoundaryCones (B.fan c) (0, t) := by
      intro t hmem htb
      have hfan := hcof c hrays hc
      obtain ⟨hσmem, hwσ, hwrel, -, -, hcones'⟩ :=
        isFanRationalStarSubdivision_iff.mp hfan
      have hwne : ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hrays)).prodMap
          LinearMap.id) v ≠ 0 := by
        intro h0
        apply hv_ne
        have h1 : (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hrays)) v.1 = 0 := by
          simpa using congrArg Prod.fst h0
        have h2 : v.2 = 0 := by
          simpa using congrArg Prod.snd h0
        refine Prod.ext ?_ h2
        funext r
        have hr := congrFun h1 (Set.inclusion hrays r)
        simp only [Function.ExtendByZero.linearMap_apply] at hr
        rw [(Set.inclusion_injective hrays).extend_apply v.1 0 r] at hr
        simpa using hr
      have hsimp := starFan_support_simplicial hfan hwne (B.isSimplicial c)
      ext κ
      constructor
      · intro hκbd
        rw [mem_fanBoundaryCones] at hκbd
        obtain ⟨hκmem', p, hpκ, hprel, hpexit⟩ := hκbd
        have hpexitΦ : ∀ᶠ ε : ℝ in 𝓝[>] 0,
            p + ε • (0, t) ∉ (B.fan c).support := by
          rw [← hsimp.1]
          exact hpexit
        rw [hcones' hwne] at hκmem'
        rcases hκmem' with ⟨hκΦ, -⟩ |
          ⟨τ, hτΦ, hστ, γ, hγface, hσγ, rfl⟩
        · exact mem_fanBoundaryCones.mpr ⟨hκΦ, p, hpκ, hprel, hpexitΦ⟩
        · exfalso
          obtain ⟨s, hsfin, hsli, hτeq⟩ := B.isSimplicial c τ hτΦ
          have hκleτ : γ ⊔ PointedCone.hull ℝ
              {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hrays)).prodMap
                LinearMap.id) v} ≤ τ :=
            sup_le hγface.le (Submodule.span_le.mpr
              (Set.singleton_subset_iff.mpr (hστ hwσ)))
          have hpτ : p ∈ τ := hκleτ hpκ
          have hpτ' : p ∈ PointedCone.hull ℝ s := by
            rw [hτeq]
            exact hpτ
          obtain ⟨ξ, hξsupp, hξpos, hξsum⟩ := mem_hull_set.mp hpτ'
          have hσfaceτ : (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
              (Set.inclusion hrays)).prodMap LinearMap.id)).IsFaceOf τ :=
            (B.fan c).isFaceOf_of_le hτΦ hσmem hστ
          have hσeq : (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
              (Set.inclusion hrays)).prodMap LinearMap.id)) =
              PointedCone.hull ℝ
                (s ∩ ↑(δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id))) :=
            hσfaceτ.eq_hull_inter_of_eq_hull hτeq.symm
          obtain ⟨α, hαsupp, hαpos, hαsum⟩ := mem_hull_set.mp
            (show ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hrays)).prodMap
                LinearMap.id) v ∈ PointedCone.hull ℝ
                (s ∩ ↑(δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id))) from by
              rwa [← hσeq])
          have hαpos' : ∀ u ∈ s ∩ ↑(δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
              (Set.inclusion hrays)).prodMap LinearMap.id)), 0 < α u := by
            intro u hu
            by_contra hnot
            have hαu : α u = 0 := le_antisymm (le_of_not_gt hnot) (hαpos u)
            have hli : LinearIndepOn ℝ id
                (s ∩ ↑(δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id))) := by
              rw [linearIndepOn_iff] at hsli ⊢
              intro l hl hlc
              apply hsli l _ hlc
              rw [Finsupp.mem_supported] at hl ⊢
              exact hl.trans Set.inter_subset_left
            have hface0 : (PointedCone.hull ℝ
                ((s ∩ ↑(δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id))) \ {u})).IsFaceOf
                (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id)) := by
              have h1 := isFaceOf_hull_of_subset
                (t := (s ∩ ↑(δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id))) \ {u})
                hli Set.sdiff_subset
              rwa [← hσeq] at h1
            have hwγ₀ : ((Function.ExtendByZero.linearMap ℝ ℝ
                (Set.inclusion hrays)).prodMap LinearMap.id) v ∈
                PointedCone.hull ℝ
                ((s ∩ ↑(δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id))) \ {u}) := by
              rw [mem_hull_set]
              refine ⟨α, ?_, hαpos, hαsum⟩
              intro w hw
              have hwne' : α w ≠ 0 := Finsupp.mem_support_iff.mp hw
              have hws : w ∈ s ∩ ↑(δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                (Set.inclusion hrays)).prodMap LinearMap.id)) := hαsupp hw
              refine ⟨hws, ?_⟩
              rw [Set.mem_singleton_iff]
              intro hwu
              subst hwu
              exact hwne' hαu
            have hne0 : PointedCone.hull ℝ
                ((s ∩ ↑(δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id))) \ {u}) ≠
                δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id) := by
              intro heq0
              have huσ : u ∈ δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id) := by
                have h1 : u ∈ PointedCone.hull ℝ
                    (s ∩ ↑(δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                      (Set.inclusion hrays)).prodMap LinearMap.id))) :=
                  subset_hull hu
                rwa [← hσeq] at h1
              have huγ₀ : u ∈ PointedCone.hull ℝ
                  ((s ∩ ↑(δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hrays)).prodMap LinearMap.id))) \ {u}) := by
                rw [heq0]
                exact huσ
              obtain ⟨d, hdsupp, -, hdsum⟩ := mem_hull_set.mp huγ₀
              have hsingle : Finsupp.single u (1 : ℝ) = d := by
                apply eq_of_sum_eq_of_linearIndepOn hsli
                · intro w hw
                  have hwne'' : (Finsupp.single u (1 : ℝ)) w ≠ 0 :=
                    Finsupp.mem_support_iff.mp hw
                  have hwu : w = u := by
                    by_contra hne
                    apply hwne''
                    rw [Finsupp.single_apply, if_neg (Ne.symm hne)]
                  subst hwu
                  exact hu.1
                · exact fun w hw => (hdsupp hw).1.1
                · rw [hdsum, Finsupp.sum_single_index (by simp), one_smul]
              have hdu : d u = 0 := Finsupp.notMem_support_iff.mp
                fun hw => (hdsupp hw).2 (Set.mem_singleton_iff.mpr rfl)
              have hcoord := congrFun (congrArg DFunLike.coe hsingle) u
              rw [Finsupp.single_eq_same, hdu] at hcoord
              exact one_ne_zero hcoord
            exact hwrel _ hface0 hne0 hwγ₀
          have hξpos' : ∀ y ∈ s ∩ ↑(δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
              (Set.inclusion hrays)).prodMap LinearMap.id)), 0 < ξ y := by
            intro y hy
            by_contra hnot
            have hξy : ξ y = 0 := le_antisymm (le_of_not_gt hnot) (hξpos y)
            have hγeq : γ = PointedCone.hull ℝ (s ∩ ↑γ) :=
              hγface.eq_hull_inter_of_eq_hull hτeq.symm
            have hκeq : γ ⊔ PointedCone.hull ℝ
                {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hrays)).prodMap
                  LinearMap.id) v} =
                PointedCone.hull ℝ ((s ∩ ↑γ) ∪
                  {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hrays)).prodMap
                    LinearMap.id) v}) := by
              conv_lhs => rw [hγeq]
              exact (Submodule.span_union _ _).symm
            obtain ⟨η, hηsupp, hηpos, hηsum⟩ := mem_hull_set.mp
              (show p ∈ PointedCone.hull ℝ ((s ∩ ↑γ) ∪
                  {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hrays)).prodMap
                    LinearMap.id) v}) from by rwa [← hκeq])
            have hηlc : (Finsupp.linearCombination ℝ id) η = p := by
              simp only [Finsupp.linearCombination_apply, id_eq]
              exact hηsum
            have hαlc : (Finsupp.linearCombination ℝ id) α =
                ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hrays)).prodMap
                  LinearMap.id) v := by
              simp only [Finsupp.linearCombination_apply, id_eq]
              exact hαsum
            have hsplit : η.erase (((Function.ExtendByZero.linearMap ℝ ℝ
                (Set.inclusion hrays)).prodMap LinearMap.id) v) +
                Finsupp.single (((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id) v)
                  (η (((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hrays)).prodMap LinearMap.id) v)) = η := by
              ext w
              by_cases hw : w = ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id) v
              · subst hw
                simp [Finsupp.erase_apply]
              · rw [Finsupp.add_apply, Finsupp.erase_apply, if_neg hw,
                  Finsupp.single_apply, if_neg (Ne.symm hw), add_zero]
            have herase_lc : (Finsupp.linearCombination ℝ id)
                (η.erase (((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id) v)) =
                p - (η (((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id) v)) •
                  (((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hrays)).prodMap LinearMap.id) v) := by
              have h3 := congrArg (Finsupp.linearCombination ℝ id) hsplit
              simp only [map_add, Finsupp.linearCombination_single, id_eq] at h3
              rw [hηlc] at h3
              exact eq_sub_of_add_eq h3
            have hξ'lc : (Finsupp.linearCombination ℝ id)
                (η.erase (((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id) v) +
                  (η (((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hrays)).prodMap LinearMap.id) v)) • α) = p := by
              rw [map_add, map_smul, herase_lc, hαlc]
              simp
            have huniq : η.erase (((Function.ExtendByZero.linearMap ℝ ℝ
                (Set.inclusion hrays)).prodMap LinearMap.id) v) +
                (η (((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id) v)) • α = ξ := by
              apply eq_of_sum_eq_of_linearIndepOn hsli
              · intro w hw
                have hwne'' : (η.erase (((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hrays)).prodMap LinearMap.id) v) +
                    (η (((Function.ExtendByZero.linearMap ℝ ℝ
                      (Set.inclusion hrays)).prodMap LinearMap.id) v)) • α) w ≠ 0 :=
                  Finsupp.mem_support_iff.mp hw
                rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hwne''
                by_cases h1 : (η.erase (((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hrays)).prodMap LinearMap.id) v)) w ≠ 0
                · by_cases hwv : w = ((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hrays)).prodMap LinearMap.id) v
                  · subst hwv
                    simp [Finsupp.erase_apply] at h1
                  · have hηw : η w ≠ 0 := by
                      rw [Finsupp.erase_apply, if_neg hwv] at h1
                      exact h1
                    have hmem := hηsupp (Finsupp.mem_support_iff.mpr hηw)
                    rcases hmem with h | h
                    · exact h.1
                    · exact absurd (Set.mem_singleton_iff.mp h) hwv
                · have hαw : α w ≠ 0 := fun hα0 =>
                    hwne'' (by rw [not_ne_iff.mp h1, hα0]; simp)
                  exact (hαsupp (Finsupp.mem_support_iff.mpr hαw)).1
              · exact hξsupp
              · have h1 : (η.erase (((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hrays)).prodMap LinearMap.id) v) +
                    (η (((Function.ExtendByZero.linearMap ℝ ℝ
                      (Set.inclusion hrays)).prodMap LinearMap.id) v)) • α).sum
                    (fun m r => r • m) = p := by
                  simpa [Finsupp.linearCombination_apply] using hξ'lc
                rw [h1, hξsum]
            have hcoord := congrFun (congrArg DFunLike.coe huniq) y
            have hcoord' : ξ y = (η.erase (((Function.ExtendByZero.linearMap ℝ ℝ
                (Set.inclusion hrays)).prodMap LinearMap.id) v)) y +
                (η (((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id) v)) * α y := by
              rw [← hcoord]
              simp [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
            have herase_nonneg : 0 ≤ (η.erase (((Function.ExtendByZero.linearMap ℝ ℝ
                (Set.inclusion hrays)).prodMap LinearMap.id) v)) y := by
              by_cases h : y = ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id) v
              · subst h
                simp [Finsupp.erase_apply]
              · rw [Finsupp.erase_apply, if_neg h]
                exact hηpos y
            have hηw0 : η (((Function.ExtendByZero.linearMap ℝ ℝ
                (Set.inclusion hrays)).prodMap LinearMap.id) v) = 0 := by
              have hαy : 0 < α y := hαpos' y hy
              have hterm_nonneg : 0 ≤ (η (((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id) v)) * α y :=
                mul_nonneg (hηpos _) hαy.le
              rw [hξy] at hcoord'
              have hterm0 : (η (((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id) v)) * α y = 0 := by
                linarith
              rcases mul_eq_zero.mp hterm0 with h | h
              · exact h
              · exact absurd h (ne_of_gt hαy)
            have hpγ : p ∈ γ := by
              rw [hγeq, mem_hull_set]
              refine ⟨η.erase (((Function.ExtendByZero.linearMap ℝ ℝ
                (Set.inclusion hrays)).prodMap LinearMap.id) v), ?_, ?_, ?_⟩
              · intro w hw
                have hwne'' : (η.erase (((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hrays)).prodMap LinearMap.id) v)) w ≠ 0 :=
                  Finsupp.mem_support_iff.mp hw
                by_cases hwv : w = ((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hrays)).prodMap LinearMap.id) v
                · subst hwv
                  exact absurd (by simp [Finsupp.erase_apply]) hwne''
                · have hηw : η w ≠ 0 := by
                    rw [Finsupp.erase_apply, if_neg hwv] at hwne''
                    exact hwne''
                  have hmem := hηsupp (Finsupp.mem_support_iff.mpr hηw)
                  rcases hmem with h | h
                  · exact h
                  · exact absurd (Set.mem_singleton_iff.mp h) hwv
              · intro w
                by_cases hwv : w = ((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hrays)).prodMap LinearMap.id) v
                · subst hwv
                  simp [Finsupp.erase_apply]
                · rw [Finsupp.erase_apply, if_neg hwv]
                  exact hηpos w
              · have h1 : (η.erase (((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hrays)).prodMap LinearMap.id) v)).sum
                    (fun m r => r • m) = p := by
                  have h2 : (Finsupp.linearCombination ℝ id)
                      (η.erase (((Function.ExtendByZero.linearMap ℝ ℝ
                        (Set.inclusion hrays)).prodMap LinearMap.id) v)) = p := by
                    rw [herase_lc, hηw0]
                    simp
                  simpa [Finsupp.linearCombination_apply] using h2
                exact h1
            have hγfaceκ : γ.IsFaceOf (γ ⊔ PointedCone.hull ℝ
                {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hrays)).prodMap
                  LinearMap.id) v}) := by
              refine ⟨le_sup_left, ?_⟩
              intro x z a hx hz ha hmemγ
              exact hγface.mem_of_smul_add_mem (hκleτ hx) (hκleτ hz) ha hmemγ
            have hγneκ : γ ≠ γ ⊔ PointedCone.hull ℝ
                {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hrays)).prodMap
                  LinearMap.id) v} := by
              intro heqκ
              have hle2 : PointedCone.hull ℝ
                  {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hrays)).prodMap
                    LinearMap.id) v} ≤ γ ⊔ PointedCone.hull ℝ
                  {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hrays)).prodMap
                    LinearMap.id) v} := le_sup_right
              have hwκ : ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id) v ∈
                  γ ⊔ PointedCone.hull ℝ
                  {((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hrays)).prodMap
                    LinearMap.id) v} :=
                hle2 (subset_hull (Set.mem_singleton_iff.mpr rfl))
              have hwγ : ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id) v ∈ γ := by
                rw [heqκ]
                exact hwκ
              apply hσγ
              have hinfτ : ((δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id)) ⊓ γ).IsFaceOf τ :=
                hσfaceτ.inf_left hγface
              have hinf : ((δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id)) ⊓ γ).IsFaceOf
                  (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hrays)).prodMap LinearMap.id)) :=
                (hinfτ.isFaceOf_iff_le hσfaceτ).mpr inf_le_left
              have hwmem : ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id) v ∈
                  (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hrays)).prodMap LinearMap.id)) ⊓ γ :=
                ⟨hwσ, hwγ⟩
              have hinf_eq : (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                  (Set.inclusion hrays)).prodMap LinearMap.id)) ⊓ γ =
                  δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
                    (Set.inclusion hrays)).prodMap LinearMap.id) := by
                by_contra hne
                exact hwrel _ hinf hne hwmem
              exact inf_eq_left.mp hinf_eq
            exact hprel γ hγfaceκ hγneκ hpγ
          set F := PointedCone.hull ℝ {y ∈ s | 0 < ξ y} with hFdef
          have hFsub : {y ∈ s | 0 < ξ y} ⊆ s := fun y hy => hy.1
          have hFface : F.IsFaceOf τ := by
            rw [hFdef, ← hτeq]
            exact isFaceOf_hull_of_subset hsli hFsub
          have hpF : p ∈ F := by
            rw [hFdef, mem_hull_set]
            refine ⟨ξ, ?_, hξpos, hξsum⟩
            intro w hw
            have hwne : ξ w ≠ 0 := Finsupp.mem_support_iff.mp hw
            exact ⟨hξsupp hw, lt_of_le_of_ne (hξpos w) (Ne.symm hwne)⟩
          have hprelF : ∀ τ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
              τ'.IsFaceOf F → τ' ≠ F → p ∉ τ' := by
            intro τ' hτ'F hτ'ne hpτ'
            have hτ'τ : τ'.IsFaceOf τ := hτ'F.trans hFface
            have hτ'eq : τ' = PointedCone.hull ℝ (s ∩ ↑τ') :=
              hτ'τ.eq_hull_inter_of_eq_hull hτeq.symm
            obtain ⟨ξ', hξ'supp, hξ'pos, hξ'sum⟩ := mem_hull_set.mp
              (show p ∈ PointedCone.hull ℝ (s ∩ ↑τ') from by
                rwa [hτ'eq] at hpτ')
            have hξeq : ξ = ξ' :=
              eq_of_sum_eq_of_linearIndepOn hsli hξsupp
                (fun w hw => (hξ'supp hw).1) (by rw [hξsum, hξ'sum])
            obtain ⟨y, hyF, hyτ'⟩ : ∃ y ∈ {y ∈ s | 0 < ξ y}, y ∉ τ' := by
              by_contra hcon
              push_neg at hcon
              apply hτ'ne
              apply le_antisymm hτ'F.le
              rw [hFdef]
              exact Submodule.span_le.mpr hcon
            have hξ'y : ξ' y = 0 := Finsupp.notMem_support_iff.mp
              (fun hw => hyτ' (hξ'supp hw).2)
            have hξy0 : ξ y = 0 := by
              rw [hξeq]
              exact hξ'y
            exact absurd hξy0 (ne_of_gt hyF.2)
          have hFmem : F ∈ (B.fan c).cones :=
            (B.fan c).mem_of_isFaceOf hτΦ hFface
          have hFbd : F ∈ fanBoundaryCones (B.fan c) (0, t) :=
            mem_fanBoundaryCones.mpr ⟨hFmem, p, hpF, hprelF, hpexitΦ⟩
          have hσF : (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
              (Set.inclusion hrays)).prodMap LinearMap.id)) ≤ F := by
            conv_lhs => rw [hσeq]
            rw [hFdef]
            exact Submodule.span_le.mpr
              fun y hy => subset_hull ⟨hy.1, hξpos' y hy⟩
          exact htb (htransfer c hrays hc t
            (hmem F hFbd _ ((B.fan c).isFaceOf_of_le hFmem hσmem hσF)))
      · intro hκbd
        have hκbd0 := hκbd
        rw [mem_fanBoundaryCones] at hκbd
        obtain ⟨hκΦ, p, hpκ, hprel, hpexit⟩ := hκbd
        have hσbd : ¬ ((δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
            (Set.inclusion hrays)).prodMap LinearMap.id)) ≤ κ) := by
          intro hσκ
          have hσfaceκ : (δ.map ((Function.ExtendByZero.linearMap ℝ ℝ
              (Set.inclusion hrays)).prodMap LinearMap.id)).IsFaceOf κ :=
            (B.fan c).isFaceOf_of_le hκΦ hσmem hσκ
          exact htb (htransfer c hrays hc t
            (hmem κ hκbd0 _ hσfaceκ))
        refine mem_fanBoundaryCones.mpr ⟨?_, p, hpκ, hprel, ?_⟩
        · rw [hcones' hwne]
          exact Set.mem_union_left _ ⟨hκΦ, hσbd⟩
        · rw [hsimp.1]
          exact hpexit
    refine ⟨heq_t (-1) (B.lower_mem_of_isFaceOf c) hbound.1,
      heq_t 1 (B.upper_mem_of_isFaceOf c) hbound.2⟩
  · rw [hunch c hc]
    exact ⟨rfl, rfl⟩

end HodgeAtoms
