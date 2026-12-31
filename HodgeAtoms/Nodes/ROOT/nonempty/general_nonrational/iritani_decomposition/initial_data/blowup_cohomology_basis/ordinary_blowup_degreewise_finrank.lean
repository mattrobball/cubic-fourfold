module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions

public section

open scoped DirectSum

namespace HodgeAtoms

/-- Degreewise finrank extraction from a bijective graded splitting map: if the
total shifted direct-sum map built from `φ k : X k → B k` and
`centerDegMap ℓ k : Z k → B (k + 2(ℓ+1))` is bijective, then in every degree `t`
the finrank of `B t` is the finrank of `X t` plus the finranks of the center
pieces `Z (t - 2(ℓ+1))` for those `ℓ < r - 1` with `2(ℓ+1) ≤ t` (inactive terms
contribute `0`). -/
@[blueprint "ordinary_blowup_degreewise_finrank"]
theorem ordinaryBlowupDegreewiseFinrank
    {K : Type*} [Field K] {r : ℕ}
    {X Z B : ℕ → Type*}
    [∀ k, AddCommGroup (X k)] [∀ k, Module K (X k)] [∀ k, Module.Finite K (X k)]
    [∀ k, AddCommGroup (Z k)] [∀ k, Module K (Z k)] [∀ k, Module.Finite K (Z k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module K (B k)] [∀ k, Module.Finite K (B k)]
    (φ : ∀ k, X k →ₗ[K] B k)
    (centerDegMap : ∀ ℓ : Fin (r - 1), ∀ k : ℕ, Z k →ₗ[K] B (k + 2 * (ℓ.val + 1)))
    (hbij :
      let φStar : (⨁ k : ℕ, X k) →ₗ[K] (⨁ k : ℕ, B k) := DirectSum.lmap φ
      let centerMap (ℓ : Fin (r - 1)) : (⨁ k : ℕ, Z k) →ₗ[K] (⨁ k : ℕ, B k) :=
        DirectSum.toModule K ℕ (⨁ k : ℕ, B k) fun k =>
          (DirectSum.lof K ℕ (fun m => B m) (k + 2 * (ℓ.val + 1))).comp
            (centerDegMap ℓ k)
      let splittingMap :
          ((⨁ k : ℕ, X k) × (⨁ _ : Fin (r - 1), ⨁ k : ℕ, Z k)) →ₗ[K]
            (⨁ k : ℕ, B k) :=
        φStar.comp (LinearMap.fst K _ _) +
          (DirectSum.toModule K (Fin (r - 1)) (⨁ k : ℕ, B k) centerMap).comp
            (LinearMap.snd K _ _)
      Function.Bijective splittingMap) :
    ∀ t : ℕ, Module.finrank K (B t) = Module.finrank K (X t) +
      ∑ ℓ ∈ Finset.range (r - 1),
        (if 2 * (ℓ + 1) ≤ t then Module.finrank K (Z (t - 2 * (ℓ + 1))) else 0) := by
  classical
  set φStar : (⨁ k : ℕ, X k) →ₗ[K] (⨁ k : ℕ, B k) :=
    DirectSum.lmap φ with hφStar
  set centerMap : ∀ ℓ : Fin (r - 1), (⨁ k : ℕ, Z k) →ₗ[K] (⨁ k : ℕ, B k) :=
    fun ℓ => DirectSum.toModule K ℕ (⨁ k : ℕ, B k) fun k =>
      (DirectSum.lof K ℕ (fun m => B m) (k + 2 * (ℓ.val + 1))).comp
        (centerDegMap ℓ k) with hcenterMap
  set splittingMap :
      ((⨁ k : ℕ, X k) × (⨁ _ : Fin (r - 1), ⨁ k : ℕ, Z k)) →ₗ[K]
        (⨁ k : ℕ, B k) :=
    φStar.comp (LinearMap.fst K _ _) +
      (DirectSum.toModule K (Fin (r - 1)) (⨁ k : ℕ, B k) centerMap).comp
        (LinearMap.snd K _ _) with hsplitting
  have hbij' : Function.Bijective splittingMap := hbij
  have hsplit_apply : ∀ (x : ⨁ k : ℕ, X k)
      (y : ⨁ _ : Fin (r - 1), ⨁ k : ℕ, Z k),
      splittingMap (x, y) = φStar x +
        (DirectSum.toModule K (Fin (r - 1)) (⨁ k : ℕ, B k) centerMap) y := by
    intro x y
    simp [hsplitting]
  intro t
  have hcast_lof : ∀ {j : ℕ} (h : j = t) (x : B j),
      DirectSum.lof K ℕ B j x =
        DirectSum.lof K ℕ B t (LinearEquiv.cast (R := K) (M := B) h x) := by
    intro j h x
    subst h
    simp
  have hcast0 : ∀ {j : ℕ} (h : j = t),
      LinearEquiv.cast (R := K) (M := B) h (0 : B j) = 0 :=
    fun h => map_zero _
  have hcast_eq : ∀ {j : ℕ} (h : j = t) (x : B j),
      LinearEquiv.cast (R := K) (M := B) h x = h ▸ x := by
    intro j h x
    subst h
    rfl
  -- Forward block map in degree `t`.
  set Fwd : (X t × ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
      Z (t - 2 * i.val.val - 2)) →ₗ[K] B t :=
    (φ t).comp (LinearMap.fst K _ _) +
    ∑ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
      ((LinearEquiv.cast (R := K) (M := B)
        (show (t - 2 * i.val.val - 2) + 2 * (i.val.val + 1) = t by
          have _hi := i.property; omega)).toLinearMap.comp
        ((centerDegMap i.val (t - 2 * i.val.val - 2)).comp
          ((LinearMap.proj i).comp (LinearMap.snd K _ _)))) with hFwdDef
  have hFwd : ∀ (a : X t)
      (z : ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t}, Z (t - 2 * i.val.val - 2)),
      Fwd (a, z) = φ t a + ∑ i, LinearEquiv.cast (R := K) (M := B)
        (show (t - 2 * i.val.val - 2) + 2 * (i.val.val + 1) = t by
          have _hi := i.property; omega)
        (centerDegMap i.val (t - 2 * i.val.val - 2) (z i)) := by
    intro a z
    simp [hFwdDef]
  -- Extraction of the degree-`t` block from a total element.
  set Ext : ((⨁ k : ℕ, X k) × (⨁ _ : Fin (r - 1), ⨁ k : ℕ, Z k)) →ₗ[K]
      (X t × ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (t - 2 * i.val.val - 2)) :=
    ((DirectSum.component K ℕ X t).comp (LinearMap.fst K _ _)).prod
      (LinearMap.pi fun i =>
        (DirectSum.component K ℕ Z (t - 2 * i.val.val - 2)).comp
          ((DirectSum.component K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) i.val).comp
            (LinearMap.snd K _ _))) with hExtDef
  have hExt : ∀ w : ((⨁ k : ℕ, X k) × (⨁ _ : Fin (r - 1), ⨁ k : ℕ, Z k)),
      Ext w = (DirectSum.component K ℕ X t w.1,
        fun i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t} =>
        DirectSum.component K ℕ Z (t - 2 * i.val.val - 2)
          (DirectSum.component K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) i.val w.2)) := by
    intro w
    refine Prod.ext rfl ?_
    funext i
    rfl
  -- Projection of the total map to degree `t` is `Fwd ∘ Ext`.
  have key1map : Fwd.comp Ext =
      (DirectSum.component K ℕ B t).comp splittingMap := by
    apply LinearMap.prod_ext
    · refine DirectSum.linearMap_ext K fun s => ?_
      apply LinearMap.ext fun a => ?_
      simp only [LinearMap.comp_apply, LinearMap.inl_apply]
      rw [hExt, hFwd]
      by_cases hs : s = t
      · subst hs
        simp [hsplit_apply, hφStar, DirectSum.lmap_lof, DirectSum.component.of, hcast0]
      · simp [hs, hsplit_apply, hφStar, DirectSum.lmap_lof, DirectSum.component.of, hcast0]
    · refine DirectSum.linearMap_ext K fun ℓ => ?_
      refine DirectSum.linearMap_ext K fun s => ?_
      apply LinearMap.ext fun z => ?_
      simp only [LinearMap.comp_apply, LinearMap.inr_apply]
      rw [hExt, hFwd]
      by_cases hact : 2 * ℓ.val + 2 ≤ t
      · by_cases hst : s + 2 * (ℓ.val + 1) = t
        · have hs_eq : s = t - 2 * ℓ.val - 2 := by omega
          subst hs_eq
          have hidx : (t - 2 * ℓ.val - 2) + 2 * (ℓ.val + 1) = t := by omega
          simp only [map_zero, zero_add]
          rw [Finset.sum_eq_single (⟨ℓ, hact⟩ : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t})]
          · simp [hidx, hsplit_apply, hφStar, hcenterMap, DirectSum.toModule_lof,
              DirectSum.component.of, DirectSum.component.lof_self, hcast_eq, hcast0]
          · intro i _ hi
            have hval : ℓ ≠ i.val := by
              intro h
              apply hi
              exact Subtype.ext h.symm
            have hz0 : DirectSum.component K ℕ Z (t - 2 * i.val.val - 2)
                (DirectSum.component K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) i.val
                  (DirectSum.lof K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) ℓ
                    (DirectSum.lof K ℕ Z (t - 2 * ℓ.val - 2) z))) = 0 := by
              simp [DirectSum.component.of, hval]
            simp [hz0, hcast0]
          · simp
        · have hs_ne : s ≠ t - 2 * ℓ.val - 2 := by omega
          simp only [map_zero, zero_add]
          rw [Finset.sum_eq_zero]
          · simp [hst, hsplit_apply, hφStar, hcenterMap, DirectSum.toModule_lof,
              DirectSum.component.of]
          · intro i _
            by_cases hval : i.val = ℓ
            · have hs_ne' : s ≠ t - 2 * i.val.val - 2 := by
                rw [hval]; exact hs_ne
              have hz0 : DirectSum.component K ℕ Z (t - 2 * i.val.val - 2)
                  (DirectSum.component K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) i.val
                    (DirectSum.lof K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) ℓ
                      (DirectSum.lof K ℕ Z s z))) = 0 := by
                rw [← hval]
                simp [DirectSum.component.of, hs_ne']
              simp [hz0, hcast0]
            · have hval' : ℓ ≠ i.val := fun h => hval h.symm
              have hz0 : DirectSum.component K ℕ Z (t - 2 * i.val.val - 2)
                  (DirectSum.component K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) i.val
                    (DirectSum.lof K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) ℓ
                      (DirectSum.lof K ℕ Z s z))) = 0 := by
                simp [DirectSum.component.of, hval']
              simp [hz0, hcast0]
      · simp only [map_zero, zero_add]
        rw [Finset.sum_eq_zero]
        · have hne : s + 2 * (ℓ.val + 1) ≠ t := by omega
          simp [hne, hsplit_apply, hφStar, hcenterMap, DirectSum.toModule_lof,
              DirectSum.component.of]
        · intro i _
          have hval : ℓ ≠ i.val := by
            intro h
            apply hact
            have hv := congrArg Fin.val h
            have hi := i.property
            omega
          have hz0 : DirectSum.component K ℕ Z (t - 2 * i.val.val - 2)
              (DirectSum.component K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) i.val
                (DirectSum.lof K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) ℓ
                  (DirectSum.lof K ℕ Z s z))) = 0 := by
            simp [DirectSum.component.of, hval]
          simp [hz0, hcast0]
  have key1 : ∀ w : ((⨁ k : ℕ, X k) × (⨁ _ : Fin (r - 1), ⨁ k : ℕ, Z k)),
      Fwd (Ext w) = DirectSum.component K ℕ B t (splittingMap w) := by
    intro w
    have h := LinearMap.ext_iff.mp key1map w
    simpa [LinearMap.comp_apply] using h
  -- Embedding of a degree-`t` block element into the total domain.
  set Emb : (X t × ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (t - 2 * i.val.val - 2)) →
      ((⨁ k : ℕ, X k) × (⨁ _ : Fin (r - 1), ⨁ k : ℕ, Z k)) :=
    fun p => (DirectSum.lof K ℕ X t p.1, ∑ i,
      DirectSum.lof K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) i.val
        (DirectSum.lof K ℕ Z (t - 2 * i.val.val - 2) (p.2 i))) with hEmbDef
  have key2 : ∀ (a : X t)
      (z : ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (t - 2 * i.val.val - 2)),
      splittingMap (Emb (a, z)) = DirectSum.lof K ℕ B t (Fwd (a, z)) := by
    intro a z
    rw [hFwd]
    have hEmbEq : Emb (a, z) = (DirectSum.lof K ℕ X t a, ∑ i,
        DirectSum.lof K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) i.val
          (DirectSum.lof K ℕ Z (t - 2 * i.val.val - 2) (z i))) := rfl
    rw [hEmbEq, hsplit_apply]
    have stepx : φStar (DirectSum.lof K ℕ X t a) =
        DirectSum.lof K ℕ B t (φ t a) := by
      simp [hφStar, DirectSum.lmap_lof]
    rw [stepx]
    have stepz : (DirectSum.toModule K (Fin (r - 1)) (⨁ k : ℕ, B k) centerMap)
        (∑ i, DirectSum.lof K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) i.val
          (DirectSum.lof K ℕ Z (t - 2 * i.val.val - 2) (z i))) =
        ∑ i, DirectSum.lof K ℕ B ((t - 2 * i.val.val - 2) + 2 * (i.val.val + 1))
          (centerDegMap i.val (t - 2 * i.val.val - 2) (z i)) := by
      simp [hcenterMap, DirectSum.toModule_lof, map_sum]
    rw [stepz]
    have hsumEq : (∑ i, DirectSum.lof K ℕ B
        ((t - 2 * i.val.val - 2) + 2 * (i.val.val + 1))
        (centerDegMap i.val (t - 2 * i.val.val - 2) (z i))) =
        DirectSum.lof K ℕ B t (∑ i, LinearEquiv.cast (R := K) (M := B)
          (show (t - 2 * i.val.val - 2) + 2 * (i.val.val + 1) = t by
            have _hi := i.property; omega)
          (centerDegMap i.val (t - 2 * i.val.val - 2) (z i))) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact hcast_lof _ _
    rw [hsumEq, ← map_add]
  -- The block equivalence.
  set E : ((⨁ k : ℕ, X k) × (⨁ _ : Fin (r - 1), ⨁ k : ℕ, Z k)) ≃ₗ[K]
      (⨁ k : ℕ, B k) := LinearEquiv.ofBijective splittingMap hbij' with hEDef
  have hE : ∀ w, E w = splittingMap w := fun w => rfl
  set G : B t →ₗ[K] (X t × ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (t - 2 * i.val.val - 2)) :=
    Ext.comp ((E.symm.toLinearMap).comp (DirectSum.lof K ℕ B t)) with hGDef
  have hGF : ∀ b : B t, Fwd (G b) = b := by
    intro b
    have h1 : G b = Ext (E.symm (DirectSum.lof K ℕ B t b)) := rfl
    rw [h1, key1]
    have h2 : splittingMap (E.symm (DirectSum.lof K ℕ B t b)) =
        DirectSum.lof K ℕ B t b := by
      rw [← hE]
      exact LinearEquiv.apply_symm_apply E _
    rw [h2, DirectSum.component.lof_self]
  have hFG : ∀ p : (X t × ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (t - 2 * i.val.val - 2)), G (Fwd p) = p := by
    rintro ⟨a, z⟩
    have h1 : G (Fwd (a, z)) =
        Ext (E.symm (DirectSum.lof K ℕ B t (Fwd (a, z)))) := rfl
    rw [h1]
    have h2 : E.symm (DirectSum.lof K ℕ B t (Fwd (a, z))) = Emb (a, z) := by
      rw [LinearEquiv.symm_apply_eq, hE]
      exact (key2 a z).symm
    have hEmbEq : Emb (a, z) = (DirectSum.lof K ℕ X t a, ∑ i,
        DirectSum.lof K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) i.val
          (DirectSum.lof K ℕ Z (t - 2 * i.val.val - 2) (z i))) := rfl
    rw [h2, hEmbEq, hExt]
    refine Prod.ext ?_ ?_
    · simp [DirectSum.component.lof_self]
    · funext i
      simp only [map_sum]
      rw [Finset.sum_eq_single i]
      · simp [DirectSum.component.lof_self]
      · intro j _ hji
        have hval : j.val ≠ i.val := fun h => hji (Subtype.ext h)
        have hz0 : DirectSum.component K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) i.val
            (DirectSum.lof K (Fin (r - 1)) (fun ℓ => ⨁ k : ℕ, Z k) j.val
              (DirectSum.lof K ℕ Z (t - 2 * j.val.val - 2) (z j))) = 0 := by
          simp [DirectSum.component.of, hval]
        simp [hz0, hcast0]
      · simp
  let blockEquiv : (X t × ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (t - 2 * i.val.val - 2)) ≃ₗ[K] B t :=
    LinearEquiv.ofLinearMap Fwd G
      (LinearMap.ext fun b => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply]; exact hGF b)
      (LinearMap.ext fun p => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply]; exact hFG p)
  have hfin : Module.finrank K (B t) = Module.finrank K
      (X t × ∀ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Z (t - 2 * i.val.val - 2)) :=
    (LinearEquiv.finrank_eq blockEquiv).symm
  rw [hfin, Module.finrank_prod, Module.finrank_pi_fintype]
  congr 1
  have hsum : (∑ i : {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t},
        Module.finrank K (Z (t - 2 * i.val.val - 2))) =
      ∑ ℓ : Fin (r - 1), (if 2 * ℓ.val + 2 ≤ t then
        Module.finrank K (Z (t - 2 * ℓ.val - 2)) else 0) := by
    rw [← Finset.sum_filter]
    have huniv : (Finset.univ : Finset {ℓ : Fin (r - 1) // 2 * ℓ.val + 2 ≤ t}) =
        Finset.subtype (fun ℓ : Fin (r - 1) => 2 * ℓ.val + 2 ≤ t) Finset.univ := by
      ext x
      simp
    rw [huniv]
    exact Finset.sum_subtype_eq_sum_filter
      (fun ℓ : Fin (r - 1) => Module.finrank K (Z (t - 2 * ℓ.val - 2)))
  rw [hsum, Fin.sum_univ_eq_sum_range
    (fun ℓ => if 2 * ℓ + 2 ≤ t then Module.finrank K (Z (t - 2 * ℓ - 2)) else 0)
    (r - 1)]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [show 2 * (ℓ + 1) = 2 * ℓ + 2 from by ring, Nat.sub_sub]

end HodgeAtoms
