module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.facet_data
public import TauCeti.Geometry.Toric.Algebraic.AffineScheme
public import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
public import Mathlib.GroupTheory.Finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.equivariant_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.torus_spectrum
import Mathlib.Algebra.MonoidAlgebra.Basic
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A centred toric chart at a point of a toric variety over `Spec ℂ`: an affine chart
isomorphic to `Spec ℂ[S]` for a coordinate submonoid `S` of `ℤ ^ rank`, finitely
generated, saturated and spanning, centred at the point (a monomial vanishes at the
centre exactly when its negative is outside `S`), with the dense torus detected by
nonvanishing of all monomials, and invariant under the torus action. -/
theorem exists_centred_chart
    (X : HodgeAtoms.ToricVarietyOver (Spec (CommRingCat.of ℂ))) (q : X.X.left) :
    ∃ (S : AddSubmonoid (Fin X.rank → ℤ)) (Y : Scheme) (j : Y ⟶ X.X.left)
      (hj : IsOpenImmersion j) (yq : Y) (hq : j yq = q)
      (φ : Y ≅ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))),
      (φ.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) =
        j ≫ X.X.hom) ∧
      S.FG ∧
      (∀ x (k : ℕ), 0 < k → k • x ∈ S → x ∈ S) ∧
      (∀ x, ∃ a ∈ S, ∃ b ∈ S, x = a - b) ∧
      (∀ x (hx : x ∈ S), AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ) ∈
        (φ.hom yq).asIdeal ↔ -x ∉ S) ∧
      (∀ p : Y, j p ∈ Set.range X.embedding.left ↔
        ∀ x (hx : x ∈ S), AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ) ∉
          (φ.hom p).asIdeal) ∧
      (∃ (actionY : ModObj (splitTorusOver (Spec (CommRingCat.of ℂ))
          (ULift (Fin X.rank))).X (Over.mk (j ≫ X.X.hom))),
        letI := actionY
        letI : ModObj (splitTorusOver (Spec (CommRingCat.of ℂ))
          (ULift (Fin X.rank))).X X.X := X.action
        IsModHom (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift (Fin X.rank))).X
          (Over.homMk j rfl : Over.mk (j ≫ X.X.hom) ⟶ X.X)) := by
  classical
  have := X.integral
  have := X.normal
  have := X.separated
  have := X.locallyOfFiniteType
  have := X.quasiCompact
  have := X.embedding_isOpenImmersion
  let idx := ULift.{0} (Fin X.rank)
  have hi : TauCeti.Toric.IsIntegralLattice ((Int.castAddHom ℝ).compLeft idx) :=
    TauCeti.Toric.isIntegralLattice_intCast_compLeft idx
  obtain ⟨L⟩ : Nonempty (((idx → ℤ) →+ ℤ) ≃+ (idx →₀ ℤ)) :=
    ⟨((addMonoidHomLequivInt (A := idx → ℤ) (B := ℤ) ℤ).trans
      (((Pi.basisFun ℤ idx).constr ℤ).symm.trans
        (Finsupp.linearEquivFunOnFinite ℤ ℤ idx).symm)).toAddEquiv⟩
  obtain ⟨e, he⟩ := exists_splitTorusOver_iso idx L
  let := X.action
  have hbotface : ∀ (σ : PointedCone ℝ (idx → ℝ)),
      TauCeti.Toric.IsToricCone ((Int.castAddHom ℝ).compLeft idx) σ →
      (⊥ : PointedCone ℝ (idx → ℝ)).IsFaceOf σ := by
    intro σ hσ
    refine ⟨fun x hx => ?_, ?_⟩
    · have hx0 : x = 0 := by simpa using hx
      rw [hx0]
      exact zero_mem σ
    · intro x y a hx hy ha hxy
      have hxy0 : a • x + y = 0 := by simpa using hxy
      have hax : a • x ∈ σ := σ.smul_mem ha.le hx
      have hneg : -(a • x) ∈ σ := by
        have h2 : y = -(a • x) := eq_neg_of_add_eq_zero_left (add_comm (a • x) y ▸ hxy0)
        rw [← h2]
        exact hy
      by_contra hx0
      exact hσ.salient _ hax
        (smul_ne_zero (ne_of_gt ha) (fun h => hx0 (h.symm ▸ zero_mem ⊥))) hneg
  obtain ⟨σ, hσ, h, p, hh, hp, hrange, hpm, hstr, act, hact⟩ :=
    exists_equivariant_toric_chart hi X.X e X.embedding X.action_extends_multiplication q
      hbotface
  -- The character lattice iso θ : ((idx → ℤ) →+ ℤ) ≃+ (Fin rank → ℤ).
  let θfwd : ((idx → ℤ) →+ ℤ) →+ (Fin X.rank → ℤ) := {
    toFun := fun m j => m (Pi.single (ULift.up j) 1)
    map_zero' := by
      funext j
      simp
    map_add' := by
      intro m₁ m₂
      funext j
      simp }
  let θinv : (Fin X.rank → ℤ) →+ ((idx → ℤ) →+ ℤ) := {
    toFun := fun a => {
      toFun := fun x => ∑ j, x (ULift.up j) * a j
      map_zero' := by simp
      map_add' := by
        intro x y
        simp [add_mul, Finset.sum_add_distrib] }
    map_zero' := by
      ext x
      simp
    map_add' := by
      intro a₁ a₂
      ext x
      simp [mul_add, Finset.sum_add_distrib] }
  have hx_eq : ∀ x : idx → ℤ, x = ∑ k, Pi.single k (x k) := fun x =>
    funext fun i => by
      rw [Finset.sum_apply]
      exact (Fintype.sum_pi_single i x).symm
  have hθinv_fwd : ∀ m, θinv (θfwd m) = m := by
    intro m
    refine AddMonoidHom.ext fun x => ?_
    have hterm : ∀ k : idx, (Pi.single k (x k) : idx → ℤ) =
        (x k) • (Pi.single k (1 : ℤ) : idx → ℤ) := by
      intro k
      funext j
      by_cases hjk : j = k
      · subst hjk
        simp [Pi.single_apply]
      · simp [Pi.single_apply, hjk, Pi.smul_apply]
    have hmx : m x = ∑ k, x k * m (Pi.single k 1) := by
      calc m x = m (∑ k, Pi.single k (x k)) := by conv_lhs => rw [hx_eq x]
        _ = ∑ k, m (Pi.single k (x k)) := map_sum m _ _
        _ = ∑ k, x k * m (Pi.single k 1) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [hterm k, map_zsmul, smul_eq_mul]
    show ∑ j, x (ULift.up j) * m (Pi.single (ULift.up j) 1) = m x
    rw [hmx]
    exact Equiv.sum_comp Equiv.ulift.symm
      (fun k => x k * m (Pi.single k 1))
  have hθfwd_inv : ∀ a, θfwd (θinv a) = a := by
    intro a
    funext j
    show ∑ k, (Pi.single (ULift.up j) (1 : ℤ) : idx → ℤ) (ULift.up k) * a k = a j
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      rw [Pi.single_apply, if_neg (fun h => hk (ULift.up_inj.mp h)), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  let θ : ((idx → ℤ) →+ ℤ) ≃+ (Fin X.rank → ℤ) :=
    { θfwd with
      invFun := θinv
      left_inv := hθinv_fwd
      right_inv := hθfwd_inv }
  let S0 : AddSubmonoid ((idx → ℤ) →+ ℤ) := TauCeti.Toric.dualSemigroup hi σ
  let S : AddSubmonoid (Fin X.rank → ℤ) := S0.map θ.toAddMonoidHom
  have hSmem : ∀ x, x ∈ S ↔ θ.symm x ∈ S0 := by
    intro x
    constructor
    · intro hx
      obtain ⟨a, ha, hax⟩ := AddSubmonoid.mem_map.mp hx
      rw [← hax]
      change θ.symm (θ a) ∈ S0
      rw [θ.symm_apply_apply]
      exact ha
    · intro hx
      exact AddSubmonoid.mem_map.mpr ⟨θ.symm x, hx, θ.apply_symm_apply x⟩
  -- The subtype iso S0 ≃+ S and the ring iso.
  let eS : S0 ≃+ S := {
    toFun := fun m => ⟨θ m.1, AddSubmonoid.mem_map.mpr ⟨m.1, m.2, rfl⟩⟩
    invFun := fun m => ⟨θ.symm m.1, (hSmem m.1).mp m.2⟩
    left_inv := fun m => Subtype.ext (θ.symm_apply_apply m.1)
    right_inv := fun m => Subtype.ext (θ.apply_symm_apply m.1)
    map_add' := fun m₁ m₂ => Subtype.ext (map_add θ m₁.1 m₂.1) }
  let Θring : AddMonoidAlgebra ℂ S ≃ₐ[ℂ] TauCeti.Toric.affineCoordinateRing hi σ :=
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ S).trans
      (MonoidAlgebra.domCongr ℂ ℂ eS.symm.toMultiplicative)
  haveI : IsIso (Spec.map (CommRingCat.ofHom Θring.toRingHom)) :=
    ⟨⟨Spec.map (CommRingCat.ofHom Θring.symm.toRingHom), by
      rw [← Spec.map_comp]
      have hrr : Θring.toRingHom.comp Θring.symm.toRingHom = RingHom.id _ :=
        RingHom.ext fun x => AlgEquiv.apply_symm_apply Θring x
      simp only [← CommRingCat.ofHom_comp, hrr, CommRingCat.ofHom_id, Spec.map_id], by
      rw [← Spec.map_comp]
      have hrr : Θring.symm.toRingHom.comp Θring.toRingHom = RingHom.id _ :=
        RingHom.ext fun x => AlgEquiv.symm_apply_apply Θring x
      simp only [← CommRingCat.ofHom_comp, hrr, CommRingCat.ofHom_id, Spec.map_id]⟩⟩
  let φiso : TauCeti.Toric.affineToricScheme hi σ ≅
      Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)) :=
    asIso (Spec.map (CommRingCat.ofHom Θring.toRingHom))
  have hφhom : φiso.hom = Spec.map (CommRingCat.ofHom Θring.toRingHom) := rfl
  have hover : φiso.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = h ≫ X.X.hom := by
    rw [hφhom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hrr : Θring.toRingHom.comp (algebraMap ℂ (AddMonoidAlgebra ℂ S)) =
        algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi σ) :=
      RingHom.ext fun c => Θring.commutes c
    rw [hrr]
    exact hstr.symm
  have hfgS : S.FG := by
    have h0 : S0.FG := hσ.fg_dualSemigroup hi
    exact AddSubmonoid.FG.map h0 θ.toAddMonoidHom
  have hsatS : ∀ x (k : ℕ), 0 < k → k • x ∈ S → x ∈ S := by
    intro x k hkpos hxmem
    have h0 : θ.symm (k • x) ∈ S0 := (hSmem _).mp hxmem
    have hk0 : k • θ.symm x ∈ S0 := by
      rw [← map_nsmul]
      exact h0
    rcases AddSubmonoid.nsmulSaturated_iff_nsmul.mp
        (TauCeti.Toric.nsmulSaturated_dualSemigroup hi σ) k (θ.symm x) hk0 with hk0' | hmem
    · exfalso
      omega
    · exact (hSmem x).mpr hmem
  have hgenS : ∀ x, ∃ a ∈ S, ∃ b ∈ S, x = a - b := by
    obtain ⟨s, hsσ⟩ := TauCeti.Toric.isLatticeRational_iff.mp hσ.rational
    -- A strictly positive character of the dual semigroup, via Gordan over ℚ.
    have hgen0 : ∀ m : (idx → ℤ) →+ ℤ, ∃ a ∈ S0, ∃ b ∈ S0, m = a - b := by
      -- Gordan's theorem applied to the nonzero generators over ℚ.
      have hrel : ∀ x : ↥(s.filter fun g => g ≠ 0) → ℚ, 0 ≤ x →
          ∑ j, x j • (fun t => ((j.1 t : ℤ) : ℚ)) = 0 → x = 0 := by
        intro x hx0 hsum0
        have hsumR : ∑ j, (x j : ℝ) • (((Int.castAddHom ℝ).compLeft idx) j.1) = 0 := by
          funext t
          have ht := congrFun hsum0 t
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ht
          have htR : ((∑ j, x j * ((j.1 t : ℤ) : ℚ) : ℚ) : ℝ) = 0 := by
            rw [ht]
            simp
          push_cast at htR
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using htR
        have hmemσ : ∀ j : ↥(s.filter fun g => g ≠ 0),
            ((Int.castAddHom ℝ).compLeft idx) j.1 ∈ σ := by
          intro j
          rw [hsσ]
          exact PointedCone.subset_hull
            (Set.mem_image_of_mem _ (Finset.mem_filter.mp j.2).1)
        have hterm : ∀ j : ↥(s.filter fun g => g ≠ 0),
            (x j : ℝ) • (((Int.castAddHom ℝ).compLeft idx) j.1) ∈ σ :=
          fun j => σ.smul_mem (by exact_mod_cast Pi.le_def.mp hx0 j) (hmemσ j)
        funext j0
        have herase : ∑ j ∈ Finset.univ.erase j0,
            (x j : ℝ) • (((Int.castAddHom ℝ).compLeft idx) j.1) ∈ σ :=
          sum_mem fun j _ => hterm j
        have hsplit : (x j0 : ℝ) • (((Int.castAddHom ℝ).compLeft idx) j0.1) +
            ∑ j ∈ Finset.univ.erase j0,
              (x j : ℝ) • (((Int.castAddHom ℝ).compLeft idx) j.1) = 0 := by
          rw [← hsumR]
          exact Finset.add_sum_erase Finset.univ
            (fun j => (x j : ℝ) • (((Int.castAddHom ℝ).compLeft idx) j.1))
            (Finset.mem_univ j0)
        have hterm0 : (x j0 : ℝ) • (((Int.castAddHom ℝ).compLeft idx) j0.1) = 0 := by
          have hsplit' := hsplit
          rw [add_comm] at hsplit'
          have hneg : -((x j0 : ℝ) • (((Int.castAddHom ℝ).compLeft idx) j0.1)) =
              ∑ j ∈ Finset.univ.erase j0,
                (x j : ℝ) • (((Int.castAddHom ℝ).compLeft idx) j.1) :=
            neg_eq_of_add_eq_zero_left hsplit'
          by_contra hne
          exact hσ.salient _ (hterm j0) hne (hneg ▸ herase)
        rcases smul_eq_zero.mp hterm0 with hx0R | hi0
        · simpa using hx0R
        · exfalso
          apply (Finset.mem_filter.mp j0.2).2
          funext t
          have ht := congrFun hi0 t
          simpa using ht
      obtain ⟨y, hypos⟩ := (TauCeti.exists_forall_dual_pos_iff
        (fun j : ↥(s.filter fun g => g ≠ 0) => fun t => ((j.1 t : ℤ) : ℚ))).mpr hrel
      -- Scale y to an integer character.
      have hden_pos : ∀ t : idx, 0 < (y (Pi.single t (1 : ℚ))).den :=
        fun t => Rat.den_pos _
      let D : ℕ := ∏ t, (y (Pi.single t (1 : ℚ))).den
      have hDpos : 0 < D := Finset.prod_pos fun t _ => hden_pos t
      have hz_exists : ∀ t, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * y (Pi.single t (1 : ℚ)) := by
        intro t
        set q := y (Pi.single t (1 : ℚ)) with hqdef
        have hdvd : q.den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
        have hden_ne : ((q.den : ℚ)) ≠ 0 := by
          exact_mod_cast (hden_pos t).ne'
        refine ⟨q.num * ((D / q.den : ℕ) : ℤ), ?_⟩
        have h1 : (((D / q.den : ℕ) : ℚ)) * ((q.den : ℚ)) = (D : ℚ) := by
          have hcast := congrArg (fun n : ℕ => (n : ℚ)) (Nat.div_mul_cancel hdvd)
          simpa using hcast
        have h2 : (q.num : ℚ) = ((q.den : ℚ)) * q := by
          have h3 := (div_eq_iff hden_ne).mp (Rat.num_div_den q)
          rw [mul_comm q ((q.den : ℚ))] at h3
          exact h3
        calc (((q.num * ((D / q.den : ℕ) : ℤ)) : ℤ) : ℚ)
            = (q.num : ℚ) * (((D / q.den : ℕ) : ℚ)) := by
              simp only [Int.cast_mul, Int.cast_natCast]
          _ = (((q.den : ℚ)) * q) * (((D / q.den : ℕ) : ℚ)) := by rw [h2]
          _ = (D : ℚ) * q := by rw [← h1]; ring
      choose z hz using hz_exists
      let u : (idx → ℤ) →+ ℤ := {
        toFun := fun x => ∑ t, z t * x t
        map_zero' := by simp
        map_add' := by
          intro a b
          simp [Pi.add_apply, mul_add, Finset.sum_add_distrib] }
      have hu_eq : ∀ g : idx → ℤ, ((u g : ℤ) : ℚ) =
          (D : ℚ) * y (fun t => ((g t : ℤ) : ℚ)) := by
        intro g
        have htermQ : ∀ t : idx, (Pi.single t ((g t : ℤ) : ℚ) : idx → ℚ) =
            ((g t : ℤ) : ℚ) • (Pi.single t (1 : ℚ) : idx → ℚ) := by
          intro t
          funext j
          by_cases hjt : j = t
          · subst hjt
            simp
          · simp [Pi.single_apply, hjt]
        have hcast : (fun t => ((g t : ℤ) : ℚ)) =
            ∑ t, ((g t : ℤ) : ℚ) • (Pi.single t (1 : ℚ) : idx → ℚ) := by
          funext i
          rw [Finset.sum_apply]
          have hsum := Fintype.sum_pi_single i (fun t => ((g t : ℤ) : ℚ))
          rw [← hsum]
          apply Finset.sum_congr rfl
          intro t _
          rw [htermQ t]
        calc ((u g : ℤ) : ℚ) = ∑ t, (z t : ℚ) * ((g t : ℤ) : ℚ) := by
              show ((∑ t, z t * g t : ℤ) : ℚ) = ∑ t, (z t : ℚ) * ((g t : ℤ) : ℚ)
              simp [map_sum]
          _ = ∑ t, ((D : ℚ) * y (Pi.single t (1 : ℚ))) * ((g t : ℤ) : ℚ) := by
              apply Finset.sum_congr rfl
              intro t _
              rw [hz t]
          _ = (D : ℚ) * ∑ t, ((g t : ℤ) : ℚ) • y (Pi.single t (1 : ℚ)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro t _
              rw [smul_eq_mul]
              ring
          _ = (D : ℚ) * y (∑ t, ((g t : ℤ) : ℚ) • (Pi.single t (1 : ℚ) : idx → ℚ)) := by
              rw [map_sum]
              congr 1
              apply Finset.sum_congr rfl
              intro t _
              rw [map_smul]
          _ = (D : ℚ) * y (fun t => ((g t : ℤ) : ℚ)) := by rw [← hcast]
      have hu_pos : ∀ g ∈ s, g ≠ 0 → 0 < u g := by
        intro g hg hgne
        have hposQ : (0 : ℚ) < ((u g : ℤ) : ℚ) := by
          rw [hu_eq g]
          apply mul_pos (by exact_mod_cast hDpos)
          exact hypos ⟨g, Finset.mem_filter.mpr ⟨hg, hgne⟩⟩
        exact_mod_cast hposQ
      have hu_mem : u ∈ S0 := by
        show u ∈ TauCeti.Toric.dualSemigroup hi σ
        rw [hsσ, TauCeti.Toric.mem_dualSemigroup_hull_image]
        intro g hg
        by_cases hg0 : g = 0
        · subst hg0
          simp
        · exact (hu_pos g hg hg0).le
      intro m
      let K : ℕ := ∑ g ∈ s, (m g).natAbs
      have hK : ∀ g ∈ s, (m g).natAbs ≤ K :=
        fun g hg => Finset.single_le_sum (f := fun g => (m g).natAbs)
          (fun g _ => Nat.zero_le _) hg
      refine ⟨K • u + m, ?_, K • u, S0.nsmul_mem hu_mem K, by rw [add_sub_cancel_left]⟩
      show K • u + m ∈ TauCeti.Toric.dualSemigroup hi σ
      rw [hsσ, TauCeti.Toric.mem_dualSemigroup_hull_image]
      intro g hg
      have h1 : (K • u + m) g = ((K : ℤ)) * (u g) + m g := by
        simp [nsmul_eq_mul]
      rw [h1]
      by_cases hg0 : g = 0
      · subst hg0
        simp
      · have hu1 : 1 ≤ u g := hu_pos g hg hg0
        have hK1 : ((m g).natAbs : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK g hg
        have hneg : -(m g) ≤ ((m g).natAbs : ℤ) := by omega
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ (K : ℤ) by exact_mod_cast Nat.zero_le K)
          (show (0 : ℤ) ≤ u g - 1 by omega)]
    intro x
    obtain ⟨a0, ha0, b0, hb0, hm⟩ := hgen0 (θ.symm x)
    refine ⟨θ a0, AddSubmonoid.mem_map.mpr ⟨a0, ha0, rfl⟩, θ b0,
      AddSubmonoid.mem_map.mpr ⟨b0, hb0, rfl⟩, ?_⟩
    calc x = θ (θ.symm x) := (θ.apply_symm_apply x).symm
      _ = θ (a0 - b0) := congrArg θ hm
      _ = θ a0 - θ b0 := map_sub θ a0 b0
  have hmemφ : ∀ (pt : TauCeti.Toric.affineToricScheme hi σ)
      (a : AddMonoidAlgebra ℂ S), a ∈ (φiso.hom pt).asIdeal ↔ Θring a ∈ pt.asIdeal := by
    intro pt a
    rw [hφhom]
    exact Ideal.mem_comap
  have hΘsingle : ∀ (x : Fin X.rank → ℤ) (hx : x ∈ S),
      Θring (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ)) =
        MonoidAlgebra.single (Multiplicative.ofAdd ⟨θ.symm x, (hSmem x).mp hx⟩) (1 : ℂ) := by
    intro x hx
    simp only [Θring, AlgEquiv.trans_apply, AddMonoidAlgebra.toMultiplicativeAlgEquiv_single,
      MonoidAlgebra.domCongr_single]
    rfl
  have hcentreS : ∀ x (hx : x ∈ S), AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ) ∈
      (φiso.hom p).asIdeal ↔ -x ∉ S := by
    intro x hx
    rw [hmemφ, hΘsingle x hx]
    have hneg : θ.symm (-x) = -(θ.symm x) := map_neg θ.symm x
    constructor
    · intro h1
      intro h2
      exact (hpm ⟨θ.symm x, (hSmem x).mp hx⟩).mp h1 (hneg.symm ▸ (hSmem (-x)).mp h2)
    · intro h1
      apply (hpm ⟨θ.symm x, (hSmem x).mp hx⟩).mpr
      intro h2
      exact h1 ((hSmem (-x)).mpr (hneg ▸ h2))
  have htorusS : ∀ pt : TauCeti.Toric.affineToricScheme hi σ,
      h pt ∈ Set.range X.embedding.left ↔
      ∀ x (hx : x ∈ S), AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ) ∉
        (φiso.hom pt).asIdeal := by
    intro pt
    constructor
    · intro hpt x hx hmem
      rw [hmemφ, hΘsingle x hx] at hmem
      obtain ⟨t, ht⟩ := (hrange pt).mp hpt
      rw [← ht] at hmem
      have hface_mem : TauCeti.Toric.faceAffineCoordinateRingMap hi (hbotface σ hσ)
          (MonoidAlgebra.single (Multiplicative.ofAdd ⟨θ.symm x, (hSmem x).mp hx⟩) (1 : ℂ)) ∈
            t.asIdeal := by
        rw [TauCeti.Toric.faceAffineToricSchemeMap_def, Spec.map_apply] at hmem
        exact Ideal.mem_comap.mp hmem
      rw [TauCeti.Toric.faceAffineCoordinateRingMap_single] at hface_mem
      have hmem_bot : ∀ u : (idx → ℤ) →+ ℤ, u ∈ TauCeti.Toric.dualSemigroup hi ⊥ := by
        intro u
        rw [TauCeti.Toric.dualSemigroup_bot]
        trivial
      have hunit : IsUnit (MonoidAlgebra.single
          (Multiplicative.ofAdd
            (⟨θ.symm x, hmem_bot _⟩ : TauCeti.Toric.dualSemigroup hi ⊥)) (1 : ℂ)) := by
        refine ⟨⟨MonoidAlgebra.single
          (Multiplicative.ofAdd
            (⟨θ.symm x, hmem_bot _⟩ : TauCeti.Toric.dualSemigroup hi ⊥)) (1 : ℂ),
          MonoidAlgebra.single
          (Multiplicative.ofAdd
            (⟨-(θ.symm x), hmem_bot _⟩ : TauCeti.Toric.dualSemigroup hi ⊥)) (1 : ℂ), ?_, ?_⟩,
          rfl⟩
        · rw [MonoidAlgebra.single_mul_single, mul_one]
          have h0 : (⟨θ.symm x, hmem_bot (θ.symm x)⟩ :
              TauCeti.Toric.dualSemigroup hi ⊥) +
              ⟨-(θ.symm x), hmem_bot _⟩ = 0 := Subtype.ext (add_neg_cancel _)
          change MonoidAlgebra.single (Multiplicative.ofAdd
            ((⟨θ.symm x, hmem_bot (θ.symm x)⟩ : TauCeti.Toric.dualSemigroup hi ⊥) +
              ⟨-(θ.symm x), hmem_bot _⟩)) (1 : ℂ) = 1
          rw [h0]
          show MonoidAlgebra.single (1 : Multiplicative _) (1 : ℂ) = 1
          rw [MonoidAlgebra.one_def]
        · rw [MonoidAlgebra.single_mul_single, mul_one]
          have h0 : (⟨-(θ.symm x), hmem_bot (-(θ.symm x))⟩ :
              TauCeti.Toric.dualSemigroup hi ⊥) +
              ⟨θ.symm x, hmem_bot _⟩ = 0 := Subtype.ext (neg_add_cancel _)
          change MonoidAlgebra.single (Multiplicative.ofAdd
            ((⟨-(θ.symm x), hmem_bot (-(θ.symm x))⟩ :
              TauCeti.Toric.dualSemigroup hi ⊥) +
              ⟨θ.symm x, hmem_bot _⟩)) (1 : ℂ) = 1
          rw [h0]
          show MonoidAlgebra.single (1 : Multiplicative _) (1 : ℂ) = 1
          rw [MonoidAlgebra.one_def]
      have htop := Ideal.eq_top_of_isUnit_mem _ hface_mem hunit
      exact t.isPrime.ne_top htop
    · intro hall
      apply (hrange pt).mpr
      obtain ⟨m0, hm0S0, hm0eq⟩ :=
        hσ.rational.exists_mem_dualSemigroup_inf_ker_eq hi (hbotface σ hσ)
      have hrange_aux : ∀ (τ : PointedCone ℝ (idx → ℝ)) (hτ : τ.IsFaceOf σ),
          σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m0)) = τ →
          Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi hτ) =
            (PrimeSpectrum.basicOpen
              (MonoidAlgebra.single (Multiplicative.ofAdd
                (⟨m0, hm0S0⟩ : TauCeti.Toric.dualSemigroup hi σ)) (1 : ℂ)) :
              Set (PrimeSpectrum (TauCeti.Toric.affineCoordinateRing hi σ))) := by
        intro τ hτ hτeq
        subst hτeq
        exact TauCeti.Toric.range_faceAffineToricSchemeMap hi hσ.rational.fg ⟨m0, hm0S0⟩
      have hrange_eq := hrange_aux ⊥ (hbotface σ hσ) hm0eq
      have hxS : θ m0 ∈ S := AddSubmonoid.mem_map.mpr ⟨m0, hm0S0, rfl⟩
      have hnot := hall (θ m0) hxS
      rw [hmemφ, hΘsingle (θ m0) hxS] at hnot
      show pt ∈ Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi (hbotface σ hσ))
      rw [hrange_eq]
      apply (PrimeSpectrum.mem_basicOpen _ _).mpr
      simpa using hnot
  exact ⟨S, TauCeti.Toric.affineToricScheme hi σ, h, hh, p, hp, φiso, hover, hfgS,
    hsatS, hgenS, hcentreS, htorusS, act, hact⟩

/-- Facet data for the centred chart monoid at a point of a toric variety over
`Spec ℂ`. -/
theorem exists_centred_chart_facet_data
    (X : HodgeAtoms.ToricVarietyOver (Spec (CommRingCat.of ℂ))) (q : X.X.left) :
    ∃ (S : AddSubmonoid (Fin X.rank → ℤ)) (m : ℕ)
      (l : Fin m → (Fin X.rank → ℤ) →+ ℤ) (sf xx : Fin m → Fin X.rank → ℤ),
      (∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x) ∧ (∀ j, sf j ∈ S) ∧ (∀ j, l j (sf j) = 0) ∧
      (∀ j k, k ≠ j → 0 < l k (sf j)) ∧ (∀ j, l j (xx j) = 1) := by
  obtain ⟨S, -, -, -, -, -, -, -, hfgS, hsatS, hgenS, -, -, -⟩ := exists_centred_chart X q
  obtain ⟨m, l, sf, xx, h1, h2, h3, h4, h5⟩ := exists_facet_data S hfgS hsatS hgenS
  exact ⟨S, m, l, sf, xx, h1, h2, h3, h4, h5⟩

end HodgeAtoms
