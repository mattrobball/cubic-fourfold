module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.one_star_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.two_sided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.center_star_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cell_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_pi_profile_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.piece_count
import Mathlib.Order.Prod.Lex.Basic

/-!
# Making an independent cone one-sided in every maximal cone

Fix an independent cone `T` of a cobordism over its minimal cell. Star subdividing at the center of
the circuit of a maximal cone of largest profile among those in which `T` meets both sides lowers
the number of such cones, or their largest profile. So finitely many steps make `T` one-sided in
every maximal cone, without raising the profile of the cobordism and without changing the maximal
cones in which `T` already is on one side. This replaces the preparation of Abramovich, Matsuki,
Rashid, arXiv:math/9803126v2, §5, Step 3.
-/

public section

namespace HodgeAtoms

universe u

open TauCeti.Toric

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {D : K.Cobordism}

/-- One step: starring at the circuit center of a maximal two-sided cone. -/
theorem exists_two_sided_step {a : K.Cell} {T : PointedCone ℝ ((K.rays a → ℝ) × ℝ)}
    (hT : T ∈ (D.fan a).cones) (hfull : ∀ r : K.rays a, ∃ v ∈ T, v.1 r ≠ 0)
    (hTi : ¬ IsPiDependent T) (w : D.CellCone) (hw : IsTwoSided a T w.cell w.cone)
    (hwmax : IsMax w.toGlobal) :
    ∃ C : K.Cobordism, D.IsOneStarStep C ∧
      (∀ c, fanBoundaryCones (C.fan c) (0, -1) = fanBoundaryCones (D.fan c) (0, -1) ∧
        fanBoundaryCones (C.fan c) (0, 1) = fanBoundaryCones (D.fan c) (0, 1)) ∧
      (D.IsProjective → C.IsProjective) ∧
      (∀ c, ∀ x ∈ (D.fan c).cones, ¬ IsPiDependent x → x ∈ (C.fan c).cones) ∧
      C.piMultiplicityProfile ≤ D.piMultiplicityProfile ∧
      (∀ c, ∀ η, ∀ hη : η ∈ (D.fan c).cones, IsMax (CellCone.toGlobal ⟨c, η, hη⟩ : D.GlobalCone) →
        (∃ h : K.rays a ⊆ K.rays c, IsOneSided η (T.map
          ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id))) →
        ∃ hη' : η ∈ (C.fan c).cones, IsMax (CellCone.toGlobal ⟨c, η, hη'⟩ : C.GlobalCone)) ∧
      ∀ p, (∀ Y : D.GlobalCone, IsMax Y → (∃ z : D.CellCone, z.toGlobal = Y ∧
            IsTwoSided a T z.cell z.cone) → Y.piProfile ≤ p) → w.toGlobal.piProfile = p →
        (∀ X : C.GlobalCone, IsMax X → (∃ z : C.CellCone, z.toGlobal = X ∧
            IsTwoSided a T z.cell z.cone) → X.piProfile ≤ p) ∧
        {X : C.GlobalCone | (IsMax X ∧ ∃ z : C.CellCone, z.toGlobal = X ∧
            IsTwoSided a T z.cell z.cone) ∧ X.piProfile = p}.ncard <
          {Y : D.GlobalCone | (IsMax Y ∧ ∃ z : D.CellCone, z.toGlobal = Y ∧
            IsTwoSided a T z.cell z.cone) ∧ Y.piProfile = p}.ncard := by
  classical
  obtain ⟨haw, hw₁, hwle, hwone⟩ := isTwoSided_iff.1 hw
  have hTwi : ¬ IsPiDependent (T.map
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hw₁)).prodMap LinearMap.id)) := fun h =>
    hTi ((isPiDependent_map_iff (extendByZero_injective hw₁) T).1 h)
  obtain ⟨C, hstep, hbd, hproj, href, hind, hwC, hgood, hrule⟩ :=
    exists_center_star_step w hTwi hwone
  have hTC : T ∈ (C.fan a).cones := hind a T hT hTi
  have hkeep : ∀ (c : K.Cell) (hc : K.rays a ⊆ K.rays c), ∀ η ∈ (D.fan c).cones,
      IsOneSided η (T.map
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion hc)).prodMap LinearMap.id)) →
      η ∈ (C.fan c).cones := hgood a T hw₁ rfl
  refine ⟨C, hstep, hbd, hproj, hind, ?_, ?_, ?_⟩
  · refine (piMultiplicityProfile_le_of_pieces href (fun z _ x hx hmax => ?_)
      fun z _ x hx x' hx' hmax hmax' h h' => ?_).1
    · rw [CellCone.piProfile_toGlobal, CellCone.piProfile_toGlobal]
      exact ((hrule z.cell z.cone z.mem).1 x hmax).1
    · rw [CellCone.piProfile_toGlobal, CellCone.piProfile_toGlobal] at h h'
      exact (hrule z.cell z.cone z.mem).2 x hmax x' hmax' h h'
  · rintro c η hη hmax ⟨hc, hone⟩
    exact ⟨hkeep c hc η hη hone, isMax_toGlobal_of_mem href hη _ hmax⟩
  intro p hp hwp
  -- a two-sided maximal cone of `C` is a piece of a two-sided maximal cone of `D`
  choose rep hrep using fun Y : D.GlobalCone => CellCone.toGlobal_surjective Y
  have hover : ∀ X : C.GlobalCone, ∃ Y : D.GlobalCone,
      (IsMax X ∧ ∃ z : C.CellCone, z.toGlobal = X ∧ IsTwoSided a T z.cell z.cone) →
      (IsMax Y ∧ ∃ z : D.CellCone, z.toGlobal = Y ∧ IsTwoSided a T z.cell z.cone) ∧
        X.piProfile ≤ Y.piProfile ∧ (X.piProfile = Y.piProfile →
          ∃ h : (rep Y).cone ∈ (C.fan (rep Y).cell).cones,
            (CellCone.toGlobal ⟨(rep Y).cell, _, h⟩ : C.GlobalCone) = X) := by
    intro X
    by_cases hX : IsMax X ∧ ∃ z : C.CellCone, z.toGlobal = X ∧ IsTwoSided a T z.cell z.cone
    swap
    · exact ⟨w.toGlobal, fun h => absurd h hX⟩
    obtain ⟨hXmax, z', hz', hz'two⟩ := hX
    obtain ⟨Y, hYmax, hY⟩ := exists_isMax_forall_piece href hXmax
    obtain ⟨x, hx, hxX, hxmax⟩ := hY (rep Y) (hrep Y)
    have hxtwo : IsTwoSided a T (rep Y).cell x :=
      isTwoSided_of_toGlobal_eq (y := ⟨a, T, hTC⟩) (CellCone.isFullySupported_iff.2 hfull) (z := z') (z' := ⟨(rep Y).cell, x, hx⟩)
        (hz'.trans hxX.symm) hz'two
    obtain ⟨hac, hc, hxle, hxone⟩ := isTwoSided_iff.1 hxtwo
    have hprofX : X.piProfile = conePiProfile (K.cellLattice (rep Y).cell) x
        (C.isSimplicial _ x hx) := by
      rw [← hxX]; exact CellCone.piProfile_toGlobal _
    have hprofY : Y.piProfile = conePiProfile (K.cellLattice (rep Y).cell) (rep Y).cone
        (D.isSimplicial _ _ (rep Y).mem) :=
      (congrArg GlobalCone.piProfile (hrep Y)).symm.trans (CellCone.piProfile_toGlobal _)
    refine ⟨Y, fun _ => ⟨⟨hYmax, rep Y, hrep Y, isTwoSided_iff.2 ⟨hac, hc,
      hxle.trans hxmax.1.2, fun hone => ?_⟩⟩, ?_, fun h => ?_⟩⟩
    · have h1 := hkeep _ hc _ (rep Y).mem hone
      have h2 : x = (rep Y).cone := le_antisymm hxmax.1.2 (hxmax.2 ⟨h1, le_rfl⟩ hxmax.1.2)
      exact hxone (h2 ▸ hone)
    · rw [hprofX, hprofY]
      exact ((hrule _ _ (rep Y).mem).1 x hxmax).1
    · rw [hprofX, hprofY] at h
      rcases ((hrule _ _ (rep Y).mem).1 x hxmax).2 h with h1 | ⟨F, -, -, -, -, hF, hmaxF⟩
      · subst h1
        exact ⟨hx, hxX⟩
      · exact absurd (hF.mono (hmaxF _ ((map_extend_mem_iff hac hc).2 hT) hxle)) hxone
  choose f hf using hover
  set M : Finset D.GlobalCone := (Set.toFinite {Y : D.GlobalCone | IsMax Y ∧
    ∃ z : D.CellCone, z.toGlobal = Y ∧ IsTwoSided a T z.cell z.cone}).toFinset with hM
  set M' : Finset C.GlobalCone := (Set.toFinite {X : C.GlobalCone | IsMax X ∧
    ∃ z : C.CellCone, z.toGlobal = X ∧ IsTwoSided a T z.cell z.cone}).toFinset with hM'
  have hmem : ∀ Y, Y ∈ M ↔ IsMax Y ∧ ∃ z : D.CellCone, z.toGlobal = Y ∧
      IsTwoSided a T z.cell z.cone := fun Y => (Set.toFinite _).mem_toFinset
  have hmem' : ∀ X, X ∈ M' ↔ IsMax X ∧ ∃ z : C.CellCone, z.toGlobal = X ∧
      IsTwoSided a T z.cell z.cone := fun X => (Set.toFinite _).mem_toFinset
  have hcount := card_filter_le_of_fiber (X := M') (Y := M) (f := f) (w := GlobalCone.piProfile)
    (w' := GlobalCone.piProfile) (fun X hX => (hmem _).2 (hf X ((hmem' X).1 hX)).1)
    (fun X hX => (hf X ((hmem' X).1 hX)).2.1) (fun X hX X' hX' hff h h' => ?_) (p := p)
    (fun Y hY => hp Y ((hmem Y).1 hY).1 ((hmem Y).1 hY).2)
  · have e1 : {X : C.GlobalCone | (IsMax X ∧ ∃ z : C.CellCone, z.toGlobal = X ∧
        IsTwoSided a T z.cell z.cone) ∧ X.piProfile = p} =
          (M'.filter fun x => x.piProfile = p : Finset _) := by
      ext X; simp only [Finset.coe_filter, hmem', Set.mem_ofPred_eq]
    have e2 : {Y : D.GlobalCone | (IsMax Y ∧ ∃ z : D.CellCone, z.toGlobal = Y ∧
        IsTwoSided a T z.cell z.cone) ∧ Y.piProfile = p} =
          (M.filter fun x => x.piProfile = p : Finset _) := by
      ext Y; simp only [Finset.coe_filter, hmem, Set.mem_ofPred_eq]
    rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset]
    refine ⟨fun X hX hXt => ?_, hcount.2 ⟨w.toGlobal, (hmem _).2 ⟨hwmax, w, rfl, hw⟩, hwp,
      fun X hX hXw => ?_⟩⟩
    · obtain ⟨⟨h1, h2⟩, h3, -⟩ := hf X ⟨hX, hXt⟩
      exact h3.trans (hp _ h1 h2)
    · obtain ⟨-, h3, h4⟩ := hf X ((hmem' X).1 hX)
      refine lt_of_le_of_ne (h3.trans_eq (hXw ▸ hwp)) fun h => hwC ?_
      obtain ⟨h5, -⟩ := h4 (h.trans (hXw ▸ hwp).symm)
      exact mem_of_toGlobal_eq ((hrep (f X)).trans hXw) h5
  · obtain ⟨h1, h2⟩ := (hf X ((hmem' X).1 hX)).2.2 h
    obtain ⟨h1', h2'⟩ := (hf X' ((hmem' X').1 hX')).2.2 h'
    have h3 : ∀ Y Y' : D.GlobalCone, Y = Y' → ∀ (h : (rep Y).cone ∈ (C.fan (rep Y).cell).cones)
        (h' : (rep Y').cone ∈ (C.fan (rep Y').cell).cones),
        (CellCone.toGlobal ⟨(rep Y).cell, _, h⟩ : C.GlobalCone) =
          CellCone.toGlobal ⟨(rep Y').cell, _, h'⟩ := by
      rintro Y _ rfl _ _; rfl
    exact h2.symm.trans ((h3 _ _ hff h1 h1').trans h2')

/-- Finitely many star steps make an independent cone one-sided in every maximal cone, without
raising the profile and without changing the maximal cones in which it is on one side. -/
@[blueprint "one_sided_preparation"]
theorem exists_reflTransGen_not_two_sided {a : K.Cell}
    {T : PointedCone ℝ ((K.rays a → ℝ) × ℝ)} (hfull : ∀ r : K.rays a, ∃ v ∈ T, v.1 r ≠ 0)
    (hTi : ¬ IsPiDependent T) (D : K.Cobordism) (hT : T ∈ (D.fan a).cones) :
    ∃ C : K.Cobordism, Relation.ReflTransGen IsOneStarStep D C ∧
      (∀ c, fanBoundaryCones (C.fan c) (0, -1) = fanBoundaryCones (D.fan c) (0, -1) ∧
        fanBoundaryCones (C.fan c) (0, 1) = fanBoundaryCones (D.fan c) (0, 1)) ∧
      (D.IsProjective → C.IsProjective) ∧
      (∀ c, ∀ x ∈ (D.fan c).cones, ¬ IsPiDependent x → x ∈ (C.fan c).cones) ∧
      C.piMultiplicityProfile ≤ D.piMultiplicityProfile ∧
      (∀ c, ∀ η, ∀ hη : η ∈ (D.fan c).cones, IsMax (CellCone.toGlobal ⟨c, η, hη⟩ : D.GlobalCone) →
        (∃ h : K.rays a ⊆ K.rays c, IsOneSided η (T.map
          ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id))) →
        ∃ hη' : η ∈ (C.fan c).cones, IsMax (CellCone.toGlobal ⟨c, η, hη'⟩ : C.GlobalCone)) ∧
      ∀ z : C.CellCone, IsMax z.toGlobal → ¬ IsTwoSided a T z.cell z.cone := by
  classical
  have main : ∀ (p : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ) (n : ℕ) (D : K.Cobordism), T ∈ (D.fan a).cones →
      (∀ Y : D.GlobalCone, IsMax Y → (∃ z : D.CellCone, z.toGlobal = Y ∧
        IsTwoSided a T z.cell z.cone) → Y.piProfile ≤ p) →
      {Y : D.GlobalCone | (IsMax Y ∧ ∃ z : D.CellCone, z.toGlobal = Y ∧
        IsTwoSided a T z.cell z.cone) ∧ Y.piProfile = p}.ncard ≤ n →
      ∃ C : K.Cobordism, Relation.ReflTransGen IsOneStarStep D C ∧
        (∀ c, fanBoundaryCones (C.fan c) (0, -1) = fanBoundaryCones (D.fan c) (0, -1) ∧
          fanBoundaryCones (C.fan c) (0, 1) = fanBoundaryCones (D.fan c) (0, 1)) ∧
        (D.IsProjective → C.IsProjective) ∧
        (∀ c, ∀ x ∈ (D.fan c).cones, ¬ IsPiDependent x → x ∈ (C.fan c).cones) ∧
        C.piMultiplicityProfile ≤ D.piMultiplicityProfile ∧
        (∀ c, ∀ η, ∀ hη : η ∈ (D.fan c).cones,
          IsMax (CellCone.toGlobal ⟨c, η, hη⟩ : D.GlobalCone) →
          (∃ h : K.rays a ⊆ K.rays c, IsOneSided η (T.map
            ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id))) →
          ∃ hη' : η ∈ (C.fan c).cones, IsMax (CellCone.toGlobal ⟨c, η, hη'⟩ : C.GlobalCone)) ∧
        ∀ z : C.CellCone, IsMax z.toGlobal → ¬ IsTwoSided a T z.cell z.cone := by
    intro p
    induction p using WellFoundedLT.induction with
    | ind p ihp =>
      intro n
      induction n with
      | zero =>
        intro D hT hp hn
        by_cases hex : ∃ z : D.CellCone, IsMax z.toGlobal ∧ IsTwoSided a T z.cell z.cone
        swap
        · exact ⟨D, .refl, fun _ => ⟨rfl, rfl⟩, id, fun _ _ h _ => h, le_rfl,
            fun _ _ hη hmax _ => ⟨hη, hmax⟩, fun z hz h => hex ⟨z, hz, h⟩⟩
        obtain ⟨z₀, hz₀, hz₀two⟩ := hex
        obtain ⟨Y, ⟨hYmax, hYtwo⟩, hYtop⟩ := Set.exists_max_image {Y : D.GlobalCone | IsMax Y ∧
          ∃ z : D.CellCone, z.toGlobal = Y ∧ IsTwoSided a T z.cell z.cone} GlobalCone.piProfile
          (Set.toFinite _) ⟨z₀.toGlobal, hz₀, z₀, rfl, hz₀two⟩
        have hlt : Y.piProfile < p := by
          refine lt_of_le_of_ne (hp Y hYmax hYtwo) fun h => ?_
          have h0 := (Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 hn)
          exact (Set.eq_empty_iff_forall_notMem.1 h0 Y) ⟨⟨hYmax, hYtwo⟩, h⟩
        exact ihp _ hlt _ D hT (fun Z hZ hZt => hYtop Z ⟨hZ, hZt⟩) le_rfl
      | succ n ihn =>
        intro D hT hp hn
        by_cases hex : ∃ w : D.CellCone, IsMax w.toGlobal ∧ IsTwoSided a T w.cell w.cone ∧
            w.toGlobal.piProfile = p
        swap
        · refine ihn D hT hp ?_
          have h0 : {Y : D.GlobalCone | (IsMax Y ∧ ∃ z : D.CellCone, z.toGlobal = Y ∧
              IsTwoSided a T z.cell z.cone) ∧ Y.piProfile = p} = ∅ := by
            refine Set.eq_empty_of_forall_notMem ?_
            rintro _ ⟨⟨hY, z, rfl, hz⟩, h⟩
            exact hex ⟨z, hY, hz, h⟩
          rw [h0, Set.ncard_empty]
          exact Nat.zero_le _
        obtain ⟨w, hwmax, hw, hwp⟩ := hex
        obtain ⟨C, hstep, hbd, hproj, hind, hprof, hkeep, hcount⟩ :=
          exists_two_sided_step hT hfull hTi w hw hwmax
        obtain ⟨hle, hlt⟩ := hcount p hp hwp
        obtain ⟨C', hs', hbd', hproj', hind', hprof', hkeep', hfree⟩ :=
          ihn C (hind a T hT hTi) hle (Nat.lt_succ_iff.1 (hlt.trans_le hn))
        refine ⟨C', .head hstep hs', fun c => ⟨(hbd' c).1.trans (hbd c).1,
          (hbd' c).2.trans (hbd c).2⟩, fun h => hproj' (hproj h),
          fun c x hx hxi => hind' c x (hind c x hx hxi) hxi, hprof'.trans hprof,
          fun c η hη hmax hone => ?_, hfree⟩
        obtain ⟨h1, h2⟩ := hkeep c η hη hmax hone
        exact hkeep' c η h1 h2 hone
  by_cases hex : ∃ z : D.CellCone, IsMax z.toGlobal ∧ IsTwoSided a T z.cell z.cone
  swap
  · exact ⟨D, .refl, fun _ => ⟨rfl, rfl⟩, id, fun _ _ h _ => h, le_rfl,
      fun _ _ hη hmax _ => ⟨hη, hmax⟩, fun z hz h => hex ⟨z, hz, h⟩⟩
  obtain ⟨z₀, hz₀, hz₀two⟩ := hex
  obtain ⟨Y, -, hYtop⟩ := Set.exists_max_image {Y : D.GlobalCone | IsMax Y ∧
    ∃ z : D.CellCone, z.toGlobal = Y ∧ IsTwoSided a T z.cell z.cone} GlobalCone.piProfile
    (Set.toFinite _) ⟨z₀.toGlobal, hz₀, z₀, rfl, hz₀two⟩
  exact main _ _ D hT (fun Z hZ hZt => hYtop Z ⟨hZ, hZt⟩) le_rfl

end ConeComplex.Cobordism

end HodgeAtoms
