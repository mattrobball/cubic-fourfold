module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.one_star_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsProjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.center_star_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.face_star_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.profile_top_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.two_sided_preparation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cell_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_minimal_cell_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_pi_profile_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.one_sided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.pi_multiplicity_eq_one_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.piece_count
import Mathlib.Order.Prod.Lex.Basic

/-!
# Profile decrease block

If a simplicial cobordism with regular lower and upper boundary is not `π`-nonsingular, a finite
sequence of rational star subdivisions, none at a boundary cone, reaches a simplicial cobordism of
smaller `π`-multiplicity profile (Abramovich, Matsuki, Rashid, arXiv:math/9803126v2, §5). The
sequence: star at the center of the circuit of a maximal cone of largest profile, unless it has a
face of the largest multiplicity on one side; make a minimal singular cone in that face one-sided
in every maximal cone; then star at a point over a lattice point of its open parallelepiped.
-/

public section

namespace HodgeAtoms

universe u

open TauCeti.Toric

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}}

/-- After at most one star step, the profile drops or some maximal cone of largest profile has an
independent face of the largest multiplicity on one side. -/
theorem exists_one_sided_top_face {D : K.Cobordism} (hD : Nonempty D.GlobalCone) :
    ∃ C : K.Cobordism, Relation.ReflTransGen IsOneStarStep D C ∧
      (∀ c, fanBoundaryCones (C.fan c) (0, -1) = fanBoundaryCones (D.fan c) (0, -1) ∧
        fanBoundaryCones (C.fan c) (0, 1) = fanBoundaryCones (D.fan c) (0, 1)) ∧
      (D.IsProjective → C.IsProjective) ∧
      (∀ c, ∀ x ∈ (D.fan c).cones, ¬ IsPiDependent x → x ∈ (C.fan c).cones) ∧
      (C.piMultiplicityProfile < D.piMultiplicityProfile ∨
        C.piMultiplicityProfile = D.piMultiplicityProfile ∧
        ∃ z : C.CellCone, IsMax z.toGlobal ∧
          z.toGlobal.piProfile = (ofLex C.piMultiplicityProfile).1 ∧
          ∃ F ∈ (C.fan z.cell).cones, F ≤ z.cone ∧ ¬ IsPiDependent F ∧ IsOneSided z.cone F ∧
            piMultiplicity (K.cellLattice z.cell) F = (ofLex z.toGlobal.piProfile).1 ∧
            (¬ IsPiDependent z.cone ∨ piMultiplicity (K.cellLattice z.cell) F =
              piTopMultiplicity (K.cellLattice z.cell) z.cone)) := by
  classical
  obtain ⟨⟨z, hzmax, hz⟩, -⟩ := exists_attaining hD
  -- the first entry of the profile, for independent and dependent cones
  have hind : ∀ (C : K.Cobordism) (w : C.CellCone), ¬ IsPiDependent w.cone →
      piMultiplicity (K.cellLattice w.cell) w.cone = (ofLex w.toGlobal.piProfile).1 := by
    intro C w hw
    rw [CellCone.piProfile_toGlobal, conePiProfile_of_not_isPiDependent _ hw]; rfl
  have hdep : ∀ (C : K.Cobordism) (w : C.CellCone), IsPiDependent w.cone →
      piTopMultiplicity (K.cellLattice w.cell) w.cone = (ofLex w.toGlobal.piProfile).1 := by
    intro C w hw
    rw [CellCone.piProfile_toGlobal, conePiProfile_of_isPiDependent _ hw]; rfl
  by_cases hd : IsPiDependent z.cone
  swap
  · exact ⟨D, .refl, fun _ => ⟨rfl, rfl⟩, id, fun _ _ h _ => h, Or.inr ⟨rfl, z, hzmax, hz, z.cone,
      z.mem, le_rfl, hd, isOneSided_of_not_isPiDependent hd, hind D z hd, Or.inl hd⟩⟩
  obtain ⟨F, hF, hFz, hFi, hFm⟩ := exists_top_face z.mem hd
  by_cases hone : IsOneSided z.cone F
  · exact ⟨D, .refl, fun _ => ⟨rfl, rfl⟩, id, fun _ _ h _ => h, Or.inr ⟨rfl, z, hzmax, hz, F, hF,
      hFz, hFi, hone, hFm.trans (hdep D z hd), Or.inr hFm⟩⟩
  obtain ⟨C, hstep, hbd, hproj, href, hkeep, hzC, -, hrule⟩ := exists_center_star_step z hFi hone
  refine ⟨C, .single hstep, hbd, hproj, hkeep, ?_⟩
  obtain ⟨hle, hlt⟩ := piMultiplicityProfile_le_of_pieces (D := D) (E := C) href
    (fun w _ x hx hmax => by
      rw [CellCone.piProfile_toGlobal, CellCone.piProfile_toGlobal]
      exact ((hrule w.cell w.cone w.mem).1 x hmax).1)
    fun w _ x hx x' hx' hmax hmax' h h' => by
      rw [CellCone.piProfile_toGlobal, CellCone.piProfile_toGlobal] at h h'
      exact (hrule w.cell w.cone w.mem).2 x hmax x' hmax' h h'
  by_cases hall : ∀ x (hx : x ∈ (C.fan z.cell).cones),
      Maximal (fun γ => γ ∈ (C.fan z.cell).cones ∧ γ ≤ z.cone) x →
      IsMax (CellCone.toGlobal ⟨z.cell, x, hx⟩ : C.GlobalCone) →
      (CellCone.toGlobal ⟨z.cell, x, hx⟩ : C.GlobalCone).piProfile < z.toGlobal.piProfile
  · exact Or.inl (hlt ⟨z, hzmax, hz, hall⟩)
  refine hle.lt_or_eq.imp id fun hCD => ⟨hCD, ?_⟩
  push Not at hall
  obtain ⟨x, hx, hxmax, hxM, hxp⟩ := hall
  rw [CellCone.piProfile_toGlobal, CellCone.piProfile_toGlobal] at hxp
  obtain ⟨h1, h2⟩ := (hrule z.cell z.cone z.mem).1 x hxmax
  have heq := le_antisymm h1 hxp
  have hxz : (CellCone.toGlobal ⟨z.cell, x, hx⟩ : C.GlobalCone).piProfile =
      (ofLex C.piMultiplicityProfile).1 := by
    rw [hCD, ← hz, CellCone.piProfile_toGlobal, CellCone.piProfile_toGlobal]
    exact heq
  refine ⟨⟨z.cell, x, hx⟩, hxM, hxz, ?_⟩
  by_cases hxd : IsPiDependent x
  swap
  · exact ⟨x, hx, le_rfl, hxd, isOneSided_of_not_isPiDependent hxd, hind C ⟨z.cell, x, hx⟩ hxd,
      Or.inl hxd⟩
  rcases h2 heq with h | ⟨F₀, hF₀, hF₀x, hF₀i, hF₀m, hF₀s, -⟩
  · exact absurd (h ▸ hx) hzC
  · exact ⟨F₀, hkeep _ _ hF₀ hF₀i, hF₀x, hF₀i, hF₀s,
      hF₀m.trans (hdep C ⟨z.cell, x, hx⟩ hxd), Or.inr hF₀m⟩

/-- A singular independent cone contains the extension of a minimal singular one over its minimal
cell. -/
theorem exists_minimal_singular_cellCone {D : K.Cobordism} {c : K.Cell}
    {F : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hF : F ∈ (D.fan c).cones) (hFi : ¬ IsPiDependent F)
    (hFm : 1 < piMultiplicity (K.cellLattice c) F) :
    ∃ y : D.CellCone, y.IsFullySupported ∧ ¬ IsPiDependent y.cone ∧
      1 < piMultiplicity (K.cellLattice y.cell) y.cone ∧
      (∀ σ : PointedCone ℝ ((K.rays y.cell → ℝ) × ℝ), σ.IsFaceOf y.cone → σ ≠ y.cone →
        ¬ 1 < piMultiplicity (K.cellLattice y.cell) σ) ∧
      K.faceLE y.cell c ∧ ∃ h : K.rays y.cell ⊆ K.rays c, y.cone.map
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤ F := by
  obtain ⟨T, hT⟩ := Set.Finite.exists_minimal
    (s := {x | x ∈ (D.fan c).cones ∧ x ≤ F ∧ 1 < piMultiplicity (K.cellLattice c) x})
    ((D.fan c).finite_cones.subset fun _ h => h.1) ⟨F, hF, le_rfl, hFm⟩
  obtain ⟨hTmem, hTF, hTm⟩ := hT.1
  have hTi := not_isPiDependent_of_le hFi hTF
  obtain ⟨y, ⟨hy, hyfull⟩, -⟩ := CellCone.existsUnique_isFaceRestriction_isFullySupported
    (⟨c, T, hTmem⟩ : D.CellCone)
  obtain ⟨hyc, h, hTy⟩ := CellCone.isFaceRestriction_iff_eq_map.1 hy
  replace hTy : T = y.cone.map
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) := hTy
  -- independent cones over the cell of `y` and their extensions have the same multiplicity
  have hmult : ∀ σ ∈ (D.fan y.cell).cones, ¬ IsPiDependent σ →
      piMultiplicity (K.cellLattice c) (σ.map ((Function.ExtendByZero.linearMap ℝ ℝ
        (Set.inclusion h)).prodMap LinearMap.id)) = piMultiplicity (K.cellLattice y.cell) σ := by
    intro σ hσ hσi
    refine piMultiplicity_eq_of_toGlobal_eq
      (z := ⟨c, _, (map_extend_mem_iff hyc h).2 hσ⟩) (w := ⟨y.cell, σ, hσ⟩)
      (CellCone.toGlobal_eq_toGlobal_iff.2 (.rel _ _
        (CellCone.isFaceRestriction_iff_eq_map.2 ⟨hyc, h, rfl⟩))) ?_ hσi
    exact fun hd => hσi ((isPiDependent_map_iff (extendByZero_injective h) σ).1 hd)
  have hyi : ¬ IsPiDependent y.cone := fun hd =>
    hTi (hTy ▸ (isPiDependent_map_iff (extendByZero_injective h) y.cone).2 hd)
  refine ⟨y, hyfull, hyi, by rw [← hmult _ y.mem hyi, ← hTy]; exact hTm, fun σ hσ hne hσm => ?_,
    hyc, h, hTy ▸ hTF⟩
  have hσmem := (D.fan y.cell).mem_of_isFaceOf y.mem hσ
  have hσi := not_isPiDependent_of_le hyi hσ.le
  have hσT : σ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
      LinearMap.id) ≤ T := by
    refine le_trans (fun p hp => ?_) hTy.ge
    obtain ⟨q, hq, rfl⟩ := PointedCone.mem_map.1 hp
    exact PointedCone.mem_map.2 ⟨q, hσ.le hq, rfl⟩
  have hTσ := hT.2 ⟨(map_extend_mem_iff hyc h).2 hσmem, hσT.trans hTF, by
    rw [hmult σ hσmem hσi]; exact hσm⟩ hσT
  refine hne (le_antisymm hσ.le fun p hp => ?_)
  obtain ⟨q, hq, hqp⟩ := PointedCone.mem_map.1 (hTσ (hTy ▸ PointedCone.mem_map.2 ⟨p, hp, rfl⟩))
  exact prodMap_id_injective (extendByZero_injective h) hqp ▸ hq

end ConeComplex.Cobordism

open ConeComplex ConeComplex.Cobordism in
/-- The profile-decrease block of π-desingularization. Let `K` be a cone complex and `B` a
simplicial cobordism over `K` that is not π-nonsingular and whose projected lower and upper
boundaries are subdivisions of `K` with regular fans. Then there is a simplicial cobordism `C`
over `K` obtained from `B` by a finite sequence of rational star subdivisions at rational
vectors in relative interiors of cones of `B` and of the intermediate cobordisms, none of
which is a cone of the lower or upper boundary, such that `C` has strictly smaller
π-multiplicity profile than `B`, every π-independent π-nonsingular cone of `B` is a cone of
`C`, the lower and upper boundary cones of `C` equal those of `B`, and if `B` is projective
so is `C`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.profile_decrease_block"]
theorem ConeComplex.Cobordism.profile_decrease_block {K : ConeComplex.{u}} {B : K.Cobordism}
    (hns : ¬ B.IsPiNonsingular)
    (hreg_low : ∀ c : K.Cell, ∀ ρ ∈ (B.lower.fan c).cones, IsRegularCone (K.cellLattice c) ρ)
    (hreg_up : ∀ c : K.Cell, ∀ ρ ∈ (B.upper.fan c).cones, IsRegularCone (K.cellLattice c) ρ) :
    ∃ C : K.Cobordism,
      Relation.ReflTransGen ConeComplex.Cobordism.IsOneStarStep B C ∧
      C.piMultiplicityProfile < B.piMultiplicityProfile ∧
      (∀ (c : K.Cell) (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        σ ∈ (B.fan c).cones → K.IsPiNonsingularCone c σ → σ ∈ (C.fan c).cones) ∧
      (∀ c : K.Cell,
        fanBoundaryCones (C.fan c) (0, -1) = fanBoundaryCones (B.fan c) (0, -1) ∧
        fanBoundaryCones (C.fan c) (0, 1) = fanBoundaryCones (B.fan c) (0, 1)) ∧
      (B.IsProjective → C.IsProjective) := by
  classical
  -- the cobordism has a singular independent cone, so the first entry of its profile exceeds one
  obtain ⟨c₁, σ₁, hσ₁, hσ₁i, hσ₁s⟩ : ∃ c, ∃ σ ∈ (B.fan c).cones, ¬ IsPiDependent σ ∧
      ¬ K.IsPiNonsingularCone c σ := by
    by_contra hcon
    push Not at hcon
    exact hns (isPiNonsingular_iff.2 hcon)
  have hσ₁m : 1 < piMultiplicity (K.cellLattice c₁) σ₁ := by
    refine lt_of_le_of_ne (Nat.succ_le_of_lt (piMultiplicity_pos hσ₁ hσ₁i)) fun h => ?_
    exact hσ₁s ((piMultiplicity_eq_one_iff B c₁ hσ₁ hσ₁i).1 h.symm)
  have htop : 1 < (ofLex (ofLex B.piMultiplicityProfile).1).1 :=
    hσ₁m.trans_le (piMultiplicity_le_fst_profile ⟨c₁, σ₁, hσ₁⟩ hσ₁i)
  -- cones with regular projection have multiplicity one, so boundary cones are not singular
  have hbdry : ∀ (C : K.Cobordism), (∀ c,
      fanBoundaryCones (C.fan c) (0, -1) = fanBoundaryCones (B.fan c) (0, -1) ∧
        fanBoundaryCones (C.fan c) (0, 1) = fanBoundaryCones (B.fan c) (0, 1)) →
      ∀ y : C.CellCone, ¬ IsPiDependent y.cone →
        1 < piMultiplicity (K.cellLattice y.cell) y.cone →
        y.cone ∉ fanBoundaryCones (C.fan y.cell) (0, -1) ∧
          y.cone ∉ fanBoundaryCones (C.fan y.cell) (0, 1) := by
    intro C hC y hyi hym
    have hone : IsRegularCone (K.cellLattice y.cell)
        (y.cone.map (LinearMap.fst ℝ (K.rays y.cell → ℝ) ℝ)) → False := fun h =>
      hym.ne' ((piMultiplicity_eq_one_iff C y.cell y.mem hyi).2
        (isPiNonsingularCone_iff.2 ⟨hyi, h⟩))
    refine ⟨fun h => hone (hreg_low y.cell _ ?_), fun h => hone (hreg_up y.cell _ ?_)⟩
    · rw [B.lower_cones, ← (hC y.cell).1]; exact ⟨_, h, rfl⟩
    · rw [B.upper_cones, ← (hC y.cell).2]; exact ⟨_, h, rfl⟩
  have hreg : ∀ {c : K.Cell} {σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)},
      K.IsPiNonsingularCone c σ → ¬ IsPiDependent σ := fun h => (isPiNonsingularCone_iff.1 h).1
  -- first round: a one-sided face of the largest multiplicity
  obtain ⟨C₁, hs₁, hbd₁, hproj₁, hkeep₁, h₁⟩ :=
    exists_one_sided_top_face (D := B) ⟨CellCone.toGlobal ⟨c₁, σ₁, hσ₁⟩⟩
  rcases h₁ with hlt | ⟨hprof₁, z, hzmax, hz, F, hF, hFz, hFi, hFs, hFm, hFtop⟩
  · exact ⟨C₁, hs₁, hlt, fun c σ hσ h => hkeep₁ c σ hσ (hreg h), hbd₁, hproj₁⟩
  -- second round: a minimal singular cone in it, made one-sided everywhere
  obtain ⟨y, hyfull, hyi, hym, hymin, hyc, hyz, hyF⟩ := exists_minimal_singular_cellCone hF hFi
    (by rw [hFm, hz, hprof₁]; exact htop)
  obtain ⟨C₂, hs₂, hbd₂, hproj₂, hkeep₂, hprof₂, hgood₂, hfree⟩ :=
    exists_reflTransGen_not_two_sided (a := y.cell) (T := y.cone)
      (CellCone.isFullySupported_iff.1 hyfull) hyi C₁ y.mem
  have hbd₂' : ∀ c, fanBoundaryCones (C₂.fan c) (0, -1) = fanBoundaryCones (B.fan c) (0, -1) ∧
      fanBoundaryCones (C₂.fan c) (0, 1) = fanBoundaryCones (B.fan c) (0, 1) := fun c =>
    ⟨(hbd₂ c).1.trans (hbd₁ c).1, (hbd₂ c).2.trans (hbd₁ c).2⟩
  have hkeep₂' : ∀ (c : K.Cell) (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      σ ∈ (B.fan c).cones → K.IsPiNonsingularCone c σ → σ ∈ (C₂.fan c).cones := fun c σ hσ h =>
    hkeep₂ c σ (hkeep₁ c σ hσ (hreg h)) (hreg h)
  rcases hprof₂.lt_or_eq with hlt | hprof₂
  · exact ⟨C₂, hs₁.trans hs₂, hlt.trans_eq hprof₁, hkeep₂', hbd₂', fun h => hproj₂ (hproj₁ h)⟩
  obtain ⟨hzC₂, hzmax₂⟩ := hgood₂ z.cell z.cone z.mem hzmax ⟨hyz, hFs.mono hyF⟩
  -- third round: the star at the minimal singular cone
  have hyraw := CellCone.isFullySupported_iff.1 hyfull
  let y₂ : C₂.CellCone := ⟨y.cell, y.cone, hkeep₂ _ _ y.mem hyi⟩
  obtain ⟨C₃, hs₃, hbd₃, hkeep₃, hproj₃, href₃, hrule⟩ := exists_face_star_step y₂
    (CellCone.isFullySupported_iff.2 hyraw) hyi hym hymin
    (hbdry C₂ hbd₂' y₂ hyi hym)
  have hside : ∀ w : C₂.CellCone, IsMax w.toGlobal →
      ∀ h : K.rays y.cell ⊆ K.rays w.cell, K.faceLE y.cell w.cell → y.cone.map
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤ w.cone →
      ¬ IsPiDependent w.cone ∨ IsOneSided w.cone (y.cone.map
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)) := by
    intro w hw h hyw hle
    by_contra hcon
    push Not at hcon
    exact hfree w hw (isTwoSided_iff.2 ⟨hyw, h, hle, hcon.2⟩)
  have hlt : C₃.piMultiplicityProfile < C₂.piMultiplicityProfile := by
    refine (piMultiplicityProfile_le_of_pieces href₃ (fun w hw x hx hmax => ?_)
      fun w hw x hx x' hx' hmax hmax' h h' => ?_).2 ⟨⟨z.cell, z.cone, hzC₂⟩, hzmax₂, ?_,
        fun x hx hmax _ => ?_⟩
    · rw [CellCone.piProfile_toGlobal, CellCone.piProfile_toGlobal]
      exact (hrule w.cell w.cone w.mem (hside w hw)).1 x hmax
    · rw [CellCone.piProfile_toGlobal, CellCone.piProfile_toGlobal] at h h'
      exact (hrule w.cell w.cone w.mem (hside w hw)).2.1 x hmax x' hmax' h h'
    · rw [hprof₂, ← hz, CellCone.piProfile_toGlobal, CellCone.piProfile_toGlobal]
    · rw [CellCone.piProfile_toGlobal, CellCone.piProfile_toGlobal]
      exact (hrule z.cell z.cone hzC₂ (hside ⟨z.cell, z.cone, hzC₂⟩ hzmax₂)).2.2 hyz hyc
        (hyF.trans hFz) (hFtop.imp id fun h => ⟨F, hkeep₂ _ _ hF hFi, hFz, hFi, hyF, h⟩) x hmax
  exact ⟨C₃, (hs₁.trans hs₂).tail hs₃, hlt.trans_eq (hprof₂.trans hprof₁),
    fun c σ hσ h => hkeep₃ c σ (hkeep₂' c σ hσ h) h,
    fun c => ⟨(hbd₃ c).1.trans (hbd₂' c).1, (hbd₃ c).2.trans (hbd₂' c).2⟩,
    fun h => hproj₃ (hproj₂ (hproj₁ h))⟩

end HodgeAtoms
