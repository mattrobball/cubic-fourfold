module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.one_sided
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_order_public.IsCellFace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cell_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_minimal_cell_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.piece_count

/-!
# Cones in which a given cone meets both sides of the circuit

Fix a cone `T` over a cell `a` of a cone complex. A cone `η` over a cell `c` is two-sided for `T`
if `a` is a face of `c`, the extension of `T` lies in `η`, and this extension is not on one side
in `η`. For the cones of a cobordism the condition only depends on the global cone.
-/

public section

namespace HodgeAtoms

universe u

open TauCeti.Toric

variable {K : ConeComplex.{u}}

/-- The cone `η` over `c` contains the extension of the cone `T` over the face `a` of `c`, and this
extension meets both sides of the circuit of `η`. -/
@[blueprint "two_sided_cone"]
def IsTwoSided (a : K.Cell) (T : PointedCone ℝ ((K.rays a → ℝ) × ℝ)) (c : K.Cell)
    (η : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) : Prop :=
  K.faceLE a c ∧ ∃ h : K.rays a ⊆ K.rays c,
    T.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤ η ∧
      ¬ IsOneSided η
        (T.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id))

/-- Two-sidedness, unfolded. -/
theorem isTwoSided_iff {a c : K.Cell} {T : PointedCone ℝ ((K.rays a → ℝ) × ℝ)}
    {η : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} :
    IsTwoSided a T c η ↔ K.faceLE a c ∧ ∃ h : K.rays a ⊆ K.rays c,
      T.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤ η ∧
        ¬ IsOneSided η
          (T.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
            LinearMap.id)) := Iff.rfl

namespace ConeComplex.Cobordism

variable {B D E : K.Cobordism}

/-- A cell cone with the global cone of a fully supported one is its extension. -/
theorem CellCone.isFaceRestriction_of_toGlobal_eq {x y : B.CellCone} (hy : y.IsFullySupported)
    (h : x.toGlobal = y.toGlobal) : x.IsFaceRestriction y := by
  obtain ⟨y', ⟨hxy', hy'⟩, -⟩ := x.existsUnique_isFaceRestriction_isFullySupported
  have h1 : y'.toGlobal = y.toGlobal :=
    (CellCone.toGlobal_eq_toGlobal_iff.2 (.rel _ _ hxy')).symm.trans h
  have h2 : y' = y := (existsUnique_minimalCellCone y.toGlobal).unique ⟨h1, hy'⟩ ⟨rfl, hy⟩
  exact h2 ▸ hxy'

/-- If a cell cone contains the extension of a fully supported cone `y`, so does every cell cone with
the same global cone, and `y` is on one side in both or in none. -/
theorem exists_extension_le_of_toGlobal_eq {y : B.CellCone} (hy : y.IsFullySupported)
    {z z' : B.CellCone} (hz : z.toGlobal = z'.toGlobal) (hc : K.faceLE y.cell z.cell)
    (h : K.rays y.cell ⊆ K.rays z.cell)
    (hle : y.cone.map
      ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ≤ z.cone) :
    K.faceLE y.cell z'.cell ∧ ∃ h' : K.rays y.cell ⊆ K.rays z'.cell,
      y.cone.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h')).prodMap
        LinearMap.id) ≤ z'.cone ∧
      (IsOneSided z'.cone (y.cone.map
          ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h')).prodMap LinearMap.id)) ↔
        IsOneSided z.cone (y.cone.map
          ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id))) := by
  -- the statement for one restriction, in both directions
  have step : ∀ u w : B.CellCone, u.IsFaceRestriction w →
      ((K.faceLE y.cell u.cell ∧ ∃ h₁ : K.rays y.cell ⊆ K.rays u.cell, y.cone.map
          ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h₁)).prodMap LinearMap.id) ≤
            u.cone) ↔
        K.faceLE y.cell w.cell ∧ ∃ h₂ : K.rays y.cell ⊆ K.rays w.cell, y.cone.map
          ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h₂)).prodMap LinearMap.id) ≤
            w.cone) ∧
      ∀ (h₁ : K.rays y.cell ⊆ K.rays u.cell) (h₂ : K.rays y.cell ⊆ K.rays w.cell),
        IsOneSided u.cone (y.cone.map
          ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h₁)).prodMap LinearMap.id)) ↔
        IsOneSided w.cone (y.cone.map
          ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h₂)).prodMap LinearMap.id)) := by
    intro u w huw
    obtain ⟨hwu, k, hk⟩ := CellCone.isFaceRestriction_iff_eq_map.1 huw
    refine ⟨⟨fun ⟨hyu, h₁, hle₁⟩ => ?_, fun ⟨hyw, h₂, hle₂⟩ => ?_⟩, fun h₁ h₂ => ?_⟩
    · obtain ⟨x', hx', hx'le, hx'g⟩ := exists_mem_le_of_toGlobal_eq (E := B)
        (CellCone.toGlobal_eq_toGlobal_iff.2 (.rel _ _ huw)) ((map_extend_mem_iff hyu h₁).2 y.mem)
        hle₁
      have hyx : CellCone.IsFaceRestriction (⟨u.cell, _, (map_extend_mem_iff hyu h₁).2 y.mem⟩ :
          B.CellCone) y := CellCone.isFaceRestriction_iff_eq_map.2 ⟨hyu, h₁, rfl⟩
      obtain ⟨h3, h4, h5⟩ := CellCone.isFaceRestriction_iff_eq_map.1
        (CellCone.isFaceRestriction_of_toGlobal_eq hy
          (hx'g.trans (CellCone.toGlobal_eq_toGlobal_iff.2 (.rel _ _ hyx))))
      exact ⟨h3, h4, h5 ▸ hx'le⟩
    · refine ⟨?_, h₂.trans k, ?_⟩
      · have hyx : CellCone.IsFaceRestriction (⟨w.cell, _, (map_extend_mem_iff hyw h₂).2 y.mem⟩ :
            B.CellCone) y := CellCone.isFaceRestriction_iff_eq_map.2 ⟨hyw, h₂, rfl⟩
        have hux : CellCone.IsFaceRestriction (⟨u.cell, _, (map_extend_mem_iff hwu k).2
            ((map_extend_mem_iff hyw h₂).2 y.mem)⟩ : B.CellCone)
              ⟨w.cell, _, (map_extend_mem_iff hyw h₂).2 y.mem⟩ :=
          CellCone.isFaceRestriction_iff_eq_map.2 ⟨hwu, k, rfl⟩
        exact (CellCone.isFaceRestriction_iff.1 (hux.trans hyx)).1
      · rw [hk, ← map_extend_extend h₂ k]
        intro p hp
        obtain ⟨q, hq, rfl⟩ := PointedCone.mem_map.1 hp
        exact PointedCone.mem_map.2 ⟨q, hle₂ hq, rfl⟩
    · rw [hk, ← map_extend_extend h₂ k, isOneSided_map_iff (extendByZero_injective k)]
  have key : ∀ u w : B.CellCone, Relation.EqvGen CellCone.IsFaceRestriction u w →
      ((K.faceLE y.cell u.cell ∧ ∃ h₁ : K.rays y.cell ⊆ K.rays u.cell, y.cone.map
          ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h₁)).prodMap LinearMap.id) ≤
            u.cone ∧ (IsOneSided u.cone (y.cone.map
              ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h₁)).prodMap LinearMap.id)) ↔
              IsOneSided z.cone (y.cone.map
          ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)))) ↔
        K.faceLE y.cell w.cell ∧ ∃ h₂ : K.rays y.cell ⊆ K.rays w.cell, y.cone.map
          ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h₂)).prodMap LinearMap.id) ≤
            w.cone ∧ (IsOneSided w.cone (y.cone.map
              ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h₂)).prodMap LinearMap.id)) ↔
              IsOneSided z.cone (y.cone.map
          ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)))) := by
    intro u w huw
    induction huw with
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | rel u w huw =>
      obtain ⟨s1, s2⟩ := step u w huw
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        obtain ⟨h5, h6, h7⟩ := s1.1 ⟨h1, h2, h3⟩
        exact ⟨h5, h6, h7, (s2 h2 h6).symm.trans h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        obtain ⟨h5, h6, h7⟩ := s1.2 ⟨h1, h2, h3⟩
        exact ⟨h5, h6, h7, (s2 h6 h2).trans h4⟩
  exact (key z z' (CellCone.toGlobal_eq_toGlobal_iff.1 hz)).1 ⟨hc, h, hle, Iff.rfl⟩

/-- For the cones of a cobordism, two-sidedness only depends on the global cone. -/
theorem isTwoSided_of_toGlobal_eq {y : B.CellCone} (hy : y.IsFullySupported)
    {z z' : B.CellCone} (hz : z.toGlobal = z'.toGlobal)
    (h : IsTwoSided y.cell y.cone z.cell z.cone) : IsTwoSided y.cell y.cone z'.cell z'.cone := by
  obtain ⟨hc, h1, hle, hone⟩ := h
  obtain ⟨hc', h1', hle', hiff⟩ := exists_extension_le_of_toGlobal_eq hy hz hc h1 hle
  exact ⟨hc', h1', hle', fun h => hone (hiff.1 h)⟩

/-- Whether a cone survives a refinement only depends on its global cone. -/
theorem mem_of_toGlobal_eq {z w : D.CellCone} (h : z.toGlobal = w.toGlobal)
    (hz : z.cone ∈ (E.fan z.cell).cones) : w.cone ∈ (E.fan w.cell).cones := by
  obtain ⟨x', hx', hx'w, hx'g⟩ := exists_mem_le_of_toGlobal_eq (D := D) (E := E) h hz le_rfl
  obtain ⟨x'', hx'', hx''x', hx''g⟩ := exists_mem_le_of_toGlobal_eq (D := E) (E := D)
    (z := ⟨z.cell, z.cone, hz⟩) (z' := ⟨w.cell, x', hx'⟩) hx'g.symm z.mem le_rfl
  have h1 : x'' = w.cone :=
    eq_of_le_of_toGlobal_eq hx'' w.mem (hx''x'.trans hx'w) (hx''g.trans h)
  exact le_antisymm hx'w (h1 ▸ hx''x') ▸ hx'

/-- A maximal cone which survives a refinement stays maximal. -/
theorem isMax_toGlobal_of_mem
    (href : ∀ c, ∀ x ∈ (E.fan c).cones, ∃ y ∈ (D.fan c).cones, x ≤ y)
    {c : K.Cell} {η : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hη : η ∈ (D.fan c).cones)
    (hη' : η ∈ (E.fan c).cones) (hmax : IsMax (CellCone.toGlobal ⟨c, η, hη⟩ : D.GlobalCone)) :
    IsMax (CellCone.toGlobal ⟨c, η, hη'⟩ : E.GlobalCone) := by
  obtain ⟨X, hX, hXmax⟩ := Set.Finite.exists_le_maximal
    (Set.toFinite (Set.univ : Set E.GlobalCone))
    (Set.mem_univ (CellCone.toGlobal ⟨c, η, hη'⟩ : E.GlobalCone))
  obtain ⟨Y, -, hY⟩ := exists_isMax_forall_piece href (X := X)
    fun Z hZ => hXmax.2 (Set.mem_univ Z) hZ
  obtain ⟨z, hz⟩ := CellCone.toGlobal_surjective Y
  obtain ⟨x, hx, hxX, hxmax⟩ := hY z hz
  obtain ⟨x', hx', hx'x, hx'g⟩ := exists_face_of_le_toGlobal (z := ⟨z.cell, x, hx⟩)
    (hX.trans hxX.ge)
  obtain ⟨x'', hx'', hx''x', hx''g⟩ := exists_mem_le_of_toGlobal_eq (D := E) (E := D)
    (z := ⟨c, η, hη'⟩) (z' := ⟨z.cell, x', hx'⟩) hx'g.symm hη le_rfl
  have hle : x'' ≤ z.cone := hx''x'.trans (hx'x.trans hxmax.1.2)
  have h1 : (CellCone.toGlobal ⟨z.cell, x'', hx''⟩ : D.GlobalCone) = CellCone.toGlobal z :=
    le_antisymm (toGlobal_le_toGlobal hx'' z.mem hle)
      (hx''g.symm ▸ hmax (hx''g ▸ toGlobal_le_toGlobal hx'' z.mem hle))
  have h2 : x'' = z.cone := eq_of_le_of_toGlobal_eq hx'' z.mem hle h1
  have h3 : x' = x := le_antisymm hx'x (hxmax.1.2.trans (h2 ▸ hx''x'))
  have h4 : (CellCone.toGlobal ⟨z.cell, x', hx'⟩ : E.GlobalCone) =
      CellCone.toGlobal ⟨z.cell, x, hx⟩ :=
    le_antisymm (toGlobal_le_toGlobal hx' hx h3.le) (toGlobal_le_toGlobal hx hx' h3.ge)
  rw [← hx'g, h4, hxX]
  exact fun Z hZ => hXmax.2 (Set.mem_univ Z) hZ

end ConeComplex.Cobordism

end HodgeAtoms
