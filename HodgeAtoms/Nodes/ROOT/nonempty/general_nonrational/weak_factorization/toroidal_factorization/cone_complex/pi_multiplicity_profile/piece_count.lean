module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_order_public.IsCellFace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_order.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_pi_profile_eq

/-!
# Counting the pieces of a subdivision of a cobordism

Let `E` be a cobordism whose cones over every cell lie in cones of a cobordism `D`. Every maximal
global cone of `E` is a piece of a maximal global cone of `D`: over every cell in which the
latter is represented, it is a maximal cone of `E` inside it. If the pieces of every maximal cone
have at most its π-multiplicity profile, and at most one piece reaches it, then the profile of the
cobordism does not increase (Abramovich, Matsuki, Rashid, arXiv:math/9803126v2, §5, Step 4).
-/

public section

namespace HodgeAtoms

universe u

/-- Counting along a map: if `f` maps `X` to `Y`, weights do not grow, and at most one element over
each `y` has the weight of `y`, then the number of elements of weight `p` does not grow, for `p` an
upper bound of the weights of `Y`; it drops if no element over some `y` of weight `p` has weight
`p`. -/
theorem card_filter_le_of_fiber {α β P : Type*} [LinearOrder P] {X : Finset α} {Y : Finset β}
    {f : α → β} {w : α → P} {w' : β → P} (hf : ∀ x ∈ X, f x ∈ Y) (hle : ∀ x ∈ X, w x ≤ w' (f x))
    (hinj : ∀ x ∈ X, ∀ x' ∈ X, f x = f x' → w x = w' (f x) → w x' = w' (f x') → x = x')
    {p : P} (hp : ∀ y ∈ Y, w' y ≤ p) :
    (X.filter fun x => w x = p).card ≤ (Y.filter fun y => w' y = p).card ∧
      ((∃ y ∈ Y, w' y = p ∧ ∀ x ∈ X, f x = y → w x < p) →
        (X.filter fun x => w x = p).card < (Y.filter fun y => w' y = p).card) := by
  classical
  have heq : ∀ x ∈ X, w x = p → w' (f x) = p := fun x hx h =>
    le_antisymm (hp _ (hf x hx)) (h ▸ hle x hx)
  have hmaps : ∀ x ∈ X.filter fun x => w x = p, f x ∈ Y.filter fun y => w' y = p := by
    intro x hx
    obtain ⟨hx, h⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hf x hx, heq x hx h⟩
  have hinj' : Set.InjOn f (X.filter fun x => w x = p) := by
    intro x hx x' hx' h
    obtain ⟨hx, h1⟩ := Finset.mem_filter.1 hx
    obtain ⟨hx', h2⟩ := Finset.mem_filter.1 hx'
    exact hinj x hx x' hx' h (h1.trans (heq x hx h1).symm) (h2.trans (heq x' hx' h2).symm)
  refine ⟨Finset.card_le_card_of_injOn f hmaps hinj', ?_⟩
  rintro ⟨y, hy, hyp, hlt⟩
  rw [← Finset.card_image_of_injOn hinj']
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2
    ⟨y, Finset.mem_filter.2 ⟨hy, hyp⟩, fun hz => ?_⟩)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact hmaps x hx
  · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hz
    obtain ⟨hx, h⟩ := Finset.mem_filter.1 hx
    exact (hlt x hx hxy).ne h

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {D E : K.Cobordism}

/-- A cone of `E` inside a cone of `D` is carried along every change of the representative of the
global cone of `D`, without changing its own global cone. -/
theorem exists_mem_le_of_toGlobal_eq {z z' : D.CellCone} (h : z.toGlobal = z'.toGlobal)
    {x : PointedCone ℝ ((K.rays z.cell → ℝ) × ℝ)} (hx : x ∈ (E.fan z.cell).cones)
    (hle : x ≤ z.cone) :
    ∃ (x' : PointedCone ℝ ((K.rays z'.cell → ℝ) × ℝ)) (hx' : x' ∈ (E.fan z'.cell).cones),
      x' ≤ z'.cone ∧
        (CellCone.toGlobal ⟨z'.cell, x', hx'⟩ : E.GlobalCone) =
          CellCone.toGlobal ⟨z.cell, x, hx⟩ := by
  have key : ∀ y y' : D.CellCone, Relation.EqvGen CellCone.IsFaceRestriction y y' →
      (∀ x (hx : x ∈ (E.fan y.cell).cones), x ≤ y.cone →
        ∃ x', ∃ hx' : x' ∈ (E.fan y'.cell).cones, x' ≤ y'.cone ∧
          (CellCone.toGlobal ⟨y'.cell, x', hx'⟩ : E.GlobalCone) =
            CellCone.toGlobal ⟨y.cell, x, hx⟩) ∧
      (∀ x (hx : x ∈ (E.fan y'.cell).cones), x ≤ y'.cone →
        ∃ x', ∃ hx' : x' ∈ (E.fan y.cell).cones, x' ≤ y.cone ∧
          (CellCone.toGlobal ⟨y.cell, x', hx'⟩ : E.GlobalCone) =
            CellCone.toGlobal ⟨y'.cell, x, hx⟩) := by
    intro y y' h
    induction h with
    | refl => exact ⟨fun x hx hle => ⟨x, hx, hle, rfl⟩, fun x hx hle => ⟨x, hx, hle, rfl⟩⟩
    | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      constructor
      · intro x hx hle
        obtain ⟨x₁, hx₁, hle₁, e₁⟩ := ih₁.1 x hx hle
        obtain ⟨x₂, hx₂, hle₂, e₂⟩ := ih₂.1 x₁ hx₁ hle₁
        exact ⟨x₂, hx₂, hle₂, e₂.trans e₁⟩
      · intro x hx hle
        obtain ⟨x₁, hx₁, hle₁, e₁⟩ := ih₂.2 x hx hle
        obtain ⟨x₂, hx₂, hle₂, e₂⟩ := ih₁.2 x₁ hx₁ hle₁
        exact ⟨x₂, hx₂, hle₂, e₂.trans e₁⟩
    | rel y y' h =>
      obtain ⟨hface, hsub, hvan, e⟩ := CellCone.isFaceRestriction_iff.1 h
      have hcompat := E.face_compat y.cell y'.cell hsub hface
      constructor
      · intro x hx hle
        have hvx : ∀ v ∈ x, ∀ r : K.rays y.cell, r.1 ∉ K.rays y'.cell → v.1 r = 0 :=
          fun v hv => hvan v (hle hv)
        have hx' : x.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)).prodMap LinearMap.id) ∈
            (E.fan y'.cell).cones := by
          rw [hcompat]
          exact ⟨x, ⟨hx, hvx⟩, rfl⟩
        have hrel : CellCone.IsFaceRestriction (⟨y.cell, x, hx⟩ : E.CellCone)
            ⟨y'.cell, _, hx'⟩ := CellCone.isFaceRestriction_iff.2 ⟨hface, hsub, hvx, rfl⟩
        refine ⟨_, hx', ?_, (CellCone.toGlobal_eq_toGlobal_iff.2 (.rel _ _ hrel)).symm⟩
        rw [e]
        intro p hp
        obtain ⟨q, hq, rfl⟩ := PointedCone.mem_map.1 hp
        exact PointedCone.mem_map.2 ⟨q, hle hq, rfl⟩
      · intro x' hx' hle
        have hx'' := hx'
        rw [hcompat] at hx''
        obtain ⟨x, ⟨hx, hvx⟩, hxx'⟩ := hx''
        have hrel : CellCone.IsFaceRestriction (⟨y.cell, x, hx⟩ : E.CellCone)
            ⟨y'.cell, x', hx'⟩ := CellCone.isFaceRestriction_iff.2 ⟨hface, hsub, hvx, hxx'.symm⟩
        refine ⟨x, hx, fun p hp => ?_, CellCone.toGlobal_eq_toGlobal_iff.2 (.rel _ _ hrel)⟩
        have h1 : ((LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)).prodMap LinearMap.id) p ∈
            y'.cone := hle (hxx' ▸ PointedCone.mem_map.2 ⟨p, hp, rfl⟩)
        rw [e] at h1
        obtain ⟨q, hq, hqp⟩ := PointedCone.mem_map.1 h1
        have hqp1 : (fun r => q.1 (Set.inclusion hsub r)) = fun r => p.1 (Set.inclusion hsub r) :=
          congrArg Prod.fst hqp
        have hqp2 : q.2 = p.2 := by
          have h2 := congrArg Prod.snd hqp
          exact h2
        have hqp' : q = p := by
          refine Prod.ext (funext fun r => ?_) hqp2
          by_cases hr : r.1 ∈ K.rays y'.cell
          · exact congrFun hqp1 ⟨r.1, hr⟩
          · rw [hvan q hq r hr, hvx p hp r hr]
        exact hqp' ▸ hq
  exact (key z z' (CellCone.toGlobal_eq_toGlobal_iff.1 h)).1 x hx hle

/-- In one fan, a cone inside another one is a face of it. -/
theorem isFaceOf_of_le {c : K.Cell} {x y : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hx : x ∈ (D.fan c).cones) (hy : y ∈ (D.fan c).cones) (h : x ≤ y) : x.IsFaceOf y := by
  have h1 := (D.fan c).inf_isFaceOf_left hy hx
  rwa [inf_eq_right.2 h] at h1

/-- Every global cone below the class of `z` is the class of a face of `z`. -/
theorem exists_face_of_le_toGlobal {g : D.GlobalCone} {z : D.CellCone} (h : g ≤ z.toGlobal) :
    ∃ (x : PointedCone ℝ ((K.rays z.cell → ℝ) × ℝ)) (hx : x ∈ (D.fan z.cell).cones),
      x ≤ z.cone ∧ (CellCone.toGlobal ⟨z.cell, x, hx⟩ : D.GlobalCone) = g := by
  have key : ∀ g' : D.GlobalCone, Relation.ReflTransGen GlobalCone.IsCellFace g g' →
      ∀ z : D.CellCone, z.toGlobal = g' → ∃ x, ∃ hx : x ∈ (D.fan z.cell).cones,
        x ≤ z.cone ∧ (CellCone.toGlobal ⟨z.cell, x, hx⟩ : D.GlobalCone) = g := by
    intro g' h
    induction h with
    | refl => exact fun z hz => ⟨z.cone, z.mem, le_rfl, hz⟩
    | tail _ hbc ih =>
      intro z hz
      obtain ⟨c, σ, τ, hσ, hτ, hf, rfl, hτz⟩ := GlobalCone.isCellFace_iff.1 hbc
      obtain ⟨x, hx, hle, hxg⟩ := ih ⟨c, σ, hσ⟩ rfl
      obtain ⟨x', hx', hle', hxg'⟩ := exists_mem_le_of_toGlobal_eq (E := D)
        (z := ⟨c, τ, hτ⟩) (z' := z) (hτz.trans hz.symm) hx (hle.trans hf.le)
      exact ⟨x', hx', hle', hxg'.trans hxg⟩
  exact key _ (GlobalCone.le_iff.1 h) z rfl

/-- Inclusion of cones over a cell gives the order of the global cones. -/
theorem toGlobal_le_toGlobal {c : K.Cell} {x y : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hx : x ∈ (D.fan c).cones) (hy : y ∈ (D.fan c).cones) (h : x ≤ y) :
    (CellCone.toGlobal ⟨c, x, hx⟩ : D.GlobalCone) ≤ CellCone.toGlobal ⟨c, y, hy⟩ :=
  GlobalCone.le_iff.2 (.single (GlobalCone.isCellFace_iff.2
    ⟨c, x, y, hx, hy, isFaceOf_of_le hx hy h, rfl, rfl⟩))

/-- Cones over a cell with one inside the other and the same global cone are equal. -/
theorem eq_of_le_of_toGlobal_eq {c : K.Cell} {x y : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hx : x ∈ (D.fan c).cones) (hy : y ∈ (D.fan c).cones) (h : x ≤ y)
    (he : (CellCone.toGlobal ⟨c, x, hx⟩ : D.GlobalCone) = CellCone.toGlobal ⟨c, y, hy⟩) :
    x = y := by
  rcases CellCone.eq_or_finrank_span_lt_of_isFaceOf (isFaceOf_of_le hx hy h) with h | hlt
  · exact h
  · have h1 := congrArg GlobalCone.dim he
    rw [CellCone.dim_toGlobal, CellCone.dim_toGlobal] at h1
    exact absurd h1 hlt.ne

/-- Every maximal global cone of `E` is a piece of a maximal global cone of `D`, over every cell in
which the latter is represented. -/
theorem exists_isMax_forall_piece
    (href : ∀ c, ∀ x ∈ (E.fan c).cones, ∃ y ∈ (D.fan c).cones, x ≤ y)
    {X : E.GlobalCone} (hX : IsMax X) :
    ∃ Y : D.GlobalCone, IsMax Y ∧ ∀ z : D.CellCone, z.toGlobal = Y →
      ∃ (x : PointedCone ℝ ((K.rays z.cell → ℝ) × ℝ)) (hx : x ∈ (E.fan z.cell).cones),
        (CellCone.toGlobal ⟨z.cell, x, hx⟩ : E.GlobalCone) = X ∧
          Maximal (fun γ => γ ∈ (E.fan z.cell).cones ∧ γ ≤ z.cone) x := by
  obtain ⟨⟨c, x₀, hx₀⟩, rfl⟩ := CellCone.toGlobal_surjective X
  obtain ⟨y₀, hy₀, hle⟩ := href c x₀ hx₀
  obtain ⟨Y, hY, hYmax⟩ := Set.Finite.exists_le_maximal (Set.toFinite (Set.univ : Set D.GlobalCone))
    (Set.mem_univ (CellCone.toGlobal ⟨c, y₀, hy₀⟩ : D.GlobalCone))
  refine ⟨Y, fun Z hZ => hYmax.2 (Set.mem_univ Z) hZ, fun z hz => ?_⟩
  obtain ⟨y, hy, hyz, hyg⟩ := exists_face_of_le_toGlobal (z := z) (hz.symm ▸ hY)
  obtain ⟨x, hx, hxy, hxg⟩ := exists_mem_le_of_toGlobal_eq (E := E) (z := ⟨c, y₀, hy₀⟩)
    (z' := ⟨z.cell, y, hy⟩) hyg.symm hx₀ hle
  refine ⟨x, hx, hxg, ⟨hx, hxy.trans hyz⟩, fun x' hx' hxx' => ?_⟩
  have h1 := toGlobal_le_toGlobal hx hx'.1 hxx'
  have h2 : (CellCone.toGlobal ⟨z.cell, x, hx⟩ : E.GlobalCone) =
      CellCone.toGlobal ⟨z.cell, x', hx'.1⟩ := le_antisymm h1 (hxg ▸ hX (hxg ▸ h1))
  exact (eq_of_le_of_toGlobal_eq hx hx'.1 hxx' h2).ge

/-- If the cones of `E` lie in cones of `D`, the pieces of every maximal cone of `D` have at most
its profile and at most one of them reaches it, then the profile of `E` is at most that of `D`. It
is smaller if all pieces of some maximal cone of largest profile which are maximal cones of `E`
have smaller profile. -/
@[blueprint "cobordism_piece_profile_count"]
theorem piMultiplicityProfile_le_of_pieces
    (href : ∀ c, ∀ x ∈ (E.fan c).cones, ∃ y ∈ (D.fan c).cones, x ≤ y)
    (hle : ∀ z : D.CellCone, IsMax z.toGlobal → ∀ x (hx : x ∈ (E.fan z.cell).cones),
      Maximal (fun γ => γ ∈ (E.fan z.cell).cones ∧ γ ≤ z.cone) x →
        (CellCone.toGlobal ⟨z.cell, x, hx⟩ : E.GlobalCone).piProfile ≤ z.toGlobal.piProfile)
    (huniq : ∀ z : D.CellCone, IsMax z.toGlobal → ∀ x (hx : x ∈ (E.fan z.cell).cones),
      ∀ x' (hx' : x' ∈ (E.fan z.cell).cones),
      Maximal (fun γ => γ ∈ (E.fan z.cell).cones ∧ γ ≤ z.cone) x →
      Maximal (fun γ => γ ∈ (E.fan z.cell).cones ∧ γ ≤ z.cone) x' →
      (CellCone.toGlobal ⟨z.cell, x, hx⟩ : E.GlobalCone).piProfile = z.toGlobal.piProfile →
      (CellCone.toGlobal ⟨z.cell, x', hx'⟩ : E.GlobalCone).piProfile = z.toGlobal.piProfile →
        x = x') :
    E.piMultiplicityProfile ≤ D.piMultiplicityProfile ∧
      ((∃ z : D.CellCone, IsMax z.toGlobal ∧
          z.toGlobal.piProfile = (ofLex D.piMultiplicityProfile).1 ∧
          ∀ x (hx : x ∈ (E.fan z.cell).cones),
            Maximal (fun γ => γ ∈ (E.fan z.cell).cones ∧ γ ≤ z.cone) x →
            IsMax (CellCone.toGlobal ⟨z.cell, x, hx⟩ : E.GlobalCone) →
            (CellCone.toGlobal ⟨z.cell, x, hx⟩ : E.GlobalCone).piProfile <
              z.toGlobal.piProfile) →
        E.piMultiplicityProfile < D.piMultiplicityProfile) := by
  classical
  by_cases hD : Nonempty D.GlobalCone
  swap
  · have hDe : IsEmpty D.GlobalCone := not_nonempty_iff.1 hD
    have hEe : IsEmpty E.GlobalCone := ⟨fun X => by
      obtain ⟨⟨c, x, hx⟩, -⟩ := CellCone.toGlobal_surjective X
      obtain ⟨y, hy, -⟩ := href c x hx
      exact hDe.false (CellCone.toGlobal ⟨c, y, hy⟩)⟩
    refine ⟨by rw [piMultiplicityProfile_of_isEmpty, piMultiplicityProfile_of_isEmpty], ?_⟩
    rintro ⟨z, -⟩
    exact (hDe.false z.toGlobal).elim
  set M : Finset D.GlobalCone := (Set.toFinite {g : D.GlobalCone | IsMax g}).toFinset with hM
  have hMne : M.Nonempty := (Set.toFinite _).toFinset_nonempty.2 (exists_isMax_globalCone hD)
  have hDprof : D.piMultiplicityProfile = toLex (M.sup' hMne GlobalCone.piProfile,
      (M.filter fun x => x.piProfile = M.sup' hMne GlobalCone.piProfile).card) :=
    piMultiplicityProfile_of_nonempty hD
  set p := M.sup' hMne GlobalCone.piProfile with hp
  have hMp : ∀ y ∈ M, y.piProfile ≤ p := fun y hy => Finset.le_sup' GlobalCone.piProfile hy
  have hcard : 0 < (M.filter fun x => x.piProfile = p).card := by
    obtain ⟨y, hy, hyp⟩ := Finset.exists_mem_eq_sup' hMne GlobalCone.piProfile
    exact Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, hyp.symm⟩⟩
  by_cases hE : Nonempty E.GlobalCone
  swap
  · have hEe : IsEmpty E.GlobalCone := not_nonempty_iff.1 hE
    have hlt : E.piMultiplicityProfile < D.piMultiplicityProfile := by
      rw [piMultiplicityProfile_of_isEmpty, hDprof]
      refine Prod.Lex.toLex_lt_toLex.2 ?_
      have h0 : (toLex (0, toLex (0, toLex (0, 0))) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ) ≤ p := by
        exact bot_le
      exact h0.lt_or_eq.imp id fun h => ⟨h, hcard⟩
    exact ⟨hlt.le, fun _ => hlt⟩
  set M' : Finset E.GlobalCone := (Set.toFinite {g : E.GlobalCone | IsMax g}).toFinset with hM'
  have hMne' : M'.Nonempty := (Set.toFinite _).toFinset_nonempty.2 (exists_isMax_globalCone hE)
  have hEprof : E.piMultiplicityProfile = toLex (M'.sup' hMne' GlobalCone.piProfile,
      (M'.filter fun x => x.piProfile = M'.sup' hMne' GlobalCone.piProfile).card) :=
    piMultiplicityProfile_of_nonempty hE
  -- the maximal cone of `D` above a maximal cone of `E`
  have hover : ∀ X : E.GlobalCone, ∃ Y : D.GlobalCone, X ∈ M' → IsMax Y ∧
      ∀ z : D.CellCone, z.toGlobal = Y → ∃ x, ∃ hx : x ∈ (E.fan z.cell).cones,
        (CellCone.toGlobal ⟨z.cell, x, hx⟩ : E.GlobalCone) = X ∧
          Maximal (fun γ => γ ∈ (E.fan z.cell).cones ∧ γ ≤ z.cone) x := by
    intro X
    by_cases hX : X ∈ M'
    · obtain ⟨Y, hY⟩ := exists_isMax_forall_piece href (X := X) (by simpa [hM'] using hX)
      exact ⟨Y, fun _ => hY⟩
    · exact ⟨hD.some, fun h => absurd h hX⟩
  choose f hf using hover
  have hfM : ∀ X ∈ M', f X ∈ M := fun X hX => by simpa [hM] using (hf X hX).1
  have hfle : ∀ X ∈ M', X.piProfile ≤ (f X).piProfile := by
    intro X hX
    obtain ⟨z, hz⟩ := CellCone.toGlobal_surjective (f X)
    obtain ⟨x, hx, rfl, hmax⟩ := (hf X hX).2 z hz
    rw [← hz]
    exact hle z (hz ▸ (hf _ hX).1) x hx hmax
  have hfinj : ∀ X ∈ M', ∀ X' ∈ M', f X = f X' → X.piProfile = (f X).piProfile →
      X'.piProfile = (f X').piProfile → X = X' := by
    intro X hX X' hX' hff h h'
    obtain ⟨z, hz⟩ := CellCone.toGlobal_surjective (f X)
    obtain ⟨x, hx, hxX, hmax⟩ := (hf X hX).2 z hz
    obtain ⟨x', hx', hxX', hmax'⟩ := (hf X' hX').2 z (hz.trans hff)
    have hxx' : x = x' := huniq z (hz ▸ (hf X hX).1) x hx x' hx' hmax hmax'
      (by rw [hxX, hz]; exact h) (by rw [hxX', hz, hff]; exact h')
    subst hxx'
    exact hxX.symm.trans hxX'
  obtain ⟨hc, hc'⟩ := card_filter_le_of_fiber hfM hfle hfinj hMp
  have hsup : M'.sup' hMne' GlobalCone.piProfile ≤ p :=
    Finset.sup'_le _ _ fun X hX => (hfle X hX).trans (hMp _ (hfM X hX))
  rw [hEprof, hDprof]
  constructor
  · refine Prod.Lex.toLex_le_toLex.2 (hsup.lt_or_eq.imp id fun h => ⟨h, ?_⟩)
    have h' : M'.sup' hMne' GlobalCone.piProfile = p := h
    simp only [h']
    exact hc
  · rintro ⟨z, hz, hzp, hzlt⟩
    have hzp' : z.toGlobal.piProfile = p := hzp
    refine Prod.Lex.toLex_lt_toLex.2 (hsup.lt_or_eq.imp id fun h => ⟨h, ?_⟩)
    have h' : M'.sup' hMne' GlobalCone.piProfile = p := h
    simp only [h']
    refine hc' ⟨z.toGlobal, by simpa [hM] using hz, hzp', fun X hX hXz => ?_⟩
    obtain ⟨x, hx, hxX, hmax⟩ := (hf X hX).2 z hXz.symm
    rw [← hzp', ← hxX]
    exact hzlt x hx hmax (hxX ▸ by simpa [hM'] using hX)

end ConeComplex.Cobordism

end HodgeAtoms
