module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_base_weak_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bubble_open

/-! # Functions with a simple pole at a mark that vanish at another mark -/

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
namespace HodgeAtoms
universe u
set_option quotPrecheck false in
/-- The restriction of a function to a smaller open set. -/
local notation "res[" X ", " h "]" => CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))
/-- The pull-back of a function along a map of schemes. -/
local notation "pb[" f ", " V ", " T ", " e "]" => CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

/-- Pulling back a function twice is pulling it back along the composite. -/
theorem appLE_appLE_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (e : V ≤ g ⁻¹ᵁ U) (e' : W ≤ f ⁻¹ᵁ V) (a : Γ(Z, U)) :
    pb[f, V, W, e'] (pb[g, U, V, e] a) = pb[f ≫ g, U, W, fun _ hx => e (e' hx)] a :=
  congrArg (fun φ => φ.hom a) (Scheme.Hom.appLE_comp_appLE f g U V W e e')

/-- The pull-back of a function depends only on the map. -/
theorem appLE_apply_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) {V : Y.Opens} {W : X.Opens} (e : W ≤ f ⁻¹ᵁ V)
    (e' : W ≤ g ⁻¹ᵁ V) (a : Γ(Y, V)) : pb[f, V, W, e] a = pb[g, V, W, e'] a := by
  subst h; rfl

/-- The pull-back of a function along the identity is its restriction. -/
theorem appLE_id_apply {X : Scheme.{u}} {V W : X.Opens} (e : W ≤ V) (a : Γ(X, V)) :
    pb[𝟙 X, V, W, e] a = res[X, e] a := by
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  rfl

/-- An open set on which a function is invertible lies in the basic open set of the function. -/
theorem le_basicOpen_of_isUnit {X : Scheme.{u}} {V W : X.Opens} (e : W ≤ V) (a : Γ(X, V)) (h : IsUnit (res[X, e] a)) :
    W ≤ X.basicOpen a := by
  have := Scheme.basicOpen_of_isUnit (X := X) h
  rw [Scheme.basicOpen_res] at this
  exact inf_eq_left.mp this

/-- A function is invertible on every open subset of its basic open set. -/
theorem isUnit_of_le_basicOpen {X : Scheme.{u}} {V W : X.Opens} (e : W ≤ V) (a : Γ(X, V)) (h : W ≤ X.basicOpen a) :
    IsUnit (res[X, e] a) := by
  have := (RingedSpace.isUnit_res_basicOpen X.toLocallyRingedSpace.toRingedSpace a).map res[X, h]
  exact (functionRestrict_restrict h (X.basicOpen_le a) a) ▸ this

variable {S : Scheme.{u}} {n : ℕ}

/-- The complement of a mark in the total space of a family of curves. -/
def offMark (P : PointedPrestableFamily S n) (i : Fin n) : P.total.Opens :=
  ⟨(Set.range (P.marking i))ᶜ, (P.marking i).isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- A point lies in the complement of a mark if it is not a value of the mark. -/
theorem mem_offMark (P : PointedPrestableFamily S n) (i : Fin n) (x : P.total) :
    x ∈ offMark P i ↔ x ∉ Set.range (P.marking i) := Iff.rfl

/-- The other marks lie in the complement of a mark. -/
theorem le_preimage_offMark (P : PointedPrestableFamily S n) {i k : Fin n} (h : k ≠ i) (B : S.Opens) :
    B ≤ P.marking k ⁻¹ᵁ (P.toBase ⁻¹ᵁ B ⊓ offMark P i) := by
  intro s hs
  refine ⟨?_, fun hr => Set.disjoint_left.mp (P.pairwise_disjoint_range h) ⟨s, rfl⟩ hr⟩
  change P.toBase (P.marking k s) ∈ B
  rwa [← Scheme.Hom.comp_apply, P.marking_comp_toBase]

/-- A mark is a section over every open subset of the base. -/
theorem le_preimage_marking (P : PointedPrestableFamily S n) (k : Fin n) (B : S.Opens) :
    B ≤ P.marking k ⁻¹ᵁ (P.toBase ⁻¹ᵁ B) := by
  intro s hs
  change P.toBase (P.marking k s) ∈ B
  rwa [← Scheme.Hom.comp_apply, P.marking_comp_toBase]

/-- Over an open subset `B` of the base of a family of curves, a function `h` off the mark `i` with a simple pole along
this mark that vanishes at the mark `j`, together with its inverse `u` on the open set where `h` is invertible or
infinite. The function `u` vanishes exactly along the mark `i`, also on test schemes. -/
structure NormalPole (P : PointedPrestableFamily S n) (i j : Fin n) (B : S.Opens) where
  /-- The open set where the function is invertible or infinite. -/
  near : P.total.Opens
  near_le : near ≤ P.toBase ⁻¹ᵁ B
  /-- The inverse of the function. -/
  u : Γ(P.total, near)
  /-- The function off the mark. -/
  h : Γ(P.total, P.toBase ⁻¹ᵁ B ⊓ offMark P i)
  mark_mem : ∀ s ∈ B, P.marking i s ∈ near
  near_off : near ⊓ offMark P i = P.total.basicOpen h
  mul : res[P.total, inf_le_inf_right (offMark P i) near_le] h * res[P.total, inf_le_left] u = 1
  value : ∀ e : B ≤ P.marking j ⁻¹ᵁ (P.toBase ⁻¹ᵁ B ⊓ offMark P i), pb[P.marking j, _, B, e] h = 0
  zero_iff : ∀ {T : Scheme.{u}} (z : T ⟶ P.total) (hz : ⊤ ≤ z ⁻¹ᵁ near),
    pb[z, near, ⊤, hz] u = 0 ↔ z ≫ P.toBase ≫ P.marking i = z

/-- The value at another mark of a function with a pole at the mark `i`. -/
def NormalPole.at {P : PointedPrestableFamily S n} {i j : Fin n} {B : S.Opens} (F : NormalPole P i j B) {k : Fin n}
    (hk : k ≠ i) : Γ(S, B) := pb[P.marking k, _, B, le_preimage_offMark P hk B] F.h

/-- The definition of the value at another mark. -/
theorem NormalPole.at_eq {P : PointedPrestableFamily S n} {i j : Fin n} {B : S.Opens} (F : NormalPole P i j B)
    {k : Fin n} (hk : k ≠ i) : F.at hk = pb[P.marking k, _, B, le_preimage_offMark P hk B] F.h := (rfl)

/-- **A pole chart gives a normalized pole function.** -/
theorem exists_normalPole_of_weakPoleData (P : PointedPrestableFamily S n) {i j : Fin n} (hij : j ≠ i) {B : S.Opens}
    (D : WeakPoleData P.toBase (P.marking i) (offMark P i) B) :
    ∃ (F : NormalPole P i j B) (c : Γ(S, B)),
      F.h = D.h - pb[P.toBase, B, P.toBase ⁻¹ᵁ B ⊓ offMark P i, inf_le_left] c := by
  have hm : ∀ x, x ∈ offMark P i ↔ x ∉ Set.range (P.marking i) := mem_offMark P i
  let π := P.toBase
  let Um := offMark P i
  let c : Γ(S, B) := pb[P.marking j, _, B, le_preimage_offMark P hij B] D.h
  let h := D.h - pb[π, B, π ⁻¹ᵁ B ⊓ Um, inf_le_left] c
  let v := 1 - pb[π, B, D.W, D.le] c * D.u
  let W₀ := P.total.basicOpen v
  have hW₀ : W₀ ≤ D.W := P.total.basicOpen_le v
  let Wh := P.total.basicOpen h
  have hWh : Wh ≤ π ⁻¹ᵁ B ⊓ Um := P.total.basicOpen_le h
  have hu : ∀ {T : P.total.Opens}, T ≤ D.W → T ≤ Um → T ≤ P.total.basicOpen D.u := fun h₁ h₂ => by
    rw [D.basic_u]; exact le_inf h₁ h₂
  -- the relation `h * u = v` on every open set off the mark
  have rel : ∀ {T : P.total.Opens} (h₁ : T ≤ D.W) (h₂ : T ≤ π ⁻¹ᵁ B ⊓ Um),
      res[P.total, h₂] h * res[P.total, h₁] D.u = res[P.total, h₁] v := by
    intro T h₁ h₂
    have m := congrArg (res[P.total, hu h₁ (h₂.trans inf_le_right)]) D.mul
    rw [map_mul, map_one, functionRestrict_restrict, functionRestrict_restrict] at m
    simp only [h, v, map_sub, map_one, map_mul, functionRestrict_appLE]
    linear_combination m
  obtain ⟨v', hv'⟩ := (isUnit_of_le_basicOpen hW₀ v le_rfl).exists_right_inv
  obtain ⟨h', hh'⟩ := (isUnit_of_le_basicOpen hWh h le_rfl).exists_right_inv
  obtain ⟨u, hu₁, hu₂⟩ := exists_functionGlue (X := P.total) (le_sup_left : W₀ ≤ W₀ ⊔ Wh) le_sup_right le_rfl
    (res[P.total, hW₀] D.u * v') h' (by
      have r := rel (inf_le_left.trans hW₀) (inf_le_right.trans hWh : W₀ ⊓ Wh ≤ _)
      have a := congrArg (res[P.total, (inf_le_left : W₀ ⊓ Wh ≤ W₀)]) hv'
      have b := congrArg (res[P.total, (inf_le_right : W₀ ⊓ Wh ≤ Wh)]) hh'
      rw [map_mul, map_one, functionRestrict_restrict] at a b
      rw [map_mul, functionRestrict_restrict]
      linear_combination (res[P.total, inf_le_left] v') * (res[P.total, inf_le_right] h') * r +
        (res[P.total, inf_le_right] h') * a -
        (res[P.total, inf_le_left.trans hW₀] D.u) * (res[P.total, inf_le_left] v') * b)
  have le : W₀ ⊔ Wh ≤ π ⁻¹ᵁ B := sup_le (hW₀.trans D.le) (hWh.trans inf_le_left)
  have off₀ : W₀ ⊓ Um ≤ Wh := by
    have h₂ : W₀ ⊓ Um ≤ π ⁻¹ᵁ B ⊓ Um := inf_le_inf_right _ (hW₀.trans D.le)
    refine le_basicOpen_of_isUnit h₂ h (isUnit_of_mul_isUnit_left (y := res[P.total, inf_le_left.trans hW₀] D.u) ?_)
    rw [rel]
    exact isUnit_of_le_basicOpen _ v inf_le_left
  have off : (W₀ ⊔ Wh) ⊓ Um = Wh := by
    refine le_antisymm ?_ (le_inf le_sup_right (hWh.trans inf_le_right))
    rw [inf_sup_right]
    exact sup_le off₀ inf_le_left
  have mark_u : ∀ {T : Scheme.{u}} (z : T ⟶ P.total) (hz : ⊤ ≤ z ⁻¹ᵁ D.W), z ≫ π ≫ P.marking i = z →
      pb[z, D.W, ⊤, hz] D.u = 0 := by
    intro T z hz e
    have hB := D.appLE_marking hm
    have k : pb[P.marking i, D.W, P.marking i ⁻¹ᵁ D.W, le_rfl] D.u = 0 := by
      have : D.u ∈ (P.marking i).ker.ideal ⟨D.W, D.isAffine⟩ := by
        rw [D.ker]; exact Ideal.subset_span rfl
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at this
      rwa [← Scheme.Hom.app_eq_appLE]
    have e' : (z ≫ π) ≫ P.marking i = z := (Category.assoc _ _ _).trans e
    have hz' : ⊤ ≤ (z ≫ π) ⁻¹ᵁ (P.marking i ⁻¹ᵁ D.W) := by
      intro t ht
      change ((z ≫ π) ≫ P.marking i) t ∈ D.W
      rw [e']; exact hz ht
    have k' := congrArg (pb[z ≫ π, P.marking i ⁻¹ᵁ D.W, ⊤, hz']) k
    rw [appLE_appLE_apply, map_zero] at k'
    exact (appLE_apply_congr e'.symm _ _ _).trans k'
  have mark_W₀ : ∀ x : P.total, x ∈ D.W → x ∉ Um → x ∈ W₀ := by
    intro x hx hxU
    by_contra hx₀
    -- at a point of the mark the function `u` is not invertible, so `v` is
    have hxu : x ∉ P.total.basicOpen D.u := fun hh => hxU ((D.basic_u.le hh).2)
    rw [Scheme.mem_basicOpen _ _ x hx] at hxu
    rw [Scheme.mem_basicOpen _ _ x hx] at hx₀
    have := IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := P.total.presheaf.germ D.W x hx v)
      (b := P.total.presheaf.germ D.W x hx (pb[π, B, D.W, D.le] c * D.u)) (by
        rw [← map_add, sub_add_cancel, map_one]; exact isUnit_one)
    rcases this with h | h
    · exact hx₀ h
    · rw [map_mul] at h
      exact hxu (isUnit_of_mul_isUnit_right h)
  refine ⟨⟨W₀ ⊔ Wh, le, u, h, fun s hs => ?_, off, ?_, fun e => ?_, fun {T} z hz => ⟨fun h₀ => ?_, fun e => ?_⟩⟩, c, rfl⟩
  · have hsW : P.marking i s ∈ D.W := (D.appLE_marking hm).ge (by
      change (P.marking i ≫ π) s ∈ B
      rwa [P.marking_comp_toBase])
    exact Opens.mem_sup.mpr (Or.inl (mark_W₀ _ hsW fun hh => (hm _).mp hh ⟨s, rfl⟩))
  · have a := congrArg (res[P.total, off.le]) hh'
    rw [map_mul, map_one, functionRestrict_restrict, ← hu₂, functionRestrict_restrict] at a
    exact a
  · simp only [h, map_sub]
    have a : pb[P.marking j, P.toBase ⁻¹ᵁ B ⊓ offMark P i, B, e] (pb[π, B, π ⁻¹ᵁ B ⊓ Um, inf_le_left] c) = c :=
      (appLE_appLE_apply _ _ _ _ _).trans ((appLE_apply_congr (P.marking_comp_toBase j) (W := B) _ le_rfl c).trans
        ((appLE_id_apply le_rfl c).trans (congrArg (fun f => f.hom c) (S.presheaf.map_id _))))
    exact (congrArg (pb[P.marking j, P.toBase ⁻¹ᵁ B ⊓ offMark P i, B, e] D.h - ·) a).trans (sub_self _)
  · -- the function `u` vanishes along `z`, so `z` avoids the open set where `h` is finite
    have uh : Wh ≤ P.total.basicOpen u := le_basicOpen_of_isUnit le_sup_right u (by
      rw [hu₂]; exact IsUnit.of_mul_eq_one_right _ hh')
    have hz₀ : ⊤ ≤ z ⁻¹ᵁ W₀ := by
      intro t _
      rcases Opens.mem_sup.mp (hz (Opens.mem_top t)) with ht | ht
      · exact ht
      · exfalso
        have : t ∈ T.basicOpen (pb[z, _, ⊤, hz] u) := by
          rw [Scheme.basicOpen_appLE]; exact ⟨Opens.mem_top t, uh ht⟩
        rw [h₀, Scheme.basicOpen_zero] at this
        exact this
    have hzW : ⊤ ≤ z ⁻¹ᵁ D.W := fun t ht => hW₀ (hz₀ ht)
    have zu : pb[z, D.W, ⊤, hzW] D.u = 0 := by
      have a : res[P.total, hW₀] D.u = res[P.total, (le_sup_left : W₀ ≤ W₀ ⊔ Wh)] u * res[P.total, hW₀] v := by
        rw [hu₁]; linear_combination -(res[P.total, hW₀] D.u) * hv'
      have b := congrArg (pb[z, W₀, ⊤, hz₀]) a
      rw [map_mul, appLE_functionRestrict, appLE_functionRestrict, h₀, zero_mul] at b
      exact b
    refine T.affineCover.hom_ext _ _ fun k => ?_
    have := eq_comp_retraction_of_generator_zero (P.marking i) (π ≫ P.marking i)
      (by rw [← Category.assoc, P.marking_comp_toBase, Category.id_comp]) D.isAffine
      (fun x hx => (D.appLE_marking hm).ge (by
        change (P.marking i ≫ π) (π x) ∈ B
        rw [P.marking_comp_toBase]; exact D.le hx)) D.ker (T.affineCover.f k ≫ z)
      (fun t ht => hzW (Opens.mem_top _)) (by
        have := congrArg (pb[T.affineCover.f k, ⊤, ⊤, fun _ _ => Opens.mem_top _]) zu
        exact (appLE_appLE_apply _ _ hzW (fun _ _ => Opens.mem_top _) D.u).symm.trans (this.trans (map_zero _)))
    rw [this]
    simp only [Category.assoc]
    rfl
  · have hzU : ∀ t, z t ∉ Um := fun t hh => (hm _).mp hh ⟨(z ≫ π) t, by
      rw [← Scheme.Hom.comp_apply, Category.assoc, e]⟩
    have hz₀ : ⊤ ≤ z ⁻¹ᵁ W₀ := by
      intro t ht
      rcases Opens.mem_sup.mp (hz (Opens.mem_top t)) with ht | ht
      · exact ht
      · exact absurd (hWh ht).2 (hzU t)
    have hzW : ⊤ ≤ z ⁻¹ᵁ D.W := fun t ht => hW₀ (hz₀ ht)
    have a := congrArg (pb[z, W₀, ⊤, hz₀]) hu₁
    rw [map_mul, appLE_functionRestrict, appLE_functionRestrict, mark_u z hzW e, zero_mul] at a
    exact a

end HodgeAtoms
