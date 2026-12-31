module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_base_weak_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_change

/-! # The cross ratio function of a genus zero family with three marks -/

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
namespace HodgeAtoms
universe u
set_option quotPrecheck false in
/-- The restriction of a function to a smaller open set. -/
local notation "res[" X ", " h "]" => CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))
/-- The pull-back of a function along a map of schemes. -/
local notation "pb[" f ", " V ", " T ", " e "]" => CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

/-- Two functions that agree near every point are equal. -/
theorem function_eq_of_local {X : Scheme.{u}} {N : X.Opens} (a b : Γ(X, N))
    (h : ∀ x ∈ N, ∃ (V : X.Opens) (e : V ≤ N), x ∈ V ∧ res[X, e] a = res[X, e] b) : a = b := by
  choose V e m c using h
  exact X.sheaf.eq_of_locally_eq' (fun x : N => V x.1 x.2) N (fun x => homOfLE (e x.1 x.2))
    (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, m x hx⟩) a b fun x => c x.1 x.2

variable {S : Scheme.{u}} {n : ℕ}

/-- **Existence of normalized pole functions.** -/
theorem exists_normalPole (P : PointedPrestableFamily S n) (hg : Stack.GenusZero P.toBase) {i j : Fin n} (hij : j ≠ i)
    (s : S) : ∃ B : S.Opens, s ∈ B ∧ Nonempty (NormalPole P i j B) := by
  obtain ⟨B, -, hs, -, D, -⟩ := exists_weakPoleData_le P i hg (B := ⊤) (s := s) trivial (N := ⊤) trivial
  obtain ⟨F, -⟩ := exists_normalPole_of_weakPoleData P hij D
  exact ⟨B, hs, ⟨F⟩⟩

/-- The open set of the family where the cross ratio function is defined. -/
def crossDomain (P : PointedPrestableFamily S n) (i j : Fin n) : P.total.Opens :=
  ⨆ F : (Σ B : S.Opens, NormalPole P i j B), F.2.near

/-- The points where the cross ratio function is defined. -/
theorem mem_crossDomain (P : PointedPrestableFamily S n) (i j : Fin n) (x : P.total) :
    x ∈ crossDomain P i j ↔ ∃ (B : S.Opens) (F : NormalPole P i j B), x ∈ F.near :=
  Opens.mem_iSup.trans ⟨fun ⟨F, h⟩ => ⟨F.1, F.2, h⟩, fun ⟨B, F, h⟩ => ⟨⟨B, F⟩, h⟩⟩

/-- The neighbourhood of a normalized pole function lies in the domain. -/
theorem NormalPole.near_le_crossDomain {P : PointedPrestableFamily S n} {i j : Fin n} {B : S.Opens}
    (F : NormalPole P i j B) : F.near ≤ crossDomain P i j :=
  fun x hx => (mem_crossDomain P i j x).mpr ⟨B, F, hx⟩

/-- The mark lies in the domain. -/
theorem marking_mem_crossDomain (P : PointedPrestableFamily S n) (hg : Stack.GenusZero P.toBase) {i j : Fin n}
    (hij : j ≠ i) (s : S) : P.marking i s ∈ crossDomain P i j := by
  obtain ⟨B, hs, ⟨F⟩⟩ := exists_normalPole P hg hij s
  exact F.near_le_crossDomain (F.mark_mem s hs)

/-- The local cross ratio functions agree. -/
theorem NormalPole.cross_agree {P : PointedPrestableFamily S n} (hg : Stack.GenusZero P.toBase) {i j k : Fin n}
    (hij : j ≠ i) (hk : k ≠ i) {B B' : S.Opens} (F : NormalPole P i j B) (F' : NormalPole P i j B')
    {N : P.total.Opens} (h : N ≤ F.near) (h' : N ≤ F'.near) :
    pb[P.toBase, B, N, h.trans F.near_le] (F.at hk) * res[P.total, h] F.u =
      pb[P.toBase, B', N, h'.trans F'.near_le] (F'.at hk) * res[P.total, h'] F'.u := by
  refine function_eq_of_local _ _ fun x hx => ?_
  obtain ⟨B₀, b, b', ε, hs, -, -, hu, ha⟩ := F.exists_unit hg hij F' (F.near_le (h hx)) (F'.near_le (h' hx))
  refine ⟨N ⊓ P.toBase ⁻¹ᵁ B₀, inf_le_left, ⟨hx, hs⟩, ?_⟩
  have u₁ := hu (N := N ⊓ P.toBase ⁻¹ᵁ B₀) (inf_le_left.trans h) (inf_le_left.trans h') inf_le_right
  have a₁ := congrArg (pb[P.toBase, B₀, N ⊓ P.toBase ⁻¹ᵁ B₀, inf_le_right]) (ha hk)
  have r (C : S.Opens) (l : B₀ ≤ C) (c : Γ(S, C)) := appLE_functionRestrict P.toBase
    (inf_le_right : N ⊓ P.toBase ⁻¹ᵁ B₀ ≤ P.toBase ⁻¹ᵁ B₀) l c
  rw [map_mul] at a₁
  have r₁ := r B b (F.at hk)
  have r₂ := r B' b' (F'.at hk)
  simp only [map_mul, functionRestrict_restrict, functionRestrict_appLE]
  linear_combination (pb[P.toBase, B, N ⊓ P.toBase ⁻¹ᵁ B₀, inf_le_left.trans (h.trans F.near_le)] (F.at hk)) * u₁
    - (res[P.total, inf_le_left.trans h'] F'.u) * (a₁ - r₂ +
      (pb[P.toBase, B₀, N ⊓ P.toBase ⁻¹ᵁ B₀, inf_le_right] ε) * r₁)

/-- The local cross ratio functions glue. -/
theorem exists_crossFunction (P : PointedPrestableFamily S n) (hg : Stack.GenusZero P.toBase) {i j k : Fin n}
    (hij : j ≠ i) (hk : k ≠ i) : ∃ c : Γ(P.total, crossDomain P i j), ∀ (B : S.Opens) (F : NormalPole P i j B),
      res[P.total, F.near_le_crossDomain] c = pb[P.toBase, B, F.near, F.near_le] (F.at hk) * F.u := by
  let U (F : Σ B : S.Opens, NormalPole P i j B) : P.total.Opens := F.2.near
  let sf (F : Σ B : S.Opens, NormalPole P i j B) : Γ(P.total, U F) :=
    pb[P.toBase, F.1, F.2.near, F.2.near_le] (F.2.at hk) * F.2.u
  obtain ⟨c, hc, -⟩ := P.total.sheaf.existsUnique_gluing' U (crossDomain P i j)
    (fun F => homOfLE F.2.near_le_crossDomain) (by rw [crossDomain]) sf (fun F F' => by
      change res[P.total, (inf_le_left : U F ⊓ U F' ≤ U F)] (sf F) = res[P.total, (inf_le_right : U F ⊓ U F' ≤ U F')] (sf F')
      have k := F.2.cross_agree hg hij hk F'.2 (N := U F ⊓ U F') inf_le_left inf_le_right
      dsimp only [sf]
      rw [map_mul, map_mul]
      refine (congrArg (· * _) (functionRestrict_appLE ..)).trans (k.trans (congrArg (· * _) ?_))
      exact (functionRestrict_appLE ..).symm)
  exact ⟨c, fun B F => hc ⟨B, F⟩⟩

/-- **The cross ratio function.** Near the mark `i` it is the inverse of the function with a pole at `i` that vanishes
at the mark `j` and has the value one at the mark `k`; it has no choice in it. -/
noncomputable def crossFunction (P : PointedPrestableFamily S n) (hg : Stack.GenusZero P.toBase) {i j k : Fin n}
    (hij : j ≠ i) (hk : k ≠ i) : Γ(P.total, crossDomain P i j) := (exists_crossFunction P hg hij hk).choose

/-- The cross ratio function in terms of a normalized pole function. -/
theorem crossFunction_res (P : PointedPrestableFamily S n) (hg : Stack.GenusZero P.toBase) {i j k : Fin n}
    (hij : j ≠ i) (hk : k ≠ i) {B : S.Opens} (F : NormalPole P i j B) {N : P.total.Opens} (h : N ≤ F.near)
    (h' : N ≤ crossDomain P i j) : res[P.total, h'] (crossFunction P hg hij hk) =
      pb[P.toBase, B, N, h.trans F.near_le] (F.at hk) * res[P.total, h] F.u := by
  have k := congrArg (res[P.total, h]) ((exists_crossFunction P hg hij hk).choose_spec B F)
  rw [map_mul] at k
  refine (functionRestrict_restrict h F.near_le_crossDomain _).symm.trans (k.trans (congrArg (· * _) ?_))
  exact functionRestrict_appLE ..

variable {S' : Scheme.{u}} {P' : PointedPrestableFamily S' n} {P : PointedPrestableFamily S n} {g : S' ⟶ S}
  {φ : P'.total ⟶ P.total}

/-- **The domain of the cross ratio function is compatible with base change.** -/
theorem crossDomain_baseChange (sq : IsPullback φ P'.toBase P.toBase g)
    (hm : ∀ m, P'.marking m ≫ φ = g ≫ P.marking m) (hg : Stack.GenusZero P.toBase) (hg' : Stack.GenusZero P'.toBase)
    {i j : Fin n} (hij : j ≠ i) : crossDomain P' i j = φ ⁻¹ᵁ crossDomain P i j := by
  ext x
  refine ((mem_crossDomain P' i j x).trans ⟨?_, ?_⟩).trans (mem_crossDomain P i j (φ x)).symm
  · rintro ⟨B', F', hx⟩
    obtain ⟨B, hs, ⟨F⟩⟩ := exists_normalPole P hg hij (g (P'.toBase x))
    obtain ⟨F₁, hn, -⟩ := F.exists_baseChange sq hm (B' := g ⁻¹ᵁ B) le_rfl
    obtain ⟨B₀, -, -, -, h₀, -, e, -⟩ := F'.exists_unit hg' hij F₁ (F'.near_le hx) hs
    have := (e.le ⟨hx, h₀⟩).1
    rw [hn] at this
    exact ⟨B, F, this.1⟩
  · rintro ⟨B, F, hx⟩
    obtain ⟨F₁, hn, -⟩ := F.exists_baseChange sq hm (B' := g ⁻¹ᵁ B) le_rfl
    refine ⟨_, F₁, hn ▸ ⟨hx, ?_⟩⟩
    change g (P'.toBase x) ∈ B
    rw [← Scheme.Hom.comp_apply, ← sq.w]
    exact F.near_le hx

/-- **The cross ratio function is compatible with base change.** -/
theorem crossFunction_baseChange (sq : IsPullback φ P'.toBase P.toBase g)
    (hm : ∀ m, P'.marking m ≫ φ = g ≫ P.marking m) (hg : Stack.GenusZero P.toBase) (hg' : Stack.GenusZero P'.toBase)
    {i j k : Fin n} (hij : j ≠ i) (hk : k ≠ i) (e : crossDomain P' i j ≤ φ ⁻¹ᵁ crossDomain P i j) :
    crossFunction P' hg' hij hk = pb[φ, _, _, e] (crossFunction P hg hij hk) := by
  refine function_eq_of_local _ _ fun x hx => ?_
  obtain ⟨B, F, hF⟩ := (mem_crossDomain P i j (φ x)).mp (e hx)
  obtain ⟨F₁, hn, hu, -, ha⟩ := F.exists_baseChange sq hm (B' := g ⁻¹ᵁ B) le_rfl
  have hx₁ : x ∈ F₁.near := hn ▸ ⟨hF, by
    change g (P'.toBase x) ∈ B
    rw [← Scheme.Hom.comp_apply, ← sq.w]
    exact F.near_le hF⟩
  have l : F₁.near ≤ φ ⁻¹ᵁ F.near := hn.le.trans inf_le_left
  refine ⟨F₁.near, F₁.near_le_crossDomain, hx₁, ?_⟩
  rw [crossFunction_res P' hg' hij hk F₁ le_rfl, functionRestrict_appLE, hu le_rfl l, ha hk]
  have k := congrArg (pb[φ, F.near, F₁.near, l]) (crossFunction_res P hg hij hk F le_rfl F.near_le_crossDomain)
  rw [map_mul, res_self] at k
  refine Eq.trans (congrArg (· * _) ?_) (k.symm.trans (appLE_functionRestrict φ l F.near_le_crossDomain _))
  exact (appLE_appLE_apply _ _ _ _ _).trans ((appLE_apply_congr sq.w.symm _ _ _).trans
    (appLE_appLE_apply φ P.toBase F.near_le l _).symm)

end HodgeAtoms
