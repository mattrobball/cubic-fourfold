module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_base_weak_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_base_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_change
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Scheme.Opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bubble_open

/-! # Pull-back and comparison of normalized pole functions -/

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
namespace HodgeAtoms
universe u
set_option quotPrecheck false in
/-- The restriction of a function to a smaller open set. -/
local notation "res[" X ", " h "]" => CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))
/-- The pull-back of a function along a map of schemes. -/
local notation "pb[" f ", " V ", " T ", " e "]" => CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

/-- **Zeros of a function on an affine open set.** The functions on an affine open set that vanish on the closed
subscheme defined by one function are its multiples. -/
theorem exists_zeroScheme {X : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W) (a : Γ(X, W)) :
    ∃ (T : Scheme.{u}) (_ : IsAffine T) (z : T ⟶ X) (hz : ⊤ ≤ z ⁻¹ᵁ W),
      ∀ x : Γ(X, W), pb[z, W, ⊤, hz] x = 0 ↔ x ∈ Ideal.span {a} := by
  let φ : Γ(X, W) ⟶ CommRingCat.of (Γ(X, W) ⧸ Ideal.span {a}) := CommRingCat.ofHom (Ideal.Quotient.mk _)
  have hz : ⊤ ≤ (Spec.map φ ≫ hW.fromSpec) ⁻¹ᵁ W := by
    rw [Scheme.Hom.comp_preimage, hW.fromSpec_preimage_self]; exact le_rfl
  refine ⟨Spec (CommRingCat.of (Γ(X, W) ⧸ Ideal.span {a})), inferInstance, Spec.map φ ≫ hW.fromSpec, hz, fun x => ?_⟩
  have h₀ : ⊤ ≤ hW.fromSpec ⁻¹ᵁ W := hW.fromSpec_preimage_self.ge
  have e : (Spec.map φ ≫ hW.fromSpec).appLE W ⊤ hz = φ ≫ (Scheme.ΓSpecIso _).inv := by
    rw [← Scheme.Hom.appLE_comp_appLE (Spec.map φ) hW.fromSpec W ⊤ ⊤ h₀ le_top, hW.fromSpec_appLE_self h₀,
      Scheme.ΓSpecIso_inv_naturality]
    refine congrArg (_ ≫ ·) ?_
    simp only [Scheme.Hom.appLE]
    exact (congrArg (_ ≫ ·) ((Spec _).presheaf.map_id _)).trans (Category.comp_id _)
  rw [e, ← Ideal.Quotient.eq_zero_iff_mem]
  exact map_eq_zero_iff (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, W) ⧸ Ideal.span {a}))).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, W) ⧸ Ideal.span {a}))).inv).1

variable {S : Scheme.{u}} {n : ℕ}

/-- A function on the base, pulled back to the family and restricted to a mark, is the function itself. -/
theorem marking_appLE_toBase (P : PointedPrestableFamily S n) (k : Fin n) {B B' : S.Opens} {V : P.total.Opens}
    (e : V ≤ P.toBase ⁻¹ᵁ B) (e' : B' ≤ P.marking k ⁻¹ᵁ V) (h : B' ≤ B) (c : Γ(S, B)) :
    pb[P.marking k, V, B', e'] (pb[P.toBase, B, V, e] c) = res[S, h] c :=
  (appLE_appLE_apply _ _ _ _ _).trans
    ((appLE_apply_congr (P.marking_comp_toBase k) (W := B') _ h c).trans (appLE_id_apply h c))

/-- The restriction of a function to the open set where it is given is the function. -/
theorem res_self {X : Scheme.{u}} {V : X.Opens} (e : V ≤ V) (a : Γ(X, V)) : res[X, e] a = a :=
  congrArg (fun f => f.hom a) (X.presheaf.map_id _)

/-- **Small pole charts.** A genus zero family has a pole chart near every point of the base, inside a given open
neighbourhood of the point of the mark. -/
theorem exists_weakPoleData_le (P : PointedPrestableFamily S n) (i : Fin n) (hg : Stack.GenusZero P.toBase)
    {s : S} {B : S.Opens} (hs : s ∈ B) {N : P.total.Opens} (hN : P.marking i s ∈ N) :
    ∃ B₀ : S.Opens, IsAffineOpen B₀ ∧ s ∈ B₀ ∧ B₀ ≤ B ∧
      ∃ D : WeakPoleData P.toBase (P.marking i) (offMark P i) B₀, D.W ≤ N := by
  obtain ⟨B₁, hB₁, hs₁, ⟨D⟩⟩ := exists_weakPoleData_toBase P i hg (offMark P i) (mem_offMark P i) s
  have hsW : P.marking i s ∈ D.W := (D.appLE_marking (mem_offMark P i)).ge (by
    change (P.marking i ≫ P.toBase) s ∈ B₁
    rwa [P.marking_comp_toBase])
  obtain ⟨g, hgN, hsg⟩ := D.isAffine.exists_basicOpen_le (V := N) ⟨P.marking i s, hN⟩ hsW
  obtain ⟨φ, hφ, hsφ⟩ := hB₁.exists_basicOpen_le (V := P.marking i ⁻¹ᵁ P.total.basicOpen g ⊓ B) ⟨s, hsg, hs⟩ hs₁
  let W₁ := P.total.basicOpen g
  have h₁ : W₁ ≤ D.W := P.total.basicOpen_le g
  have aff₁ : IsAffineOpen W₁ := D.isAffine.basicOpen g
  have hφ₁ : S.basicOpen φ ≤ B₁ := S.basicOpen_le φ
  let W' := P.total.basicOpen (pb[P.toBase, B₁, W₁, h₁.trans D.le] φ)
  have hW' : W' = W₁ ⊓ P.toBase ⁻¹ᵁ S.basicOpen φ := Scheme.basicOpen_appLE ..
  have le₁ : W' ≤ W₁ := hW'.le.trans inf_le_left
  have le : W' ≤ D.W := le₁.trans h₁
  have leB : W' ≤ P.toBase ⁻¹ᵁ S.basicOpen φ := hW'.le.trans inf_le_right
  have mono : P.toBase ⁻¹ᵁ S.basicOpen φ ⊓ offMark P i ≤ P.toBase ⁻¹ᵁ B₁ ⊓ offMark P i :=
    inf_le_inf_right _ (P.toBase.preimage_mono hφ₁)
  have hu : P.total.basicOpen (res[P.total, le] D.u) = W' ⊓ offMark P i := by
    rw [Scheme.basicOpen_res, D.basic_u]
    exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
      (le_inf inf_le_left (le_inf (inf_le_left.trans le) inf_le_right))
  refine ⟨S.basicOpen φ, hB₁.basicOpen φ, hsφ, hφ.trans inf_le_right,
    { W := W', isAffine := aff₁.basicOpen _, le := leB, cover := fun x hx => ?_, u := res[P.total, le] D.u
      h := res[P.total, mono] D.h, basic_u := hu, mul := ?_, ker := ?_
      regular := fun T hT a ha => D.regular T (hT.trans le) a (by rwa [functionRestrict_restrict] at ha) },
    le₁.trans hgN⟩
  · by_cases hU : x ∈ offMark P i
    · exact Opens.mem_sup.mpr (Or.inl hU)
    · refine Opens.mem_sup.mpr (Or.inr ?_)
      obtain ⟨t, rfl⟩ : x ∈ Set.range (P.marking i) := by
        by_contra h; exact hU ((mem_offMark P i x).mpr h)
      have ht : t ∈ S.basicOpen φ := by
        have : (P.marking i ≫ P.toBase) t ∈ S.basicOpen φ := hx
        rwa [P.marking_comp_toBase] at this
      exact hW'.ge ⟨(hφ ht).1, hx⟩
  · have a := congrArg (res[P.total, hu.le.trans ((inf_le_inf_right _ le).trans D.basic_u.ge)]) D.mul
    rw [map_mul, map_one, functionRestrict_restrict, functionRestrict_restrict] at a
    rw [functionRestrict_restrict, functionRestrict_restrict]
    exact a
  · let Wa : P.total.affineOpens := ⟨W', aff₁.basicOpen _⟩
    let Va : P.total.affineOpens := ⟨D.W, D.isAffine⟩
    change (P.marking i).ker.ideal Wa = _
    rw [← (P.marking i).ker.map_ideal (U := Wa) (V := Va) le, D.ker, Ideal.map_span, Set.image_singleton]
    rfl

/-- **Pull-back of normalized pole functions.** -/
theorem NormalPole.exists_baseChange {S' : Scheme.{u}} {P' : PointedPrestableFamily S' n}
    {P : PointedPrestableFamily S n} {g : S' ⟶ S} {φ : P'.total ⟶ P.total} (sq : IsPullback φ P'.toBase P.toBase g)
    (hm : ∀ m, P'.marking m ≫ φ = g ≫ P.marking m) {i j : Fin n} {B : S.Opens} (F : NormalPole P i j B)
    {B' : S'.Opens} (hB : B' ≤ g ⁻¹ᵁ B) :
    ∃ F' : NormalPole P' i j B', F'.near = φ ⁻¹ᵁ F.near ⊓ P'.toBase ⁻¹ᵁ B' ∧
      (∀ {N : P'.total.Opens} (h₁ : N ≤ F'.near) (h₂ : N ≤ φ ⁻¹ᵁ F.near),
        res[P'.total, h₁] F'.u = pb[φ, F.near, N, h₂] F.u) ∧
      (∀ {N : P'.total.Opens} (h₁ : N ≤ P'.toBase ⁻¹ᵁ B' ⊓ offMark P' i) (h₂ : N ≤ φ ⁻¹ᵁ (P.toBase ⁻¹ᵁ B ⊓ offMark P i)),
        res[P'.total, h₁] F'.h = pb[φ, P.toBase ⁻¹ᵁ B ⊓ offMark P i, N, h₂] F.h) ∧
      ∀ {k : Fin n} (hk : k ≠ i), F'.at hk = pb[g, B, B', hB] (F.at hk) := by
  have sqm : IsPullback (P'.marking i) g φ (P.marking i) := by
    refine .of_right ?_ (hm i) sq.flip
    rw [P'.marking_comp_toBase, P.marking_comp_toBase]
    exact IsPullback.id_horiz g
  have off (x : P'.total) : x ∈ offMark P' i ↔ φ x ∈ offMark P i := by
    rw [mem_offMark, mem_offMark, Scheme.Pullback.range_fst_of_isPullback sqm]
    rfl
  have hw : ∀ x, P.toBase (φ x) = g (P'.toBase x) := fun x => by
    rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
  have le : P'.toBase ⁻¹ᵁ B' ⊓ offMark P' i ≤ φ ⁻¹ᵁ (P.toBase ⁻¹ᵁ B ⊓ offMark P i) := fun x hx =>
    ⟨by change P.toBase (φ x) ∈ B; rw [hw]; exact hB hx.1, (off x).mp hx.2⟩
  let h' := pb[φ, _, _, le] F.h
  let near' := φ ⁻¹ᵁ F.near ⊓ P'.toBase ⁻¹ᵁ B'
  let u' := pb[φ, F.near, near', inf_le_left] F.u
  have at' {k : Fin n} (hk : k ≠ i) (e : B' ≤ P'.marking k ⁻¹ᵁ (P'.toBase ⁻¹ᵁ B' ⊓ offMark P' i)) :
      pb[P'.marking k, _, B', e] h' = pb[g, B, B', hB] (F.at hk) := by
    rw [F.at_eq, appLE_appLE_apply, appLE_appLE_apply]
    exact appLE_apply_congr (hm k) _ _ _
  refine ⟨{ near := near', near_le := inf_le_right, u := u', h := h', mark_mem := fun s hs => ⟨?_, ?_⟩
            near_off := ?_, mul := ?_, value := fun e => ?_, zero_iff := fun {T} z hz => ?_ }, rfl,
    fun h₁ h₂ => functionRestrict_appLE .., fun h₁ h₂ => functionRestrict_appLE .., fun hk => ?_⟩
  · change φ (P'.marking i s) ∈ F.near
    rw [← Scheme.Hom.comp_apply, hm, Scheme.Hom.comp_apply]
    exact F.mark_mem _ (hB hs)
  · exact le_preimage_marking P' i B' hs
  · rw [Scheme.basicOpen_appLE, ← F.near_off]
    ext x
    refine ⟨fun hx => ⟨⟨hx.1.2, hx.2⟩, hx.1.1, (off x).mp hx.2⟩, fun hx => ⟨⟨hx.2.1, hx.1.1⟩, hx.1.2⟩⟩
  · have a := congrArg (pb[φ, F.near ⊓ offMark P i, near' ⊓ offMark P' i, fun x hx => ⟨hx.1.1, (off x).mp hx.2⟩]) F.mul
    rw [map_mul, map_one] at a
    refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) a
    · exact (functionRestrict_appLE φ _ _ F.h).trans (appLE_functionRestrict φ _ _ F.h).symm
    · exact (functionRestrict_appLE φ _ _ F.u).trans (appLE_functionRestrict φ _ _ F.u).symm
  · by_cases hj : j = i
    · subst hj
      have : B' = ⊥ := by
        rw [eq_bot_iff]
        intro s hs
        exact ((mem_offMark P' j _).mp (e hs).2 ⟨s, rfl⟩).elim
      subst this
      exact Subsingleton.elim _ _
    · rw [at' hj e, F.at_eq, F.value, map_zero]
  · have hz' : ⊤ ≤ (z ≫ φ) ⁻¹ᵁ F.near := fun t ht => (hz ht).1
    have a : pb[z, near', ⊤, hz] u' = pb[z ≫ φ, F.near, ⊤, hz'] F.u := appLE_appLE_apply _ _ _ _ _
    have w : (z ≫ φ) ≫ P.toBase ≫ P.marking i = (z ≫ P'.toBase ≫ P'.marking i) ≫ φ := by
      simp only [Category.assoc]
      rw [hm, sq.w_assoc]
    rw [a, F.zero_iff, w]
    refine ⟨fun h => sq.hom_ext h ?_, fun h => by rw [h]⟩
    simp only [Category.assoc]
    rw [P'.marking_comp_toBase, Category.comp_id]
  · rw [NormalPole.at_eq]
    exact at' hk _

/-- **Uniqueness of pole functions, compared with a pole chart.** -/
theorem NormalPole.compare_weak (P : PointedPrestableFamily S n) (hg : Stack.GenusZero P.toBase) {i j : Fin n}
    (hij : j ≠ i) {B : S.Opens} (hB : IsAffineOpen B) (F : NormalPole P i j B)
    (D : WeakPoleData P.toBase (P.marking i) (offMark P i) B) (hW : D.W ≤ F.near) :
    ∃ (α : Γ(S, B)) (c : Γ(S, B)) (v : Γ(P.total, D.W)), IsUnit α ∧ IsUnit v ∧
      c = pb[P.marking j, _, B, le_preimage_offMark P hij B] D.h ∧
      F.h = pb[P.toBase, B, _, inf_le_left] α * (D.h - pb[P.toBase, B, _, inf_le_left] c) ∧
      v = 1 - pb[P.toBase, B, D.W, D.le] c * D.u ∧
      res[P.total, hW] F.u * (pb[P.toBase, B, D.W, D.le] α * v) = D.u := by
  have hm : ∀ x, x ∈ offMark P i ↔ x ∉ Set.range (P.marking i) := mem_offMark P i
  have hc₀ : IsClosedImmersion (P.marking i ≫ P.toBase) := by rw [P.marking_comp_toBase]; infer_instance
  have hr := isIso_app_of_genusZero P.toBase hg
  have markW : B ≤ P.marking i ⁻¹ᵁ D.W := by
    rw [D.appLE_marking hm, P.marking_comp_toBase]; exact le_rfl
  have markD : pb[P.marking i, D.W, B, markW] D.u = 0 := by
    have : D.u ∈ (P.marking i).ker.ideal ⟨D.W, D.isAffine⟩ := by
      rw [D.ker]; exact Ideal.subset_span rfl
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker, Scheme.Hom.app_eq_appLE] at this
    have := congrArg (res[S, markW]) this
    rwa [functionRestrict_appLE, map_zero] at this
  let a := res[P.total, hW] F.u
  -- the functions `F.u` and `D.u` generate the same ideal on the affine neighbourhood of the mark
  obtain ⟨δ, hδ⟩ : ∃ δ, δ * D.u = a := by
    obtain ⟨T, _, z, hz, h⟩ := exists_zeroScheme D.isAffine D.u
    refine Ideal.mem_span_singleton'.mp ((h a).mp ?_)
    refine (appLE_functionRestrict z hz hW F.u).trans ((F.zero_iff z fun t ht => hW (hz ht)).mpr ?_)
    refine (eq_comp_retraction_of_generator_zero (P.marking i) (P.toBase ≫ P.marking i)
      (by rw [← Category.assoc, P.marking_comp_toBase, Category.id_comp]) D.isAffine
      (fun x hx => (D.appLE_marking hm).ge (by
        change (P.marking i ≫ P.toBase) (P.toBase x) ∈ B
        rw [P.marking_comp_toBase]; exact D.le hx)) D.ker z hz ((h D.u).mpr (Ideal.subset_span rfl))).symm
  obtain ⟨γ, hγ⟩ : ∃ γ, γ * a = D.u := by
    obtain ⟨T, _, z, hz, h⟩ := exists_zeroScheme D.isAffine a
    refine Ideal.mem_span_singleton'.mp ((h D.u).mp ?_)
    have e : z ≫ P.toBase ≫ P.marking i = z := (F.zero_iff z fun t ht => hW (hz ht)).mp (by
      exact (appLE_functionRestrict z hz hW F.u).symm.trans ((h a).mpr (Ideal.subset_span rfl)))
    have e' : (z ≫ P.toBase) ≫ P.marking i = z := (Category.assoc _ _ _).trans e
    have hz' : ⊤ ≤ (z ≫ P.toBase) ⁻¹ᵁ B := fun t ht => D.le (hz ht)
    have k := congrArg (pb[z ≫ P.toBase, B, ⊤, hz']) markD
    rw [appLE_appLE_apply, map_zero] at k
    exact (appLE_apply_congr e'.symm _ _ _).trans k
  have hγδ : γ * δ = 1 := by
    have : (1 - γ * δ) * res[P.total, le_rfl] D.u = 0 := by
      rw [res_self]; linear_combination -hγ + γ * (-hδ)
    exact (sub_eq_zero.mp (D.regular _ le_rfl _ this)).symm
  have hbu : P.total.basicOpen D.u ≤ F.near ⊓ offMark P i := by
    rw [D.basic_u]; exact inf_le_inf_right _ hW
  have hFγ : res[P.total, D.basic_le] F.h * res[P.total, P.total.basicOpen_le D.u] D.u =
      res[P.total, P.total.basicOpen_le D.u] γ := by
    have m := congrArg (res[P.total, hbu]) F.mul
    have k := congrArg (res[P.total, P.total.basicOpen_le D.u]) hγ
    simp only [a, map_mul, map_one, functionRestrict_restrict] at m k
    linear_combination (res[P.total, P.total.basicOpen_le D.u] γ) * m - (res[P.total, D.basic_le] F.h) * k
  obtain ⟨α, c', hα⟩ := D.exists_sub_mem hm hB γ
  obtain ⟨β, hβ, hβ'⟩ := D.exists_global hr (F.h - pb[P.toBase, B, _, inf_le_left] α * D.h) c' (by
    apply D.isUnit_u.mul_right_cancel
    have k := congrArg (res[P.total, P.total.basicOpen_le D.u]) hα
    simp only [map_sub, map_mul, map_add, functionRestrict_appLE] at k ⊢
    linear_combination hFγ + k - (pb[P.toBase, B, P.total.basicOpen D.u, _] α) * D.mul)
  let c := pb[P.marking j, _, B, le_preimage_offMark P hij B] D.h
  have hβc : β = - (α * c) := by
    have k := congrArg (pb[P.marking j, _, B, le_preimage_offMark P hij B]) hβ
    rw [map_sub, map_mul, F.value, marking_appLE_toBase P j _ _ le_rfl, marking_appLE_toBase P j _ _ le_rfl, res_self,
      res_self, zero_sub] at k
    exact k
  have hγ' : γ = pb[P.toBase, B, D.W, D.le] α * (1 - pb[P.toBase, B, D.W, D.le] c * D.u) := by
    rw [hα, ← hβ', hβc]
    simp only [map_neg, map_mul]
    ring
  have hγu : IsUnit γ := IsUnit.of_mul_eq_one _ hγδ
  refine ⟨α, c, _, ?_, ?_, rfl, ?_, rfl, ?_⟩
  · have k := congrArg (pb[P.marking i, D.W, B, markW]) hα
    rw [map_add, map_mul, markD, mul_zero, add_zero, marking_appLE_toBase P i _ _ le_rfl, res_self] at k
    exact k ▸ hγu.map (pb[P.marking i, D.W, B, markW])
  · rw [hγ'] at hγu
    exact isUnit_of_mul_isUnit_right hγu
  · rw [hβc] at hβ
    simp only [map_neg, map_mul] at hβ
    linear_combination -hβ
  · rw [← hγ', mul_comm]
    exact hγ

end HodgeAtoms
