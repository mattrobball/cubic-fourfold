module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_from_marking
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_ratio_affine

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Polynomial

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "res[" X ", " h "]" =>
  CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))

local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

/-- A function vanishing on both members of a cover vanishes. -/
theorem functionRestrict_eq_zero_of_cover {X : Scheme.{u}} {T T₁ T₂ : X.Opens}
    (hc : T ≤ T₁ ⊔ T₂) (s : Γ(X, T))
    (h₁ : res[X, (inf_le_left : T ⊓ T₁ ≤ T)] s = 0)
    (h₂ : res[X, (inf_le_left : T ⊓ T₂ ≤ T)] s = 0) : s = 0 := by
  refine X.sheaf.eq_of_locally_eq₂ (U₁ := T ⊓ T₁) (U₂ := T ⊓ T₂) (V := T)
    (homOfLE inf_le_left) (homOfLE inf_le_left) (fun x hx => ?_) _ _ ?_ ?_
  · rcases Opens.mem_sup.mp (hc hx) with h | h
    · exact Opens.mem_sup.mpr (Or.inl ⟨hx, h⟩)
    · exact Opens.mem_sup.mpr (Or.inr ⟨hx, h⟩)
  · change res[X, (inf_le_left : T ⊓ T₁ ≤ T)] s = res[X, (inf_le_left : T ⊓ T₁ ≤ T)] 0
    rw [h₁, map_zero]
  · change res[X, (inf_le_left : T ⊓ T₂ ≤ T)] s = res[X, (inf_le_left : T ⊓ T₂ ≤ T)] 0
    rw [h₂, map_zero]

/-- A morphism from the spectrum of a field lands in every open containing its point. -/
theorem top_le_preimage_of_closedPoint_mem {X : Scheme.{u}} {K : Type u} [Field K]
    (f : Spec (.of K) ⟶ X) {O : X.Opens} (h : f (IsLocalRing.closedPoint K) ∈ O) :
    ⊤ ≤ f ⁻¹ᵁ O := fun z _ => by
  change f z ∈ O
  rwa [Subsingleton.elim z (IsLocalRing.closedPoint K)]

namespace PoleData

variable {S Y X : Scheme.{u}} {r : X ⟶ Y} {p : S ⟶ X} {Um : X.Opens} {V : Y.Opens}

/-- The function of a pole chart may be changed by an invertible affine substitution with
coefficients from the target. -/
theorem exists_change [IsClosedImmersion p] [IsClosedImmersion (p ≫ r)]
    [IsAffineHom (Um.ι ≫ r)] [IsProper r] (D : PoleData r p Um V) (hV : IsAffineOpen V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hr : ∀ W : Y.Opens, IsIso (r.app W))
    (v c : Γ(Y, V)) (hv : IsUnit v) :
    ∃ D' : PoleData r p Um V, D'.h =
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] v * D.h +
        pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] c := by
  have hU : IsAffineOpen (r ⁻¹ᵁ V ⊓ Um) := isAffineOpen_compl hV
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : Γ(X, r ⁻¹ᵁ V ⊓ Um), h₁ =
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] v * D.h +
        pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] c := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Γ(X, D.W), w =
      pb[r, V, D.W, D.le] v + pb[r, V, D.W, D.le] c * D.u := ⟨_, rfl⟩
  have hbU : X.basicOpen h₁ ≤ r ⁻¹ᵁ V ⊓ Um := X.basicOpen_le h₁
  have hwW : X.basicOpen w ≤ D.W := X.basicOpen_le w
  have hmul : res[X, D.basic_le] D.h * res[X, X.basicOpen_le D.u] D.u = 1 := D.mul
  have hT : res[X, D.basic_le] h₁ * res[X, X.basicOpen_le D.u] D.u =
      res[X, X.basicOpen_le D.u] w := by
    have e : ∀ a : Γ(Y, V), res[X, D.basic_le] (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a) =
        res[X, X.basicOpen_le D.u] (pb[r, V, D.W, D.le] a) := fun a => by
      rw [functionRestrict_appLE, functionRestrict_appLE]
    rw [hh₁, hw, map_add, map_add, map_mul, map_mul, e, e]
    linear_combination (res[X, X.basicOpen_le D.u] (pb[r, V, D.W, D.le] v)) * hmul
  have hTw : X.basicOpen D.u ⊓ X.basicOpen h₁ = X.basicOpen D.u ⊓ X.basicOpen w := by
    have hu : X.basicOpen (res[X, X.basicOpen_le D.u] D.u) = X.basicOpen D.u :=
      X.basicOpen_of_isUnit D.isUnit_u
    have e := congrArg X.basicOpen hT
    rw [Scheme.basicOpen_mul, hu] at e
    rw [Scheme.basicOpen_res, Scheme.basicOpen_res] at e
    rw [← e, inf_right_comm, inf_idem]
  have hchart : X.basicOpen h₁ ⊓ D.W = X.basicOpen w ⊓ Um := by
    have h₂ : X.basicOpen h₁ ⊓ D.W ≤ X.basicOpen D.u := by
      rw [D.basic_u]
      exact le_inf inf_le_right (inf_le_left.trans (hbU.trans inf_le_right))
    have e₁ : X.basicOpen h₁ ⊓ D.W = X.basicOpen D.u ⊓ X.basicOpen h₁ :=
      le_antisymm (le_inf h₂ inf_le_left)
        (le_inf inf_le_right (inf_le_left.trans (X.basicOpen_le D.u)))
    rw [e₁, hTw, D.basic_u]
    exact le_antisymm (le_inf inf_le_right (inf_le_left.trans inf_le_right))
      (le_inf (le_inf (inf_le_left.trans hwW) inf_le_right) inf_le_left)
  obtain ⟨a, ha⟩ : ∃ a : Γ(X, X.basicOpen h₁), res[X, X.basicOpen_le h₁] h₁ * a = 1 :=
    (X.toLocallyRingedSpace.toRingedSpace.isUnit_res_basicOpen h₁).exists_right_inv
  obtain ⟨b, hb⟩ : ∃ b : Γ(X, X.basicOpen w), res[X, X.basicOpen_le w] w * b = 1 :=
    (X.toLocallyRingedSpace.toRingedSpace.isUnit_res_basicOpen w).exists_right_inv
  obtain ⟨u₂, hu₂⟩ : ∃ u₂ : Γ(X, X.basicOpen w), u₂ = res[X, hwW] D.u * b := ⟨_, rfl⟩
  have hover : X.basicOpen h₁ ⊓ X.basicOpen w ≤ X.basicOpen D.u := by
    rw [D.basic_u]
    exact le_inf (inf_le_right.trans hwW) (inf_le_left.trans (hbU.trans inf_le_right))
  have hTo : res[X, (inf_le_left.trans hbU :
        X.basicOpen h₁ ⊓ X.basicOpen w ≤ r ⁻¹ᵁ V ⊓ Um)] h₁ *
      res[X, (inf_le_right.trans hwW : X.basicOpen h₁ ⊓ X.basicOpen w ≤ D.W)] D.u =
      res[X, (inf_le_right.trans hwW : X.basicOpen h₁ ⊓ X.basicOpen w ≤ D.W)] w := by
    have e := congrArg (res[X, hover]) hT
    rwa [map_mul, functionRestrict_restrict, functionRestrict_restrict,
      functionRestrict_restrict] at e
  obtain ⟨u'', hua, huw⟩ : ∃ u'' : Γ(X, X.basicOpen h₁ ⊔ X.basicOpen w),
      res[X, (le_sup_left : X.basicOpen h₁ ≤ X.basicOpen h₁ ⊔ X.basicOpen w)] u'' = a ∧
      res[X, (le_sup_right : X.basicOpen w ≤ X.basicOpen h₁ ⊔ X.basicOpen w)] u'' = u₂ := by
    refine exists_functionGlue le_sup_left le_sup_right le_rfl a u₂ ?_
    have e₁ := congrArg (res[X, (inf_le_left :
      X.basicOpen h₁ ⊓ X.basicOpen w ≤ X.basicOpen h₁)]) ha
    have e₂ := congrArg (res[X, (inf_le_right :
      X.basicOpen h₁ ⊓ X.basicOpen w ≤ X.basicOpen w)]) hb
    rw [map_mul, map_one, functionRestrict_restrict] at e₁
    rw [map_mul, map_one, functionRestrict_restrict] at e₂
    rw [hu₂, map_mul, functionRestrict_restrict]
    refine (IsUnit.of_mul_eq_one _ e₁).mul_left_cancel ?_
    rw [e₁, ← mul_assoc, hTo, e₂]
  have hbu : X.basicOpen u'' = X.basicOpen h₁ := by
    have e₁ : X.basicOpen h₁ ⊓ X.basicOpen u'' = X.basicOpen h₁ := by
      rw [← Scheme.basicOpen_res X u''
        (homOfLE (le_sup_left : X.basicOpen h₁ ≤ X.basicOpen h₁ ⊔ X.basicOpen w)).op, hua]
      exact X.basicOpen_of_isUnit (IsUnit.of_mul_eq_one_right _ ha)
    have e₂ : X.basicOpen w ⊓ X.basicOpen u'' = X.basicOpen w ⊓ Um := by
      rw [← Scheme.basicOpen_res X u''
        (homOfLE (le_sup_right : X.basicOpen w ≤ X.basicOpen h₁ ⊔ X.basicOpen w)).op, huw, hu₂,
        Scheme.basicOpen_mul, Scheme.basicOpen_res,
        X.basicOpen_of_isUnit (IsUnit.of_mul_eq_one_right _ hb), D.basic_u]
      exact le_antisymm
        (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans inf_le_right)))
        (le_inf (le_inf inf_le_left (le_inf (inf_le_left.trans hwW) inf_le_right)) inf_le_left)
    have e₃ : X.basicOpen u'' =
        X.basicOpen h₁ ⊓ X.basicOpen u'' ⊔ X.basicOpen w ⊓ X.basicOpen u'' := by
      rw [← inf_sup_right, inf_eq_right.mpr (X.basicOpen_le u'')]
    rw [e₃, e₁, e₂, ← hchart]
    exact sup_eq_left.mpr inf_le_left
  have hle : X.basicOpen h₁ ⊔ X.basicOpen w ≤ r ⁻¹ᵁ V :=
    sup_le (hbU.trans inf_le_left) (hwW.trans D.le)
  have hbasic : X.basicOpen u'' = (X.basicOpen h₁ ⊔ X.basicOpen w) ⊓ Um := by
    rw [hbu, inf_sup_right, ← hchart, inf_eq_left.mpr (hbU.trans inf_le_right),
      sup_eq_left.mpr inf_le_left]
  have hcover : r ⁻¹ᵁ V ≤ Um ⊔ (X.basicOpen h₁ ⊔ X.basicOpen w) := by
    intro x hx
    by_cases hxm : x ∈ Um
    · exact Opens.mem_sup.mpr (Or.inl hxm)
    have hxW : x ∈ D.W := by
      rcases Opens.mem_sup.mp (D.cover hx) with h | h
      · exact absurd h hxm
      · exact h
    refine Opens.mem_sup.mpr (Or.inr (Opens.mem_sup.mpr (Or.inr ?_)))
    rw [Scheme.mem_basicOpen X w x hxW, hw, map_add, map_mul]
    have hu : X.presheaf.germ D.W x hxW D.u ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen X D.u x hxW,
        D.basic_u]
      exact fun h => hxm h.2
    rw [← IsLocalRing.notMem_maximalIdeal,
      Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ _ hu), IsLocalRing.notMem_maximalIdeal]
    exact (hv.map _).map _
  have hmarkw : ∀ s : S, p s ∈ X.basicOpen h₁ ⊔ X.basicOpen w → p s ∈ X.basicOpen w := by
    intro s hs
    rcases Opens.mem_sup.mp hs with h | h
    · exact absurd (Set.mem_range_self s) ((hUm _).mp (hbU h).2)
    · exact h
  have hua' : res[X, (le_sup_left : X.basicOpen h₁ ≤ X.basicOpen h₁ ⊔ X.basicOpen w)] u'' *
      res[X, X.basicOpen_le h₁] h₁ = 1 := by
    rw [hua, mul_comm, ha]
  have haff : IsAffineOpen (X.basicOpen h₁ ⊔ X.basicOpen w) := by
    have : IsAffine V.toScheme := hV
    have hD : IsAffineOpen ((r ⁻¹ᵁ V).ι ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w)) := by
      refine isAffineOpen_of_simple_pole_ratio (r ∣_ V)
        ((r ⁻¹ᵁ V).ι ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w))
        ((r ⁻¹ᵁ V).ι ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um)) ?_
        (pb[(r ⁻¹ᵁ V).ι, r ⁻¹ᵁ V ⊓ Um, (r ⁻¹ᵁ V).ι ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um), le_rfl] h₁)
        (pb[(r ⁻¹ᵁ V).ι, X.basicOpen h₁ ⊔ X.basicOpen w,
          (r ⁻¹ᵁ V).ι ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w), le_rfl] u'') ?_ ?_ ?_
      · refine eq_top_iff.mpr fun x _ => ?_
        rcases Opens.mem_sup.mp (hcover x.2) with h | h
        · exact Opens.mem_sup.mpr (Or.inr ⟨x.2, h⟩)
        · exact Opens.mem_sup.mpr (Or.inl h)
      · have hle' : (r ⁻¹ᵁ V).ι ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w) ⊓
              (r ⁻¹ᵁ V).ι ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um) ≤
            (r ⁻¹ᵁ V).ι ⁻¹ᵁ X.basicOpen h₁ := by
          rintro x ⟨hx, hxm⟩
          change (r ⁻¹ᵁ V).ι x ∈ X.basicOpen h₁
          rw [← hbu, hbasic]
          exact ⟨hx, hxm.2⟩
        have e₁ := congrArg (pb[(r ⁻¹ᵁ V).ι, X.basicOpen h₁, _, hle']) hua'
        rw [map_mul, map_one, appLE_functionRestrict, appLE_functionRestrict] at e₁
        change res[(r ⁻¹ᵁ V).toScheme, inf_le_left] _ * res[(r ⁻¹ᵁ V).toScheme, inf_le_right] _ = 1
        rw [functionRestrict_appLE, functionRestrict_appLE]
        exact e₁
      · rw [Scheme.basicOpen_appLE]
        rintro x ⟨-, hx⟩
        exact Opens.mem_sup.mpr (Or.inl hx)
      · intro K _ _ α β hαβ hmem hval
        rw [← cancel_mono (r ⁻¹ᵁ V).ι]
        obtain ⟨pa, hpa⟩ : ∃ pa : Spec (.of K) ⟶ X, pa = α ≫ (r ⁻¹ᵁ V).ι := ⟨_, rfl⟩
        obtain ⟨pc, hpc⟩ : ∃ pc : Spec (.of K) ⟶ X, pc = β ≫ (r ⁻¹ᵁ V).ι := ⟨_, rfl⟩
        rw [← hpa, ← hpc]
        have hbase : pa ≫ r = pc ≫ r := by
          have e := congrArg (· ≫ V.ι) hαβ
          simp only [Category.assoc, morphismRestrict_ι] at e
          rw [hpa, hpc, Category.assoc, Category.assoc]
          exact e
        have hxa : pa (IsLocalRing.closedPoint K) ∈ r ⁻¹ᵁ V := by
          rw [hpa]
          exact (α (IsLocalRing.closedPoint K)).2
        have hxc : pc (IsLocalRing.closedPoint K) ∈ r ⁻¹ᵁ V := by
          rw [hpc]
          exact (β (IsLocalRing.closedPoint K)).2
        have hmem' : pa (IsLocalRing.closedPoint K) ∈ X.basicOpen h₁ ⊔ X.basicOpen w ↔
            pc (IsLocalRing.closedPoint K) ∈ X.basicOpen h₁ ⊔ X.basicOpen w := by
          rw [hpa, hpc]
          exact hmem
        have hbv : ∀ (O : X.Opens) (e : O ≤ r ⁻¹ᵁ V) (ha : ⊤ ≤ pa ⁻¹ᵁ O)
            (hc : ⊤ ≤ pc ⁻¹ᵁ O) (y : Γ(Y, V)),
            pb[pa, O, ⊤, ha] (pb[r, V, O, e] y) = pb[pc, O, ⊤, hc] (pb[r, V, O, e] y) := by
          intro O e ha hc y
          have h₃ : ⊤ ≤ (pa ≫ r) ⁻¹ᵁ V := ha.trans ((Opens.map _).monotone e)
          have h₄ : ⊤ ≤ (pc ≫ r) ⁻¹ᵁ V := hc.trans ((Opens.map _).monotone e)
          have e₁ := congrArg (fun φ => φ.hom y)
            (Scheme.Hom.appLE_comp_appLE pa r V O ⊤ e ha)
          have e₂ := congrArg (fun φ => φ.hom y)
            (Scheme.Hom.appLE_comp_appLE pc r V O ⊤ e hc)
          have e₃ := congrArg (fun φ => φ.hom y) (appLE_top_congr hbase h₃ h₄)
          exact e₁.trans (e₃.trans e₂.symm)
        have heqU : ∀ (ha : ⊤ ≤ pa ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um)) (hc : ⊤ ≤ pc ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um)),
            pb[pa, r ⁻¹ᵁ V ⊓ Um, ⊤, ha] h₁ = pb[pc, r ⁻¹ᵁ V ⊓ Um, ⊤, hc] h₁ →
            pa = pc := by
          intro ha hc e
          have hsur : Function.Surjective
              (eval₂RingHom pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h) := fun m => by
            obtain ⟨P, hP⟩ := D.exists_eval_h hUm hr hV m
            exact ⟨P, hP⟩
          refine hom_eq_of_appLE_eq hU pa pc ha hc ?_
          refine (RingHom.cancel_right hsur).mp (Polynomial.ringHom_ext (fun y => ?_) ?_)
          · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
            exact hbv _ inf_le_left ha hc y
          · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
            rw [hh₁, map_add, map_add, map_mul, map_mul, hbv _ inf_le_left ha hc v,
              hbv _ inf_le_left ha hc c] at e
            exact ((hv.map _).map _).mul_left_cancel (add_right_cancel e)
        have heqW : ∀ (ha : ⊤ ≤ pa ⁻¹ᵁ D.W) (hc : ⊤ ≤ pc ⁻¹ᵁ D.W),
            pb[pa, D.W, ⊤, ha] D.u = pb[pc, D.W, ⊤, hc] D.u → pa = pc := by
          intro ha hc e
          have hsur : Function.Surjective (eval₂RingHom pb[r, V, D.W, D.le] D.u) := fun m => by
            obtain ⟨P, hP⟩ := D.exists_eval_u hUm hr hV hU m
            exact ⟨P, hP⟩
          refine hom_eq_of_appLE_eq D.isAffine pa pc ha hc ?_
          refine (RingHom.cancel_right hsur).mp (Polynomial.ringHom_ext (fun y => ?_) ?_)
          · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
            exact hbv _ D.le ha hc y
          · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
            exact e
        -- Values of the reciprocal function at the two points.
        have huval : ∀ (ha : ⊤ ≤ pa ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w))
            (hc : ⊤ ≤ pc ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w)),
            pb[pa, X.basicOpen h₁ ⊔ X.basicOpen w, ⊤, ha] u'' =
              pb[pc, X.basicOpen h₁ ⊔ X.basicOpen w, ⊤, hc] u'' := by
          intro ha hc
          have key : ∀ (γ : Spec (.of K) ⟶ (r ⁻¹ᵁ V).toScheme) (pg : Spec (.of K) ⟶ X)
              (_ : pg = γ ≫ (r ⁻¹ᵁ V).ι)
              (hg : ⊤ ≤ pg ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w))
              (hγ : ⊤ ≤ γ ⁻¹ᵁ ((r ⁻¹ᵁ V).ι ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w))),
              γ.appLE ((r ⁻¹ᵁ V).ι ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w)) ⊤ hγ
                (pb[(r ⁻¹ᵁ V).ι, X.basicOpen h₁ ⊔ X.basicOpen w,
                  (r ⁻¹ᵁ V).ι ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w), le_rfl] u'') =
              pb[pg, X.basicOpen h₁ ⊔ X.basicOpen w, ⊤, hg] u'' := by
            intro γ pg hpg hg hγ
            subst hpg
            exact congrArg (fun φ => φ.hom u'')
              (Scheme.Hom.appLE_comp_appLE γ (r ⁻¹ᵁ V).ι (X.basicOpen h₁ ⊔ X.basicOpen w)
                ((r ⁻¹ᵁ V).ι ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w)) ⊤ le_rfl hγ)
          have hα : ⊤ ≤ α ⁻¹ᵁ ((r ⁻¹ᵁ V).ι ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w)) := by
            change ⊤ ≤ (α ≫ (r ⁻¹ᵁ V).ι) ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w)
            rw [← hpa]
            exact ha
          have hβ : ⊤ ≤ β ⁻¹ᵁ ((r ⁻¹ᵁ V).ι ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w)) := by
            change ⊤ ≤ (β ≫ (r ⁻¹ᵁ V).ι) ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w)
            rw [← hpc]
            exact hc
          rw [← key α pa hpa ha hα, ← key β pc hpc hc hβ]
          exact hval hα hβ
        -- Where the reciprocal function is nonzero the point lies off the marking.
        have hnz : ∀ (pg : Spec (.of K) ⟶ X)
            (hg : ⊤ ≤ pg ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w)),
            pb[pg, X.basicOpen h₁ ⊔ X.basicOpen w, ⊤, hg] u'' = 0 ↔
              pg (IsLocalRing.closedPoint K) ∉ X.basicOpen h₁ := by
          intro pg hg
          rw [appLE_eq_zero_iff_notMem_basicOpen, hbu]
        have hinv : ∀ (pg : Spec (.of K) ⟶ X)
            (hg : ⊤ ≤ pg ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w))
            (ho : ⊤ ≤ pg ⁻¹ᵁ X.basicOpen h₁) (hgU : ⊤ ≤ pg ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um)),
            pb[pg, X.basicOpen h₁ ⊔ X.basicOpen w, ⊤, hg] u'' *
              pb[pg, r ⁻¹ᵁ V ⊓ Um, ⊤, hgU] h₁ = 1 := by
          intro pg hg ho hgU
          have e := congrArg (pb[pg, X.basicOpen h₁, ⊤, ho]) hua'
          rwa [map_mul, map_one, appLE_functionRestrict, appLE_functionRestrict] at e
        have hUof : ∀ pg : Spec (.of K) ⟶ X,
            pg (IsLocalRing.closedPoint K) ∈ X.basicOpen h₁ →
            ⊤ ≤ pg ⁻¹ᵁ X.basicOpen h₁ ∧ ⊤ ≤ pg ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um) := fun pg h =>
          ⟨top_le_preimage_of_closedPoint_mem pg h,
            top_le_preimage_of_closedPoint_mem pg (hbU h)⟩
        by_cases hW' : pa (IsLocalRing.closedPoint K) ∈ X.basicOpen h₁ ⊔ X.basicOpen w
        · have ha := top_le_preimage_of_closedPoint_mem pa hW'
          have hc := top_le_preimage_of_closedPoint_mem pc (hmem'.mp hW')
          have e := huval ha hc
          by_cases ho : pa (IsLocalRing.closedPoint K) ∈ X.basicOpen h₁
          · have e₁ := hinv pa ha (hUof pa ho).1 (hUof pa ho).2
            have ho' : pc (IsLocalRing.closedPoint K) ∈ X.basicOpen h₁ := by
              by_contra h
              rw [e, (hnz pc hc).mpr h, zero_mul] at e₁
              exact zero_ne_one (α := Γ(Spec (.of K), ⊤)) (by
                exact e₁)
            have e₂ := hinv pc hc (hUof pc ho').1 (hUof pc ho').2
            refine heqU (hUof pa ho).2 (hUof pc ho').2 ?_
            rw [← e] at e₂
            exact (IsUnit.of_mul_eq_one _ e₁).mul_left_cancel (e₁.trans e₂.symm)
          · have ho' : pc (IsLocalRing.closedPoint K) ∉ X.basicOpen h₁ := by
              rw [← hnz pc hc, ← e, hnz pa ha]
              exact ho
            have hoff : ∀ (pg : Spec (.of K) ⟶ X),
                pg (IsLocalRing.closedPoint K) ∈ r ⁻¹ᵁ V →
                pg (IsLocalRing.closedPoint K) ∈ X.basicOpen h₁ ⊔ X.basicOpen w →
                pg (IsLocalRing.closedPoint K) ∉ X.basicOpen h₁ →
                pg (IsLocalRing.closedPoint K) ∈ D.W ∧
                  pg (IsLocalRing.closedPoint K) ∉ X.basicOpen D.u := by
              intro pg hx hxW hxo
              have hxm : pg (IsLocalRing.closedPoint K) ∉ Um := fun h =>
                hxo (by
                  rw [← hbu, hbasic]
                  exact ⟨hxW, h⟩)
              refine ⟨?_, fun h => hxm (D.basic_le h).2⟩
              rcases Opens.mem_sup.mp (D.cover hx) with h | h
              · exact absurd h hxm
              · exact h
            have o₁ := hoff pa hxa hW' ho
            have o₂ := hoff pc hxc (hmem'.mp hW') ho'
            have ha' := top_le_preimage_of_closedPoint_mem pa o₁.1
            have hc' := top_le_preimage_of_closedPoint_mem pc o₂.1
            refine heqW ha' hc' ?_
            rw [(appLE_eq_zero_iff_notMem_basicOpen D.u pa ha').mpr o₁.2,
              (appLE_eq_zero_iff_notMem_basicOpen D.u pc hc').mpr o₂.2]
        · have hoff : ∀ (pg : Spec (.of K) ⟶ X),
              pg (IsLocalRing.closedPoint K) ∈ r ⁻¹ᵁ V →
              pg (IsLocalRing.closedPoint K) ∉ X.basicOpen h₁ ⊔ X.basicOpen w →
              pg (IsLocalRing.closedPoint K) ∈ r ⁻¹ᵁ V ⊓ Um ∧
                pg (IsLocalRing.closedPoint K) ∉ X.basicOpen h₁ := by
            intro pg hx hxW
            refine ⟨⟨hx, ?_⟩, fun h => hxW (Opens.mem_sup.mpr (Or.inl h))⟩
            rcases Opens.mem_sup.mp (hcover hx) with h | h
            · exact h
            · exact absurd h hxW
          have o₁ := hoff pa hxa hW'
          have o₂ := hoff pc hxc (mt hmem'.mpr hW')
          have ha := top_le_preimage_of_closedPoint_mem pa o₁.1
          have hc := top_le_preimage_of_closedPoint_mem pc o₂.1
          refine heqU ha hc ?_
          rw [(appLE_eq_zero_iff_notMem_basicOpen h₁ pa ha).mpr o₁.2,
            (appLE_eq_zero_iff_notMem_basicOpen h₁ pc hc).mpr o₂.2]
    have e : (r ⁻¹ᵁ V).ι ''ᵁ ((r ⁻¹ᵁ V).ι ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w)) =
        X.basicOpen h₁ ⊔ X.basicOpen w := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr hle]
    exact e ▸ hD.image_of_isOpenImmersion (r ⁻¹ᵁ V).ι
  have hkerw : p.ker.ideal (X.affineBasicOpen (U := ⟨D.W, D.isAffine⟩) w) =
      Ideal.span {res[X, hwW] D.u} := by
    rw [← p.ker.map_ideal_basicOpen ⟨D.W, D.isAffine⟩ w, D.ker, Ideal.map_span,
      Set.image_singleton]
  rw [Scheme.Hom.ker_apply] at hkerw
  have hp0 : (p.app (X.basicOpen w)) (res[X, hwW] D.u) = 0 := by
    have h : res[X, hwW] D.u ∈ RingHom.ker (p.app (X.basicOpen w)).hom := by
      change _ ∈ RingHom.ker (p.app (X.affineBasicOpen (U := ⟨D.W, D.isAffine⟩) w).1).hom
      rw [hkerw]
      exact Ideal.mem_span_singleton_self _
    exact h
  have hpre : p ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w) ≤ p ⁻¹ᵁ X.basicOpen w :=
    fun s hs => hmarkw s hs
  have hker : p.ker.ideal ⟨X.basicOpen h₁ ⊔ X.basicOpen w, haff⟩ = Ideal.span {u''} := by
    rw [Scheme.Hom.ker_apply]
    apply le_antisymm
    · intro m hm
      change p.app (X.basicOpen h₁ ⊔ X.basicOpen w) m = 0 at hm
      have hmw : res[X, (le_sup_right : X.basicOpen w ≤ X.basicOpen h₁ ⊔ X.basicOpen w)] m ∈
          Ideal.span {res[X, hwW] D.u} := by
        have h : res[X, (le_sup_right : X.basicOpen w ≤ X.basicOpen h₁ ⊔ X.basicOpen w)] m ∈
            RingHom.ker (p.app (X.basicOpen w)).hom := by
          have e := congrArg (fun φ => φ.hom m) (p.naturality
            (homOfLE (le_sup_right : X.basicOpen w ≤ X.basicOpen h₁ ⊔ X.basicOpen w)).op)
          change p.app (X.basicOpen w)
              (res[X, (le_sup_right : X.basicOpen w ≤ X.basicOpen h₁ ⊔ X.basicOpen w)] m) =
            (S.presheaf.map _) (p.app (X.basicOpen h₁ ⊔ X.basicOpen w) m) at e
          rw [hm, map_zero] at e
          exact e
        have h' : res[X, (le_sup_right : X.basicOpen w ≤ X.basicOpen h₁ ⊔ X.basicOpen w)] m ∈
            RingHom.ker (p.app (X.affineBasicOpen (U := ⟨D.W, D.isAffine⟩) w).1).hom := h
        rw [hkerw] at h'
        exact h'
      obtain ⟨n, hn⟩ := Ideal.mem_span_singleton'.mp hmw
      obtain ⟨m', hm'a, hm'w⟩ : ∃ m' : Γ(X, X.basicOpen h₁ ⊔ X.basicOpen w),
          res[X, (le_sup_left : X.basicOpen h₁ ≤ X.basicOpen h₁ ⊔ X.basicOpen w)] m' =
            res[X, (le_sup_left : X.basicOpen h₁ ≤ X.basicOpen h₁ ⊔ X.basicOpen w)] m *
              res[X, X.basicOpen_le h₁] h₁ ∧
          res[X, (le_sup_right : X.basicOpen w ≤ X.basicOpen h₁ ⊔ X.basicOpen w)] m' =
            n * res[X, X.basicOpen_le w] w := by
        refine exists_functionGlue le_sup_left le_sup_right le_rfl _ _ ?_
        have e := congrArg (res[X, (inf_le_right :
          X.basicOpen h₁ ⊓ X.basicOpen w ≤ X.basicOpen w)]) hn
        rw [map_mul, functionRestrict_restrict, functionRestrict_restrict] at e
        rw [map_mul, map_mul, functionRestrict_restrict, functionRestrict_restrict,
          functionRestrict_restrict, ← e, ← hTo]
        ring
      refine Ideal.mem_span_singleton'.mpr ⟨m', ?_⟩
      rw [← sub_eq_zero]
      refine functionRestrict_eq_zero_of_cover
        (T₁ := X.basicOpen h₁) (T₂ := X.basicOpen w) le_rfl _ ?_ ?_
      · have key : res[X, (le_sup_left : X.basicOpen h₁ ≤ X.basicOpen h₁ ⊔ X.basicOpen w)]
            (m' * u'' - m) = 0 := by
          rw [map_sub, map_mul, hm'a, hua, mul_assoc, ha, mul_one, sub_self]
        have e := congrArg (res[X, (inf_le_right :
          (X.basicOpen h₁ ⊔ X.basicOpen w) ⊓ X.basicOpen h₁ ≤ X.basicOpen h₁)]) key
        rwa [functionRestrict_restrict, map_zero] at e
      · have key : res[X, (le_sup_right : X.basicOpen w ≤ X.basicOpen h₁ ⊔ X.basicOpen w)]
            (m' * u'' - m) = 0 := by
          rw [map_sub, map_mul, hm'w, huw, hu₂, ← hn]
          linear_combination (n * res[X, hwW] D.u) * hb
        have e := congrArg (res[X, (inf_le_right :
          (X.basicOpen h₁ ⊔ X.basicOpen w) ⊓ X.basicOpen w ≤ X.basicOpen w)]) key
        rwa [functionRestrict_restrict, map_zero] at e
    · rw [Ideal.span_singleton_le_iff_mem]
      change p.app (X.basicOpen h₁ ⊔ X.basicOpen w) u'' = 0
      have e : p.appLE (X.basicOpen h₁ ⊔ X.basicOpen w)
          (p ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w)) le_rfl u'' =
          p.appLE (X.basicOpen w) (p ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w)) hpre u₂ := by
        rw [← huw, appLE_functionRestrict]
      rw [Scheme.Hom.app_eq_appLE, e, hu₂, map_mul]
      have e₀ : p.appLE (X.basicOpen w) (p ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w)) hpre
          (res[X, hwW] D.u) = 0 := by
        have e' : p.appLE (X.basicOpen w) (p ⁻¹ᵁ (X.basicOpen h₁ ⊔ X.basicOpen w)) hpre =
            p.app (X.basicOpen w) ≫ S.presheaf.map (homOfLE hpre).op := by
          rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
        rw [e', CommRingCat.comp_apply, hp0, map_zero]
      rw [e₀, zero_mul]
  refine ⟨{
    W := X.basicOpen h₁ ⊔ X.basicOpen w
    isAffine := haff
    le := hle
    cover := hcover
    u := u''
    h := h₁
    basic_u := hbasic
    basic_h := hbu.symm
    mul := ?_
    ker := hker
    regular := ?_ }, hh₁⟩
  · have e := congrArg (res[X, hbu.le]) hua'
    rw [map_mul, map_one, functionRestrict_restrict, functionRestrict_restrict] at e
    rw [mul_comm]
    exact e
  · intro T hTle s hs
    refine functionRestrict_eq_zero_of_cover (T₁ := X.basicOpen h₁) (T₂ := X.basicOpen w)
      hTle s ?_ ?_
    · have e := congrArg (res[X, (inf_le_left : T ⊓ X.basicOpen h₁ ≤ T)]) hs
      rw [map_mul, map_zero, functionRestrict_restrict] at e
      have hunit : IsUnit (res[X, (inf_le_left.trans hTle :
          T ⊓ X.basicOpen h₁ ≤ X.basicOpen h₁ ⊔ X.basicOpen w)] u'') := by
        have e' := congrArg (res[X, (inf_le_right : T ⊓ X.basicOpen h₁ ≤ X.basicOpen h₁)]) hua'
        rw [map_mul, map_one, functionRestrict_restrict] at e'
        exact IsUnit.of_mul_eq_one _ e'
      exact hunit.mul_left_eq_zero.mp e
    · have e := congrArg (res[X, (inf_le_left : T ⊓ X.basicOpen w ≤ T)]) hs
      rw [map_mul, map_zero, functionRestrict_restrict] at e
      have e₁ : res[X, (inf_le_left.trans hTle :
            T ⊓ X.basicOpen w ≤ X.basicOpen h₁ ⊔ X.basicOpen w)] u'' =
          res[X, (inf_le_right.trans hwW : T ⊓ X.basicOpen w ≤ D.W)] D.u *
            res[X, (inf_le_right : T ⊓ X.basicOpen w ≤ X.basicOpen w)] b := by
        have e' := congrArg (res[X, (inf_le_right : T ⊓ X.basicOpen w ≤ X.basicOpen w)]) huw
        rwa [hu₂, map_mul, functionRestrict_restrict, functionRestrict_restrict] at e'
      have hbunit : IsUnit (res[X, (inf_le_right : T ⊓ X.basicOpen w ≤ X.basicOpen w)] b) :=
        (IsUnit.of_mul_eq_one_right _ hb).map _
      rw [e₁, ← mul_assoc] at e
      exact D.regular _ (inf_le_right.trans hwW) _ (hbunit.mul_left_eq_zero.mp e)

end PoleData

end HodgeAtoms
