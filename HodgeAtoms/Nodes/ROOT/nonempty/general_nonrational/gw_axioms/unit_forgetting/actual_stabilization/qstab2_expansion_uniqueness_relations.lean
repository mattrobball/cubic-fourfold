module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Polynomial

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "res[" X ", " h "]" =>
  CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))

local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

namespace PoleData

variable {S Y X : Scheme.{u}} {r : X ⟶ Y} {p : S ⟶ X} {Um : X.Opens} {V : Y.Opens}

/-- A function on the target vanishing along the marking, times the pole function, comes from
the target. -/
theorem exists_relation [IsClosedImmersion p] (D : PoleData r p Um V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hr : ∀ W : Y.Opens, IsIso (r.app W))
    (f : Γ(Y, V)) (hf : (p ≫ r).app V f = 0) :
    ∃ c : Γ(Y, V), pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f * D.h =
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] c := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp ((D.mem_span_iff hUm f).mpr hf)
  obtain ⟨c, hc, -⟩ := D.exists_global hr (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f * D.h) d (by
    have hb : res[X, D.basic_le] (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f) =
        res[X, X.basicOpen_le D.u] (pb[r, V, D.W, D.le] f) := by
      rw [functionRestrict_appLE, functionRestrict_appLE]
    have hmul : res[X, D.basic_le] D.h * res[X, X.basicOpen_le D.u] D.u = 1 := D.mul
    rw [map_mul, hb, ← hd, map_mul]
    linear_combination (res[X, X.basicOpen_le D.u] d) * hmul)
  exact ⟨c, hc.symm⟩

/-- A polynomial relation satisfied by the pole function lies in every ideal containing the
linear relations. -/
theorem mem_of_eval_h_eq_zero [IsClosedImmersion p] (D : PoleData r p Um V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hr : ∀ W : Y.Opens, IsIso (r.app W))
    (𝔞 : Ideal (Polynomial Γ(Y, V)))
    (h𝔞 : ∀ f c : Γ(Y, V), (p ≫ r).app V f = 0 →
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f * D.h = pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] c →
      C f * Polynomial.X - C c ∈ 𝔞)
    (P : Polynomial Γ(Y, V))
    (hP : P.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h = 0) : P ∈ 𝔞 := by
  have key : ∀ (n : ℕ) (P : Polynomial Γ(Y, V)), P.natDegree ≤ n →
      P.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h = 0 → P ∈ 𝔞 := by
    intro n
    induction n with
    | zero =>
      intro P hn hP
      rw [eq_C_of_natDegree_le_zero hn] at hP ⊢
      rw [eval₂_C] at hP
      rw [D.eq_zero_of_appLE_eq_zero hr _ hP, map_zero]
      exact zero_mem _
    | succ n ih =>
      intro P hn hP
      have h0 := D.marking_app_coeff_eq_zero hUm n P hn hP
      obtain ⟨c, hc⟩ := D.exists_relation hUm hr _ h0
      have hmem : (C (P.coeff (n + 1)) * Polynomial.X - C c) * Polynomial.X ^ n ∈ 𝔞 :=
        𝔞.mul_mem_right _ (h𝔞 _ c h0 hc)
      have hsplit : P - (C (P.coeff (n + 1)) * Polynomial.X - C c) * Polynomial.X ^ n =
          P - C (P.coeff (n + 1)) * Polynomial.X ^ (n + 1) + C c * Polynomial.X ^ n := by
        ring
      have hdeg : (P - (C (P.coeff (n + 1)) * Polynomial.X - C c) *
          Polynomial.X ^ n).natDegree ≤ n := by
        rw [hsplit, natDegree_le_iff_coeff_eq_zero]
        intro m hm
        rw [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
          ite_eq_right (show m ≠ n by omega), add_zero]
        split_ifs with h
        · rw [h, sub_self]
        · rw [sub_zero]
          exact coeff_eq_zero_of_natDegree_lt (by omega)
      have heval : (P - (C (P.coeff (n + 1)) * Polynomial.X - C c) * Polynomial.X ^ n).eval₂
          pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h = 0 := by
        rw [eval₂_sub, eval₂_mul, eval₂_sub, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, hc,
          sub_self, zero_mul, sub_zero, hP]
      have := add_mem (ih _ hdeg heval) hmem
      rwa [sub_add_cancel] at this
  exact key _ P le_rfl hP

/-- A pole chart restricts to every basic open of the base. -/
theorem exists_restrict_basicOpen (D : PoleData r p Um V) (s : Γ(Y, V)) :
    ∃ D' : PoleData r p Um (Y.basicOpen s),
      D'.h = res[X, inf_le_inf_right Um (r.preimage_mono (Y.basicOpen_le s))] D.h := by
  set W' := X.basicOpen (pb[r, V, D.W, D.le] s) with hW'
  have hW'eq : W' = D.W ⊓ r ⁻¹ᵁ Y.basicOpen s := by
    rw [hW', Scheme.basicOpen_appLE]
  have hW'W : W' ≤ D.W := hW'eq.le.trans inf_le_left
  have hW'V : W' ≤ r ⁻¹ᵁ Y.basicOpen s := hW'eq.le.trans inf_le_right
  have hmono : r ⁻¹ᵁ Y.basicOpen s ⊓ Um ≤ r ⁻¹ᵁ V ⊓ Um :=
    inf_le_inf_right Um (r.preimage_mono (Y.basicOpen_le s))
  have hu : X.basicOpen (res[X, hW'W] D.u) = W' ⊓ Um := by
    rw [Scheme.basicOpen_res, D.basic_u]
    exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
      (le_inf inf_le_left (le_inf (inf_le_left.trans hW'W) inf_le_right))
  have hh : X.basicOpen (res[X, hmono] D.h) = X.basicOpen (res[X, hW'W] D.u) := by
    rw [Scheme.basicOpen_res, D.basic_h, D.basic_u, hu, hW'eq]
    exact le_antisymm
      (le_inf (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_left))
        (inf_le_left.trans inf_le_right))
      (le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right))
  have hmul : res[X, hu.le.trans (inf_le_inf_right Um hW'V)] (res[X, hmono] D.h) *
      res[X, X.basicOpen_le (res[X, hW'W] D.u)] (res[X, hW'W] D.u) = 1 := by
    have hle : X.basicOpen (res[X, hW'W] D.u) ≤ X.basicOpen D.u := by
      rw [Scheme.basicOpen_res]
      exact inf_le_right
    have hmul0 : res[X, D.basic_le] D.h * res[X, X.basicOpen_le D.u] D.u = 1 := D.mul
    have h1 := congrArg (res[X, hle]) hmul0
    rw [map_mul, map_one, functionRestrict_restrict, functionRestrict_restrict] at h1
    rw [functionRestrict_restrict, functionRestrict_restrict]
    exact h1
  have haff : IsAffineOpen W' := D.isAffine.basicOpen _
  have hker : p.ker.ideal ⟨W', haff⟩ = Ideal.span {res[X, hW'W] D.u} := by
    rw [← p.ker.map_ideal (U := ⟨W', haff⟩) (V := ⟨D.W, D.isAffine⟩) hW'W, D.ker,
      Ideal.map_span, Set.image_singleton]
    rfl
  refine ⟨{
    W := W'
    isAffine := haff
    le := hW'V
    cover := fun x hx => ?_
    u := res[X, hW'W] D.u
    h := res[X, hmono] D.h
    basic_u := hu
    basic_h := hh
    mul := hmul
    ker := hker
    regular := fun T hT a ha => D.regular T (hT.trans hW'W) a (by
      rwa [functionRestrict_restrict] at ha) }, rfl⟩
  rcases Opens.mem_sup.mp (D.cover (r.preimage_mono (Y.basicOpen_le s) hx)) with h | h
  · exact Opens.mem_sup.mpr (Or.inl h)
  · exact Opens.mem_sup.mpr (Or.inr (hW'eq.ge ⟨h, hx⟩))

/-- If a second marking lies on the zero locus of the pole function, then the coefficient of a
linear relation vanishes on its image in the target. -/
theorem app_relation_eq_zero_of_marking (D : PoleData r p Um V)
    (x : S ⟶ X) (hxUm : ∀ s, x s ∈ Um)
    (hx : ∀ e : (x ≫ r) ⁻¹ᵁ V ≤ x ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um),
      x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e D.h = 0)
    (f c : Γ(Y, V))
    (hc : pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f * D.h =
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] c) : (x ≫ r).app V c = 0 := by
  have e : (x ≫ r) ⁻¹ᵁ V ≤ x ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um) := fun s hs => ⟨hs, hxUm s⟩
  have key : ∀ a : Γ(Y, V), x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e
      (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a) = (x ≫ r).app V a := by
    intro a
    have h1 : r.appLE V (r ⁻¹ᵁ V ⊓ Um) inf_le_left ≫
        x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e = (x ≫ r).app V := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun φ => φ.hom a) h1
  have h2 := congrArg (fun a => x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e a) hc
  change x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e
      (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f * D.h) =
    x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] c) at h2
  rw [map_mul, key, key, hx e, mul_zero] at h2
  exact h2.symm

end PoleData

end HodgeAtoms
