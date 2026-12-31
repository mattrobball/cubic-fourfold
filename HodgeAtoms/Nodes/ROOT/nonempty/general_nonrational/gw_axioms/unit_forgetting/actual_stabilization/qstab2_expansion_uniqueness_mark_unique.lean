module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_relations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_iso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Polynomial

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "res[" X ", " h "]" =>
  CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))

local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

set_option quotPrecheck false in
local notation "tp[" O "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι O) O ⊤
    (le_of_eq (Scheme.Opens.ι_preimage_self O).symm))

namespace WeakPoleData

variable {S Y X : Scheme.{u}} {r : X ⟶ Y} {p : S ⟶ X} {Um : X.Opens} {V : Y.Opens}

/-- A function off the marking whose pole has order at most one is linear in the pole
function. -/
theorem exists_eq_linear [IsClosedImmersion p] [IsClosedImmersion (p ≫ r)]
    (D : WeakPoleData r p Um V) (hV : IsAffineOpen V) (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p)
    (hr : ∀ W : Y.Opens, IsIso (r.app W)) (m : Γ(X, r ⁻¹ᵁ V ⊓ Um)) (z : Γ(X, D.W))
    (hz : res[X, D.basic_le] m * res[X, X.basicOpen_le D.u] D.u =
      res[X, X.basicOpen_le D.u] z) :
    ∃ a b : Γ(Y, V), m = pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a * D.h +
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] b := by
  obtain ⟨a, c, hac⟩ := D.exists_sub_mem hUm hV z
  obtain ⟨b, hb, -⟩ := D.exists_global hr
    (m - pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a * D.h) c (by
      apply D.isUnit_u.mul_right_cancel
      have ha : res[X, D.basic_le] (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a) =
          res[X, X.basicOpen_le D.u] (pb[r, V, D.W, D.le] a) := by
        rw [functionRestrict_appLE, functionRestrict_appLE]
      have hmul : res[X, D.basic_le] D.h * res[X, X.basicOpen_le D.u] D.u = 1 := D.mul
      rw [hac, map_add, map_mul] at hz
      rw [map_sub, map_mul, ha]
      linear_combination hz -
        (res[X, X.basicOpen_le D.u] (pb[r, V, D.W, D.le] a)) * hmul)
  exact ⟨a, b, by rw [hb]; ring⟩

/-- A function on an open near the marking which vanishes off the marking is zero. -/
theorem eq_of_restrict_eq (D : WeakPoleData r p Um V) {T : X.Opens} (hT : T ≤ D.W)
    (a b : Γ(X, T)) (hab : res[X, (inf_le_left : T ⊓ Um ≤ T)] a =
      res[X, (inf_le_left : T ⊓ Um ≤ T)] b) : a = b := by
  have hcov : ∀ z : T, ∃ (N : X.Opens) (_ : N ≤ T), IsAffineOpen N ∧ (z : X) ∈ N := by
    intro z
    obtain ⟨N, hN, hzN, hNT⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) z.2
    exact ⟨N, hNT, hN, hzN⟩
  choose N hNT hN hzN using hcov
  refine X.sheaf.eq_of_locally_eq' N T (fun z => homOfLE (hNT z))
    (fun z hz => Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hzN ⟨z, hz⟩⟩) a b fun z => ?_
  change res[X, hNT z] a = res[X, hNT z] b
  rw [← sub_eq_zero, ← map_sub]
  apply D.eq_zero_of_restrict_eq_zero (hN z) ((hNT z).trans hT)
  have h := congrArg (res[X, (inf_le_inf_right Um (hNT z) : N z ⊓ Um ≤ T ⊓ Um)]) hab
  rw [functionRestrict_restrict, functionRestrict_restrict] at h
  rw [functionRestrict_restrict, map_sub, h, sub_self]

/-- If a function off the marking has a pole of order at most one near every point of the
marking, it has a pole of order at most one on the whole chart. -/
theorem exists_mul_u_of_locally (D : WeakPoleData r p Um V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (m : Γ(X, r ⁻¹ᵁ V ⊓ Um))
    (h : ∀ s : S, p s ∈ D.W → ∃ (N : X.Opens) (hN : N ≤ D.W), p s ∈ N ∧ ∃ c : Γ(X, N),
      res[X, (inf_le_inf_right Um (hN.trans D.le) : N ⊓ Um ≤ r ⁻¹ᵁ V ⊓ Um)] m *
          res[X, (inf_le_left.trans hN : N ⊓ Um ≤ D.W)] D.u =
        res[X, (inf_le_left : N ⊓ Um ≤ N)] c) :
    ∃ z : Γ(X, D.W), res[X, D.basic_le] m * res[X, X.basicOpen_le D.u] D.u =
      res[X, X.basicOpen_le D.u] z := by
  choose N hN hpN c hc using h
  let I := Option {s : S // p s ∈ D.W}
  let O : I → X.Opens := fun i => i.elim (X.basicOpen D.u) fun s => N s.1 s.2
  have hO : ∀ i, O i ≤ D.W := fun i => by
    rcases i with - | s
    · exact X.basicOpen_le D.u
    · exact hN s.1 s.2
  let sec : ∀ i, Γ(X, O i) := fun i => match i with
    | none => res[X, D.basic_le] m * res[X, X.basicOpen_le D.u] D.u
    | some s => c s.1 s.2
  -- off the marking every local section is `m u`
  have hoff : ∀ (i : I) (T : X.Opens) (hT : T ≤ O i) (hTm : T ≤ Um),
      res[X, hT] (sec i) =
        res[X, (le_inf (hT.trans ((hO i).trans D.le)) hTm : T ≤ r ⁻¹ᵁ V ⊓ Um)] m *
          res[X, hT.trans (hO i)] D.u := by
    intro i T hT hTm
    rcases i with - | s
    · change res[X, hT] (res[X, D.basic_le] m * res[X, X.basicOpen_le D.u] D.u) = _
      exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (functionRestrict_restrict _ _ _)
        (functionRestrict_restrict _ _ _))
    · change res[X, hT] (c s.1 s.2) = _
      have h1 := congrArg (res[X, (le_inf hT hTm : T ≤ N s.1 s.2 ⊓ Um)]) (hc s.1 s.2)
      rw [map_mul, functionRestrict_restrict, functionRestrict_restrict,
        functionRestrict_restrict] at h1
      exact h1.symm
  have hcompat : TopCat.Presheaf.IsCompatible X.sheaf.obj O sec := by
    intro i j
    change res[X, (inf_le_left : O i ⊓ O j ≤ O i)] (sec i) =
      res[X, (inf_le_right : O i ⊓ O j ≤ O j)] (sec j)
    apply D.eq_of_restrict_eq (inf_le_left.trans (hO i))
    rw [functionRestrict_restrict, functionRestrict_restrict,
      hoff i _ (inf_le_left.trans inf_le_left) inf_le_right,
      hoff j _ (inf_le_left.trans inf_le_right) inf_le_right]
  have hcover : D.W ≤ iSup O := by
    intro y hy
    rw [Opens.mem_iSup]
    by_cases h : y ∈ Set.range p
    · obtain ⟨s, rfl⟩ := h
      exact ⟨some ⟨s, hy⟩, hpN s hy⟩
    · refine ⟨none, ?_⟩
      change y ∈ X.basicOpen D.u
      rw [D.basic_u]
      exact ⟨hy, (hUm _).mpr h⟩
  obtain ⟨z, hz, -⟩ := X.sheaf.existsUnique_gluing' O D.W (fun i => homOfLE (hO i)) hcover
    sec hcompat
  exact ⟨z, (hz none).symm⟩

/-- Pulling the pole function back along an automorphism over the target gives a linear
relation with coefficients on the target. -/
theorem exists_pullback_eq_linear {W : Y.Opens} [IsClosedImmersion p]
    [IsClosedImmersion (p ≫ r)] (E : WeakPoleData r p Um W) (hW : IsAffineOpen W)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hr : ∀ O : Y.Opens, IsIso (r.app O))
    (σ : (r ⁻¹ᵁ W).toScheme ≅ (r ⁻¹ᵁ W).toScheme) (hσ : σ.hom ≫ (r ∣_ W) = (r ∣_ W))
    (hσp : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
      a ≫ (r ⁻¹ᵁ W).ι = z ≫ p → a ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι = z ≫ p) :
    ∃ (hU : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ W ⊓ Um ≤ r ⁻¹ᵁ W) ≫ σ.hom ≫
      (r ⁻¹ᵁ W).ι) ⁻¹ᵁ (r ⁻¹ᵁ W ⊓ Um)) (a b : Γ(Y, W)),
      pb[X.homOfLE inf_le_left ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι, r ⁻¹ᵁ W ⊓ Um, ⊤, hU] E.h =
        tp[r ⁻¹ᵁ W ⊓ Um] (pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] a * E.h +
          pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] b) := by
  -- the marking, as a morphism into the preimage of `W`
  have hprange : Set.range (((p ≫ r) ⁻¹ᵁ W).ι ≫ p) ⊆ Set.range (r ⁻¹ᵁ W).ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact t.2
  obtain ⟨pw, hpw⟩ : ∃ pw : ((p ≫ r) ⁻¹ᵁ W).toScheme ⟶ (r ⁻¹ᵁ W).toScheme,
      pw ≫ (r ⁻¹ᵁ W).ι = ((p ≫ r) ⁻¹ᵁ W).ι ≫ p :=
    ⟨IsOpenImmersion.lift _ _ hprange, IsOpenImmersion.lift_fac _ _ _⟩
  have hpwσ : pw ≫ σ.hom = pw := by
    rw [← cancel_mono (r ⁻¹ᵁ W).ι, Category.assoc, hpw]
    exact hσp _ _ hpw
  have hpwσ' : pw ≫ σ.inv = pw :=
    (congrArg (· ≫ σ.inv) hpwσ).symm.trans (by rw [Category.assoc, σ.hom_inv_id,
      Category.comp_id])
  have hpwpt : ∀ z : (r ⁻¹ᵁ W).toScheme, (r ⁻¹ᵁ W).ι z ∈ Set.range p →
      ∃ t, pw t = z := by
    rintro z ⟨s, hs⟩
    have hsW : s ∈ (p ≫ r) ⁻¹ᵁ W := by
      change r (p s) ∈ W
      rw [hs]
      exact z.2
    refine ⟨⟨s, hsW⟩, (r ⁻¹ᵁ W).ι.isOpenEmbedding.injective ?_⟩
    change (pw ≫ (r ⁻¹ᵁ W).ι) ⟨s, hsW⟩ = _
    rw [hpw]
    exact hs
  have hfix : ∀ (τ : (r ⁻¹ᵁ W).toScheme ⟶ (r ⁻¹ᵁ W).toScheme), pw ≫ τ = pw →
      ∀ z, (r ⁻¹ᵁ W).ι z ∈ Set.range p → τ z = z := by
    intro τ hτ z hz
    obtain ⟨t, rfl⟩ := hpwpt z hz
    change (pw ≫ τ) t = pw t
    rw [hτ]
  have hσσ' : ∀ z : (r ⁻¹ᵁ W).toScheme, σ.inv (σ.hom z) = z := fun z => by
    change (σ.hom ≫ σ.inv) z = z
    rw [σ.hom_inv_id]
    rfl
  have hpres : ∀ z : (r ⁻¹ᵁ W).toScheme, (r ⁻¹ᵁ W).ι (σ.hom z) ∈ Set.range p →
      (r ⁻¹ᵁ W).ι z ∈ Set.range p := by
    intro z hz
    have h1 := hfix σ.inv hpwσ' _ hz
    rw [hσσ'] at h1
    rw [h1]
    exact hz
  set U := r ⁻¹ᵁ W ⊓ Um with hUdef
  have hUW : U ≤ r ⁻¹ᵁ W := inf_le_left
  -- pulling functions back along `σ`
  have hU : ⊤ ≤ (X.homOfLE hUW ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι) ⁻¹ᵁ U := by
    intro z _
    refine ⟨(σ.hom (X.homOfLE hUW z)).2, (hUm _).mpr fun h => ?_⟩
    have h1 := hpres _ h
    have h2 : (r ⁻¹ᵁ W).ι (X.homOfLE hUW z) = U.ι z := by
      change (X.homOfLE hUW ≫ (r ⁻¹ᵁ W).ι) z = _
      rw [X.homOfLE_ι]
    have h3 : U.ι z ∈ Set.range p := by
      rw [← h2]
      exact h1
    exact (hUm _).mp z.2.2 h3
  obtain ⟨m, hm⟩ := (opens_appLE_top_bijective U).2
    (pb[X.homOfLE hUW ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι, U, ⊤, hU] E.h)
  -- `σ^* h` has a pole of order at most one
  have hpole : ∃ z : Γ(X, E.W), res[X, E.basic_le] m * res[X, X.basicOpen_le E.u] E.u =
      res[X, X.basicOpen_le E.u] z := by
    apply E.exists_mul_u_of_locally hUm
    intro s hs
    have hsW : p s ∈ r ⁻¹ᵁ W := E.le hs
    obtain ⟨t, ht⟩ := hpwpt ⟨p s, hsW⟩ ⟨s, rfl⟩
    -- an affine neighbourhood of the point which `σ⁻¹` keeps in the chart
    set M : X.Opens := (r ⁻¹ᵁ W).ι ''ᵁ (σ.inv ⁻¹ᵁ ((r ⁻¹ᵁ W).ι ⁻¹ᵁ E.W)) with hM
    have hσ'pt : σ.inv ⟨p s, hsW⟩ = ⟨p s, hsW⟩ := hfix σ.inv hpwσ' _ ⟨s, rfl⟩
    have hσpt : σ.hom ⟨p s, hsW⟩ = ⟨p s, hsW⟩ := hfix σ.hom hpwσ _ ⟨s, rfl⟩
    have hpM : p s ∈ M := by
      refine ⟨⟨p s, hsW⟩, ?_, rfl⟩
      change (r ⁻¹ᵁ W).ι (σ.inv ⟨p s, hsW⟩) ∈ E.W
      rw [hσ'pt]
      exact hs
    obtain ⟨N0, hN0, hsN0, hN0le⟩ : ∃ N0 : X.Opens, IsAffineOpen N0 ∧ p s ∈ N0 ∧
        N0 ≤ E.W ⊓ M :=
      (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
        (show p s ∈ E.W ⊓ M from ⟨hs, hpM⟩)
    have hN0W : N0 ≤ E.W := hN0le.trans inf_le_left
    have hN0r : N0 ≤ r ⁻¹ᵁ W := hN0W.trans E.le
    have hq' : ⊤ ≤ (X.homOfLE hN0r ≫ σ.inv ≫ (r ⁻¹ᵁ W).ι) ⁻¹ᵁ E.W := by
      intro z _
      obtain ⟨y, hy, hyz⟩ := (hN0le z.2).2
      have h1 : y = X.homOfLE hN0r z := by
        apply (r ⁻¹ᵁ W).ι.isOpenEmbedding.injective
        refine hyz.trans ?_
        change _ = (X.homOfLE hN0r ≫ (r ⁻¹ᵁ W).ι) z
        rw [X.homOfLE_ι]
        rfl
      change (r ⁻¹ᵁ W).ι (σ.inv (X.homOfLE hN0r z)) ∈ E.W
      rw [← h1]
      exact hy
    obtain ⟨a, ha⟩ := (opens_appLE_top_bijective N0).2
      (pb[X.homOfLE hN0r ≫ σ.inv ≫ (r ⁻¹ᵁ W).ι, E.W, ⊤, hq'] E.u)
    have hap : p.app N0 a = 0 := by
      set T := p ⁻¹ᵁ N0 with hTdef
      have hTr : T ≤ (p ≫ r) ⁻¹ᵁ W := fun t ht => hN0r ht
      have hTN : Set.range (T.ι ≫ p) ⊆ Set.range N0.ι := by
        rintro _ ⟨t, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact t.2
      obtain ⟨j, hj⟩ : ∃ j : T.toScheme ⟶ N0.toScheme, j ≫ N0.ι = T.ι ≫ p :=
        ⟨IsOpenImmersion.lift _ _ hTN, IsOpenImmersion.lift_fac _ _ _⟩
      have hjσ : j ≫ (X.homOfLE hN0r ≫ σ.inv ≫ (r ⁻¹ᵁ W).ι) = T.ι ≫ p := by
        have h1 : j ≫ X.homOfLE hN0r = S.homOfLE hTr ≫ pw := by
          rw [← cancel_mono (r ⁻¹ᵁ W).ι, Category.assoc, Category.assoc, X.homOfLE_ι, hj,
            hpw, S.homOfLE_ι_assoc]
        rw [← Category.assoc, h1, Category.assoc, ← Category.assoc pw, hpwσ', hpw,
          S.homOfLE_ι_assoc]
      have hTp : ⊤ ≤ (T.ι ≫ p) ⁻¹ᵁ E.W := fun t _ => hN0W t.2
      apply (opens_appLE_top_bijective T).1
      rw [map_zero]
      have hTp0 : ⊤ ≤ (T.ι ≫ p) ⁻¹ᵁ N0 := fun t _ => t.2
      have h1 : tp[T] (p.app N0 a) = pb[T.ι ≫ p, N0, ⊤, hTp0] a := by
        have h2 : p.app N0 ≫ T.ι.appLE T ⊤
            (le_of_eq (Scheme.Opens.ι_preimage_self T).symm) =
              (T.ι ≫ p).appLE N0 ⊤ hTp0 := by
          rw [Scheme.Hom.app_eq_appLE]
          exact Scheme.Hom.appLE_comp_appLE T.ι p N0 T ⊤ le_rfl _
        exact congrArg (fun φ => φ.hom a) h2
      have hjN : ⊤ ≤ (j ≫ N0.ι) ⁻¹ᵁ N0 := by rw [hj]; exact hTp0
      have h3 : pb[T.ι ≫ p, N0, ⊤, hTp0] a = pb[j, ⊤, ⊤, le_top] (tp[N0] a) := by
        rw [← comp_appLE_top j N0.ι (le_of_eq (Scheme.Opens.ι_preimage_self N0).symm) hjN,
          appLE_top_congr hj hjN hTp0]
      have hjq : ⊤ ≤ (j ≫ (X.homOfLE hN0r ≫ σ.inv ≫ (r ⁻¹ᵁ W).ι)) ⁻¹ᵁ E.W := by
        rw [hjσ]; exact hTp
      rw [h1, h3, ha, ← comp_appLE_top j _ hq' hjq, appLE_top_congr hjσ hjq hTp]
      -- the reciprocal function vanishes on the marking
      have hu0 : p.app E.W E.u = 0 := by
        have h4 : E.u ∈ p.ker.ideal ⟨E.W, E.isAffine⟩ := by
          rw [E.ker]
          exact Ideal.mem_span_singleton_self _
        rw [Scheme.Hom.ker_apply] at h4
        exact h4
      have hTW : T ≤ p ⁻¹ᵁ E.W := fun t ht => hN0W ht
      have h5 : p.app E.W ≫ S.presheaf.map (homOfLE hTW).op ≫
          T.ι.appLE T ⊤ (le_of_eq (Scheme.Opens.ι_preimage_self T).symm) =
            (T.ι ≫ p).appLE E.W ⊤ hTp := by
        rw [← Category.assoc, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
        exact Scheme.Hom.appLE_comp_appLE T.ι p E.W T ⊤ hTW _
      have h6 := congrArg (fun φ => φ.hom E.u) h5
      change tp[T] (res[S, hTW] (p.app E.W E.u)) = pb[T.ι ≫ p, E.W, ⊤, hTp] E.u at h6
      rw [← h6, hu0, map_zero, map_zero]
    have haspan : a ∈ Ideal.span {res[X, hN0W] E.u} := by
      have h1 : a ∈ p.ker.ideal ⟨N0, hN0⟩ := by
        rw [Scheme.Hom.ker_apply]
        exact hap
      rw [← p.ker.map_ideal (U := ⟨N0, hN0⟩) (V := ⟨E.W, E.isAffine⟩) hN0W, E.ker,
        Ideal.map_span, Set.image_singleton] at h1
      exact h1
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp haspan
    -- pull the identity back along `σ`
    set N : X.Opens := N0 ⊓ (r ⁻¹ᵁ W).ι ''ᵁ (σ.hom ⁻¹ᵁ ((r ⁻¹ᵁ W).ι ⁻¹ᵁ N0)) with hNdef
    have hNN0 : N ≤ N0 := inf_le_left
    have hNW : N ≤ E.W := hNN0.trans hN0W
    have hNr : N ≤ r ⁻¹ᵁ W := hNN0.trans hN0r
    have hsN : p s ∈ N := by
      refine ⟨hsN0, ⟨p s, hsW⟩, ?_, rfl⟩
      change (r ⁻¹ᵁ W).ι (σ.hom ⟨p s, hsW⟩) ∈ N0
      rw [hσpt]
      exact hsN0
    have hqpt : ∀ z : N.toScheme, (r ⁻¹ᵁ W).ι (σ.hom (X.homOfLE hNr z)) ∈ N0 := by
      intro z
      obtain ⟨y, hy, hyz⟩ := z.2.2
      have h1 : y = X.homOfLE hNr z := by
        apply (r ⁻¹ᵁ W).ι.isOpenEmbedding.injective
        refine hyz.trans ?_
        change _ = (X.homOfLE hNr ≫ (r ⁻¹ᵁ W).ι) z
        rw [X.homOfLE_ι]
        rfl
      rw [← h1]
      exact hy
    have hqN0 : Set.range (X.homOfLE hNr ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι) ⊆ Set.range N0.ι := by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hqpt z
    obtain ⟨k, hk⟩ : ∃ k : N.toScheme ⟶ N0.toScheme,
        k ≫ N0.ι = X.homOfLE hNr ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι :=
      ⟨IsOpenImmersion.lift _ _ hqN0, IsOpenImmersion.lift_fac _ _ _⟩
    have hkσ : k ≫ (X.homOfLE hN0r ≫ σ.inv ≫ (r ⁻¹ᵁ W).ι) = N.ι := by
      have h1 : k ≫ X.homOfLE hN0r = X.homOfLE hNr ≫ σ.hom := by
        rw [← cancel_mono (r ⁻¹ᵁ W).ι, Category.assoc, X.homOfLE_ι, hk, Category.assoc]
      rw [← Category.assoc, h1, Category.assoc, σ.hom_inv_id_assoc, X.homOfLE_ι]
    have hqN : ⊤ ≤ (X.homOfLE hNr ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι) ⁻¹ᵁ N0 := fun z _ => hqpt z
    obtain ⟨c, hc⟩ := (opens_appLE_top_bijective N).2
      (pb[X.homOfLE hNr ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι, N0, ⊤, hqN] d)
    refine ⟨N, hNW, hsN, c, ?_⟩
    set M' := N ⊓ Um with hM'
    have hM'N : M' ≤ N := inf_le_left
    have hM'U : M' ≤ U := inf_le_inf_right Um hNr
    set q := X.homOfLE (hM'N.trans hNr) ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι with hqdef
    have hqU : X.homOfLE hM'U ≫ (X.homOfLE hUW ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι) = q := by
      rw [← Category.assoc, X.homOfLE_homOfLE]
    have hqN' : X.homOfLE hM'N ≫ (X.homOfLE hNr ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι) = q := by
      rw [← Category.assoc, X.homOfLE_homOfLE]
    have hqin0 : ⊤ ≤ q ⁻¹ᵁ N0 := by
      intro z _
      rw [← hqN']
      exact hqpt (X.homOfLE hM'N z)
    have hqinU : ⊤ ≤ q ⁻¹ᵁ U := by
      intro z _
      rw [← hqU]
      exact hU (show X.homOfLE hM'U z ∈ (⊤ : U.toScheme.Opens) from trivial)
    have hqinB : ⊤ ≤ q ⁻¹ᵁ X.basicOpen E.u := by
      intro z _
      rw [E.basic_u]
      exact ⟨hN0W (hqin0 (show z ∈ (⊤ : M'.toScheme.Opens) from trivial)),
        (hqinU (show z ∈ (⊤ : M'.toScheme.Opens) from trivial)).2⟩
    have hqinW : ⊤ ≤ q ⁻¹ᵁ E.W := hqin0.trans (q.preimage_mono hN0W)
    apply (opens_appLE_top_bijective M').1
    rw [map_mul]
    -- the three factors, pulled back to the open off the marking
    have t1 : tp[M'] (res[X, hM'U] m) = pb[q, U, ⊤, hqinU] E.h := by
      rw [← homOfLE_appLE_top hM'U, hm]
      have h1 : ⊤ ≤ (X.homOfLE hM'U ≫
          (X.homOfLE hUW ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι)) ⁻¹ᵁ U := by rw [hqU]; exact hqinU
      rw [← comp_appLE_top (X.homOfLE hM'U) _ hU h1, appLE_top_congr hqU h1 hqinU]
    have t2 : tp[M'] (res[X, inf_le_left.trans hNW] E.u) =
        pb[q, N0, ⊤, hqin0] d * pb[q, E.W, ⊤, hqinW] E.u := by
      have hNN : ⊤ ≤ (k ≫ (X.homOfLE hN0r ≫ σ.inv ≫ (r ⁻¹ᵁ W).ι)) ⁻¹ᵁ E.W := by
        rw [hkσ]
        intro z _
        exact hNW z.2
      have hNι : ⊤ ≤ N.ι ⁻¹ᵁ E.W := fun z _ => hNW z.2
      have s1 : tp[N] (res[X, hNW] E.u) = pb[k, ⊤, ⊤, le_top] (tp[N0] a) := by
        rw [ha, ← comp_appLE_top k _ hq' hNN, appLE_top_congr hkσ hNN hNι]
        have h2 : X.presheaf.map (homOfLE hNW).op ≫
            N.ι.appLE N ⊤ (le_of_eq (Scheme.Opens.ι_preimage_self N).symm) =
              N.ι.appLE E.W ⊤ hNι := Scheme.Hom.map_appLE _ _ _
        exact congrArg (fun φ => φ.hom E.u) h2
      have hkid : ∀ b : Γ(X, N0), pb[k, ⊤, ⊤, le_top] (tp[N0] b) =
          pb[X.homOfLE hNr ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι, N0, ⊤, hqN] b := by
        intro b
        have h1 : ⊤ ≤ (k ≫ N0.ι) ⁻¹ᵁ N0 := by rw [hk]; exact hqN
        rw [← comp_appLE_top k N0.ι (le_of_eq (Scheme.Opens.ι_preimage_self N0).symm) h1,
          appLE_top_congr hk h1 hqN]
      have hres : ∀ b : Γ(X, N0), pb[X.homOfLE hM'N, ⊤, ⊤, le_top]
          (pb[X.homOfLE hNr ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι, N0, ⊤, hqN] b) =
            pb[q, N0, ⊤, hqin0] b := by
        intro b
        have h1 : ⊤ ≤ (X.homOfLE hM'N ≫
            (X.homOfLE hNr ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι)) ⁻¹ᵁ N0 := by rw [hqN']; exact hqin0
        rw [← comp_appLE_top (X.homOfLE hM'N) _ hqN h1, appLE_top_congr hqN' h1 hqin0]
      have s2 : res[X, inf_le_left.trans hNW] E.u = res[X, hM'N] (res[X, hNW] E.u) :=
        (functionRestrict_restrict hM'N hNW E.u).symm
      rw [s2, ← homOfLE_appLE_top hM'N, s1, hkid, hres, ← hd, map_mul]
      congr 1
      have h4 : ⊤ ≤ q ⁻¹ᵁ N0 := hqin0
      have h5 : X.presheaf.map (homOfLE hN0W).op ≫ q.appLE N0 ⊤ h4 = q.appLE E.W ⊤ hqinW :=
        Scheme.Hom.map_appLE _ _ _
      exact congrArg (fun φ => φ.hom E.u) h5
    have t3 : tp[M'] (res[X, hM'N] c) = pb[q, N0, ⊤, hqin0] d := by
      rw [← homOfLE_appLE_top hM'N, hc]
      have h1 : ⊤ ≤ (X.homOfLE hM'N ≫
          (X.homOfLE hNr ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι)) ⁻¹ᵁ N0 := by rw [hqN']; exact hqin0
      rw [← comp_appLE_top (X.homOfLE hM'N) _ hqN h1, appLE_top_congr hqN' h1 hqin0]
    have t4 : pb[q, U, ⊤, hqinU] E.h * pb[q, E.W, ⊤, hqinW] E.u = 1 := by
      have hmul : res[X, E.basic_le] E.h * res[X, X.basicOpen_le E.u] E.u = 1 := E.mul
      have h1 := congrArg (q.appLE (X.basicOpen E.u) ⊤ hqinB) hmul
      rw [map_mul, map_one] at h1
      have h2 : X.presheaf.map (homOfLE E.basic_le).op ≫
          q.appLE (X.basicOpen E.u) ⊤ hqinB = q.appLE U ⊤ hqinU := Scheme.Hom.map_appLE _ _ _
      have h3 : X.presheaf.map (homOfLE (X.basicOpen_le E.u)).op ≫
          q.appLE (X.basicOpen E.u) ⊤ hqinB = q.appLE E.W ⊤ hqinW := Scheme.Hom.map_appLE _ _ _
      rw [show pb[q, U, ⊤, hqinU] E.h = q.appLE (X.basicOpen E.u) ⊤ hqinB
          (res[X, E.basic_le] E.h) from (congrArg (fun φ => φ.hom E.h) h2).symm,
        show pb[q, E.W, ⊤, hqinW] E.u = q.appLE (X.basicOpen E.u) ⊤ hqinB
          (res[X, X.basicOpen_le E.u] E.u) from (congrArg (fun φ => φ.hom E.u) h3).symm]
      exact h1
    rw [t1, t2, t3, mul_left_comm, t4, mul_one]
  obtain ⟨z, hz⟩ := hpole
  obtain ⟨a, b, hab⟩ := E.exists_eq_linear hW hUm hr m z hz
  refine ⟨hU, a, b, ?_⟩
  rw [← hm, hab, map_add, map_mul]

end WeakPoleData

namespace PoleData

variable {S Y X : Scheme.{u}} {r : X ⟶ Y} {p : S ⟶ X} {Um : X.Opens} {V : Y.Opens}

/-- Compatibility wrapper for the original pole-chart API. -/
theorem exists_eq_linear [IsClosedImmersion p] [IsClosedImmersion (p ≫ r)]
    (D : PoleData r p Um V) (hV : IsAffineOpen V) (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p)
    (hr : ∀ W : Y.Opens, IsIso (r.app W)) (m : Γ(X, r ⁻¹ᵁ V ⊓ Um)) (z : Γ(X, D.W))
    (hz : res[X, D.basic_le] m * res[X, X.basicOpen_le D.u] D.u =
      res[X, X.basicOpen_le D.u] z) :
    ∃ a b : Γ(Y, V), m = pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a * D.h +
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] b :=
  WeakPoleData.exists_eq_linear D.toWeakPoleData hV hUm hr m z hz

/-- Compatibility wrapper for the original pole-chart API. -/
theorem eq_of_restrict_eq (D : PoleData r p Um V) {T : X.Opens} (hT : T ≤ D.W)
    (a b : Γ(X, T)) (hab : res[X, (inf_le_left : T ⊓ Um ≤ T)] a =
      res[X, (inf_le_left : T ⊓ Um ≤ T)] b) : a = b :=
  WeakPoleData.eq_of_restrict_eq D.toWeakPoleData hT a b hab

/-- Compatibility wrapper for the original pole-chart API. -/
theorem exists_mul_u_of_locally (D : PoleData r p Um V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (m : Γ(X, r ⁻¹ᵁ V ⊓ Um))
    (h : ∀ s : S, p s ∈ D.W → ∃ (N : X.Opens) (hN : N ≤ D.W), p s ∈ N ∧ ∃ c : Γ(X, N),
      res[X, (inf_le_inf_right Um (hN.trans D.le) : N ⊓ Um ≤ r ⁻¹ᵁ V ⊓ Um)] m *
          res[X, (inf_le_left.trans hN : N ⊓ Um ≤ D.W)] D.u =
        res[X, (inf_le_left : N ⊓ Um ≤ N)] c) :
    ∃ z : Γ(X, D.W), res[X, D.basic_le] m * res[X, X.basicOpen_le D.u] D.u =
      res[X, X.basicOpen_le D.u] z :=
  WeakPoleData.exists_mul_u_of_locally D.toWeakPoleData hUm m h

/-- Compatibility wrapper for the original pole-chart API. -/
theorem exists_pullback_eq_linear {W : Y.Opens} [IsClosedImmersion p]
    [IsClosedImmersion (p ≫ r)] (E : PoleData r p Um W) (hW : IsAffineOpen W)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hr : ∀ O : Y.Opens, IsIso (r.app O))
    (σ : (r ⁻¹ᵁ W).toScheme ≅ (r ⁻¹ᵁ W).toScheme) (hσ : σ.hom ≫ (r ∣_ W) = (r ∣_ W))
    (hσp : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
      a ≫ (r ⁻¹ᵁ W).ι = z ≫ p → a ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι = z ≫ p) :
    ∃ (hU : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ W ⊓ Um ≤ r ⁻¹ᵁ W) ≫ σ.hom ≫
      (r ⁻¹ᵁ W).ι) ⁻¹ᵁ (r ⁻¹ᵁ W ⊓ Um)) (a b : Γ(Y, W)),
      pb[X.homOfLE inf_le_left ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι, r ⁻¹ᵁ W ⊓ Um, ⊤, hU] E.h =
        tp[r ⁻¹ᵁ W ⊓ Um] (pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] a * E.h +
          pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] b) :=
  WeakPoleData.exists_pullback_eq_linear E.toWeakPoleData hW hUm hr σ hσ hσp

/-- **The pole function pulled back along an automorphism.** An automorphism over the target of
the preimage of `W` which fixes the marking keeps off the marking, pulls the pole function back
to a linear function of it, and preserves the linear relations of the pole function. -/
theorem exists_pullback_h_eq_linear {W : Y.Opens} [IsClosedImmersion p]
    [IsClosedImmersion (p ≫ r)] [IsAffineHom (Um.ι ≫ r)] (E : PoleData r p Um W)
    (hW : IsAffineOpen W) (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p)
    (hr : ∀ O : Y.Opens, IsIso (r.app O))
    (σ : (r ⁻¹ᵁ W).toScheme ≅ (r ⁻¹ᵁ W).toScheme) (hσ : σ.hom ≫ (r ∣_ W) = (r ∣_ W))
    (hσp : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
      a ≫ (r ⁻¹ᵁ W).ι = z ≫ p → a ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι = z ≫ p) :
    ∃ hU : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ W ⊓ Um ≤ r ⁻¹ᵁ W) ≫
        σ.hom ≫ (r ⁻¹ᵁ W).ι) ⁻¹ᵁ (r ⁻¹ᵁ W ⊓ Um),
      ∃ a b : Γ(Y, W),
        pb[X.homOfLE (inf_le_left : r ⁻¹ᵁ W ⊓ Um ≤ r ⁻¹ᵁ W) ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι,
            r ⁻¹ᵁ W ⊓ Um, ⊤, hU] E.h =
          tp[r ⁻¹ᵁ W ⊓ Um] (pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] a * E.h +
            pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] b) ∧
        ∀ f c : Γ(Y, W), pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] f * E.h =
            pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] c →
          pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] f *
              (pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] a * E.h +
                pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] b) =
            pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] c := by
  obtain ⟨hU, a, b, hpull⟩ := E.exists_pullback_eq_linear hW hUm hr σ hσ hσp
  set U := r ⁻¹ᵁ W ⊓ Um with hUdef
  have hUW : U ≤ r ⁻¹ᵁ W := inf_le_left
  obtain ⟨m, hab⟩ : ∃ m, m = pb[r, W, U, inf_le_left] a * E.h +
      pb[r, W, U, inf_le_left] b := ⟨_, rfl⟩
  have hm : tp[U] m = pb[X.homOfLE hUW ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι, U, ⊤, hU] E.h := by
    rw [hab]
    exact hpull.symm
  have hover : (X.homOfLE hUW ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι) ≫ r = U.ι ≫ r := by
    have h0 : σ.hom ≫ (r ⁻¹ᵁ W).ι ≫ r = (r ⁻¹ᵁ W).ι ≫ r := by
      rw [← morphismRestrict_ι, ← Category.assoc, hσ]
    rw [Category.assoc, Category.assoc, h0, ← Category.assoc, X.homOfLE_ι]
  have hfun : ∀ a : Γ(Y, W), pb[X.homOfLE hUW ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι, U, ⊤, hU]
      (pb[r, W, U, inf_le_left] a) = tp[U] (pb[r, W, U, inf_le_left] a) := by
    intro a
    have hT : ⊤ ≤ (U.ι ≫ r) ⁻¹ᵁ W := fun z _ => z.2.1
    have key : ∀ (q : U.toScheme ⟶ X) (hq : ⊤ ≤ q ⁻¹ᵁ U) (_ : q ≫ r = U.ι ≫ r),
        pb[q, U, ⊤, hq] (pb[r, W, U, inf_le_left] a) = pb[U.ι ≫ r, W, ⊤, hT] a := by
      intro q hq e
      have hq' : ⊤ ≤ (q ≫ r) ⁻¹ᵁ W := by rw [e]; exact hT
      have h1 : r.appLE W U inf_le_left ≫ q.appLE U ⊤ hq = (q ≫ r).appLE W ⊤ hq' :=
        Scheme.Hom.appLE_comp_appLE q r W U ⊤ inf_le_left hq
      exact (congrArg (fun φ => φ.hom a) h1).trans
        (congrArg (fun φ => φ.hom a) (appLE_top_congr e hq' hT))
    rw [key _ hU hover, key U.ι (le_of_eq (Scheme.Opens.ι_preimage_self U).symm) rfl]
  refine ⟨hU, a, b, hpull, ?_⟩
  intro f c hfc
  rw [← hab]
  apply (opens_appLE_top_bijective U).1
  rw [map_mul, hm, ← hfun f, ← map_mul, hfc, hfun]

/-- An automorphism over the target of the preimage of `W` which fixes the marking and pulls the
pole function back to itself is the identity. -/
theorem hom_eq_id_of_pullback_h_eq {W : Y.Opens} [IsClosedImmersion p]
    [IsClosedImmersion (p ≫ r)] [IsAffineHom (Um.ι ≫ r)] (E : PoleData r p Um W)
    (hW : IsAffineOpen W) (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p)
    (hr : ∀ O : Y.Opens, IsIso (r.app O))
    (σ : (r ⁻¹ᵁ W).toScheme ≅ (r ⁻¹ᵁ W).toScheme) (hσ : σ.hom ≫ (r ∣_ W) = (r ∣_ W))
    (hσp : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
      a ≫ (r ⁻¹ᵁ W).ι = z ≫ p → a ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι = z ≫ p)
    (hU : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ W ⊓ Um ≤ r ⁻¹ᵁ W) ≫
        σ.hom ≫ (r ⁻¹ᵁ W).ι) ⁻¹ᵁ (r ⁻¹ᵁ W ⊓ Um))
    (hh : pb[X.homOfLE (inf_le_left : r ⁻¹ᵁ W ⊓ Um ≤ r ⁻¹ᵁ W) ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι,
        r ⁻¹ᵁ W ⊓ Um, ⊤, hU] E.h = tp[r ⁻¹ᵁ W ⊓ Um] E.h) :
    σ.hom = 𝟙 _ := by
  have huniq : σ.hom ≫ (r ⁻¹ᵁ W).ι = (r ⁻¹ᵁ W).ι := by
    apply E.hom_unique_of_same_relations E hW hUm hUm hr rfl
    · rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, hσ, morphismRestrict_ι]
    · rfl
    · exact hσp
    · intro Z z α hα
      exact hα
    · exact ⟨hU, hh⟩
    · have hid : X.homOfLE (inf_le_left : r ⁻¹ᵁ W ⊓ Um ≤ r ⁻¹ᵁ W) ≫ (r ⁻¹ᵁ W).ι =
          (r ⁻¹ᵁ W ⊓ Um).ι := X.homOfLE_ι _
      have h1 : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ W ⊓ Um ≤ r ⁻¹ᵁ W) ≫
          (r ⁻¹ᵁ W).ι) ⁻¹ᵁ (r ⁻¹ᵁ W ⊓ Um) := by
        rw [hid]
        exact le_of_eq (Scheme.Opens.ι_preimage_self _).symm
      exact ⟨h1, congrArg (fun φ => φ E.h)
        (congrArg CommRingCat.Hom.hom (appLE_top_congr hid h1 _))⟩
  rw [← cancel_mono (r ⁻¹ᵁ W).ι, Category.id_comp]
  exact huniq

/-- **Uniqueness in the mark case.** An automorphism over the target of the preimage of `W`
which fixes the first marking and a second marking on the zero locus of the pole function is
the identity, when some linear relation has an invertible coefficient. -/
theorem hom_eq_id_of_mark {W : Y.Opens} [IsClosedImmersion p] [IsClosedImmersion (p ≫ r)]
    [IsAffineHom (Um.ι ≫ r)] (E : PoleData r p Um W) (hW : IsAffineOpen W)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hr : ∀ O : Y.Opens, IsIso (r.app O))
    (x : S ⟶ X) (hxUm : ∀ s, x s ∈ Um)
    (hx : ∀ e : (x ≫ r) ⁻¹ᵁ W ≤ x ⁻¹ᵁ (r ⁻¹ᵁ W ⊓ Um),
      x.appLE (r ⁻¹ᵁ W ⊓ Um) ((x ≫ r) ⁻¹ᵁ W) e E.h = 0)
    [IsClosedImmersion (x ≫ r)]
    (g : Γ(Y, W)) (hg : (x ≫ r).ker.ideal ⟨W, hW⟩ = Ideal.span {g})
    (hreg : g ∈ nonZeroDivisors Γ(Y, W))
    (f w : Γ(Y, W)) (hw : IsUnit w)
    (hrel : pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] f * E.h =
      pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] (w * g))
    (σ : (r ⁻¹ᵁ W).toScheme ≅ (r ⁻¹ᵁ W).toScheme) (hσ : σ.hom ≫ (r ∣_ W) = (r ∣_ W))
    (hσp : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
      a ≫ (r ⁻¹ᵁ W).ι = z ≫ p → a ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι = z ≫ p)
    (hσx : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
      a ≫ (r ⁻¹ᵁ W).ι = z ≫ x → a ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι = z ≫ x) :
    σ.hom = 𝟙 _ := by
  obtain ⟨hU, a, b, hpull, htrans⟩ := E.exists_pullback_h_eq_linear hW hUm hr σ hσ hσp
  set U := r ⁻¹ᵁ W ⊓ Um with hUdef
  have hUW : U ≤ r ⁻¹ᵁ W := inf_le_left
  obtain ⟨m, hab⟩ : ∃ m, m = pb[r, W, U, inf_le_left] a * E.h +
      pb[r, W, U, inf_le_left] b := ⟨_, rfl⟩
  have hm : tp[U] m = pb[X.homOfLE hUW ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι, U, ⊤, hU] E.h := by
    rw [hab]
    exact hpull.symm
  have hmrel : pb[r, W, U, inf_le_left] f * m = pb[r, W, U, inf_le_left] (w * g) := by
    rw [hab]
    exact htrans f (w * g) hrel
  -- and vanishes on the second marking
  have hmx : ∀ e : (x ≫ r) ⁻¹ᵁ W ≤ x ⁻¹ᵁ U, x.appLE U ((x ≫ r) ⁻¹ᵁ W) e m = 0 := by
    intro e
    set T := (x ≫ r) ⁻¹ᵁ W with hTdef
    have hxr : Set.range (T.ι ≫ x) ⊆ Set.range U.ι := by
      rintro _ ⟨t, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact e t.2
    obtain ⟨j, hj⟩ : ∃ j : T.toScheme ⟶ U.toScheme, j ≫ U.ι = T.ι ≫ x :=
      ⟨IsOpenImmersion.lift _ _ hxr, IsOpenImmersion.lift_fac _ _ _⟩
    have hjσ : j ≫ (X.homOfLE hUW ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι) = T.ι ≫ x := by
      rw [← Category.assoc]
      apply hσx
      rw [Category.assoc, X.homOfLE_ι, hj]
    apply (opens_appLE_top_bijective T).1
    rw [map_zero]
    have hTx : ⊤ ≤ (T.ι ≫ x) ⁻¹ᵁ U := fun t _ => e t.2
    have h1 : tp[T] (x.appLE U T e m) = pb[T.ι ≫ x, U, ⊤, hTx] m := by
      have h2 : x.appLE U T e ≫ T.ι.appLE T ⊤
          (le_of_eq (Scheme.Opens.ι_preimage_self T).symm) = (T.ι ≫ x).appLE U ⊤ hTx :=
        Scheme.Hom.appLE_comp_appLE T.ι x U T ⊤ e _
      exact congrArg (fun φ => φ.hom m) h2
    have hjU : ⊤ ≤ (j ≫ U.ι) ⁻¹ᵁ U := by rw [hj]; exact hTx
    have h3 : pb[T.ι ≫ x, U, ⊤, hTx] m = pb[j, ⊤, ⊤, le_top] (tp[U] m) := by
      rw [← comp_appLE_top j U.ι (le_of_eq (Scheme.Opens.ι_preimage_self U).symm) hjU,
        appLE_top_congr hj hjU hTx]
    have hjq : ⊤ ≤ (j ≫ (X.homOfLE hUW ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι)) ⁻¹ᵁ U := by
      rw [hjσ]; exact hTx
    have h4 : (x.appLE U T e) E.h = 0 := hx e
    have h5 : tp[T] (x.appLE U T e E.h) = pb[T.ι ≫ x, U, ⊤, hTx] E.h := by
      have h2 : x.appLE U T e ≫ T.ι.appLE T ⊤
          (le_of_eq (Scheme.Opens.ι_preimage_self T).symm) = (T.ι ≫ x).appLE U ⊤ hTx :=
        Scheme.Hom.appLE_comp_appLE T.ι x U T ⊤ e _
      exact congrArg (fun φ => φ.hom E.h) h2
    rw [h1, h3, hm, ← comp_appLE_top j _ hU hjq, appLE_top_congr hjσ hjq hTx, ← h5, h4,
      map_zero]
  -- the relation and the second marking force `a = 1` and `b = 0`
  have hinj : ∀ a b : Γ(Y, W), pb[r, W, U, inf_le_left] a = pb[r, W, U, inf_le_left] b →
      a = b := fun a b h =>
    sub_eq_zero.mp (E.eq_zero_of_appLE_eq_zero hr _ (by rw [map_sub, h, sub_self]))
  have e1 : a * (w * g) + b * f = w * g := hinj _ _ (by
    rw [map_add, map_mul (pb[r, W, U, inf_le_left]) a, map_mul (pb[r, W, U, inf_le_left]) b]
    refine Eq.trans (b := pb[r, W, U, inf_le_left] f * m) ?_ hmrel
    rw [← hrel, hab]
    ring)
  have hb : b ∈ Ideal.span {g} := by
    have e : (x ≫ r) ⁻¹ᵁ W ≤ x ⁻¹ᵁ U := fun s hs => ⟨hs, hxUm s⟩
    have h1 : b ∈ (x ≫ r).ker.ideal ⟨W, hW⟩ := by
      rw [Scheme.Hom.ker_apply]
      have key : ∀ d : Γ(Y, W), x.appLE U ((x ≫ r) ⁻¹ᵁ W) e
          (pb[r, W, U, inf_le_left] d) = (x ≫ r).app W d := by
        intro d
        have h2 : r.appLE W U inf_le_left ≫ x.appLE U ((x ≫ r) ⁻¹ᵁ W) e = (x ≫ r).app W := by
          rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
        exact congrArg (fun φ => φ.hom d) h2
      have h3 := hmx e
      rw [hab, map_add, map_mul, key, key, hx e, mul_zero, zero_add] at h3
      exact h3
    rwa [hg] at h1
  obtain ⟨β, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have e2 : (a - 1) * w + β * f = 0 :=
    mem_nonZeroDivisors_iff_right.mp hreg _ (by linear_combination e1)
  have hmh : m = E.h := by
    obtain ⟨v, hv⟩ := hw.exists_left_inv
    have e3 : a - 1 = -(β * f * v) := by linear_combination v * e2 - (a - 1) * hv
    have e4 : a = 1 - β * f * v := by linear_combination e3
    have hv' : pb[r, W, U, inf_le_left] v * pb[r, W, U, inf_le_left] w = 1 := by
      rw [← map_mul, hv, map_one]
    rw [hab, e4]
    rw [map_mul] at hrel
    rw [map_sub, map_one, map_mul, map_mul, map_mul]
    linear_combination (-(pb[r, W, U, inf_le_left] β * pb[r, W, U, inf_le_left] v)) * hrel -
      (pb[r, W, U, inf_le_left] β * pb[r, W, U, inf_le_left] g) * hv'
  -- hence `σ` is the identity
  refine E.hom_eq_id_of_pullback_h_eq hW hUm hr σ hσ hσp hU ?_
  change pb[X.homOfLE hUW ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι, U, ⊤, hU] E.h = tp[U] E.h
  rw [← hm, hmh]

end PoleData

end HodgeAtoms
