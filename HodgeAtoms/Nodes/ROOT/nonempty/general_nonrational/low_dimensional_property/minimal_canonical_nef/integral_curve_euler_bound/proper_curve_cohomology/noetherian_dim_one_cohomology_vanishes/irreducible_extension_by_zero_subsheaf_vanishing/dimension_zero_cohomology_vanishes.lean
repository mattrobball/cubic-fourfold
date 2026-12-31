module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.NoetherianSpace
public import Other.AlgebraicTopology.Sheaf.FlasqueGlobalSections

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

/-- A Noetherian space `S` of Krull dimension at most `0` (no strict inclusion of irreducible
closed subsets; `S` may be empty). Every sheaf of abelian groups on it is flasque, so its sheaf
cohomology `H^q(S, F)` vanishes for every `q ≥ 1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing.dimension_zero_cohomology_vanishes"]
theorem HodgeAtoms.dimension_zero_cohomology_vanishes (S : TopCat.{u}) [NoetherianSpace S]
    (hdim : ∀ Z₀ Z₁ : Set S, IsIrreducible Z₀ → IsClosed Z₀ → IsIrreducible Z₁ → IsClosed Z₁ →
      ¬ Z₀ ⊂ Z₁)
    (F : TopCat.Sheaf AddCommGrpCat.{u} S) :
    F.IsFlasque ∧ ∀ q : ℕ, 1 ≤ q → Subsingleton (CategoryTheory.Sheaf.H F q) := by
  -- every open set is closed
  have hopen_closed : ∀ {U : Set ↑S}, IsOpen U → IsClosed U := by
    intro U hU
    obtain ⟨T, hTfin, hTcl, hTirr, hTeq⟩ :=
      NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_closure (s := U))
    -- the components of `closure U` that meet `U` already cover `closure U`
    set T' : Set (Set ↑S) := {Z ∈ T | (Z ∩ U).Nonempty} with hT'
    have hT'fin : T'.Finite := hTfin.subset (fun Z hZ => hZ.1)
    have hT'cl : IsClosed (⋃₀ T') := hT'fin.isClosed_sUnion (fun Z hZ => hTcl Z hZ.1)
    have hUsub : U ⊆ ⋃₀ T' := by
      intro x hx
      have hx' : x ∈ ⋃₀ T := hTeq ▸ subset_closure hx
      obtain ⟨Z, hZT, hxZ⟩ := hx'
      exact ⟨Z, ⟨hZT, x, hxZ, hx⟩, hxZ⟩
    refine closure_subset_iff_isClosed.mp ?_
    intro y hy
    obtain ⟨Z, ⟨hZT, x, hxZ, hxU⟩, hyZ⟩ := closure_minimal hUsub hT'cl hy
    have hZirr := hTirr Z hZT
    have hZcl := hTcl Z hZT
    -- `closure {z}` is an irreducible closed subset of `Z`, hence equal to `Z`
    have hcl : ∀ z ∈ Z, closure ({z} : Set ↑S) = Z := by
      intro z hz
      have hsub : closure ({z} : Set ↑S) ⊆ Z := closure_minimal (by simpa using hz) hZcl
      by_contra hne
      exact hdim _ _ isIrreducible_singleton.closure isClosed_closure hZirr hZcl
        (lt_of_le_of_ne hsub hne)
    have hyx : y ⤳ x := specializes_iff_mem_closure.mpr (by rw [hcl y hyZ]; exact hxZ)
    exact hyx.mem_open hU hxU
  -- hence every sheaf is flasque: extend a section by zero on the open set `V \ W`
  have hF : F.IsFlasque := by
    have hclosed : ∀ U : Opens S, IsClosed (U : Set S) := fun U => hopen_closed U.isOpen
    refine ⟨fun {V W} i => ?_⟩
    rw [AddCommGrpCat.epi_iff_surjective]
    have hle : W.unop ≤ V.unop := i.unop.le
    -- the sections over the empty open set are unique
    have hbot : ∀ X : Opens S, X = ⊥ → ∀ a b : F.obj.obj (op X), a = b := by
      rintro X rfl
      obtain ⟨s, -, hs⟩ := TopCat.Sheaf.existsUnique_gluing' F
        (fun e : PEmpty.{u + 1} => (⊥ : Opens S))
        ⊥ (fun e => e.elim) bot_le (fun e => e.elim) (fun e => e.elim)
      intro a b
      exact (hs a (fun e => e.elim)).trans (hs b (fun e => e.elim)).symm
    intro s
    -- `W' = V \ W` is open
    let W' : Opens S := V.unop ⊓ ⟨(W.unop : Set S)ᶜ, (hclosed W.unop).isOpen_compl⟩
    let U : Fin 2 → Opens S := ![W.unop, W']
    have hcover : V.unop ≤ iSup U := by
      intro x hx
      by_cases hxW : x ∈ W.unop
      · exact Opens.mem_iSup.mpr ⟨0, hxW⟩
      · exact Opens.mem_iSup.mpr ⟨1, hx, hxW⟩
    let sf : ∀ i : Fin 2, F.obj.obj (op (U i)) := fun i =>
      match i with
      | 0 => s
      | 1 => 0
    have hcompat : TopCat.Presheaf.IsCompatible F.obj U sf := by
      intro i j
      have hdisj : ∀ i j : Fin 2, i ≠ j → U i ⊓ U j = ⊥ := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd rfl hij
          | (refine eq_bot_iff.mpr fun x hx => ?_
             obtain ⟨h1, h2⟩ := hx
             simp [U, W'] at h1 h2
             tauto)
      by_cases hij : i = j
      · subst hij; rfl
      · have h := hdisj i j hij
        exact hbot _ h _ _
    have hUV : ∀ i : Fin 2, U i ⟶ V.unop := fun i =>
      homOfLE (by
        fin_cases i
        · exact hle
        · exact inf_le_left)
    obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' F U V.unop hUV hcover sf hcompat
    refine ⟨t, ?_⟩
    have h0 := ht 0
    have : i = (hUV 0).op := Subsingleton.elim _ _
    rw [this]
    exact h0
  refine ⟨hF, fun q hq => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hq
  exact TopCat.Sheaf.IsFlasque.subsingleton_cohomology_succ F n
