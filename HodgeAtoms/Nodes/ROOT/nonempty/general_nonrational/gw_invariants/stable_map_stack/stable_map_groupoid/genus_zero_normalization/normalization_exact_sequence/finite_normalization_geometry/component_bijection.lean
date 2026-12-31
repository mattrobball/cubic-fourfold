module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection"]
theorem normalization_component_bijection
    (k : Type u) [Field k] (D : Scheme)
    (rho : D ⟶ Spec (CommRingCat.of k)) [IsReduced D]
    [LocallyOfFiniteType rho] [QuasiCompact rho] :
    let I := {Z : Set D // Z ∈ irreducibleComponents D}
    let eta (Z : I) := IsIrreducible.genericPoint Z.property.1
    let S := ∐ fun Z : I => Spec (D.residueField (eta Z))
    let g := CategoryTheory.Limits.Sigma.desc (fun Z : I => D.fromSpecResidueField (eta Z))
    letI : IsNoetherian D := {
      __ := LocallyOfFiniteType.isLocallyNoetherian rho
      __ := QuasiCompact.compactSpace_of_compactSpace rho }
    letI : Finite I := finite_irreducibleComponents_of_isNoetherian (X := D)
    letI : IsAffine S := by infer_instance
    letI : TopologicalSpace.NoetherianSpace
        (Spec (CommRingCat.of (∀ Z : I, D.residueField (eta Z)))) := by infer_instance
    letI : TopologicalSpace.NoetherianSpace S :=
      (TopologicalSpace.noetherianSpace_iff_of_homeomorph
        (Scheme.Hom.homeomorph (AlgebraicGeometry.sigmaSpec
          (fun Z : I => D.residueField (eta Z))))).mpr inferInstance
    letI : QuasiCompact g := quasiCompact_of_noetherianSpace_source g
    letI : QuasiSeparatedSpace S := quasiSeparatedSpace_of_isAffine S
    letI : QuasiSeparated g := QuasiSeparated.of_quasiSeparatedSpace g
    let N := Scheme.Hom.normalization g
    let nu := Scheme.Hom.fromNormalization g
    Set.BijOn (fun Z : Set N => closure (nu '' Z))
      (irreducibleComponents N) (irreducibleComponents D) := by
  set_option linter.style.haveILetI false in
  classical
  extract_lets I eta S g N nu
  -- Same instance proofs as in the statement, so `N` and `nu` match the normalization API.
  letI : IsNoetherian D := {
    __ := LocallyOfFiniteType.isLocallyNoetherian rho
    __ := QuasiCompact.compactSpace_of_compactSpace rho }
  letI : Finite I := finite_irreducibleComponents_of_isNoetherian (X := D)
  letI : IsAffine S := by infer_instance
  letI : TopologicalSpace.NoetherianSpace
      (Spec (CommRingCat.of (∀ Z : I, D.residueField (eta Z)))) := by infer_instance
  letI : TopologicalSpace.NoetherianSpace S :=
    (TopologicalSpace.noetherianSpace_iff_of_homeomorph
      (Scheme.Hom.homeomorph (AlgebraicGeometry.sigmaSpec
        (fun Z : I => D.residueField (eta Z))))).mpr inferInstance
  letI : QuasiCompact g := quasiCompact_of_noetherianSpace_source g
  letI : QuasiSeparatedSpace S := quasiSeparatedSpace_of_isAffine S
  letI : QuasiSeparated g := QuasiSeparated.of_quasiSeparatedSpace g
  -- One point of `S` for each component of `D`, sent by `g` to that component's generic point.
  let s : I → S := fun Z =>
    Sigma.ι (fun Z : I => Spec (D.residueField (eta Z))) Z (IsLocalRing.closedPoint _)
  have hs_all (p : S) : ∃ Z, p = s Z := by
    obtain ⟨⟨Z, t⟩, ht⟩ :=
      (AlgebraicGeometry.sigmaMk (fun Z : I => Spec (D.residueField (eta Z)))).surjective p
    have ht' : t = IsLocalRing.closedPoint _ := Subsingleton.elim _ _
    subst ht'
    refine ⟨Z, ?_⟩
    dsimp only [s]
    rw [← ht]
    exact AlgebraicGeometry.sigmaMk_mk (fun Z : I => Spec (D.residueField (eta Z))) Z _
  have hs_eta (Z : I) : g (s Z) = eta Z := by
    let pt : Spec (D.residueField (eta Z)) := IsLocalRing.closedPoint _
    let z := Sigma.ι (fun Z : I => Spec (D.residueField (eta Z))) Z pt
    have hz : s Z = z := rfl
    simp only [hz, z, g, ← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
    exact D.fromSpecResidueField_apply (eta Z) pt
  -- Their images in the normalization are generic points of the components of `N`.
  let x : I → N := fun Z => g.toNormalization (s Z)
  have hx_eta (Z : I) : nu (x Z) = eta Z := by
    have hxZ : x Z = g.toNormalization (s Z) := rfl
    rw [hxZ, ← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
    exact hs_eta Z
  let C : I → Set N := fun Z => closure {x Z}
  have hclosure_eta (Z : I) : closure {(eta Z : D)} = Z.1 :=
    (Z.property.1).closure_genericPoint (isClosed_of_mem_irreducibleComponents _ Z.property)
  have hψ (Z : I) : closure (nu '' C Z) = Z.1 := by
    have hgen : IsGenericPoint (x Z) (C Z) := by
      simpa [C] using isGenericPoint_closure (x := x Z)
    rw [← (hgen.image nu.continuous).def, hx_eta, hclosure_eta]
  -- `toNormalization` is dominant and `S` is a finite set of points, so `N` is the union of the `C Z`.
  have hcover : ⋃ Z, C Z = Set.univ := by
    have hrange : Set.range (⇑g.toNormalization) = Set.range x := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        obtain ⟨Z, rfl⟩ := hs_all q
        exact ⟨Z, rfl⟩
      · rintro ⟨Z, rfl⟩
        exact ⟨s Z, rfl⟩
    have hcl : closure (Set.range x) = Set.univ := by
      rw [← hrange]
      exact g.toNormalization.denseRange.closure_range
    have : Set.range x = ⋃ Z, ({x Z} : Set N) := by
      ext p
      simp [Set.mem_range]
    rw [this, closure_iUnion_of_finite] at hcl
    simpa [C] using hcl
  have hmem {W : Set N} (hW : IsIrreducible W) (hWU : W ⊆ ⋃ Z, C Z) : ∃ Z, W ⊆ C Z := by
    let t := (Set.finite_range C).toFinset
    have hcl : ∀ z ∈ t, IsClosed z := by
      intro z hz
      rw [Set.Finite.mem_toFinset] at hz
      obtain ⟨Z, rfl⟩ := hz
      exact isClosed_closure
    have hsub : W ⊆ ⋃₀ (t : Set (Set N)) := by
      rwa [Set.Finite.coe_toFinset, Set.sUnion_range]
    obtain ⟨z, hz, hWz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hW) t hcl hsub
    rw [Set.Finite.mem_toFinset] at hz
    obtain ⟨Z, rfl⟩ := hz
    exact ⟨Z, hWz⟩
  have hcomp_eq (W : Set N) (hW : W ∈ irreducibleComponents N) : ∃ Z, W = C Z := by
    have hWU : W ⊆ ⋃ Z, C Z := by
      rw [hcover]
      exact Set.subset_univ W
    obtain ⟨Z, hWZ⟩ := hmem hW.1 hWU
    have hCW : C Z ⊆ W := hW.2 (isIrreducible_singleton.closure) hWZ
    exact ⟨Z, le_antisymm hWZ hCW⟩
  have hC_mem (Z : I) : C Z ∈ irreducibleComponents N := by
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro W hW hCW
    have hWU : W ⊆ ⋃ Z', C Z' := by
      rw [hcover]
      exact Set.subset_univ W
    obtain ⟨Z', hWZ'⟩ := hmem hW hWU
    have hCsub : C Z ⊆ C Z' := hCW.trans hWZ'
    have hx : x Z ∈ C Z' := hCsub (subset_closure (Set.mem_singleton _))
    have hsp : x Z' ⤳ x Z := specializes_iff_mem_closure.mpr hx
    have hspD : eta Z' ⤳ eta Z := by
      simpa [hx_eta] using hsp.map nu.continuous
    have hcomp : Z.1 ⊆ Z'.1 := by
      rw [← hclosure_eta Z, ← hclosure_eta Z']
      exact (isClosed_closure (s := {eta Z'})).closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hspD))
    have heq : Z.1 = Z'.1 := le_antisymm hcomp (Z.property.2 Z'.property.1 hcomp)
    have hZZ : Z = Z' := Subtype.ext heq
    subst hZZ
    exact hWZ'
  refine Set.BijOn.mk ?_ ?_ ?_
  · intro W hW
    obtain ⟨Z, rfl⟩ := hcomp_eq W hW
    simp [hψ Z]
  · intro W₁ hW₁ W₂ hW₂ heq
    obtain ⟨Z₁, rfl⟩ := hcomp_eq W₁ hW₁
    obtain ⟨Z₂, rfl⟩ := hcomp_eq W₂ hW₂
    have hZ : Z₁.1 = Z₂.1 := by
      rw [← hψ Z₁, ← hψ Z₂]
      exact heq
    have : Z₁ = Z₂ := Subtype.ext hZ
    subst this
    rfl
  · intro Z hZ
    refine ⟨C ⟨Z, hZ⟩, hC_mem ⟨Z, hZ⟩, ?_⟩
    simpa using hψ ⟨Z, hZ⟩
