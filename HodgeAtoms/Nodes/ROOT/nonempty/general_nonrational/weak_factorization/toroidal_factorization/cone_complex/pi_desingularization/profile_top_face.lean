module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_order_public.IsCellFace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.one_sided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.link_multiplicity.index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cell_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.hull_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_pi_profile_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.omitted_face_multiplicity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.pi_multiplicity_eq_one_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.piece_count
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.profile_of_relation
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Faces of the largest multiplicity and the first entry of the profile

The first entry of the `π`-multiplicity profile of a cone of a cobordism is the largest
`π`-multiplicity of its independent faces, and it is reached. A cobordism which is not
`π`-nonsingular has a profile with first entry larger than one.
-/

public section

namespace HodgeAtoms

universe u

open TauCeti.Toric

/-- An independent cone is on one side of every cone. -/
theorem isOneSided_of_not_isPiDependent {E : Type*} [AddCommGroup E] [Module ℝ E]
    {η τ : PointedCone ℝ (E × ℝ)} (h : ¬ IsPiDependent η) : IsOneSided η τ := by
  by_contra hcon
  obtain ⟨m, g, s, hg, hη, hs, ⟨k, -, hk⟩, -⟩ := exists_of_not_isOneSided hcon
  have h0 := hs
  refine h (isPiDependent_iff.2 fun hinj => ?_)
  -- the positive and the negative part have the same projection
  have hmem : ∀ c : Fin m → ℝ, (∀ k, 0 ≤ c k) → ∑ k, c k • g k ∈ η := fun c hc => by
    rw [hη]
    exact Submodule.sum_mem _ fun k _ =>
      PointedCone.smul_mem _ (hc k) (PointedCone.subset_hull ⟨k, rfl⟩)
  have hsplit : ∑ k, max (s k) 0 • g k = ∑ k, max (-s k) 0 • g k + (0, 1) := by
    rw [← h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul]
    congr 1
    rcases le_total 0 (s k) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), zero_add]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), neg_add_cancel]
  have h1 := hinj (hmem _ fun k => le_max_right (s k) 0) (hmem _ fun k => le_max_right (-s k) 0)
    (by rw [hsplit, Prod.fst_add, add_zero])
  have h2 := congrArg Prod.snd (hsplit.symm.trans h1)
  rw [Prod.snd_add] at h2
  exact one_ne_zero (add_eq_left.1 h2)

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism} {c : K.Cell}

/-- A cone inside an independent cone is independent. -/
theorem not_isPiDependent_of_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {σ τ : PointedCone ℝ (E × ℝ)} (h : ¬ IsPiDependent τ) (hle : σ ≤ τ) : ¬ IsPiDependent σ := by
  rw [isPiDependent_iff, not_not] at h ⊢
  exact h.mono hle

/-- The generators of a dependent cone satisfy a nontrivial relation. -/
theorem exists_relation_of_isPiDependent {ι : Type*} [Fintype ι]
    {η : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hd : IsPiDependent η)
    {g : ι → (K.rays c → ℝ) × ℝ} {n : ι → K.rays c → ℤ} {β : ι → ℝ}
    (hg : LinearIndependent ℝ g) (hηg : η = PointedCone.hull ℝ (Set.range g))
    (hβ : ∀ k, 0 < β k) (hgn : ∀ k, K.cellLattice c (n k) = β k • (g k).1) :
    ∃ r : ι → ℝ, r ≠ 0 ∧ ∑ k, r k • K.cellLattice c (n k) = 0 := by
  rw [hηg, ← Set.image_univ] at hd
  obtain ⟨r, hr0, -, hr⟩ := exists_relation_of_isPiDependent_hull hg hβ
    (y := fun k => β k • g k) (fun _ => rfl) hd
  refine ⟨r, hr0, ?_⟩
  rw [← hr]
  exact Finset.sum_congr rfl fun k _ => by rw [hgn k]; rfl

/-- The projected generators of an independent cone are independent. -/
theorem linearIndependent_of_not_isPiDependent {ι : Type*} [Fintype ι]
    {η : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hd : ¬ IsPiDependent η)
    {g : ι → (K.rays c → ℝ) × ℝ} {n : ι → K.rays c → ℤ} {β : ι → ℝ}
    (hg : LinearIndependent ℝ g) (hηg : η = PointedCone.hull ℝ (Set.range g))
    (hβ : ∀ k, 0 < β k) (hgn : ∀ k, K.cellLattice c (n k) = β k • (g k).1) :
    LinearIndependent ℝ fun k => K.cellLattice c (n k) := by
  by_contra hcon
  rw [Fintype.linearIndependent_iff] at hcon
  push Not at hcon
  obtain ⟨t, ht0, k, hk⟩ := hcon
  have h := isPiDependent_omit_of_relation hg hβ hgn ht0
    (fun h => hk (congrFun h k)) (S := Set.univ) fun _ _ => Set.mem_univ _
  rw [Set.image_univ, ← hηg] at h
  exact hd h

/-- An independent cone of a cobordism has positive multiplicity. -/
theorem piMultiplicity_pos {η : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hη : η ∈ (B.fan c).cones) (hd : ¬ IsPiDependent η) :
    0 < piMultiplicity (K.cellLattice c) η := by
  obtain ⟨m, g, hg, hηg⟩ := exists_generators hη
  obtain ⟨n, β, hn, hβ, hgn⟩ := exists_primitive_of_generators hη hg hηg
  have hli := linearIndependent_of_not_isPiDependent hd hg hηg hβ hgn
  rw [hηg, piMultiplicity_hull_range hli hβ hgn]
  exact coneMultiplicity_hull_range_pos (linkMult_isIntegralLattice_cellLattice c) hn hli

/-- A dependent cone has an independent face of the largest multiplicity. -/
theorem exists_top_face {η : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hη : η ∈ (B.fan c).cones)
    (hd : IsPiDependent η) :
    ∃ F ∈ (B.fan c).cones, F ≤ η ∧ ¬ IsPiDependent F ∧
      piMultiplicity (K.cellLattice c) F = piTopMultiplicity (K.cellLattice c) η := by
  have hi : IsIntegralLattice (K.cellLattice c) := linkMult_isIntegralLattice_cellLattice c
  obtain ⟨m, g, hg, hηg⟩ := exists_generators hη
  obtain ⟨n, β, hn, hβ, hgn⟩ := exists_primitive_of_generators hη hg hηg
  obtain ⟨r, hr0, hr⟩ := exists_relation_of_isPiDependent hd hg hηg hβ hgn
  obtain ⟨-, j, hj, htop⟩ :=
    piMultiplicity_omit_le_piTopMultiplicity_and_exists_eq hi hg hn hβ hgn hr hr0
  have hF : (PointedCone.hull ℝ (g '' {k | k ≠ j})).IsFaceOf η :=
    PointedCone.isFaceOf_hull_image hg hηg _
  exact ⟨_, (B.fan c).mem_of_isFaceOf hη hF, hF.le, not_isPiDependent_omit_of_relation hg hβ hgn hr hj,
    by rw [htop, ← hηg]⟩

/-- The multiplicity of an independent face is at most the first entry of the profile. -/
theorem piMultiplicity_le_fst_conePiProfile {η G : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hη : η ∈ (B.fan c).cones) (hG : G ∈ (B.fan c).cones) (hGη : G ≤ η) (hGi : ¬ IsPiDependent G) :
    piMultiplicity (K.cellLattice c) G ≤
      (ofLex (conePiProfile (K.cellLattice c) η (B.isSimplicial c η hη))).1 := by
  classical
  have hi : IsIntegralLattice (K.cellLattice c) := linkMult_isIntegralLattice_cellLattice c
  have hface := isFaceOf_of_le hG hη hGη
  obtain ⟨m, g, hg, hηg⟩ := exists_generators hη
  obtain ⟨n, β, hn, hβ, hgn⟩ := exists_primitive_of_generators hη hg hηg
  by_cases hd : IsPiDependent η
  · rw [conePiProfile_of_isPiDependent _ hd]
    change _ ≤ piTopMultiplicity (K.cellLattice c) η
    obtain ⟨r, hr0, hr⟩ := exists_relation_of_isPiDependent hd hg hηg hβ hgn
    obtain ⟨j, hj, hjG, -⟩ :=
      exists_le_omit_of_not_isPiDependent hg hβ hgn hr hr0 (hηg ▸ hface) hGi
    refine (piMultiplicity_le_omit hi hg hn hβ hgn hr hj (hηg ▸ hface) hjG).trans ?_
    rw [hηg]
    exact (piMultiplicity_omit_le_piTopMultiplicity_and_exists_eq hi hg hn hβ hgn hr hr0).1 j
  · rw [conePiProfile_of_not_isPiDependent _ hd]
    change _ ≤ piMultiplicity (K.cellLattice c) η
    have hli := linearIndependent_of_not_isPiDependent hd hg hηg hβ hgn
    let S : Finset (Fin m) := Finset.univ.filter fun k => g k ∈ G
    have hGS : G = PointedCone.hull ℝ (Set.range fun k : S => g k) := by
      refine (PointedCone.Face.eq_hull_image ⟨G, hface⟩ hηg).trans (congrArg _ ?_)
      ext w
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k, (Finset.mem_filter.1 k.2).2, rfl⟩
    rw [hGS, hηg, piMultiplicity_hull_range hli hβ hgn,
      piMultiplicity_hull_range (n := fun k : S => n k) (hli.comp _ Subtype.val_injective)
        (β := fun k : S => β k) (fun k => hβ k) fun k => hgn k]
    exact coneMultiplicity_hull_range_subset_le hi hn hli S

/-- Some maximal global cone has the largest profile, and no maximal one has a larger one. -/
theorem exists_attaining (hB : Nonempty B.GlobalCone) :
    (∃ z : B.CellCone, IsMax z.toGlobal ∧
      z.toGlobal.piProfile = (ofLex B.piMultiplicityProfile).1) ∧
    ∀ z : B.CellCone, IsMax z.toGlobal →
      z.toGlobal.piProfile ≤ (ofLex B.piMultiplicityProfile).1 := by
  classical
  rw [piMultiplicityProfile_of_nonempty hB]
  set M : Finset B.GlobalCone := (Set.toFinite {g : B.GlobalCone | IsMax g}).toFinset with hM
  have hMne : M.Nonempty := (Set.toFinite _).toFinset_nonempty.2 (exists_isMax_globalCone hB)
  refine ⟨?_, fun z hz => ?_⟩
  · obtain ⟨Y, hY, hYp⟩ := Finset.exists_mem_eq_sup' hMne GlobalCone.piProfile
    obtain ⟨z, rfl⟩ := CellCone.toGlobal_surjective Y
    exact ⟨z, by simpa [hM] using hY, hYp.symm⟩
  · exact Finset.le_sup' GlobalCone.piProfile (by simpa [hM] using hz)

/-- Dependence only depends on the global cone. -/
theorem isPiDependent_iff_of_toGlobal_eq {z w : B.CellCone} (h : z.toGlobal = w.toGlobal) :
    IsPiDependent z.cone ↔ IsPiDependent w.cone := by
  have key : ∀ u v : B.CellCone, Relation.EqvGen CellCone.IsFaceRestriction u v →
      (IsPiDependent u.cone ↔ IsPiDependent v.cone) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨-, k, hk⟩ := CellCone.isFaceRestriction_iff_eq_map.1 huv
      rw [hk, isPiDependent_map_iff (extendByZero_injective k)]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key z w (CellCone.toGlobal_eq_toGlobal_iff.1 h)

/-- The multiplicity of an independent cone only depends on its global cone. -/
theorem piMultiplicity_eq_of_toGlobal_eq {z w : B.CellCone} (h : z.toGlobal = w.toGlobal)
    (hz : ¬ IsPiDependent z.cone) (hw : ¬ IsPiDependent w.cone) :
    piMultiplicity (K.cellLattice z.cell) z.cone = piMultiplicity (K.cellLattice w.cell) w.cone := by
  have h1 := congrArg GlobalCone.piProfile h
  rw [CellCone.piProfile_toGlobal, CellCone.piProfile_toGlobal,
    conePiProfile_of_not_isPiDependent _ hz, conePiProfile_of_not_isPiDependent _ hw] at h1
  exact congrArg (fun p => (ofLex p).1) h1

/-- The first entry of the profile of a cobordism bounds the multiplicity of its independent
cones. -/
@[blueprint "independent_multiplicity_le_profile"]
theorem piMultiplicity_le_fst_profile (z : B.CellCone) (hz : ¬ IsPiDependent z.cone) :
    piMultiplicity (K.cellLattice z.cell) z.cone ≤
      (ofLex (ofLex B.piMultiplicityProfile).1).1 := by
  obtain ⟨Y, hY, hYmax⟩ := Set.Finite.exists_le_maximal
    (Set.toFinite (Set.univ : Set B.GlobalCone)) (Set.mem_univ z.toGlobal)
  obtain ⟨w, rfl⟩ := CellCone.toGlobal_surjective Y
  obtain ⟨x, hx, hxw, hxz⟩ := exists_face_of_le_toGlobal hY
  have hxi : ¬ IsPiDependent x := fun hd =>
    hz ((isPiDependent_iff_of_toGlobal_eq (z := ⟨w.cell, x, hx⟩) hxz).1 hd)
  rw [← piMultiplicity_eq_of_toGlobal_eq (z := ⟨w.cell, x, hx⟩) hxz hxi hz]
  refine (piMultiplicity_le_fst_conePiProfile w.mem hx hxw hxi).trans ?_
  have h1 := (exists_attaining ⟨z.toGlobal⟩).2 w fun Z hZ => hYmax.2 (Set.mem_univ Z) hZ
  rw [CellCone.piProfile_toGlobal] at h1
  exact Prod.Lex.monotone_fst _ _ h1

end ConeComplex.Cobordism

end HodgeAtoms
