module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
public import HodgeAtoms.Nodes.«def».singular_chern_character.api
public import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points
public import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.line_frames_relation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_rank_trivial
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.is_unit_localized_lambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy_congruence.api
public import Mathlib.Algebra.Polynomial.Laurent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_chern_character_api.api

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct BigOperators

namespace HodgeAtoms

/-- For a finite locally free sheaf `E` of rank `r` on a scheme over `ℂ` whose underlying module
is the free sheaf on one generator (`PUnit`), and any `l ≠ 0`, the `l`-th Chern character class
`ch_l` of the associated topological bundle on the complex points vanishes. -/
theorem algebraicBundleSingularChernCharacter_free_punit_zero (Y : Over (Spec (CommRingCat.of ℂ))) [Nonempty Y.left] (r : ℕ)
    (E : FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (e : E.obj.obj ≅ SheafOfModules.free (R := Y.left.ringCatSheaf) PUnit)
    (l : ℕ) (hl : l ≠ 0) :
    (algebraicBundleSingularChernCharacter Y r E ℂ).2 l = 0 := by
  classical
  have hrank : r = 1 := by
    obtain ⟨x⟩ := (inferInstance : Nonempty Y.left)
    have hri := congrArg (fun lc : LocallyConstant Y.left ℕ => lc x)
      (FiniteLocallyFreeSheaf.rank_eq_of_iso (E := E.obj)
        (F := FiniteLocallyFreeSheaf.free Y.left PUnit) e)
    rw [E.rank_apply x, FiniteLocallyFreeSheaf.rank_free_apply PUnit x] at hri
    simpa using hri
  subst r
  let eul : PUnit.{1} ≃ ULift.{0} (Fin 1) :=
    { toFun := fun _ => ULift.up 0
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun x => by rcases x with ⟨i⟩; fin_cases i; rfl }
  let a : TopologicalVectorBundleOnPointsAtlas Y 1 E.obj.obj :=
    { I := PUnit.{1}
      X := fun _ => ⊤
      indexAt := fun _ => PUnit.unit
      mem_indexAt := fun z => by simp
      iso := fun _ =>
        (SheafOfModules.overFreeIso (R := Y.left.ringCatSheaf) (ULift.{0} (Fin 1)) ⊤).trans
          ((SheafOfModules.overFunctor Y.left.ringCatSheaf ⊤).mapIso
            ((SheafOfModules.freeCongr (R := Y.left.ringCatSheaf) eul).symm.trans e.symm)) }
  let B := ComplexPoint Y
  let H : ℕ → Type := fun n => ((TopCat.of B).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)
  let isoUL := (singularCochainULiftIso ℂ (TopCat.of B)).1
  let Fmod := Fin 1 → ℂ
  let V := topologicalVectorBundleOnPoints Y 1 E a
  have hfr : Module.finrank ℂ Fmod = 1 := by simp [Fmod]
  let Λ : VectorBundleCore ℂ B ℂ PUnit.{1} :=
    trivialVectorBundleCore (R := ℂ) (B := B) (F := ℂ) PUnit.{1}
  let e0 := Λ.localTriv PUnit.unit
  have hbase0 : ∀ x : B, x ∈ e0.baseSet := fun x => by
    show x ∈ (Λ.localTriv PUnit.unit).baseSet
    rw [← VectorBundleCore.baseSet_at]
    exact Set.mem_univ x
  have hc1Λ : TauCeti.lineFirstChernClass ℂ Λ.Fiber (Module.finrank_self ℂ) = 0 := by
    rw [TauCeti.lineFirstChernClass_def]
    refine TauCeti.complexEulerClass_eq_zero_of_forall_ne_zero (F := ℂ) (E := Λ.Fiber)
      (hF := (Module.finrank_self ℂ : Module.finrank ℂ ℂ = 0 + 1))
      (s := fun x => e0.symmL ℂ x (1 : ℂ)) ?_ ?_
    · exact Bundle.Trivialization.continuous_mk_symmL (e := e0) (𝕜 := ℂ)
        (b := fun b : B => b) (v := fun _ : B => (1 : ℂ))
        continuous_id continuous_const hbase0
    · intro x hzero
      have h := Bundle.Trivialization.continuousLinearMapAt_symmL
        (e := e0) (R := ℂ) (b := x) (hbase0 x) (1 : ℂ)
      rw [hzero, map_zero] at h
      exact one_ne_zero h.symm
  let v : PUnit.{1} → PUnit.{1} → B → Fmod := fun _ _ _ => 1
  have hrel := masterNormalChernClass_relation_of_line_frames
    B B Fmod Λ V (ContinuousMap.id B) v
    (fun i j => continuousOn_const)
    (fun i j x _ _ => by simp [v])
    (by
      intro i i' j j' x hi hi' hj hj'
      cases i; cases i'; cases j; cases j'
      have hV : V.coordChange PUnit.unit PUnit.unit x (1 : Fmod) = 1 :=
        V.coordChange_self PUnit.unit x (V.mem_baseSet_at x) 1
      have hL : Λ.coordChange PUnit.unit PUnit.unit x (1 : ℂ) = 1 := rfl
      simp [v, hV, hL])
    ℂ
  let M := ModuleCat.Hom.hom ((singularCoefficientChange.{0} (Int.castRingHom ℂ)
    (TopCat.of B)).1.2 2)
  let L := ModuleCat.Hom.hom ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ)
    (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso ℂ (TopCat.of B)).1).hom
  let p : OrdinaryCohomologyRing B ℂ := DirectSum.of H 2
    (L (M (TauCeti.lineFirstChernClass ℂ Λ.Fiber (Module.finrank_self ℂ))))
  have hp : p = 0 := by
    have hcomp : L (M (TauCeti.lineFirstChernClass ℂ Λ.Fiber (Module.finrank_self ℂ))) = 0 := by
      have h1 := congrArg (fun x => L (M x)) hc1Λ
      have h2 : M 0 = 0 := map_zero M
      have h3 : L (M 0) = L 0 := congrArg L h2
      have h4 : L 0 = 0 := map_zero L
      exact h1.trans (h3.trans h4)
    calc
      p = DirectSum.of H 2 (L (M (TauCeti.lineFirstChernClass ℂ Λ.Fiber (Module.finrank_self ℂ)))) := rfl
      _ = DirectSum.of H 2 0 := congrArg (DirectSum.of H 2) hcomp
      _ = 0 := map_zero (DirectSum.of H 2)
  let Dmap : OrdinaryCohomologyRing B ℂ →+ OrdinaryCohomologyRing B ℂ :=
    DirectSum.map fun n =>
      (ModuleCat.Hom.hom (TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.id B)) n)).toAddMonoidHom
  let g : Fin (Module.finrank ℂ Fmod + 1) → OrdinaryCohomologyRing B ℂ := fun i =>
    Dmap (masterNormalChernClass B Fmod V.Fiber ℂ i) * p ^ (Module.finrank ℂ Fmod - i.1)
  change ∑ i, g i = 0 at hrel
  rw [Fin.sum_univ_succ] at hrel
  let i0 : Fin (Module.finrank ℂ Fmod) := ⟨0, by rw [hfr]; norm_num⟩
  have hsum_single : (∑ i : Fin (Module.finrank ℂ Fmod), g i.succ) = g i0.succ := by
    refine Finset.sum_eq_single i0 ?_ ?_
    · intro i hi hne
      exfalso
      apply hne
      apply Fin.ext
      have h0 : i.1 = 0 := by omega
      simp [i0, h0]
    · intro hnot
      exact absurd (Finset.mem_univ i0) hnot
  rw [hsum_single] at hrel
  have hg0 : g 0 = 0 := by
    dsimp [g]
    have hpos : Module.finrank ℂ Fmod ≠ 0 := by rw [hfr]; norm_num
    simp [hp, zero_pow hpos]
  have hexp : Module.finrank ℂ Fmod - (i0.1 + 1) = 0 := by
    simp [i0, hfr]
  have hgi1 : g i0.succ = Dmap (masterNormalChernClass B Fmod V.Fiber ℂ i0.succ) := by
    dsimp [g]
    rw [hexp, pow_zero, mul_one]
  rw [hg0, zero_add, hgi1] at hrel
  have hmaps_id : ∀ (n : ℕ) (x : (TopCat.of B).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (ContinuousMap.id B)) n).hom x = x := by
    intro n x
    change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (𝟙 (TopCat.of B)) n).hom x = x
    rw [TopCat.singularCohomologyMap_id]
    simp
  have hD_of : ∀ (n : ℕ) (α : (TopCat.of B).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n),
      DirectSum.map (fun n =>
        (ModuleCat.Hom.hom (TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.id B)) n)).toAddMonoidHom)
        (DirectSum.of (fun n : ℕ => ((TopCat.of B).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) n α) =
        DirectSum.of (fun n : ℕ => ((TopCat.of B).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) n α := by
    intro n α
    rw [DirectSum.map_of]
    exact congrArg (DirectSum.of (fun n : ℕ => ((TopCat.of B).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) n) (hmaps_id n α)
  obtain ⟨α, hα⟩ := (masterNormalChernClass_spec B Fmod V.Fiber ℂ).2.1 i0.succ
  have hrel' := hrel
  rw [hα, hD_of (2 * (i0.succ).1) α] at hrel'
  have hα0 : α = 0 := by
    have hEq : (DirectSum.of H (2 * (i0.succ).1)) α =
        (DirectSum.of H (2 * (i0.succ).1)) 0 := by
      rw [show (DirectSum.of H (2 * (i0.succ).1)) 0 = 0 from map_zero _]
      exact hrel'
    exact DirectSum.of_injective (2 * (i0.succ).1) hEq
  have hc1 : masterNormalChernClass B Fmod V.Fiber ℂ i0.succ = 0 := by
    rw [hα, hα0]
    exact map_zero _
  obtain ⟨φ, hφX, hφch⟩ := singularChernCharacter_snd B Fmod V.Fiber ℂ
  have hφzero : ∀ i : Fin (Module.finrank ℂ Fmod), φ (MvPolynomial.X i) = 0 := by
    intro i
    rw [hφX i]
    let j : Fin (Module.finrank ℂ Fmod + 1) := ⟨i.1 + 1, by omega⟩
    have hj : j = i0.succ := by
      apply Fin.ext
      simp [j, i0]
      omega
    have hsi := singularChernCharacter_fst_of_le B Fmod V.Fiber ℂ j
    change DirectSum.of (fun n : ℕ => ((TopCat.of B).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * j.1)
      ((singularChernCharacter B Fmod V.Fiber ℂ).1 j.1) = 0
    rw [hsi, hj, hc1]
  have hφeq : φ.toRingHom = (algebraMap ℂ (OrdinaryCohomologyRing B ℂ)).comp MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      show φ (MvPolynomial.C r) =
        algebraMap ℂ (OrdinaryCohomologyRing B ℂ) (MvPolynomial.constantCoeff (MvPolynomial.C r))
      rw [MvPolynomial.constantCoeff_C, MvPolynomial.C_eq_algebraMap]
      exact φ.commutes r
    · intro i
      change φ (MvPolynomial.X i) = _
      rw [hφzero i]
      simp
  have hφ_constCoeff : ∀ p : MvPolynomial (Fin (Module.finrank ℂ Fmod)) ℂ,
      φ p = algebraMap ℂ (OrdinaryCohomologyRing B ℂ) (MvPolynomial.constantCoeff p) := by
    intro p
    have h := congrArg (fun ψ : MvPolynomial (Fin (Module.finrank ℂ Fmod)) ℂ →+*
        OrdinaryCohomologyRing B ℂ => ψ p) hφeq
    exact h
  have hconst : MvPolynomial.constantCoeff (TauCeti.chernCharacterPolynomial (Module.finrank ℂ Fmod) l) = 0 := by
    rw [TauCeti.chernCharacterPolynomial_def, map_mul, MvPolynomial.constantCoeff_C,
      MvPolynomial.constantCoeff_map, TauCeti.constantCoeff_newtonMvPolynomial hl, map_zero, mul_zero]
  have hP : φ ((TauCeti.chernCharacterPolynomial (Module.finrank ℂ Fmod) l).map (algebraMap ℚ ℂ)) = 0 := by
    rw [hφ_constCoeff]
    have hcc : MvPolynomial.constantCoeff
        ((TauCeti.chernCharacterPolynomial (Module.finrank ℂ Fmod) l).map (algebraMap ℚ ℂ)) = 0 := by
      rw [MvPolynomial.constantCoeff_map, hconst, map_zero]
    rw [hcc, map_zero]
  have hch_l : (singularChernCharacter B Fmod V.Fiber ℂ).2 l = 0 := by
    have hzero : DirectSum.of (fun n : ℕ => ((TopCat.of B).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * l)
        ((singularChernCharacter B Fmod V.Fiber ℂ).2 l) = 0 := by
      have h := hφch l
      rw [hP] at h
      exact h
    have hEq : (DirectSum.of H (2 * l)) ((singularChernCharacter B Fmod V.Fiber ℂ).2 l) =
        (DirectSum.of H (2 * l)) 0 := by
      rw [show (DirectSum.of H (2 * l)) 0 = 0 from map_zero _]
      exact hzero
    exact DirectSum.of_injective (2 * l) hEq
  have hchar : (algebraicBundleSingularChernCharacter Y 1 E ℂ).2 l =
      (singularChernCharacter B Fmod V.Fiber ℂ).2 l := by
    have h := congrArg Prod.snd (algebraicBundleSingularChernCharacter_eq Y 1 E a ℂ)
    exact congrFun h l
  rw [hchar, hch_l]

/-- The positive Chern character classes of the trivial line bundle `𝒪_F` (the free sheaf on
one generator) on a smooth projective complex variety `F` vanish. -/
theorem bundleChernCharacter_free_punit_zero (F : SmoothProjectiveComplexVariety)
    (l : ℕ) (hl : l ≠ 0) :
    QRR.bundleChernCharacter F (FiniteLocallyFreeSheaf.free F.scheme PUnit) l = 0 := by
  classical
  let V : FiniteLocallyFreeSheaf F.scheme := FiniteLocallyFreeSheaf.free F.scheme PUnit
  rw [QRR.bundleChernCharacter_def F V l]
  dsimp only
  have hmain := algebraicBundleSingularChernCharacter_free_punit_zero F.over
    (QRR.exists_isConstantRank F V).choose
    ⟨V, (QRR.exists_isConstantRank F V).choose_spec⟩
    (Iso.refl (SheafOfModules.free (R := F.over.left.ringCatSheaf) PUnit)) l hl
  rw [hmain]
  exact map_zero _

end HodgeAtoms
