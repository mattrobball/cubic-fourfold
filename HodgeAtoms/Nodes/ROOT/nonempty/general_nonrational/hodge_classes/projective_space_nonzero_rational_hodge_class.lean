module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexifiedRationalHodgeClassSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_even_cohomology_one_dimensional
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.existsPureHodgeStructureDegree
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ContDiff Manifold TensorProduct

namespace HodgeAtoms

/-- In each even degree at most twice the dimension, projective space has a nonzero class in the complexified rational Hodge class space. -/
@[blueprint "projective_space_nonzero_rational_hodge_class"]
theorem projectiveSpaceNonzeroRationalHodgeClass
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (hY : Nonempty (Y.scheme ≅ ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))) :
    let d := TopologicalSpace.dim Y.scheme
    letI : SmoothOfRelativeDimension d Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    let T := TopCat.of Y.analyticPoint
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    let component : ∀ p q : ℕ, Submodule ℂ (HC (p + q)) :=
      letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
        IsManifold.restrictScalars ℝ
          (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
      hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint
    let diagonal : ∀ p : ℕ, Submodule ℂ (HC (2 * p)) := fun p => (two_mul p).symm ▸ component p p
    let A : Submodule ℂ (DirectSum ℕ HC) :=
      complexifiedRationalHodgeClassSpace Y.analyticPoint diagonal
    ∀ p : ℕ, p ≤ n → ∃ y : HC (2 * p), y ≠ 0 ∧
      DirectSum.lof ℂ ℕ HC (2 * p) y ∈ A := by
  classical
  rcases hY with ⟨e⟩
  intro d T HC component diagonal A p hp
  have hdim := HodgeAtoms.projectiveSpaceEvenCohomologyOneDimensional Y n ⟨e⟩
  letI : FiniteDimensional ℂ (HC (2 * p)) := (hdim p hp).1
  have hdim1 : Module.finrank ℂ (HC (2 * p)) = 1 := by
    exact (hdim p hp).2
  let HQ : ℕ → Type := fun k =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T)
  letI : ∀ k, Module ℚ (HC k) := fun k => Module.compHom (HC k) (algebraMap ℚ ℂ)
  let coeff := HodgeAtoms.complexCoefficients Y.analyticPoint (2 * p)
  let jAll : ∀ k, HQ k →ₗ[ℚ] HC k := fun k =>
    (HodgeAtoms.complexCoefficients Y.analyticPoint k).1.1
  let j : HQ (2 * p) →ₗ[ℚ] HC (2 * p) := coeff.1.1
  let hproj := HodgeAtoms.complexPoint_projective_embedding Y.over d
  letI : T2Space Y.analyticPoint :=
    hproj.choose_spec.choose_spec.2.2.toIsEmbedding.t2Space
  letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
  have hfinite : ∀ k : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of Y.analyticPoint)).homology k) := fun k =>
    HodgeAtoms.finiteDimensional_singularHomology_of_compactManifold
      𝓘(ℝ, Fin d → ℂ) k Y.analyticPoint
  obtain ⟨⟨β, hβ⟩, _, _⟩ := coeff.2.2.2.1 hfinite
  have hcoeffLift : coeff.1.2 = (coeff.1.1).liftBaseChange ℂ := by
    rw [coeff.2.1]
  have hbetaLift : β.toLinearMap = j.liftBaseChange ℂ := by
    have hβcoeff : β.toLinearMap = coeff.1.2 :=
      hβ.trans (congrArg Prod.snd coeff.2.1).symm
    exact hβcoeff.trans hcoeffLift
  obtain ⟨H, hpieces, -⟩ := HodgeAtoms.existsPureHodgeStructureDegree Y p
  have hPiece : H.piece p p = (diagonal p).comap (j.liftBaseChange ℂ) := by
    simpa only [dite_eq_left (two_mul p).symm] using hpieces p p
  letI : FiniteDimensional ℂ (ℂ ⊗[ℚ] HQ (2 * p)) :=
    FiniteDimensional.of_injective β.toLinearMap β.injective
  have hdimTensor : Module.finrank ℂ (ℂ ⊗[ℚ] HQ (2 * p)) = 1 := by
    calc
      Module.finrank ℂ (ℂ ⊗[ℚ] HQ (2 * p)) = Module.finrank ℂ (HC (2 * p)) :=
        β.finrank_eq
      _ = 1 := hdim1
  have hPieceTop : H.piece p p = (⊤ : Submodule ℂ (ℂ ⊗[ℚ] HQ (2 * p))) := by
    let V := ℂ ⊗[ℚ] HQ (2 * p)
    letI : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hdimTensor]; norm_num)
    have hInt := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
      (fun ij : ℕ × ℕ => H.piece ij.1 ij.2)).mp H.isInternal
    have hWit (S : Submodule ℂ V) (hS : S ≠ ⊥) :
        ∃ x : V, x ∈ S ∧ x ≠ 0 := by
      by_contra h
      push_neg at h
      apply hS
      ext x
      simp only [Submodule.mem_bot]
      constructor
      · exact h x
      · intro hx
        simpa [hx]
    have htop (S : Submodule ℂ V) (hS : S ≠ ⊥) : S = ⊤ := by
      obtain ⟨x, hx, hx0⟩ := hWit S hS
      have hspan : Submodule.span ℂ ({x} : Set V) = ⊤ :=
        (TauCeti.span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one hdimTensor x).2 hx0
      apply top_unique
      rw [← hspan]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    by_contra hdiag
    have hdiagBot : H.piece p p = ⊥ := by
      by_contra hne
      exact hdiag (htop (H.piece p p) hne)
    have hexists : ∃ ij : ℕ × ℕ, H.piece ij.1 ij.2 ≠ ⊥ := by
      by_contra h
      push_neg at h
      have hbot : (⨆ ij : ℕ × ℕ, H.piece ij.1 ij.2) = ⊥ := iSup_eq_bot.mpr h
      rw [hInt.2] at hbot
      exact top_ne_bot hbot
    obtain ⟨⟨a, b⟩, hab⟩ := hexists
    have habsum : a + b = 2 * p := by
      by_contra hne
      exact hab (H.piece_eq_bot_of_add_ne a b hne)
    have habne : a ≠ b := by
      intro hab'
      subst b
      have hap : a = p := by omega
      subst a
      exact hab hdiagBot
    have hswap : H.piece b a ≠ ⊥ := by
      obtain ⟨x, hx, hx0⟩ := hWit (H.piece a b) hab
      have hcx : HodgeStructure.conjugate (HQ (2 * p)) x ∈ H.piece b a :=
        (H.conjugate_mem_iff b a x).2 hx
      have hcx0 : HodgeStructure.conjugate (HQ (2 * p)) x ≠ 0 := by
        intro hz
        apply hx0
        have hzz := congrArg (HodgeStructure.conjugate (HQ (2 * p))) hz
        simpa using hzz
      intro hbot
      have hz : HodgeStructure.conjugate (HQ (2 * p)) x = 0 := by
        simpa [hbot] using hcx
      exact hcx0 hz
    have habTop := htop (H.piece a b) hab
    have hbaTop := htop (H.piece b a) hswap
    have hpairs : (a, b) ≠ (b, a) := by
      intro h
      apply habne
      exact congrArg Prod.fst h
    have hdisj : Disjoint (H.piece a b) (H.piece b a) :=
      iSupIndep.pairwiseDisjoint hInt.1 hpairs
    have hbotTop : (⊤ : Submodule ℂ V) = ⊥ := by
      have hmeet := disjoint_iff.mp hdisj
      simpa [habTop, hbaTop] using hmeet
    exact top_ne_bot hbotTop
  have hdiagTop : diagonal p = ⊤ := by
    have hcomap : (diagonal p).comap (j.liftBaseChange ℂ) = ⊤ := by
      rw [← hPiece]
      exact hPieceTop
    have hsurj : Function.Surjective (j.liftBaseChange ℂ) := by
      intro y
      obtain ⟨x, hx⟩ := β.surjective y
      refine ⟨x, ?_⟩
      have hβx : β x = (j.liftBaseChange ℂ) x :=
        congrArg (fun f : (ℂ ⊗[ℚ] HQ (2 * p)) →ₗ[ℂ] HC (2 * p) => f x) hbetaLift
      exact hβx.symm.trans hx
    apply top_unique
    intro y hy
    obtain ⟨x, hx⟩ := hsurj y
    have hx' : x ∈ (diagonal p).comap (j.liftBaseChange ℂ) := by
      rw [hcomap]
      exact Submodule.mem_top
    rw [← hx]
    exact Submodule.mem_comap.mp hx'
  have hJexists : ∃ x : HQ (2 * p), j x ≠ 0 := by
    by_contra hj
    push_neg at hj
    have hj0 : j = 0 := by
      ext x
      exact hj x
    have hβ0 : β.toLinearMap = 0 := by
      rw [hbetaLift, hj0]
      ext z
      simp
    have hpos : 0 < Module.finrank ℂ (HC (2 * p)) := by
      rw [hdim1]
      norm_num
    obtain ⟨y, hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    obtain ⟨z, hz⟩ := β.surjective y
    apply hy
    calc
      y = β z := hz.symm
      _ = 0 := by
        change β.toLinearMap z = 0
        rw [hβ0]
        simp
  have h : ∃ y : HC (2 * p), y ≠ 0 ∧
      DirectSum.lof ℂ ℕ HC (2 * p) y ∈ A := by
    obtain ⟨x, hx⟩ := hJexists
    refine ⟨j x, hx, ?_⟩
    change DirectSum.lof ℂ ℕ HC (2 * p) (j x) ∈
      Submodule.span ℂ {z | ∃ (q : ℕ) (x' : HQ (2 * q)),
        x' ∈ ((diagonal q).restrictScalars ℚ).comap (jAll (2 * q)) ∧
        z = DirectSum.lof ℂ ℕ HC (2 * q) (jAll (2 * q) x')}
    apply Submodule.subset_span
    refine ⟨p, x, ?_, rfl⟩
    change jAll (2 * p) x ∈ diagonal p
    rw [hdiagTop]
    exact Submodule.mem_top
  exact h

end HodgeAtoms
