module

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.algebraic_bundle_chern_laurent_central
public import TauCeti.RingTheory.PowerSeries.ChernCharacter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_chern_character_api.api
import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
import HodgeAtoms.Nodes.«def».singular_chern_character.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import Mathlib.RingTheory.MvPolynomial.Tower

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms.QRR

/-- Evaluating the rational Chern character polynomial at the central constant Laurent
Chern classes in the center of `LaurentPolynomial (CohomologyRing F)` recovers the constant
Laurent polynomial of `QRR.bundleChernCharacter F N.obj l`. -/
theorem bundleChernCharacter_laurent (F : SmoothProjectiveComplexVariety)
    (r : ℕ) (N : FiniteLocallyFreeSheaf.FixedRank F.over.left r) (l : ℕ)
    [Algebra ℚ ↥(Subalgebra.center ℂ (LaurentPolynomial (CohomologyRing F)))] :
    let H := CohomologyRing F
    let R : Type := ↥(Subalgebra.center ℂ (LaurentPolynomial H))
    let ch : Fin r → R := fun i =>
      ⟨LaurentPolynomial.C (algebraicBundleChernClass F.over r N ℂ
          (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
        algebraicBundleChernLaurentCentral F.over r N i⟩
    ((MvPolynomial.aeval ch
      ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ R)) : R) :
      LaurentPolynomial H) =
    LaurentPolynomial.C (bundleChernCharacter F N.obj l) := by
  intro H R ch
  have hr : (exists_isConstantRank F N.obj).choose = r :=
    ((FiniteLocallyFreeSheaf.isConstantRank_iff N.obj _).mp
      (exists_isConstantRank F N.obj).choose_spec (genericPoint F.scheme)).symm.trans
      ((FiniteLocallyFreeSheaf.isConstantRank_iff N.obj r).mp
        N.property (genericPoint F.scheme))
  have hch : bundleChernCharacter F N.obj l =
      DirectSum.of (cohomologyPart F) (2 * l)
        ((algebraicBundleSingularChernCharacter F.over r N ℂ).2 l) := by
    rw [bundleChernCharacter_def]
    have aux (s : ℕ) (hs : FiniteLocallyFreeSheaf.isConstantRank F.over.left s N.obj)
        (he : s = r) :
        (algebraicBundleSingularChernCharacter F.over s ⟨N.obj, hs⟩ ℂ).2 l =
        (algebraicBundleSingularChernCharacter F.over r N ℂ).2 l := by
      subst he
      rfl
    exact congrArg (DirectSum.of (cohomologyPart F) (2 * l))
      (aux _ (exists_isConstantRank F N.obj).choose_spec hr)
  let a := (exists_topologicalVectorBundleOnPointsAtlas F.over r N).some
  let B := ComplexPoint F.over
  let T := (topologicalVectorBundleOnPoints F.over r N a).Fiber
  obtain ⟨f, hX, hf⟩ := singularChernCharacter_snd B (Fin r → ℂ) T ℂ
  have hdim : Module.finrank ℂ (Fin r → ℂ) = r := Module.finrank_fin_fun ℂ
  let e : Fin r ≃ Fin (Module.finrank ℂ (Fin r → ℂ)) := finCongr hdim.symm
  let g : MvPolynomial (Fin r) ℂ →ₐ[ℂ] H := f.comp (MvPolynomial.rename e)
  have hgX : ∀ i : Fin r, g (MvPolynomial.X i) =
      algebraicBundleChernClass F.over r N ℂ
        (i.succ.cast (congrArg (· + 1) hdim.symm)) := by
    intro i
    change f (MvPolynomial.rename e (MvPolynomial.X i)) = _
    rw [MvPolynomial.rename_X, hX (e i)]
    have hidx : (e i).succ = i.succ.cast (congrArg (· + 1) hdim.symm) := Fin.ext rfl
    rw [algebraicBundleChernClass_eq F.over r N a ℂ, ← hidx]
    exact singularChernCharacter_fst_of_le B (Fin r → ℂ) T ℂ (e i).succ
  have hrename : ∀ (m : ℕ) (hm : m = r) (p : ∀ n, MvPolynomial (Fin n) ℂ),
      MvPolynomial.rename (finCongr hm.symm) (p r) = p m := by
    intro m hm p
    subst hm
    change MvPolynomial.rename (Equiv.refl (Fin m)) (p m) = p m
    exact AlgHom.congr_fun MvPolynomial.rename_id (p m)
  have hgl : g ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ ℂ)) =
      bundleChernCharacter F N.obj l := by
    change f (MvPolynomial.rename e
      ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ ℂ))) = _
    rw [hrename (Module.finrank ℂ (Fin r → ℂ)) hdim
      (fun n => (TauCeti.chernCharacterPolynomial n l).map (algebraMap ℚ ℂ))]
    rw [← hf l, ← algebraicBundleSingularChernCharacter_eq F.over r N a ℂ, hch]
  let cHom : H →ₐ[ℂ] LaurentPolynomial H :=
    { LaurentPolynomial.C with
      commutes' := fun z => (LaurentPolynomial.algebraMap_apply z).symm }
  have hhom : (Subalgebra.center ℂ (LaurentPolynomial H)).val.comp
      (MvPolynomial.aeval (R := ℂ) ch) = cHom.comp g := by
    apply MvPolynomial.algHom_ext
    intro i
    change ((MvPolynomial.aeval (R := ℂ) ch (MvPolynomial.X i) : R) : LaurentPolynomial H) =
      LaurentPolynomial.C (g (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X, hgX i]
  have hrat : algebraMap ℚ R = (algebraMap ℂ R).comp (algebraMap ℚ ℂ) :=
    Subsingleton.elim _ _
  have hstep : MvPolynomial.aeval ch
      ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ R)) =
      MvPolynomial.aeval (R := ℂ) ch
        ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ ℂ)) := by
    rw [hrat, ← MvPolynomial.map_map]
    exact MvPolynomial.aeval_map_algebraMap R ch
      ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ ℂ))
  rw [hstep]
  exact (AlgHom.congr_fun hhom
    ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ ℂ))).trans
    (congrArg LaurentPolynomial.C hgl)

end HodgeAtoms.QRR
