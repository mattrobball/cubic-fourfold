module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_letter
public section
open AlgebraicTopology.Singular
namespace HodgeAtoms

/-- Pull all insertions, including the output, to a common space.
The two evaluations can use different fixed targets in the ambient space. -/
theorem bigJFixed_cap_factor_word {A B C Y : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace Y]
    [MulAction ℂˣ A] [ContinuousSMul ℂˣ A] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    [MulAction ℂˣ C] [ContinuousSMul ℂˣ C] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (ta : ∀ (t : ℂˣ) (x : A), t • x = x) (tb : ∀ (t : ℂˣ) (x : B), t • x = x)
    (tc : ∀ (t : ℂˣ) (x : C), t • x = x)
    (u : C(A,B)) (v : C(A,C)) {n : ℕ} (f : Fin (n+1) → C(B,Y)) (g : Fin (n+1) → C(C,Y))
    (hf : ∀ i (t : ℂˣ) x, f i (t • x) = t • f i x)
    (hg : ∀ i (t : ℂˣ) x, g i (t • x) = t • g i x)
    (eq : ∀ i, (f i).comp u = (g i).comp v)
    (b : Fin n → BorelCohomologyRing Y ℂ) (z : BorelCohomologyRing Y ℂ) :
    let p := fun i x => (borelTrivialActionPolynomialEquiv B tb).symm
      (borelCohomologyRingPullback (R := ℂ) (f i) (hf i) x)
    let q := fun i x => (borelTrivialActionPolynomialEquiv C tc).symm
      (borelCohomologyRingPullback (R := ℂ) (g i) (hg i) x)
    ((List.ofFn fun i => p i.castSucc (b i)).prod * p (Fin.last n) z).map
      (ordinaryCohomologyPullback ℂ u).toRingHom =
    ((List.ofFn fun i => q i.castSucc (b i)).prod * q (Fin.last n) z).map
      (ordinaryCohomologyPullback ℂ v).toRingHom := by
  intro p q
  have one (i) (x : BorelCohomologyRing Y ℂ) :
      (p i x).map (ordinaryCohomologyPullback ℂ u).toRingHom =
      (q i x).map (ordinaryCohomologyPullback ℂ v).toRingHom := by
    have h (t : ℂˣ) (y : A) : ((f i).comp u) (t • y) = t • ((f i).comp u) y := by
      rw [ta]
      exact (show f i (u y) = t • f i (u y) by simpa only [tb] using hf i t (u y))
    exact (bigJFixed_cap_letter tb (f i) (hf i) x ta u _ h rfl).trans
      (bigJFixed_cap_letter tc (g i) (hg i) x ta v _ h (eq i)).symm
  rw [Polynomial.map_mul, Polynomial.map_mul, one]
  apply congrArg (· * _)
  change Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ u).toRingHom _ =
    Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ v).toRingHom _
  rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i => one i.castSucc (b i)))

end HodgeAtoms
