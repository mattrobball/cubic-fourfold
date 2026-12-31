module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
import all TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic

public section

open CategoryTheory Topology

universe u v w

namespace HodgeAtoms

/-- In positive dimension `n + 1`, Tau Ceti's uniform local homology isomorphism
`TauCeti.singularHomologyComplSingletonFinrankIso` is the transport along
`finrank ℝ E = n + 1` of the explicit top-degree isomorphism
`TauCeti.singularHomologyComplSingletonIsoOfFinrankEq`. -/
theorem singularHomologyComplSingletonFinrankIso_eq_succ
    {A : Type u} [Category.{v, u} A] [Limits.HasCoproducts.{w, v, u} A] [Abelian A]
    (R : A) {M : Type w} [TopologicalSpace M] [T1Space M]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source)
    [FiniteDimensional ℝ E] {n : ℕ} (h : Module.finrank ℝ E = n + 1) :
    TauCeti.singularHomologyComplSingletonFinrankIso R φ hx =
      CategoryTheory.eqToIso
        (congrArg (fun d =>
          (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomology R d) h) ≪≫
        TauCeti.singularHomologyComplSingletonIsoOfFinrankEq R φ hx h := by
  have hF : ∀ (d : ℕ) (hd : Module.finrank ℝ E = d),
      CategoryTheory.eqToIso
          (congrArg (fun d =>
            (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomology R d) hd) ≪≫
        (Nat.casesOn (motive := fun d => Module.finrank ℝ E = d →
            (TopPair.singularHomology (C := A)
              (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))) R d ≅ R)) d
          (fun hd => TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx hd)
          (fun _ hd => TauCeti.singularHomologyComplSingletonIsoOfFinrankEq R φ hx hd)) hd =
        TauCeti.singularHomologyComplSingletonFinrankIso R φ hx := by
    intro d hd
    cases hd
    unfold TauCeti.singularHomologyComplSingletonFinrankIso
    unfold TauCeti.singularHomologyComplSingletonFinrankIso.match_1
    simp
  exact (hF (n + 1) h).symm

end HodgeAtoms
