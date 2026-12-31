module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_polynomial
import all HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_polynomial
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeAtoms

/-- With a trivial second twisting bundle it suffices to compute the genuine Euler
characteristics of the powers of the first bundle. -/
@[blueprint "bihomogeneous_hilbert_of_trivial_twist"]
theorem hasBihomogeneousHilbertPolynomial_of_trivial_twist
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsGrothendieckProjective (X ↘ Spec (.of k))] (L : InvertibleSheaf X)
    (P : MvPolynomial (Fin 2) ℚ) (N q : ℕ)
    (hO : SheafOfModules.IsCoherent (InvertibleSheaf.trivial X).obj)
    (hfin : ∀ m ≥ N, ∀ j : ℕ, FiniteDimensional k (Cohomology (TauCeti.tensorPow L m).obj j))
    (hvan : ∀ m ≥ N, ∀ j ≥ q, Subsingleton (Cohomology (TauCeti.tensorPow L m).obj j))
    (heval : ∀ m ≥ N, ∀ n ≥ N, P.eval ![(m : ℚ), (n : ℚ)] =
      (Scheme.Modules.eulerCharBelow k X (TauCeti.tensorPow L m).obj q : ℚ)) :
    HasBihomogeneousHilbertPolynomial k X (InvertibleSheaf.trivial X).obj L
      (InvertibleSheaf.trivial X) P := by
  refine ⟨hO, N, ?_⟩
  intro m n hm hn
  let A := TauCeti.tensorPow L m
  let O := InvertibleSheaf.trivial X
  let eB := (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso
    (InvertibleSheaf.tensorPowTrivialIso X n)
  let eA : TauCeti.SheafOfModules.tensorProduct X.sheaf O.obj A.obj ≅ A.obj :=
    eqToIso (InvertibleSheaf.tensorProduct_obj O A).symm ≪≫ InvertibleSheaf.tensorTrivialLeftIsoSheaf A
  let eAO : TauCeti.SheafOfModules.tensorProduct X.sheaf A.obj O.obj ≅ A.obj :=
    eqToIso (InvertibleSheaf.tensorProduct_obj A O).symm ≪≫ InvertibleSheaf.tensorTrivialRightIsoSheaf A
  let e : bihomogeneousTwist X O.obj L O m n ≅ A.obj :=
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf eA ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf eB ≪≫ eAO
  refine ⟨q, fun j => (Scheme.Modules.finiteDimensional_cohomology_congr k e j).mpr
    (hfin m hm j), ?_, ?_⟩
  · intro j hj
    have := hvan m hm j hj
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k e j).injective.subsingleton
  · exact (heval m hm n hn).trans (congrArg (Int.cast : ℤ → ℚ)
      (Scheme.Modules.eulerCharBelow_congr k e q).symm)

/-- On the large grid, a bihomogeneous Hilbert polynomial of the structure sheaf for
`(L, O_X)` equals the Euler characteristic of the tensor power of `L` at the witness cutoff. -/
theorem hasBihomogeneousHilbertPolynomial_trivialTwist_tensorPow_euler
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsGrothendieckProjective (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X)
    (P : MvPolynomial (Fin 2) ℚ)
    (hP : HasBihomogeneousHilbertPolynomial k X (InvertibleSheaf.trivial X).obj L
      (InvertibleSheaf.trivial X) P) :
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      ∃ c : ℕ,
        (∀ i : ℕ, FiniteDimensional k (Cohomology (TauCeti.tensorPow L m).obj i)) ∧
        (∀ i : ℕ, c ≤ i → Subsingleton (Cohomology (TauCeti.tensorPow L m).obj i)) ∧
        P.eval ![(m : ℚ), (n : ℚ)] =
          (Scheme.Modules.eulerCharBelow k X (TauCeti.tensorPow L m).obj c : ℚ) := by
  obtain ⟨_, N, hN⟩ := hP
  refine ⟨N, fun m n hm hn => ?_⟩
  obtain ⟨c, hfin, hvan, heval⟩ := hN m n hm hn
  let A := TauCeti.tensorPow L m
  let O := InvertibleSheaf.trivial X
  let eB := (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso
    (InvertibleSheaf.tensorPowTrivialIso X n)
  let eA : TauCeti.SheafOfModules.tensorProduct X.sheaf O.obj A.obj ≅ A.obj :=
    eqToIso (InvertibleSheaf.tensorProduct_obj O A).symm ≪≫
      InvertibleSheaf.tensorTrivialLeftIsoSheaf A
  let eAO : TauCeti.SheafOfModules.tensorProduct X.sheaf A.obj O.obj ≅ A.obj :=
    eqToIso (InvertibleSheaf.tensorProduct_obj A O).symm ≪≫
      InvertibleSheaf.tensorTrivialRightIsoSheaf A
  let e : bihomogeneousTwist X O.obj L O m n ≅ A.obj :=
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf eA ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf eB ≪≫ eAO
  refine ⟨c, ?_, ?_, ?_⟩
  · intro i
    exact (Scheme.Modules.finiteDimensional_cohomology_congr k e i).mp (hfin i)
  · intro i hi
    have : Subsingleton _ := hvan i hi
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k e i).symm.injective.subsingleton
  · exact heval.trans (congrArg (Int.cast : ℤ → ℚ)
      (Scheme.Modules.eulerCharBelow_congr k e c))

end HodgeAtoms
