module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.local_splitting_reflection
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- From arbitrary pointwise split/free data on a 6-chart open cover, a pair of
module morphisms is short exact, finite locally free, and locally split. -/
theorem ambientEulerExactFlf
    {P : Scheme.{0}} {I : Type} (U : I → P.Opens) (x : Fin 6 → I)
    (hU : ⨆ j : Fin 6, U (x j) = ⊤)
    {Ω S O : P.Modules} (ρ : Ω ⟶ S) (ε : S ⟶ O)
    (hlocal : ∀ j : Fin 6,
      (∃ hzero :
          (Scheme.Modules.restrictFunctor (U (x j)).ι).map ρ ≫
            (Scheme.Modules.restrictFunctor (U (x j)).ι).map ε = 0,
        Nonempty
          ((ShortComplex.mk
              ((Scheme.Modules.restrictFunctor (U (x j)).ι).map ρ)
              ((Scheme.Modules.restrictFunctor (U (x j)).ι).map ε)
              hzero).Splitting)) ∧
      Nonempty
        ((Scheme.Modules.restrictFunctor (U (x j)).ι).obj Ω ≅
          SheafOfModules.free {i : Fin 6 // i ≠ j}) ∧
      Nonempty
        ((Scheme.Modules.restrictFunctor (U (x j)).ι).obj S ≅
          SheafOfModules.free (Fin 6)) ∧
      Nonempty
        ((Scheme.Modules.restrictFunctor (U (x j)).ι).obj O ≅
          SheafOfModules.unit ((U (x j) : Scheme)).ringCatSheaf)) :
    ∃ (hcomp : ρ ≫ ε = 0),
      (ShortComplex.mk ρ ε hcomp).ShortExact ∧
      (Scheme.Modules.isFiniteLocallyFree P Ω ∧
       Scheme.Modules.isFiniteLocallyFree P S ∧
       Scheme.Modules.isFiniteLocallyFree P O) ∧
      (∀ j : Fin 6,
        Nonempty ((ShortComplex.mk ρ ε hcomp).map
                (Scheme.Modules.restrictFunctor (U (x j)).ι)).Splitting) := by
  obtain ⟨hcomp, hse, hs⟩ :=
    HodgeAtoms.shortExactOfLocalSplittings (fun j => U (x j)) hU ρ ε (fun j => (hlocal j).1)
  refine ⟨hcomp, hse, ?_, hs⟩
  refine ⟨?_, ?_, ?_⟩
  · exact HodgeAtoms.isFiniteLocallyFreeOfRestrictFreeCover (fun j => U (x j)) hU Ω fun j =>
      ⟨{i : Fin 6 // i ≠ j}, inferInstance, (hlocal j).2.1⟩
  · exact HodgeAtoms.isFiniteLocallyFreeOfRestrictFreeCover (fun j => U (x j)) hU S fun j =>
      ⟨Fin 6, inferInstance, (hlocal j).2.2.1⟩
  · exact HodgeAtoms.isFiniteLocallyFreeOfRestrictFreeCover (fun j => U (x j)) hU O fun j => by
      obtain ⟨e⟩ := (hlocal j).2.2.2
      exact ⟨PUnit, inferInstance,
        ⟨e ≪≫ (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm⟩⟩
