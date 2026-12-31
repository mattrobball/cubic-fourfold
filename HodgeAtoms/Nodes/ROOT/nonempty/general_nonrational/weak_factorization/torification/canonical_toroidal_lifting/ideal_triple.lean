module

public import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization
public import Hironaka.Scheme.IdealSheaf.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Analysis.Complex.Basic
import Hironaka.Resolution.Algebraic.Snc.DictionaryGenericPoints
import Hironaka.Scheme.IdealSheaf.Order.Constructible
import Hironaka.Scheme.Snc.EmptyFamily
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk

/-!
# The triple of an ideal on a smooth variety with empty boundary
-/

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- On an integral scheme, an ideal sheaf whose support is not the whole scheme is nonzero at every
point. -/
theorem isNonzeroEverywhere_of_notMem_support {X : Scheme} [IsIntegral X] {I : X.IdealSheafData}
    {x : X} (hx : x ∉ I.support) : I.IsNonzeroEverywhere := by
  intro y hy
  have hη : genericPoint X ∉ I.support := fun h =>
    hx (((genericPoint_spec X).specializes trivial).mem_closed I.support.isClosed h)
  have h1 := Scheme.IdealSheafData.stalkIdeal_specializes (I := I)
    ((genericPoint_spec X).specializes (Set.mem_univ y))
  rw [hy, Ideal.map_bot, Scheme.IdealSheafData.stalkIdeal_eq_top_of_notMem_support I hη] at h1
  exact top_ne_bot h1

/-- An ideal on a smooth integral complex variety that is nonzero at every point is the ideal of a
triple with empty boundary. -/
theorem exists_triple_of_ideal {X : Scheme} (x : X ⟶ 𝐒) [IsIntegral X] [Smooth x] [IsSeparated x]
    [QuasiCompact x] {I : X.IdealSheafData} (hI : I.IsNonzeroEverywhere) :
    ∃ (T : Triple ℂ) (h : T.X.left = X), T.X.hom = eqToHom h ≫ x ∧ T.I = I.comap (eqToHom h) ∧
      T.E = .empty _ := by
  have hft : FiniteType x := inferInstance
  refine ⟨{ X := AlgScheme.ofHom x hft inferInstance
            smoothOfRelativeDimension := Smooth.exists_smoothOfRelativeDimension x
            I := I
            isNonzeroEverywhere := hI
            E := .empty X
            isSnc := isSnc_empty_of_smooth x }, rfl, ?_, ?_, rfl⟩
  · exact (Category.id_comp x).symm
  · exact (Scheme.IdealSheafData.comap_id I).symm

end HodgeAtoms
