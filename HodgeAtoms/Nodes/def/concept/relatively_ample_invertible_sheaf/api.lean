module
public import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf
import all HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf
public section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The defining conditions of relative ampleness of an invertible sheaf, usable without
unfolding the definition. -/
theorem isSheafRelativelyAmple_iff {S W : Scheme.{u}} (w : W ⟶ S)
    (L : InvertibleSheaf W) :
    IsSheafRelativelyAmple w L ↔
      QuasiCompact w ∧
        ∀ s : S, ∃ V : S.Opens, s ∈ V ∧
          ∃ m : ℕ, 0 < m ∧
            ∃ (F : QuasicoherentSheaf (V : Scheme.{u}))
              (_ : Scheme.Modules.isFiniteLocallyFree (V : Scheme.{u}) F.obj),
              let A := ((gradedSymmetricAlgebra (V : Scheme.{u})).obj F).obj
              ∃ (j : (w ⁻¹ᵁ V).toScheme ⟶ A.relativeProj),
                IsImmersion j ∧
                j ≫ A.relativeProjToBase = morphismRestrict w V ∧
                Nonempty ((TauCeti.tensorPow ((InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L) m).obj ≅
                  (Scheme.Modules.pullback j).obj (A.relativeProjTwistingSheaf 1)) :=
  Iff.rfl

end HodgeAtoms
