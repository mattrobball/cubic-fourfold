module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public section
open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- An invertible sheaf `L` on `W` is relatively ample for a quasi-compact morphism `w : W ⟶ S`
when, on a neighborhood of every point of `S`, some positive tensor power of `L` is the pullback
of `𝒪(1)` along an immersion over that neighborhood into the relative `Proj` of the symmetric
algebra of a finite locally free quasi-coherent sheaf. -/
@[blueprint "def.concept.relatively_ample_invertible_sheaf"]
noncomputable def IsSheafRelativelyAmple {S W : Scheme.{u}} (w : W ⟶ S)
    (L : InvertibleSheaf W) : Prop :=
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
              (Scheme.Modules.pullback j).obj (A.relativeProjTwistingSheaf 1))

end HodgeAtoms
