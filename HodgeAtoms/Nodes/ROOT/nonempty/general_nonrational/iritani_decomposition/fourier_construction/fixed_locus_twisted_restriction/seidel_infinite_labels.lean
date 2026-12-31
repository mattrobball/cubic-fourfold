module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.split_torus_points
public import Other.AlgebraicGeometry.ComplexPoint.ClosedImmersion
public section

open AlgebraicGeometry CategoryTheory Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
theorem seidelInfiniteLabels {E : Over S} (p : E ⟶ (T).X) [IsFinite p.left]
    (surj : Function.Surjective (fun f : Over.mk (𝟙 S) ⟶ E => f ≫ p)) : ¬Finite E.left := by
    intro hfin
    let W := Over.mk (𝟙 S)
    have : LocallyOfFiniteType E.hom := by rw [← Over.w p]; infer_instance
    have hE : Finite (ComplexPoint E) := Finite.of_injective _
      (ComplexPoint.underlying_injective_of_locallyOfFiniteType (X := E))
    have hT : Finite (ComplexPoint (T).X) := Finite.of_surjective _ surj
    have : Finite (𝟙_ (Over S) ⟶ (T).X) := hT
    have hfinT : Finite ((S).asOver S ⟶ (T).X) := Finite.of_injective _
      (Iso.homCongr (ClosedPointAction.baseIso (R := ℂ)) (Iso.refl (T).X)).injective
    have he : Finite (ULift.{0} (Fin 1) → ℂˣ) :=
      Finite.of_surjective _ (TauCeti.SplitTorus.schemePointsMulEquiv
        (R := ℂ) (A := ℂ) (sigma := ULift.{0} (Fin 1))).surjective
    have : Finite ℂˣ := Finite.of_injective (fun u : ℂˣ => fun _ : ULift.{0} (Fin 1) => u)
      (fun _ _ h => congrFun h ⟨0⟩)
    suffices Finite ℂ from not_finite ℂ
    exact Finite.of_surjective (fun o : Option ℂˣ => (o.map Units.val).getD 0) (by
      intro z
      by_cases hz : z = 0
      · exact ⟨none,hz.symm⟩
      · exact ⟨some (Units.mk0 z hz),rfl⟩)
end HodgeAtoms
