module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data

public section

open AlgebraicGeometry CategoryTheory DirectSum
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- A twisted coordinate inclusion embeds the sections over an affine open, as a graded algebra,
into the coordinate quotient, with degree `d` image the classes of the sections of weight `d r`. -/
@[blueprint "twisted_coordinate_inclusion_sections"]
theorem IsTwistedCoordinateInclusion.exists_injective_range_eq
    {S X Y : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ S}
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)] {p : Over.mk x ⟶ Over.mk y}
    {chamber : RelativeGitChamber x y p}
    {A : CommMon (GradedObject ℕ Y.Modules)} [∀ d, (A.X d).IsQuasicoherent]
    {i : X ⟶ A.relativeProj} {hi : i ≫ A.relativeProjToBase = p.left}
    {Q : RelativeProjCoordinateQuotient A i p.left hi}
    {weight : (W : Y.Opens) → (d : ℕ) → ℤ → Set Γ(A.X d, W)}
    {twistingIso : ∀ d : ℕ, (Scheme.Modules.pullback i).obj
      (A.relativeProjTwistingSheaf (d : ℤ)) ≅ chamber.gradedSheaf d}
    {r : ℤ} {hr : r ∈ chamber.twists} {D : QuasiCoherentGradedAlgebra Y}
    {φ : D.obj ⟶ (chamber.invariantGradedAlgebra r hr).obj}
    (h : IsTwistedCoordinateInclusion chamber A i hi Q weight twistingIso r hr φ)
    (W : Y.affineOpens) :
    ∃ j : D.obj.gradedSectionsGrading W.1 →ₐᵍ[Γ(Y, W.1)] (Q.ideal W).quotientGrading,
      Function.Injective j ∧ ∀ d : ℕ,
        (fun z => j z) '' (D.obj.gradedSectionsGrading W.1 d : Set (⨁ n, Γ(D.obj.X n, W.1))) =
          (fun s : Γ(A.X d, W.1) => Ideal.Quotient.mk (Q.ideal W).toIdeal (DirectSum.of _ d s)) ''
            weight W.1 d ((d : ℤ) * r) := by
  obtain ⟨j, hj, h'⟩ := h W
  refine ⟨j, hj, fun d => ?_⟩
  have e := congrArg (Set.image Subtype.val) (h' d).1
  rw [← Set.range_comp, ← Set.range_comp] at e
  rw [Set.image_eq_range, Set.image_eq_range]
  exact e

end HodgeAtoms
