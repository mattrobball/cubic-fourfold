module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.target_iso_good_quotient

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- The coordinate quotient map of a chamber is an affine good quotient over the base `S`, for an
action on the semistable locus compatible with the action on the whole space. -/
theorem EmbeddedRelativeGitChamberData.coordinateQuotientMap_affineGoodQuotient
    {S X Y : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ S}
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    {p : Over.mk x ⟶ Over.mk y}
    {A : CommMon (GradedObject ℕ Y.Modules)} [∀ d, (A.X d).IsQuasicoherent]
    {i : X ⟶ A.relativeProj} [IsClosedImmersion i] {hi : i ≫ A.relativeProjToBase = p.left}
    {weight : (W : Y.Opens) → (d : ℕ) → ℤ → Set Γ(A.X d, W)}
    {m : ℕ} {a : Fin m → ℤ}
    (c : EmbeddedRelativeGitChamberData x y p A i hi weight m a)
    (r : ℤ) (hr : r ∈ c.chamber.twists) :
    ∃ (f : Over.mk ((c.chamber.semistableLocus r hr).ι ≫ x) ⟶
        Over.mk ((c.coordinateChamber r hr).coordinateAlgebra.obj.relativeProjToBase ≫ y)),
      f.left = (c.coordinateQuotientMap r hr).left ∧
      ∃ act : ModObj (splitTorusOver S (Fin 1)).X
          (Over.mk ((c.chamber.semistableLocus r hr).ι ≫ x)),
        act.smul ≫ (Over.homMk (c.chamber.semistableLocus r hr).ι rfl :
            Over.mk ((c.chamber.semistableLocus r hr).ι ≫ x) ⟶ Over.mk x) =
          ((splitTorusOver S (Fin 1)).X ◁ (Over.homMk (c.chamber.semistableLocus r hr).ι rfl :
            Over.mk ((c.chamber.semistableLocus r hr).ι ≫ x) ⟶ Over.mk x)) ≫
            ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x) ∧
        ∃ hq : act.smul ≫ f = snd (splitTorusOver S (Fin 1)).X _ ≫ f,
          affineGoodQuotient (splitTorusOver S (Fin 1)).X _ _ act f hq := by
  obtain ⟨act, h1, hq, hg⟩ := (c.chamber.quotient r hr).2.2.2
  let := act
  obtain ⟨hq', hg'⟩ := affineGoodQuotient_comp_targetIso (c.chamber.quotient r hr).1
    ((Over.map y).mapIso (c.coordinateChamber r hr).relativeProjComparison) hq hg
  exact ⟨_, rfl, act, h1, hq', hg'⟩

end HodgeAtoms
