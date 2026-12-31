module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chamber_quotient_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.twisted_invariant_algebra
import Hironaka.Scheme.ProjectiveBundle.Proper

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

/-- A projective invariant morphism with a relatively ample linearized line bundle carries
relative GIT chamber data for any nonempty set of twists. -/
theorem exists_relativeGitChamber
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S) [IsLocallyNoetherian X]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y) [IsGrothendieckProjective p.left]
    (actionY_trivial :
      ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk y) =
        snd (splitTorusOver S (Fin 1)).X (Over.mk y))
    (p_invariant :
      ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x) ≫ p =
        snd (splitTorusOver S (Fin 1)).X (Over.mk x) ≫ p)
    (L : InvertibleSheaf X) (ample : IsSheafRelativelyAmple p.left L)
    (lin : CoherentLinearizationGeneral (G := (splitTorusOver S (Fin 1)).X) x L.obj)
    (twists : Set ℤ) (nonempty : twists.Nonempty) :
    ∃ c : RelativeGitChamber x y p, c.lineBundle = L ∧ HEq c.linearization lin ∧
      c.twists = twists := by
  have proper : IsProper p.left := inferInstance
  have : QuasiCompact p.left := inferInstance
  have : QuasiSeparated p.left := inferInstance
  obtain ⟨characterTwist, spec, halg⟩ :=
    twistedInvariantAlgebra_exists x y p p_invariant L lin
  choose A sectionMap inj res range one mul using halg
  have quot := fun r : ℤ =>
    chamberQuotient_exists x y p r proper actionY_trivial p_invariant L ample lin
      (characterTwist r) (fun d U m => spec r d U m) (A r) (sectionMap r) (inj r) (res r)
      (range r) (one r) (mul r)
  exact ⟨{
    isProjective_p := inferInstance
    actionY_trivial := actionY_trivial
    p_invariant := p_invariant
    lineBundle := L
    relativelyAmple := ample
    linearization := lin
    characterTwist := characterTwist
    characterTwist_spec := fun r d U m => spec r d U m
    twists := twists
    twists_nonempty := nonempty
    invariantGradedAlgebra := fun r _ => A r
    sectionMap := fun r _ => sectionMap r
    sectionMap_injective := fun r _ => inj r
    sectionMap_res := fun r _ {_ _} h d s => res r h d s
    sectionMap_range_iff_invariant := fun r _ => range r
    sectionMap_one := fun r _ => one r
    sectionMap_mul := fun r _ => mul r
    quotient := fun r _ => Classical.choice (quot r) }, rfl, HEq.rfl, rfl⟩

end HodgeAtoms
