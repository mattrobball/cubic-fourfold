module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_base_change.pushout_of_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.pushout_legs

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
universe u

/-- Pulling back a pushout of two pointed prestable families along two markings to a scheme
over the base, where the two legs are over the base, gives a pushout of the pulled-back
families, with the pulled-back legs. -/
theorem pointedPrestable_pushout_pullback {U V : Scheme.{u}} {n₁ n₂ m : ℕ} {i₁ : Fin n₁}
    {i₂ : Fin n₂} (P₁ : PointedPrestableFamily U n₁) (P₂ : PointedPrestableFamily U n₂)
    (P : PointedPrestableFamily U m) (a : P₁.total ⟶ P.total) (b : P₂.total ⟶ P.total)
    (hpo : IsPushout (P₁.marking i₁) (P₂.marking i₂) a b)
    (ha : a ≫ P.toBase = P₁.toBase) (hb : b ≫ P.toBase = P₂.toBase) (g : V ⟶ U) :
    ∃ (ã₁ : (P₁.pullback g).total ⟶ (P.pullback g).total)
      (ã₂ : (P₂.pullback g).total ⟶ (P.pullback g).total),
      IsPushout ((P₁.pullback g).marking i₁) ((P₂.pullback g).marking i₂) ã₁ ã₂ ∧
      ã₁ ≫ pullback.fst P.toBase g = pullback.fst P₁.toBase g ≫ a ∧
      ã₁ ≫ pullback.snd P.toBase g = pullback.snd P₁.toBase g ∧
      ã₂ ≫ pullback.fst P.toBase g = pullback.fst P₂.toBase g ≫ b ∧
      ã₂ ≫ pullback.snd P.toBase g = pullback.snd P₂.toBase g := by
  haveI : IsClosedImmersion a := (isClosedImmersion_of_isPushout_legs hpo).1
  haveI : IsClosedImmersion b := (isClosedImmersion_of_isPushout_legs hpo).2
  refine ⟨pullback.lift (pullback.fst P₁.toBase g ≫ a) (pullback.snd P₁.toBase g)
      (by rw [Category.assoc, ha]; exact pullback.condition),
    pullback.lift (pullback.fst P₂.toBase g ≫ b) (pullback.snd P₂.toBase g)
      (by rw [Category.assoc, hb]; exact pullback.condition), ?_,
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _,
    pullback.lift_snd _ _ _⟩
  refine isPushout_sections_baseChange hpo P.toBase g ?_ (xf := pullback.fst P₁.toBase g)
    (xs := pullback.snd P₁.toBase g) ?_ (yf := pullback.fst P₂.toBase g)
    (ys := pullback.snd P₂.toBase g) ?_ (IsPullback.of_hasPullback P.toBase g)
    (P₁.pullback_marking_fst g _) (P₁.pullback_marking_snd g _)
    (P₂.pullback_marking_fst g _) (P₂.pullback_marking_snd g _)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  · rw [ha]; exact P₁.marking_comp_toBase _
  · rw [ha]; exact IsPullback.of_hasPullback _ _
  · rw [hb]; exact IsPullback.of_hasPullback _ _

end HodgeAtoms
