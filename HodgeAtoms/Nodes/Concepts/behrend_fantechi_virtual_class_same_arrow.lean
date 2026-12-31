module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_presentation_independence
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

variable {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
variable (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
variable (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
variable {r₁ r₀ : ℕ}

/-- Any two marked cones realizing this very obstruction morphism give the same class. -/
@[blueprint "behrend_fantechi_virtual_class_same_arrow"]
theorem behrendFantechiVirtualClass_sameArrow (W V : BehrendFantechiConeWitness hX hB p E r₁ r₀) :
    behrendFantechiVirtualClass hX hB p E W = behrendFantechiVirtualClass hX hB p E V := by
  apply behrendFantechiVirtualClass_presentationIndependence hX hB p E E W V (Iso.refl _) _ rfl
  exact (Category.id_comp E.morphism).trans
    ((congrArg (E.morphism ≫ ·)
      (dmCotangentIdentitySquareIso_self hX.1 hB.1 p.left E.presentation)).trans
        (Category.comp_id E.morphism)).symm

/-- The geometric hypotheses determine a unique Chow class, characterized by evaluation on
every marked cone. Only the proof of existence needs to exhibit one presentation. -/
@[blueprint "behrend_fantechi_virtual_class_unique"]
theorem behrendFantechiVirtualClass_unique (h : E.ConeHypotheses hX hB p r₁ r₀) :
    ∃! v : rationalChowGroup X.X (b + (r₀ : ℤ) - r₁),
      ∀ W : BehrendFantechiConeWitness hX hB p E r₁ r₀,
        behrendFantechiVirtualClass hX hB p E W = v := by
  obtain ⟨W⟩ := relativeBehrendFantechiConePresentation hX hB p E h
  exact ⟨behrendFantechiVirtualClass hX hB p E W,
    fun V => behrendFantechiVirtualClass_sameArrow hX hB p E V W, fun _ hv => (hv W).symm⟩

end HodgeAtoms.Stack
