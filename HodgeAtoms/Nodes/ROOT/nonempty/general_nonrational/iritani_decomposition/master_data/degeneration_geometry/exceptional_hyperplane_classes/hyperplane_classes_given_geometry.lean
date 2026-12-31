module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.«def».projective_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_ideal_linearization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_classes_from_ideal_linearization
import Hironaka.Scheme.BlowUp.Glue.BlowUp
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "," e "]" =>
  ((Over.homMk (I).subschemeι rfl :
    Over.mk ((I).subschemeι ≫ (X).hom) ⟶ X) ⊗ₘ e).left.ker
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Given the degeneration geometry for a smooth connected projective complex variety
and a smooth connected closed subvariety of codimension at least two, the ordinary
and equivariant exceptional hyperplane classes exist on that same geometry. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_classes_given_geometry"]
theorem hyperplaneClassesGivenGeometry
    (X : Over S)
    (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [ConnectedSpace Z.subscheme] [AlgebraicGeometry.IsIntegral Z.subscheme]
    [Smooth (Z.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : Z.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι z))
    (g : degenerationGeometry X Z
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    Nonempty (DegenerationHyperplaneClasses g) := by
  haveI : IsProjective X.hom := hX.2
  haveI : LocallyOfFiniteType (Pline).hom :=
    inferInstanceAs (LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) S))
  haveI : LocallyOfFiniteType X.hom := inferInstance
  haveI : LocallyOfFiniteType (Limits.pullback.fst X.hom (Pline).hom) := inferInstance
  haveI : IsLocallyNoetherian (X ⊗ Pline).left :=
    LocallyOfFiniteType.isLocallyNoetherian
      (Limits.pullback.fst X.hom (Pline).hom ≫ X.hom)
  haveI : IsProper (masterBlowupCentre X Z).blowUpπ :=
    Scheme.IdealSheafData.blowUp.isProper_π (masterBlowupCentre X Z)
  haveI : IsLocallyNoetherian (Bl[X ⊗ Pline, masterBlowupCentre X Z]).left :=
    LocallyOfFiniteType.isLocallyNoetherian
      ((masterBlowupCentre X Z).blowUpπ ≫
        (Limits.pullback.fst X.hom (Pline).hom ≫ X.hom))
  obtain ⟨lin, hlin⟩ := hyperplaneIdealLinearizationExists X Z
    ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  obtain ⟨c, _⟩ := hyperplaneClassesFromIdealLinearization X hX Z r hr hcodim g lin hlin
  exact ⟨c⟩

end HodgeAtoms
