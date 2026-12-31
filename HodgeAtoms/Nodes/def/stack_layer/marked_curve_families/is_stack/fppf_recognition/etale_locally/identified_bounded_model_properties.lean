module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilies
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Defs
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.absolute_relocalized_restriction
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.native_chart_property_of_atlas
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_proper
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize
import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase

import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.identified_bounded_model_arrow_iso
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.identified_bounded_model_chart_property

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Identify a supplied bounded model with the canonical relative restriction and
transport chart properties and properness across the resulting actual isomorphisms. -/
@[blueprint "identified_bounded_model_properties"]
theorem identified_bounded_model_properties (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hZ : B.Contains Stacks.AlgebraicGeometry.integerBase) {T : Scheme.{u}}
    (T₀ : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ) (X₀ : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase hZ)
    (r : X₀ ⟶ Stacks.AlgebraicGeometry.schemeSpace T₀) (X : SchemePresheaf.{u})
    (hX : Spaces.IsAlgebraicSpace X) (π : X ⟶ yoneda.obj T)
    (eT : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj T₀ ≅ T)
    (eX : X₀.obj ≅ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).op ⋙ X)
    (hcompat : ∀ (V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ) (x : X₀.obj.obj (op V)),
      π.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj V))
          (eX.hom.app (op V) x) =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).map (r.hom.app (op V) x) ≫ eT.hom)
    (p : EtalePresentation X) (hp : B.Contains p.U) :
    (∀ (P : MorphismProperty Scheme.{u}) [P.RespectsIso],
      Stacks.AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget P → P (yoneda.preimage (p.a ≫ π)) →
      Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B Stacks.AlgebraicGeometry.integerBase hZ P r.hom) ∧
    (IsProperHom π → Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase hZ r.hom) := by
  have hT : B.Contains T := B.contains_of_mono eT.inv T₀.left.property
  let g : B.obj hT ⟶ B.obj hZ := ObjectProperty.homMk (specULiftZIsTerminal.from T)
  let T₁ : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ := Over.mk g
  have hG := StacksBridge.isAlgebraicSpace_spaceRestriction B T hT X hX π p hp
  let G : Stacks.AlgebraicGeometry.AlgebraicSpaces B T hT :=
    ⟨(StacksBridge.spaceRestriction B T hT X π).toFunctor, hG⟩
  let D := (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T Stacks.AlgebraicGeometry.integerBase hT hZ g).obj G
  let q := Stacks.AlgebraicGeometry.algebraicSpaceMap B Stacks.AlgebraicGeometry.integerBase hZ T₁ D
  obtain ⟨E, eB, hsq⟩ := identified_bounded_model_arrow_iso B hZ T₀ X₀ r
    X hX π eT eX hcompat p hp
  constructor
  · exact identified_bounded_model_chart_property B hZ T₀ X₀ r X hX π eT eX
      hcompat p hp
  · intro h
    have hcan : Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase hZ q.hom :=
      (StacksBridge.isProperHom_iff_isProper_spaceRestriction B Stacks.AlgebraicGeometry.integerBase hZ T₁
        X hX π p hp hG).mp h
    have key := (Stacks.AlgebraicGeometry.Space.isProper_comp_isIso_iff B Stacks.AlgebraicGeometry.integerBase hZ q.hom
      (yoneda.map eB.hom)).mpr hcan
    rw [← hsq] at key
    exact (Stacks.AlgebraicGeometry.Space.isProper_isIso_comp_iff B Stacks.AlgebraicGeometry.integerBase hZ E.hom r.hom).mp key

end HodgeAtoms.Stack
