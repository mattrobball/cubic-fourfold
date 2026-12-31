module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Defs
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.identified_bounded_model_arrow_iso
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.native_chart_property_of_atlas
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Chart-property transfer through the actual arrow isomorphism, independently
of the inherited properness bridge and its unresolved quasi-compactness lemmas. -/
@[blueprint "identified_bounded_model_chart_property"]
theorem identified_bounded_model_chart_property (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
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
    ∀ (P : MorphismProperty Scheme.{u}) [P.RespectsIso],
      Stacks.AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget P → P (yoneda.preimage (p.a ≫ π)) →
      Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B Stacks.AlgebraicGeometry.integerBase hZ P r.hom := by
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
  intro P _ hP h
  have hcan := native_chart_property_of_atlas B Stacks.AlgebraicGeometry.integerBase hZ T₁ X π p hp hG P hP h
  have key := (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_comp_iso_iff B Stacks.AlgebraicGeometry.integerBase hZ P
    q.hom (yoneda.map eB.hom)).mpr hcan
  rw [← hsq] at key
  exact (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iso_comp_iff B Stacks.AlgebraicGeometry.integerBase hZ P E.hom r.hom).mp key

end HodgeAtoms.Stack
