module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import all HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
theorem associatedBundle_smoothProjective_properties
    {S : Scheme} [IsReduced S] {G U X B : Over S} {m s : ℕ}
    [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension s B.hom]
    {actU : G ⊗ U ⟶ U} {actX : G ⊗ X ⟶ X} {π : U ⟶ B}
    [Surjective π.left] [Flat π.left] [LocallyOfFinitePresentation π.left]
    {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle actU actX π Y cover)
    (hInt : AlgebraicGeometry.IsIntegral
      ((Over.map B.hom).obj (∏ᶜ fun _ : Fin 3 => Y)).left)
    (hProj : IsProjective ((Over.map B.hom).obj (∏ᶜ fun _ : Fin 3 => Y)).hom) :
    let Z := (Over.map B.hom).obj Y
    AlgebraicGeometry.IsIntegral Z.left ∧ IsProjective Z.hom ∧
      SmoothOfRelativeDimension (m + s) Z.hom := by
  intro Z
  have hsm : SmoothOfRelativeDimension m Y.hom := by
    have : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension m) :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (P := @SmoothOfRelativeDimension m)
        (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension m))
    have : MorphismProperty.DescendsAlong (@SmoothOfRelativeDimension m)
        (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
      MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation _
    exact MorphismProperty.of_isPullback_of_descendsAlong (P := @SmoothOfRelativeDimension m)
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
      ((Over.forget S).map_isPullback h.1.flip)
      ⟨⟨(inferInstance : Surjective π.left), (inferInstance : Flat π.left)⟩,
        (inferInstance : LocallyOfFinitePresentation π.left)⟩
      (inferInstance : SmoothOfRelativeDimension m (pullback.fst U.hom X.hom))
  have hZ : SmoothOfRelativeDimension (m + s) Z.hom :=
    smoothOfRelativeDimension_comp m s Y.hom B.hom
  let P := (Over.map B.hom).obj (∏ᶜ fun _ : Fin 3 => Y)
  let p : P ⟶ Z := (Over.map B.hom).map (Pi.π (fun _ : Fin 3 => Y) 0)
  let δ : Z ⟶ P := (Over.map B.hom).map (Pi.lift (fun _ : Fin 3 => 𝟙 Y))
  have hδ : δ.left ≫ p.left = 𝟙 Z.left := by
    have e : δ ≫ p = 𝟙 Z := by
      unfold δ p
      rw [← Functor.map_comp, Pi.lift_comp_π]
      exact (Over.map B.hom).map_id Y
    exact congrArg Over.Hom.left e
  refine ⟨?_, ?_, hZ⟩
  · have hs : Function.Surjective p.left := fun z =>
      ⟨δ.left z, congrArg (fun f : Z.left ⟶ Z.left => f z) hδ⟩
    have : Smooth Z.hom := SmoothOfRelativeDimension.smooth (m + s) Z.hom
    exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
      ⟨hs.irreducibleSpace p.left.continuous, Z.hom.isReduced_of_smooth⟩
  · have : IsSeparated (p.left ≫ Z.hom) := by rw [p.w]; infer_instance
    have : IsSeparated p.left := IsSeparated.of_comp p.left Z.hom
    have : IsClosedImmersion (δ.left ≫ p.left) := by rw [hδ]; infer_instance
    have : IsClosedImmersion δ.left := IsClosedImmersion.of_comp δ.left p.left
    obtain ⟨D⟩ := hProj.nonempty_presentation
    have := D.isClosedImmersion
    refine ⟨⟨⟨D.ambientDimension, δ.left ≫ D.immersion, ?_⟩⟩⟩
    rw [Category.assoc, D.immersion_toBase]
    exact δ.w

end HodgeAtoms
