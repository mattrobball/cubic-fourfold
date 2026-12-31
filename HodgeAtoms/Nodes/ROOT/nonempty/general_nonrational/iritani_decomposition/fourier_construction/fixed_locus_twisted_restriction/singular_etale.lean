module
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Etale

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms

/-- The singular ideal of a nodal curve pulls back under simultaneous
étale maps on the base and the total space. -/
theorem bigJFixed_singular_etale {R S : Type} [CommRing R] [CommRing S]
    {X Y : Scheme.{0}} [X.Over (Spec (.of S))] [Y.Over (Spec (.of R))]
    (hX : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of S)))
    (hY : AtWorstNodalOfRelativeDimensionOne (Y ↘ Spec (.of R)))
    (u : X ⟶ Y) (v : Spec (.of S) ⟶ Spec (.of R)) [Etale u] [Etale v]
    (h : u ≫ (Y ↘ Spec (.of R)) = (X ↘ Spec (.of S)) ≫ v) :
    letI := hX.syntomic
    letI := hY.syntomic
    X.singularLocus S = (Y.singularLocus R).comap u := by
  have hx := hX.syntomic
  have hy := hY.syntomic
  obtain ⟨φ,rfl⟩ := Spec.map_surjective v
  let := φ.hom.toAlgebra
  let p := Y ↘ Spec (.of R)
  let q := X ↘ Spec (.of S)
  let Z := pullback p (Spec.map φ)
  let g := pullback.fst p (Spec.map φ)
  let r := pullback.snd p (Spec.map φ)
  let : Z.Over (Spec (.of S)) := OverClass.ofHom r
  let w := pullback.lift u q h
  have hw : w ≫ g = u := pullback.lift_fst _ _ _
  have : Etale (w ≫ g) := hw.symm ▸ (inferInstance : Etale u)
  have : Etale w := Etale.of_comp w g
  have : w.IsOver (Spec (.of S)) := ⟨pullback.lift_snd _ _ _⟩
  have hp : IsPullback g (Z ↘ Spec (.of S)) p (Spec.algebraMap R S) :=
    IsPullback.of_hasPullback _ _
  have hz := (MorphismProperty.of_isPullback hp hY).syntomic
  rw [Scheme.singularLocus_eq_comap_of_etale w,
    Scheme.singularLocus_eq_comap_of_isPullback hp,
    ← Scheme.IdealSheafData.comap_comp, hw]

end HodgeAtoms
