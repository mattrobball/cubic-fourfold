module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- Birationality over the target makes the induced pullback on function fields an isomorphism. -/
@[blueprint "HodgeAtoms.birational_degree_functionFieldMapIso"]
theorem birational_degree_functionFieldMapIso
    {A B : Scheme.{u}} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B] (g : A ⟶ B)
    [IsDominant g]
    (hbirational : Scheme.BirationalOver g (𝟙 B)) :
    IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) := by
  classical
  rcases hbirational with ⟨e, he⟩
  letI : Nonempty e.source.toScheme := by
    rcases e.dense_source.nonempty with ⟨x, hx⟩
    exact ⟨⟨x, hx⟩⟩
  letI : Nonempty e.target.toScheme := by
    rcases e.dense_target.nonempty with ⟨x, hx⟩
    exact ⟨⟨x, hx⟩⟩
  letI : IrreducibleSpace e.source.toScheme := e.source.ι.isOpenEmbedding.irreducibleSpace
  letI : IrreducibleSpace e.target.toScheme := e.target.ι.isOpenEmbedding.irreducibleSpace
  have hmor : e.iso.hom ≫ e.target.ι = e.source.ι ≫ g := by
    simpa [Scheme.PartialIso.IsOver] using he
  let F : (e.source.toScheme ⟶ B) →
      Option (B.functionField ⟶ e.source.toScheme.functionField) := fun f =>
    if hf : IsDominant f then
      letI : IsDominant f := hf
      some (AlgebraicGeometry.Scheme.Hom.functionFieldMap f)
    else none
  have hmapEq :
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap (e.iso.hom ≫ e.target.ι)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (e.source.ι ≫ g)) := by
    have h := congrArg F hmor
    have hleft : IsDominant (e.iso.hom ≫ e.target.ι) := inferInstance
    have hright : IsDominant (e.source.ι ≫ g) := inferInstance
    dsimp [F] at h
    rw [dif_pos hleft, dif_pos hright] at h
    exact Option.some.inj h
  have hfield :
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap e.target.ι) ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap e.iso.hom) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap e.source.ι) := by
    simpa only [Scheme.Hom.functionFieldMap_comp] using hmapEq
  have htarget : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap e.target.ι) :=
    AlgebraicGeometry.isIso_functionFieldMap_of_isOpenImmersion e.target.ι
  have hsource : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap e.source.ι) :=
    AlgebraicGeometry.isIso_functionFieldMap_of_isOpenImmersion e.source.ι
  letI := htarget
  letI := hsource
  letI : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap g ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap e.source.ι)) := by
    rw [← hfield]
    infer_instance
  exact CategoryTheory.IsIso.of_isIso_comp_right (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) (AlgebraicGeometry.Scheme.Hom.functionFieldMap e.source.ι)

end HodgeAtoms
