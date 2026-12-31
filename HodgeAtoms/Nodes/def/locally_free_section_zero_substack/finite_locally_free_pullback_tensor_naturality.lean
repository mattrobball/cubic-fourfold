module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Naturality of the pullback-tensor comparison of finite locally free sheaves. -/
@[blueprint "finite_locally_free_pullback_tensor_naturality"]
theorem finiteLocallyFree_pullback_tensor_naturality :
    let pb : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (A B : FiniteLocallyFreeSheaf T),
        (FiniteLocallyFreeSheaf.pullback f).obj (A ⊗ B) ≅
          (FiniteLocallyFreeSheaf.pullback f).obj A ⊗ (FiniteLocallyFreeSheaf.pullback f).obj B :=
      fun {T' T} f A B =>
        letI : A.obj.IsQuasicoherent :=
          letI : A.obj.IsLocallyFree := A.property.1
          inferInstance
        ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree T')
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f (A ⊗ B)) ≪≫
            (Scheme.Modules.pullback f).mapIso
              (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι A B).symm ≪≫
            asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) A.obj B.obj) ≪≫
            MonoidalCategory.tensorIso
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f A).symm)
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f B).symm) ≪≫
            Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T').ι
              ((FiniteLocallyFreeSheaf.pullback f).obj A)
              ((FiniteLocallyFreeSheaf.pullback f).obj B))
    ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) {A B A' B' : FiniteLocallyFreeSheaf T}
      (α : A ≅ A') (β : B ≅ B'),
      pb f A B ≪≫
        MonoidalCategory.tensorIso
          ((FiniteLocallyFreeSheaf.pullback f).mapIso α)
          ((FiniteLocallyFreeSheaf.pullback f).mapIso β) =
      (FiniteLocallyFreeSheaf.pullback f).mapIso (MonoidalCategory.tensorIso α β) ≪≫ pb f A' B' := by
  intro pb T' T f A B A' B' α β
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp [pb]
  simp only [← MonoidalCategory.tensorHom_comp_tensorHom]
  rw [Functor.OplaxMonoidal.δ_natural_assoc]

end HodgeAtoms.Stack
