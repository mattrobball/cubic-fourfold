module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

instance finiteLocallyFreePullbackMonoidal {T' T : Scheme.{u}} (f : T' ⟶ T) :
    (FiniteLocallyFreeSheaf.pullback f).Monoidal := by
  let L := (Scheme.Modules.isFiniteLocallyFree T').lift
    ((Scheme.Modules.isFiniteLocallyFree T).ι ⋙ Scheme.Modules.pullback f)
    (fun E ↦ ⟨Scheme.Modules.isLocallyFree_pullback f E.obj,
      Scheme.Modules.isFinitePresentation_pullback f E.obj⟩)
  haveI : L.Monoidal := ObjectProperty.monoidalLift _ _ _
  exact Functor.Monoidal.transport (eqToIso (FiniteLocallyFreeSheaf.pullback_def f).symm)

/-- The underlying module morphism of the oplax tensor comparison of finite locally free
pullback equals the module pullback tensor comparison transported along the underlying-object
identifications. -/
@[blueprint "finite_locally_free_pullback_delta_hom"]
theorem finiteLocallyFree_pullback_delta_hom {T' T : Scheme.{u}} (f : T' ⟶ T) (A B : FiniteLocallyFreeSheaf T) :
    (Functor.OplaxMonoidal.δ (FiniteLocallyFreeSheaf.pullback f) A B).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f (A ⊗ B)) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) A.obj B.obj ≫
        (eqToHom ((FiniteLocallyFreeSheaf.pullback_obj_obj f A).symm) ⊗ₘ
          eqToHom ((FiniteLocallyFreeSheaf.pullback_obj_obj f B).symm)) := by
  let L : FiniteLocallyFreeSheaf T ⥤ FiniteLocallyFreeSheaf T' :=
    (Scheme.Modules.isFiniteLocallyFree T').lift
    ((Scheme.Modules.isFiniteLocallyFree T).ι ⋙ Scheme.Modules.pullback f)
    (fun E ↦ ⟨Scheme.Modules.isLocallyFree_pullback f E.obj,
      Scheme.Modules.isFinitePresentation_pullback f E.obj⟩)
  have hδ (A B : FiniteLocallyFreeSheaf T) :
      (Functor.OplaxMonoidal.δ L A B).hom =
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) A.obj B.obj := by
    rw [ObjectProperty.lift_δ_hom]
    rw [Functor.OplaxMonoidal.comp_δ]
    rw [ObjectProperty.ι_δ]
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp]
    simp only [ObjectProperty.ι_obj]
  let i : L ≅ FiniteLocallyFreeSheaf.pullback f :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_def f).symm
  have htransport := Functor.Monoidal.transport_δ i A B
  have hmap := congrArg
    (fun φ ↦ (Scheme.Modules.isFiniteLocallyFree T').ι.map φ) htransport
  simpa [finiteLocallyFreePullbackMonoidal, i, hδ,
    FiniteLocallyFreeSheaf.pullback_obj_obj, ObjectProperty.ι_map] using hmap

end HodgeAtoms.Stack
