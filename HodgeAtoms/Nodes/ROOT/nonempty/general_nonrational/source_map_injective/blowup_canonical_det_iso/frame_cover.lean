module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

universe u

variable {X : Scheme.{u}}

/-- Every finite locally free sheaf of constant rank `d` on a scheme is free on `ULift (Fin d)`
over every member of an open cover. This is the frame cover needed to trivialize determinants
locally. -/
theorem exists_frame_cover (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X) {d : ℕ}
    (hd : ∀ x, E.rank x = d) :
    ∃ (I : Type u) (U : I → X.Opens),
      (Opens.grothendieckTopology X).CoversTop U ∧
        ∀ i, Nonempty (SheafOfModules.free (R := X.ringCatSheaf.over (U i))
          (ULift.{u} (Fin d)) ≅ E.obj.over (U i)) := by
  classical
  have hchoice : ∀ x : X,
      ∃ (U : X.Opens) (_ : x ∈ U) (σ : (E.obj.over U).GeneratingSections),
        IsIso σ.π ∧ Finite σ.I := fun x ↦ E.exists_generatingSections x
  choose U hx σ hσ hfin using hchoice
  have hcard : ∀ x, Nat.card (σ x).I = d := fun x ↦ by
    haveI := hσ x
    rw [← TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_eq_natCard
      E (hx x) (σ x), hd x]
  refine ⟨X, U, ?_, fun x ↦ ?_⟩
  · rw [Opens.coversTop_iff]
    exact le_antisymm le_top fun y _ ↦ le_iSup U y (hx y)
  · refine ⟨?_⟩
    -- The free sheaf on `ULift (Fin d)` is the free sheaf on `σ x).I` transported along the
    -- cardinality equivalence, and `σ x).π` identifies the latter with `E` over `U x`.
    let e : (σ x).I ≃ Fin d := Finite.equivFinOfCardEq (hcard x)
    have hULift : ULift.{u} (Fin d) ≃ (σ x).I := Equiv.ulift.trans e.symm
    have hIso : SheafOfModules.free (R := X.ringCatSheaf.over (U x))
        (ULift.{u} (Fin d)) ≅
          SheafOfModules.free (R := X.ringCatSheaf.over (U x)) (σ x).I :=
      (SheafOfModules.freeFunctor (R := X.ringCatSheaf.over (U x))).mapIso hULift.toIso
    exact hIso ≪≫ asIso (σ x).π

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
