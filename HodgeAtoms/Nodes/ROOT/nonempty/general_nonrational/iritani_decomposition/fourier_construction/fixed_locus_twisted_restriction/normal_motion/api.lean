module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Unpack a normal weight decomposition: the equivariance data, finite local
freeness of the conormal sheaf, and the weight summands of the dual normal
bundle supported on the negated weights. -/
theorem bigJFixed_normal_motion_unpack (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V) :
    letI : ModObj (T).X (Over.mk F.over.hom) := ModObj.trivialAction (T).X (Over.mk F.over.hom)
    letI : ModObj (T).X (Over.mk Y.over.hom) := inferInstanceAs (ModObj (T).X Y.over)
    letI : Flat (T).X.hom := by
      rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
      exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
    letI : IsLocallyNoetherian F.over.left := LocallyOfFiniteType.isLocallyNoetherian F.over.hom
    let i' : Over.mk F.over.hom ⟶ Over.mk Y.over.hom := i
    ∃ (_ : IsClosedImmersion i'.left) (_ : IsModHom (T).X i')
      (hC : Scheme.Modules.isFiniteLocallyFree F.over.left (Scheme.Hom.conormal i'.left).obj),
      let D := CharacterWeightDecomposition.ofLinearization F.over.hom
        (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal i'.left).obj, hC⟩).obj
        (equivariantNormalLinearization (G := (T).X) i' hC) rfl
      (∀ b ∉ Wt, IsZero (D.summand (-b)).toSheafOfModules) ∧
        ∀ α : Wt, Nonempty ((V α).obj ≅ (D.summand (-α.val)).toSheafOfModules) :=
  hV

end HodgeAtoms
