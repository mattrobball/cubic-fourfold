module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_index
import all HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_index

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

theorem seidelSectionInverseEuler_def
    (F Y : Over S) [AlgebraicGeometry.IsIntegral F.left] [Smooth F.hom]
    [IsProjective F.hom] [ModObj T Y]
    (i : F ⟶ Y)
    (h : letI : ModObj T F := ModObj.trivialAction T F
      ∃ hcl : IsClosedImmersion i.left,
        IsModHom T i ∧
          (letI := hcl
           Scheme.Modules.isFiniteLocallyFree F.left (Scheme.Hom.conormal i.left).obj)) :
    seidelSectionInverseEuler F Y i h = (by
      letI : ModObj T F := ModObj.trivialAction T F
      letI : IsClosedImmersion i.left := h.choose
      letI : IsModHom T i := h.choose_spec.1
      letI : ModObj T (Over.mk F.hom) := ModObj.trivialAction T (Over.mk F.hom)
      letI : ModObj T (Over.mk Y.hom) := (inferInstance : ModObj T Y)
      letI : IsLocallyNoetherian F.left := LocallyOfFiniteType.isLocallyNoetherian F.hom
      letI : Flat (T).hom := by
        rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
        exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
      let N := FiniteLocallyFreeSheaf.dual
        ⟨(Scheme.Hom.conormal i.left).obj, h.choose_spec.2⟩
      let L := equivariantNormalLinearization (G := T) i h.choose_spec.2
      let D := CharacterWeightDecomposition.ofLinearization F.hom N.obj L rfl
      let V (α : ℤ) : FiniteLocallyFreeSheaf F.left :=
        ⟨(D.summand (-α)).toSheafOfModules,
          characterWeightSummand_locallyFree F.hom N.obj N.property L rfl D (-α)⟩
      exact seidelWeightSplitInverseEulerIndex
        { scheme := F.left, structureMap := F.hom } V) := by
  rfl

end HodgeAtoms
