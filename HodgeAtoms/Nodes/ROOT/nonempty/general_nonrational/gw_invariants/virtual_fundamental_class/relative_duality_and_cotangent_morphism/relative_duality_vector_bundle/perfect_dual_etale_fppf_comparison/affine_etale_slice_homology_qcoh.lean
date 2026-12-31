module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presented_modules_closure
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits

public noncomputable section

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- On the slice over an affine étale object `U` of a Deligne--Mumford stack `X`, the homology
sheaves of a cochain complex of modules over the restricted structure sheaf whose terms are
quasi-coherent are quasi-coherent. -/
@[blueprint "affine_etale_slice_homology_qcoh"]
theorem affineEtaleSlice_homology_qcoh (X : StackInGroupoids.{u})
    (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
    (E : CochainComplex (SheafOfModules.{u + 1}
      ((structureSheaf X.toSchPseudofunctor).over U)) ℤ)
    (hE : ∀ j, (E.X j).IsQuasicoherent) (i : ℤ) :
    (E.homology i).IsQuasicoherent := by
  have toQc {F : SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over U)}
      (hF : Nonempty F.Presentation) : F.IsQuasicoherent :=
    isQuasicoherent_of_presentation.{u + 1} (C := Over U)
      (J := (etaleTopology X.toSchPseudofunctor).over U)
      (R := (structureSheaf X.toSchPseudofunctor).over U) (T := Over.mk (𝟙 U))
      Over.mkIdTerminal hF.some
  have pres {F : SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over U)}
      (hF : F.IsQuasicoherent) : Nonempty F.Presentation :=
    affineSlice_qcoh_presentation X hX U hU F hF
  have hKer {P Q : SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over U)}
      (f : P ⟶ Q) (hP : Nonempty P.Presentation) (hQ : Nonempty Q.Presentation) :
      Nonempty (CategoryTheory.Limits.kernel f).Presentation :=
    pres (affineSlice_kernel_qcoh X hX U hU f hP hQ)
  have hLift {P Q : SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over U)}
      (p : P ⟶ Q) [Epi p] (hK : Nonempty (CategoryTheory.Limits.kernel p).Presentation)
      (s : Q.sections) :
      ∃ t : P.sections, SheafOfModules.sectionsMap p t = s :=
    affineSlice_sections_lift X hX U hU p (toQc hK) s
  have hCyclesPres : Nonempty (E.cycles i).Presentation := by
    obtain ⟨P⟩ := hKer (E.d i (i + 1)) (pres (hE i)) (pres (hE (i + 1)))
    exact ⟨P.ofIsIso ((CategoryTheory.Limits.limit.isLimit _).conePointUniqueUpToIso
      (E.cyclesIsKernel i (i + 1) ((ComplexShape.up ℤ).next_eq' rfl))).hom⟩
  obtain ⟨P⟩ := nonempty_presentation_cokernel hKer hLift (E.toCycles (i - 1) i)
    (pres (hE (i - 1))) hCyclesPres
  exact toQc ⟨P.ofIsIso ((CategoryTheory.Limits.colimit.isColimit _).coconePointUniqueUpToIso
    (E.homologyIsCokernel (i - 1) i (CochainComplex.prev ℤ i))).hom⟩

end HodgeAtoms.Stack
