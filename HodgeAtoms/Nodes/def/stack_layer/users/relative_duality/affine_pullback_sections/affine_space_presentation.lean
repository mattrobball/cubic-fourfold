module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.quasicoherent_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.OverTerminal
import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorFree
import StacksFrontier.AlgebraicGeometry.Spaces.InverseImageLocalPresentations

/-!
# Quasi-coherent modules on an étale site with an affine terminal chart

If the small étale site of a Deligne-Mumford stack has a terminal chart that is affine, every
quasi-coherent module has a global presentation.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe v u

/-- A sheaf of modules whose restriction to the slice over a terminal object has a presentation
has a presentation. -/
private theorem presentation_of_over_terminal {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} (S : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [HasSheafify (J.over T) AddCommGrpCat.{v}]
    [(J.over T).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (M : SheafOfModules.{v} S) (hM : Nonempty (M.over T).Presentation) :
    Nonempty M.Presentation := by
  obtain ⟨p⟩ := hM
  let F := SheafOfModules.overFunctor.{v} S T
  have hF : F.IsEquivalence := Stacks.SheafOfModules.isEquivalence_overFunctor S hT
  let E := F.asEquivalence
  let η : SheafOfModules.unit S ≅ E.inverse.obj (SheafOfModules.unit (S.over T)) :=
    E.unitIso.app (SheafOfModules.unit S) ≪≫
      E.inverse.mapIso (Stacks.Root.SheafOfModules.overFunctorUnitIso S T)
  have q : (E.inverse.obj (F.obj M)).Presentation :=
    SheafOfModules.Presentation.map (M := F.obj M) p E.inverse η
  exact ⟨q.ofIsIso (E.unitIso.inv.app M)⟩

/-- If the small étale site of a Deligne-Mumford stack has an affine terminal chart, every
quasi-coherent module on the stack has a global presentation. -/
@[blueprint "qcoh_presentation_of_affine_terminal_chart"]
theorem qcohPresentation_of_affine_terminal (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    {T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (hT : IsTerminal T)
    (hTa : IsAffineEtaleObject T)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hN : N.IsQuasicoherent) : Nonempty N.Presentation := by
  let e : ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor) ≅
      structureSheaf X.toSchPseudofunctor := structureSheafComparison X
  let E := sheafRestrictEquiv.{u + 1} e
  let M := E.inverse.obj N
  have hM : M.IsQuasicoherent := by
    refine (quasicoherent_restrict_of_isIso X hX (M := M)).mpr ?_
    exact (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso
        (E.counitIso.app N).symm hN
  obtain ⟨p⟩ := presentation_of_over_terminal (structureSheaf X.toSchPseudofunctor) hT M
    (affineSlice_qcoh_presentation X hX T hTa _ (sliceRestriction_isQuasicoherent M hM T))
  have q : (E.functor.obj M).Presentation :=
    Stacks.SheafOfModules.presentationRestrictScalars e p
  exact ⟨q.ofIsIso (E.counitIso.hom.app N)⟩

end HodgeAtoms.Stack
