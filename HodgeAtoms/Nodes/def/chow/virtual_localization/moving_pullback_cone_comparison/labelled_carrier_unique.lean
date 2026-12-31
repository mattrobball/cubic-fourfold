module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.cell_cartesian
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.labelled_descent_unique
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.quotient_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.labelled_uniqueness

/-! # Uniqueness of a bundle with a labelled split torus linearization -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- A linearization for a cell is one for every equal cell. -/
@[blueprint "HodgeAtoms.isQuotientModuleLinearization_of_cell_eq"]
theorem isQuotientModuleLinearization_of_cell_eq {F : StackInGroupoids} {Q P : StackInGroupoids}
    (t : StackInGroupoids.Hom F Q) (p a : StackInGroupoids.Hom P F)
    (hF : IsDeligneMumford F) (hP : IsDeligneMumford P)
    (D : StackFiniteLocallyFreeModule Q) (M : DifferentialStackModules F)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D)) ≅ M)
    (lin : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback a hF hP).obj M)
    {c c' : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a ≫ t} (hc : c = c')
    (h : IsQuotientModuleLinearization t p a hF hP D M ε c lin) :
    IsQuotientModuleLinearization t p a hF hP D M ε c' lin :=
  hc ▸ h

/-- Two bundles on the quotient by the trivial action of the split torus which induce the same
linearized module have isomorphic carriers. -/
@[blueprint "HodgeAtoms.exists_carrierIso_of_labelledLinearizations"]
theorem exists_carrierIso_of_labelledLinearizations {k : Type} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (T : Grp (Over (Spec (CommRingCat.of k))))
    (e : T ≅ TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))
    (hF : IsDeligneMumford (OnBase F).X)
    (hFft : dmFiniteTypeProperStacks.IsFiniteTypeStack (OnBase F))
    (hP : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase F)).X)
    (D D' : StackFiniteLocallyFreeModule
      (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F
        (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))))
          F.val)).X)
    (M : DifferentialStackModules (OnBase F).X)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F
          (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))))
            F.val)).left D)) ≅ M)
    (ε' : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F
          (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))))
            F.val)).left D')) ≅ M)
    (lin : (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)) hF hP).obj M ≅
      (dmModulePullback (trivialDmStackGroupAction T F).smul hF hP).obj M)
    (h : IsLabelledQuotientModuleLinearization
      (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F T e hF hP D M ε lin)
    (h' : IsLabelledQuotientModuleLinearization
      (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F T e hF hP D' M ε' lin) :
    Nonempty (D.carrier ≅ D'.carrier) := by
  rw [isLabelledQuotientModuleLinearization_iff] at h h'
  obtain ⟨w, h⟩ := h
  obtain ⟨w', h'⟩ := h'
  have hc : w'.cell = w.cell := splitTorus_labelled_cell_unique F T e w' w
  exact exists_carrierIso_of_quotientLinearizations (OnBase F) _ _ _ hF hFft hP w.cell
    (splitTorus_labelledCell_cartesian F T e w) (stackActionQuotientAtlasMap_fppf_cover F _)
    D D' M ε ε' lin h
    (isQuotientModuleLinearization_of_cell_eq _ _ _ _ _ _ _ _ _ hc h')

end HodgeAtoms
