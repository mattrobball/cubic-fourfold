module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Free
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.FinitePresentationDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line.api
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Flat
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

public section

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory

universe u

/-- Identify the pullback of the chart's actual local determinant line using
identifications of its two determinant factors. -/
@[blueprint "affine_local_determinant_identification"]
noncomputable def HodgeAtoms.affineLocalDeterminantIdentification
    {S W P X : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    (hsmooth : SmoothOfRelativeDimension d p) (hd : 1 ≤ d)
    (hi : HodgeAtoms.IsRegularClosedImmersion i)
    (hconormalRank : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
      Nonempty
        (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
          ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    (f : X ⟶ W) [Flat f]
    (D' C' : X.Modules) :
    letI : IsClosedImmersion i := hi.1
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules :=
      (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    let D := (SheafOfModules.exteriorPower W.sheaf d).obj ((Scheme.Modules.pullback i).obj Ω)
    let C := (SheafOfModules.exteriorPower W.sheaf (d - 1)).obj i.conormal.obj
    ∀ [D.IsQuasicoherent]
      (_ : (Scheme.Modules.pullback f).obj D ≅ D')
      (_ : (Scheme.Modules.pullback f).obj C ≅ C'),
      (Scheme.Modules.pullback f).obj (HodgeAtoms.localDeterminantLine p i d hsmooth hd hi
        hconormalRank) ≅
        D' ⊗ (ihom C').obj (𝟙_ X.Modules) := by
  intro α Ω D C _ eD eC
  haveI : C.IsFinitePresentation := by
    classical
    choose U hmem hbasis using hconormalRank
    have hcover : (Opens.grothendieckTopology W).CoversTop U := by
      rw [Opens.coversTop_iff, TopologicalSpace.IsOpenCover]
      exact top_unique fun w _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨w, hmem w⟩
    have hlocal (w : W) : (C.over (U w)).IsFinitePresentation := by
      let e := SheafOfModules.overExteriorPowerIso (d - 1)
          ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj) (U w) ≪≫
        (SheafOfModules.exteriorPower (W.sheaf.over (U w)) (d - 1)).mapIso
          (hbasis w).some.symm ≪≫
        SheafOfModules.exteriorPowerFreeIso (R := W.sheaf.over (U w))
          (ULift.{u} (Fin (d - 1))) (d - 1)
      exact (SheafOfModules.isFinitePresentation (W.ringCatSheaf.over (U w))).prop_of_iso
        e.symm (TauCeti.SheafOfModules.isFinitePresentation_free
          (R := W.ringCatSheaf.over (U w)) (Set.powersetCard (ULift.{u} (Fin (d - 1))) (d - 1)))
    exact SheafOfModules.IsFinitePresentation.of_coversTop C U hcover
  let F := Scheme.Modules.pullback f
  letI : C.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation C
  letI : Closed (show W.Modules from C) := inferInstance
  let comparison := ((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules)
  have hComparison : IsIso comparison := f.isIso_pullback_ihomComparison_app C (𝟙_ W.Modules)
  let eDual : F.obj ((ihom C).obj (𝟙_ W.Modules)) ≅ (ihom C').obj (𝟙_ X.Modules) :=
    @asIso _ _ _ _ comparison hComparison ≪≫
      (ihom (F.obj C)).mapIso (Scheme.Modules.pullbackObjUnitIso f) ≪≫
      (MonoidalClosed.internalHom.mapIso eC.symm.op).app (𝟙_ X.Modules)
  exact (Scheme.Modules.pullback f).mapIso
      (eqToIso (HodgeAtoms.localDeterminantLine_eq p i d hsmooth hd hi hconormalRank)) ≪≫
    @asIso _ _ _ _ (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) D ((ihom C).obj (𝟙_ W.Modules))) (Scheme.Modules.isIso_pullback_δ f D _) ≪≫
    MonoidalCategory.tensorIso eD eDual
