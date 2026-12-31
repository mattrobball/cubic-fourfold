module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.LeftTExactness
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_right_derived_unit_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- Negative-degree vanishing for the unbounded total direct image of a morphism of
ringed topoi: the right derived functor is left t-exact, so the cohomology of the
direct image of a module placed in degree zero vanishes in every negative degree,
for every module and every ringed-topos morphism, with no quasi-coherence or
descent hypothesis. -/
@[blueprint "relative_cech_descent_module_higher_vanishing_negative"]
theorem relativeCechDescentModuleHigherVanishingNegative
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [_hAdd : (CategoryTheory.Sheaf.moduleDirectImage φ).Additive]
    (M : SheafOfModules (ringCatSheaf S)) (q : ℤ) (hq : q < 0) :
    Limits.IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules (ringCatSheaf R)) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor
            (SheafOfModules (ringCatSheaf S)) 0).obj M))) := by
  classical
  let A := SheafOfModules (ringCatSheaf S)
  let B := SheafOfModules (ringCatSheaf R)
  let G := CategoryTheory.Sheaf.moduleDirectImage φ
  let L := (DerivedCategory.singleFunctor A 0).obj M
  have hL : L.IsGE 0 := inferInstance
  let X : CochainComplex A ℤ := DerivedCategory.Q.objPreimage L
  have eX : DerivedCategory.Q.obj X ≅ L := DerivedCategory.Q.objObjPreimageIso L
  have hXGE : X.IsGE 0 := by
    rw [← DerivedCategory.isGE_Q_obj_iff]
    exact DerivedCategory.TStructure.t.isGE_of_iso eX.symm 0
  obtain ⟨R, -, hRGE⟩ := Stacks.CochainComplex.exists_injectiveResolution_isStrictlyGE 0 X
  have hKI : R.cocomplex.IsKInjective :=
    CochainComplex.isKInjective_of_injective R.cocomplex 0
  have hqi : QuasiIso R.ι := R.quasiIso
  have hRGE' : R.cocomplex.IsStrictlyGE 0 := hRGE
  have eL : L ≅ DerivedCategory.Q.obj R.cocomplex :=
    eX.symm ≪≫ asIso (DerivedCategory.Q.map R.ι)
  have hRep : ∀ Y : CochainComplex A ℤ,
      ∃ (I : CochainComplex A ℤ) (i : Y ⟶ I), QuasiIso i ∧ CochainComplex.IsKInjective I :=
    fun Y => unbounded_k_injective_replacement D K (ringCatSheaf S) Y
  let F₀ := G.mapHomologicalComplex (ComplexShape.up ℤ)
  let Qs : CochainComplex A ℤ ⥤ DerivedCategory A := DerivedCategory.Q
  let Qr : CochainComplex B ℤ ⥤ DerivedCategory B := DerivedCategory.Q
  let F := F₀ ⋙ Qr
  let W := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  let Th : HomotopyCategory A (ComplexShape.up ℤ) ⥤ DerivedCategory B :=
    G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let e : HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ Th ≅ F :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ))
        DerivedCategory.Qh ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F₀ (DerivedCategory.quotientCompQhIso B)
  obtain ⟨hDerived, hUnitIso⟩ :=
    HodgeAtoms.rightDerived_of_kInjective_replacement hRep F Th e
  have : F.HasRightDerivedFunctor W := hDerived
  let RF := F.totalRightDerived Qs W
  let unit := F.totalRightDerivedUnit Qs W
  have hU : IsIso (unit.app R.cocomplex) := hUnitIso R.cocomplex
  have eRF : RF.obj L ≅ Qr.obj (F₀.obj R.cocomplex) :=
    RF.mapIso eL ≪≫ (asIso (unit.app R.cocomplex)).symm
  have hmap : CochainComplex.IsStrictlyGE (F₀.obj R.cocomplex) 0 :=
    Stacks.DerivedFunctor.isStrictlyGE_mapHomologicalComplex G R.cocomplex 0
  have hQGE : (Qr.obj (F₀.obj R.cocomplex)).IsGE 0 := by
    have : CochainComplex.IsGE (F₀.obj R.cocomplex) 0 := inferInstance
    rw [DerivedCategory.isGE_Q_obj_iff]
    infer_instance
  have hRFGE : (RF.obj L).IsGE 0 :=
    DerivedCategory.TStructure.t.isGE_of_iso eRF.symm 0
  exact DerivedCategory.isZero_of_isGE (RF.obj L) 0 q hq

end HodgeAtoms.Stack
