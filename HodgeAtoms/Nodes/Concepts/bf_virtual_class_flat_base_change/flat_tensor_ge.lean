module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_tensor_kflat_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api
import TauCeti.Algebra.Homology.Monoidal.KFlat.Shift
import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.LeftTExactness

public section
open CategoryTheory MonoidalCategory Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms
universe u w

/-- Derived tensor by a flat sheaf in degree zero preserves lower cohomology bounds. -/
theorem derivedTensorSingleFlatGE {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (M : SheafOfModules.{u} (ringCatSheaf R)) (hM : _root_.Flat R M)
    (E : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) (n : ℤ) [E.IsGE n] :
    letI := derived_monoidal_structure R
    ((DerivedCategory.singleFunctor _ 0).obj M ⊗ E).IsGE n := by
  let := derived_monoidal_structure R
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  let Q := DerivedCategory.Q (C := A)
  let K := Q.objPreimage E
  let e := Q.objObjPreimageIso E
  have : K.IsGE n := (DerivedCategory.isGE_Q_obj_iff K n).1
    (DerivedCategory.TStructure.t.isGE_of_iso e.symm n)
  let Y := K.truncGE n
  let eY : E ≅ Q.obj Y := e.symm ≪≫ asIso (Q.map (K.πTruncGE n))
  let P := (CochainComplex.singleFunctor A 0).obj M
  obtain ⟨hP, hflat⟩ := ringedSiteSingleIsFlatKFlat R M 0 hM
  have : P.IsKFlat := hP
  obtain ⟨m⟩ := derivedTensorKFlatModel R P hflat
  let row := ((curriedTensor A).mapBifunctorSingleRowZeroNatIso M).app Y
  have hy := Stacks.DerivedFunctor.isStrictlyGE_mapHomologicalComplex (tensorLeft M) Y n
  have h := (DerivedCategory.isGE_Q_obj_iff ((tensorLeft M).mapHomologicalComplex
    (ComplexShape.up ℤ) |>.obj Y) n).2 (by infer_instance)
  let iso := (tensorLeft (Q.obj P)).mapIso eY ≪≫ m.app (Q.obj Y) ≪≫
    P.kFlatTensorModelIso.app Y ≪≫ Q.mapIso row
  exact DerivedCategory.TStructure.t.isGE_of_iso iso.symm n

end HodgeAtoms
