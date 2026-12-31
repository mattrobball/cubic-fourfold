module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Algebra.Category.Ring.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import StacksFrontier.Algebra.Homology.CochainComplexPlusTruncation
public import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual

public noncomputable section

open CategoryTheory MonoidalCategory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u w

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- The derived internal dual of a finite locally free module placed in degree
zero is isomorphic to its ordinary internal-Hom dual placed in degree zero. -/
theorem ringedSiteSingleDualIso {C : Type u} [CategoryTheory.SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (V : SheafOfModules.{u} (ringCatSheaf R))
    (hV : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) V) :
    letI := derived_monoidal_structure R
    letI := derivedSheafMonoidalClosedData R
    Nonempty ((ihom ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V)).obj
        (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj
        ((ihom V).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))) := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  letI : MonoidalClosed (DerivedCategory A) := derivedSheafMonoidalClosedData R
  let K := (CochainComplex.singleFunctor A 0).obj V
  let D := (sheafCochainDual R).obj (Opposite.op K)
  let W : A := (ihom V).obj (𝟙_ A)
  let T := (CochainComplex.singleFunctor A 0).obj W
  have hz (i : ℤ) (hi : i ≠ 0) : IsZero (K.X i) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 V i hi
  have hK : K.X 0 = V := HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) 0 V
  let e (i : ℤ) : D.X i ≅ (ihom (K.X (-i))).obj (𝟙_ A) :=
    CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i
  have hdz (i : ℤ) (hi : i ≠ 0) : IsZero (D.X i) := by
    refine IsZero.of_iso ?_ (e i)
    apply (IsZero.iff_id_eq_zero _).2
    apply MonoidalClosed.uncurry_injective
    exact ((tensorRight _).map_isZero (hz (-i) (by omega))).eq_of_src _ _
  letI : D.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).2
    (fun i hi => hdz i hi.ne)
  letI : D.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff _ _).2
    (fun i hi => hdz i hi.ne')
  let e0 : D.X 0 ≅ W := e 0 ≪≫ eqToIso (by rw [neg_zero, hK])
  let et : D ≅ T := Stacks.CochainComplex.isoSingleOfIsStrictly D 0 ≪≫
    (CochainComplex.singleFunctor A 0).mapIso e0
  obtain ⟨hpair⟩ := derivedQ_exactPairing_of_bounded_finite_locally_free R K 0 0
    (fun i hi => hz i (by omega))
    (fun i hi1 hi2 => by rw [le_antisymm hi2 hi1, hK]; exact hV)
  letI : ExactPairing (DerivedCategory.Q.obj D)
      ((DerivedCategory.singleFunctor A 0).obj V) := hpair
  letI : ExactPairing ((DerivedCategory.singleFunctor A 0).obj W)
      ((DerivedCategory.singleFunctor A 0).obj V) :=
    exactPairingCongrLeft (DerivedCategory.Q.mapIso et.symm)
  exact ⟨TauCeti.ihomUnitIso _ _⟩

/-- A finite locally free module in degree zero and its ordinary dual in degree
zero form an exact pairing in the derived category. -/
theorem ringedSiteSingleExactPairing {C : Type u} [CategoryTheory.SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (V : SheafOfModules.{u} (ringCatSheaf R))
    (hV : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) V) :
    letI := derived_monoidal_structure R
    Nonempty (ExactPairing
      ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj
        ((ihom V).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))))
      ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V)) := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  let K := (CochainComplex.singleFunctor A 0).obj V
  let D := (sheafCochainDual R).obj (Opposite.op K)
  let W : A := (ihom V).obj (𝟙_ A)
  let T := (CochainComplex.singleFunctor A 0).obj W
  have hz (i : ℤ) (hi : i ≠ 0) : IsZero (K.X i) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 V i hi
  have hK : K.X 0 = V := HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) 0 V
  let e (i : ℤ) : D.X i ≅ (ihom (K.X (-i))).obj (𝟙_ A) :=
    CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i
  have hdz (i : ℤ) (hi : i ≠ 0) : IsZero (D.X i) := by
    refine IsZero.of_iso ?_ (e i)
    apply (IsZero.iff_id_eq_zero _).2
    apply MonoidalClosed.uncurry_injective
    exact ((tensorRight _).map_isZero (hz (-i) (by omega))).eq_of_src _ _
  letI : D.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).2
    (fun i hi => hdz i hi.ne)
  letI : D.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff _ _).2
    (fun i hi => hdz i hi.ne')
  let e0 : D.X 0 ≅ W := e 0 ≪≫ eqToIso (by rw [neg_zero, hK])
  let et : D ≅ T := Stacks.CochainComplex.isoSingleOfIsStrictly D 0 ≪≫
    (CochainComplex.singleFunctor A 0).mapIso e0
  obtain ⟨hpair⟩ := derivedQ_exactPairing_of_bounded_finite_locally_free R K 0 0
    (fun i hi => hz i (by omega))
    (fun i hi1 hi2 => by rw [le_antisymm hi2 hi1, hK]; exact hV)
  letI : ExactPairing (DerivedCategory.Q.obj D)
      ((DerivedCategory.singleFunctor A 0).obj V) := hpair
  exact ⟨exactPairingCongrLeft (DerivedCategory.Q.mapIso et.symm)⟩

end HodgeAtoms
