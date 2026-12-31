module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_q_exact_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeSingleIsFlatKFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.sourceData
import StacksFrontier.Algebra.Homology.CochainComplexPlusTruncation
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard

/-- The internal dual of a vector bundle placed in degree zero is represented
by its ordinary dual in degree zero. -/
theorem schemeDerivedDualOfSingleIso (X : Scheme.{0}) (V : X.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree X V) :
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    letI : MonoidalClosed (DerivedCategory X.Modules) := schemeDerivedClosed X
    Nonempty ((ihom ((DerivedCategory.singleFunctor X.Modules 0).obj V)).obj
        (𝟙_ (DerivedCategory X.Modules)) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.dual V)) := by
  letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
  letI : MonoidalClosed (DerivedCategory X.Modules) := schemeDerivedClosed X
  let A := SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)
  letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  let K := (CochainComplex.singleFunctor A 0).obj V
  let D := (sheafCochainDual X.sheaf).obj (Opposite.op K)
  let W : A := SheafOfModules.dual V
  let T := (CochainComplex.singleFunctor A 0).obj W
  have hW : Scheme.Modules.isFiniteLocallyFree X W := by
    letI := hV.1
    letI := hV.2
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := X.sheaf) V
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
  let e0 : D.X 0 ≅ W := e 0 ≪≫ eqToIso (by rw [neg_zero, hK]; rfl)
  let et : D ≅ T := Stacks.CochainComplex.isoSingleOfIsStrictly D 0 ≪≫
    (CochainComplex.singleFunctor A 0).mapIso e0
  have hd (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 0) : IsIso (TauCeti.dualTensorIhom (K.X i)) := by
    rw [le_antisymm hi' hi, hK]
    exact isIso_dualTensorIhom_of_isFiniteLocallyFree X.sheaf V hV
  letI dp := Classical.choice (boundedCochainDual_exactPairing X.sheaf K
    0 0 (fun i hi => hz i (by omega)) hd)
  let p := @exactPairingCongrLeft _ _ (SchemeFlatCochain.sourceData X.sheaf).monoidal T D K dp et.symm
  have hTflat := schemeSingleIsFlatKFlat X W 0 (schemeFiniteLocallyFree_flat X W hW)
  have hKflat := schemeSingleIsFlatKFlat X V 0 (schemeFiniteLocallyFree_flat X V hV)
  obtain ⟨pair⟩ := derivedQ_exactPairing X.sheaf T K hTflat.1 hTflat.2 hKflat.1 hKflat.2 p
  let W0 := (DerivedCategory.singleFunctor X.Modules 0).obj W
  let V0 := (DerivedCategory.singleFunctor X.Modules 0).obj V
  letI : ExactPairing W0 V0 := pair
  exact ⟨(TauCeti.ihomIsoTensorLeft W0 V0).app (𝟙_ (DerivedCategory X.Modules)) ≪≫ ρ_ W0⟩

end HodgeAtoms
