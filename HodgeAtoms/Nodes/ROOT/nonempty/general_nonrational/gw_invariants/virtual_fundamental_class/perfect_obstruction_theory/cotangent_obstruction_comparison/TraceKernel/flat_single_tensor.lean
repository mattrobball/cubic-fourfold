module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.flat_single_row
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.flat_tensor_localization
import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.unit_flat_terms

public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512 in
/-- The single-term tensor comparison is natural in the arbitrary right module.
Its value is specified after precomposition by any flat-term K-flat model. -/
theorem flatSingleTensorComparison.{u, w} {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (V : SheafOfModules.{u} (ringCatSheaf R)) (hV : _root_.Flat R V) (j : ℤ) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
    let K := (CochainComplex.singleFunctor A 0).obj V
    let S := CochainComplex.singleFunctor A j
    let Q := DerivedCategory.Q (C := A)
    ∃ (hK : K.IsKFlat ∧ ∀ i, _root_.Flat R (K.X i))
      (e : DerivedCategory.singleFunctor A j ⋙ tensorLeft (Q.obj K) ≅
        tensorLeft V ⋙ DerivedCategory.singleFunctor A j),
      ∀ (M : A) (P : CochainComplex A ℤ) (hP : P.IsKFlat ∧ ∀ i, _root_.Flat R (P.X i))
        (p : P ⟶ S.obj M),
      (Q.obj K ◁ Q.map p) ≫ e.hom.app M =
        (ringedSiteDerivedFlatTensorIso R K P hK hP).hom ≫ Q.map (K ◁ p) ≫
          Q.map ((((curriedTensor A).mapBifunctorSingleRowZeroNatIso V).app (S.obj M) ≪≫
            (HomologicalComplex.singleMapHomologicalComplex (tensorLeft V)
              (ComplexShape.up ℤ) j).app M).hom) := by
  intro A
  let : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  let : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  intro K S Q
  let : Limits.PreservesFiniteLimits (tensorLeft V) := hV.1
  let : Limits.PreservesFiniteColimits (tensorLeft V) := hV.2
  have hK : K.IsKFlat ∧ ∀ i, _root_.Flat R (K.X i) := by
    refine ⟨CochainComplex.isKFlat_single_of_flat V 0, ?_⟩
    intro n
    by_cases hn : n = 0
    · subst n
      exact (exactFunctor _ _).prop_of_iso
        ((tensoringLeft A).mapIso
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 V).symm) hV
    · let U := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
      have hU : Limits.IsZero (U.X 1) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ A) 1 (by decide)
      have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 V n hn
      exact (exactFunctor _ _).prop_of_iso ((tensoringLeft A).mapIso (hU.iso hz))
        (unit_flat_terms R 1)
  obtain ⟨l, hl⟩ := flatTensorLeftLocalizationIso R K hK
  obtain ⟨r, hr⟩ := flatSingleRowTensorIso R V j
  refine ⟨hK, Functor.isoWhiskerLeft S l ≪≫ Functor.isoWhiskerRight r Q, ?_⟩
  intro M P hP p
  rw [← hl P hP, ← hr M]
  exact l.hom.naturality_assoc p (Q.map (r.hom.app M))

end HodgeAtoms.Stack
