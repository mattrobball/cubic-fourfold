module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.flat_single_tensor
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.flat_tensor_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.boundary_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists

public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

/-- A functor on derived categories computed degreewise by an exact functor
carries the boundary of a short exact sequence to the boundary of its image. -/
private theorem exactComparison_boundary
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [Limits.PreservesFiniteLimits F]
    [Limits.PreservesFiniteColimits F]
    (P : DerivedCategory A ⥤ DerivedCategory B)
    (α : DerivedCategory.Q ⋙ P ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    {E : ShortComplex A} (hE : E.ShortExact) (hN : (E.map F).ShortExact) :
    P.map (hE.singleδ ≫ ((DerivedCategory.singleFunctors A).shiftIso
          (1 : ℤ) (-1) 0 (by decide)).hom.app E.X₁) ≫
        derivedSingleCochainComparison F P α.hom (-1) E.X₁ =
      derivedSingleCochainComparison F P α.hom 0 E.X₃ ≫ hN.singleδ ≫
        ((DerivedCategory.singleFunctors B).shiftIso
          (1 : ℤ) (-1) 0 (by decide)).hom.app (F.obj E.X₁) := by
  let Q := DerivedCategory.Q (C := A)
  let W := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  let D := F.mapDerivedCategory
  let φ := F.mapDerivedCategoryFactors
  let β : P ≅ D := (Localization.fullyFaithfulWhiskeringLeft Q W (DerivedCategory B)).preimageIso
    (α ≪≫ φ.symm)
  have hβ (X : CochainComplex A ℤ) : β.hom.app (Q.obj X) ≫ φ.hom.app X = α.hom.app X := by
    have h := congr_app ((Localization.fullyFaithfulWhiskeringLeft Q W
      (DerivedCategory B)).map_preimage (α ≪≫ φ.symm).hom) X
    have h' : β.hom.app (Q.obj X) = α.hom.app X ≫ φ.inv.app X := h
    rw [h', Category.assoc, ← NatTrans.comp_app, φ.inv_hom_id]
    exact Category.comp_id _
  have hc (n : ℤ) (N : A) : β.hom.app ((DerivedCategory.singleFunctor A n).obj N) ≫
      derivedSingleCochainComparison F D φ.hom n N =
        derivedSingleCochainComparison F P α.hom n N := by
    rw [derivedSingleCochainComparison_eq_public, derivedSingleCochainComparison_eq_public]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (hβ ((CochainComplex.singleFunctor A n).obj N)))
  have hP : (D.obj ((DerivedCategory.singleFunctor A 0).obj E.X₁)).IsLE 0 := by
    have hB : DerivedCategory.TStructure.t.IsLE
        ((DerivedCategory.singleFunctor B 0).obj (F.obj E.X₁)) 0 :=
      (inferInstance : ((DerivedCategory.singleFunctor B 0).obj (F.obj E.X₁)).IsLE 0)
    exact DerivedCategory.TStructure.t.isLE_of_iso
      (X := (DerivedCategory.singleFunctor B 0).obj (F.obj E.X₁))
      ((F.mapDerivedCategorySingleFunctor 0).app E.X₁).symm 0
  have h := affineObstruction_boundary_evaluation F D φ.hom F (𝟙 F) hE hN hP
    (𝟙 _) (derivedSingleCochainComparison F D φ.hom 0 E.X₃) (𝟙 _)
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp, NatTrans.id_app,
      CategoryTheory.Functor.map_id])
  rw [Category.id_comp, Category.id_comp, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Category.comp_id] at h
  rw [← hc (-1), ← hc 0, Category.assoc, ← h]
  exact β.hom.naturality_assoc _ _

set_option synthInstance.maxSize 512 in
/-- Tensoring on the left with a flat module carries the boundary of a short
exact sequence to the boundary of the tensored sequence. The single-term
comparisons are the canonical ones in degrees zero and minus one. -/
theorem flatSingleTensorComparison_boundary.{u, w} {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (V : SheafOfModules.{u} (ringCatSheaf R)) (hV : _root_.Flat R V) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
    let S := DerivedCategory.singleFunctor A 0
    let c := fun j : ℤ => (flatSingleTensorComparison R V hV j).choose_spec.choose
    ∀ {E : ShortComplex A} (hE : E.ShortExact) (hN : (E.map (tensorLeft V)).ShortExact),
      (S.obj V ◁ (hE.singleδ ≫ ((DerivedCategory.singleFunctors A).shiftIso
          (1 : ℤ) (-1) 0 (by decide)).hom.app E.X₁)) ≫ (c (-1)).hom.app E.X₁ =
        (c 0).hom.app E.X₃ ≫ hN.singleδ ≫
          ((DerivedCategory.singleFunctors A).shiftIso
            (1 : ℤ) (-1) 0 (by decide)).hom.app (V ⊗ E.X₁) := by
  intro A
  let : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  let : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  intro S c E hE hN
  let : Limits.PreservesFiniteLimits (tensorLeft V) := hV.1
  let : Limits.PreservesFiniteColimits (tensorLeft V) := hV.2
  let K := (CochainComplex.singleFunctor A 0).obj V
  let Q := DerivedCategory.Q (C := A)
  have hK : K.IsKFlat ∧ ∀ i, _root_.Flat R (K.X i) :=
    (flatSingleTensorComparison R V hV 0).choose
  obtain ⟨l, hl⟩ := flatTensorLeftLocalizationIso R K hK
  let row := (curriedTensor A).mapBifunctorSingleRowZeroNatIso V
  let α : Q ⋙ tensorLeft (Q.obj K) ≅
      (tensorLeft V).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q :=
    l ≪≫ Functor.isoWhiskerRight row Q
  have hc (j : ℤ) (M : A) : (c j).hom.app M =
      derivedSingleCochainComparison (tensorLeft V) (tensorLeft (Q.obj K)) α.hom j M := by
    obtain ⟨r⟩ := (FlatKResolution.exists R).1 ((CochainComplex.singleFunctor A j).obj M)
    have : QuasiIso r.toK := r.quasi_iso
    have : IsIso (Q.map r.toK) := inferInstance
    rw [derivedSingleCochainComparison_eq_public]
    refine (cancel_epi (Q.obj K ◁ Q.map r.toK)).mp ?_
    refine ((flatSingleTensorComparison R V hV j).choose_spec.choose_spec M r.P
      ⟨r.kFlat, r.flat_terms⟩ r.toK).trans ?_
    rw [← hl r.P ⟨r.kFlat, r.flat_terms⟩]
    have hn := l.hom.naturality r.toK
    let s := (HomologicalComplex.singleMapHomologicalComplex (tensorLeft V)
      (ComplexShape.up ℤ) j).hom.app M
    have hs := Q.map_comp (row.hom.app ((CochainComplex.singleFunctor A j).obj M)) s
    exact ((congrArg (fun q => l.hom.app r.P ≫ Q.map (K ◁ r.toK) ≫ q) hs).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans
        (Category.assoc _ _ _)))).trans
          (congrArg (fun q => (Q.obj K ◁ Q.map r.toK) ≫ q) (Category.assoc _ _ _).symm)
  rw [hc, hc]
  exact exactComparison_boundary (tensorLeft V) (tensorLeft (Q.obj K)) α hE hN

end HodgeAtoms.Stack
