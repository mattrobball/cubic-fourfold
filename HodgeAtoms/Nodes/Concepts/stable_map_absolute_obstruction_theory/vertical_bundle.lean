module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_integrate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.nodal_projection_formula_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.nodal_deformations_and_dimension.derived_sheaf_tensor_bound
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_atlas_scheme_projection_qcoh_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.derived_reduction
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

open Pretriangulated Limits


open TauCeti.AlgebraicGeometry.Spaces

set_option backward.isDefEq.respectTransparency false in
/-- Integrating vector bundle coefficients against a shifted dualizing line
on a nodal curve gives the relative triangle and the homology vanishing.
The projection formula and all tensor bounds follow from local freeness. -/
theorem verticalBundleObstructionTriangle
    {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hr : IsRepresentableWith (fun _ _ _ => True) π)
    (hc : hasAffineNodalSchemeCharts π)
    (E F N : DifferentialStackModules U) (V : DifferentialStackModules M)
    (he : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[U])) E)
    (hf' : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[U])) F)
    (hv : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) V)
    [TauCeti.SheafOfModules.IsInvertible (R := ringCatSheaf (Ret[U])) N] :
    let A := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj E
    let B := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj F
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj N
    let K := (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj V
    let J := (dmStackDerivedPullback π hM hU).obj (K⟦(1 : ℤ)⟧)
    ∀ (f : A ⟶ B) (g : B ⟶ J) (h : J ⟶ A⟦(1 : ℤ)⟧)
    (_ : Triangle.mk f g h ∈ distTriang (D[U]))
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶
      𝟙_ D[M]) [IsIso trace]
    (_cx : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U))
    (_cs : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology M))
    (_dx : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U)
    (_ds : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal M)
    (_hp : IsProperStack π)
    (_hf : IsRepresentableWith (HoldsViaSome @Flat) π)
    (_hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) π)
    (_hsch : ∀ (V : Scheme.{0}) (v : StackInGroupoids.Hom (schemeStack V) M),
      ∃ (R : SpaceRep π v) (U : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj U))
    {I : Type*} (T : I → Scheme.{0}) (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) M)
    (htC : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (_hcov : (etaleTopology M.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, htC i⟩))
    (_ct : ∀ i, @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack (T i))))
    (_dt : ∀ i, dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal (schemeStack (T i)))
    (_hsplit : ∀ i (hP : IsDeligneMumford (twoFibreProductStack π (t i))),
      let p := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π (t i)
      IsSplitEpi ((dmStackDerivedPullback p hU hP).map f)),
    let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
    ∃ (a : K ⟶ R.obj (A ⊗ H)) (w : R.obj (B ⊗ H) ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk (C := D[M]) a (R.map (f ▷ H)) w ∈ distTriang (D[M]) ∧
        (DerivedCategory.homologyFunctor _ (-1)).map w = 0 ∧
        (∀ k, (dmStackDerivedPullback (t k) hM
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (T k)))).map w = 0) := by
  intro A B H K J f g h ht trace ht' cx cs dx ds hp hf hfp hsch I T t htC hcov ct dt hsplit
  have hn : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[U])) N :=
    ⟨inferInstance, inferInstance⟩
  have hH := isQuasicoherent_homology_single_of_finiteLocallyFree U N hn (-1)
  have hA := isQuasicoherent_homology_single_of_finiteLocallyFree U E he 0
  have hB := isQuasicoherent_homology_single_of_finiteLocallyFree U F hf' 0
  have ha : ∃ n : ℤ, (A ⊗ H).IsLE n :=
    ⟨_, derivedSheafTensor_isLE (Ret[U]) A H 0 (-1) (by dsimp [A]; infer_instance)
      (by dsimp [H]; infer_instance)⟩
  have hb : ∃ n : ℤ, (B ⊗ H).IsLE n :=
    ⟨_, derivedSheafTensor_isLE (Ret[U]) B H 0 (-1) (by dsimp [B]; infer_instance)
      (by dsimp [H]; infer_instance)⟩
  let e : K⟦(1 : ℤ)⟧ ≅ (DerivedCategory.singleFunctor (DifferentialStackModules M) (-1)).obj V :=
    ((DerivedCategory.singleFunctors (DifferentialStackModules M)).shiftIso 1 (-1) 0 (by decide)).app V
  have aM : ∀ n : ℤ, (shiftFunctor (D[M]) n).Additive := fun n => by infer_instance
  have hm : ((DerivedCategory.singleFunctor (DifferentialStackModules M) (-1)).obj V).IsLE (-1) :=
    by infer_instance
  have hk : (K⟦(1 : ℤ)⟧).IsLE (-1) :=
    DerivedCategory.TStructure.t.isLE_of_iso e.symm (-1)
  have hq : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj (K⟦(1 : ℤ)⟧)).IsQuasicoherent :=
    fun i => (SheafOfModules.isQuasicoherent (ringCatSheaf (Ret[M]))).prop_of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso e).symm
      (isQuasicoherent_homology_single_of_finiteLocallyFree M V hv (-1) i)
  have hγ := nodalProjectionFormulaIso π hU hM hr hc N (K⟦(1 : ℤ)⟧) ⟨_,hk⟩ hq
  exact relativeObstructionTriangle_of_chart_split π hU hM A B H J K f g h ht (𝟙 J) trace
    cx cs dx ds hp hf hfp hsch ha (dmAtlasSchemeProjectionQcohTensor hU A H hA hH)
    hb (dmAtlasSchemeProjectionQcohTensor hU B H hB hH) T t htC hcov ct dt hsplit

end HodgeAtoms.Stack
