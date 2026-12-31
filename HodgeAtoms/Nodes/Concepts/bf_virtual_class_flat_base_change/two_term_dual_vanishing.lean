module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.bounded_dual
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_tensor_vanishing
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.tensor_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso

public section
open CategoryTheory Limits MonoidalCategory Opposite Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack
universe u w

/-- A horizontal term between two two-term vector bundle complexes has no
degree-one dual cohomology after right t-exact monoidal pullback if tensor
by that term preserves positive degrees. -/
theorem twoTermDualFiberVanishing
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
    [MonoidalCategory (DerivedCategory D)] [BraidedCategory (DerivedCategory D)]
    [MonoidalClosed (DerivedCategory D)]
    (F : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)) ⥤ DerivedCategory D)
    [F.CommShift ℤ] [F.IsTriangulated]
    (hF : ∀ K, DerivedCategory.IsLE K 0 → (F.obj K).IsLE 0)
    (X Y : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (hX : ∀ i, (i < -1 ∨ 0 < i) → IsZero (X.X i))
    (hx : ∀ i, -1 ≤ i → i ≤ 0 → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (X.X i))
    (hY : ∀ i, (i < -1 ∨ 0 < i) → IsZero (Y.X i))
    (hy : ∀ i, -1 ≤ i → i ≤ 0 → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (Y.X i))
    {A : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))}
    (u : A ⟶ DerivedCategory.Q.obj X) (x : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y)
    (w : DerivedCategory.Q.obj Y ⟶ A⟦(1 : ℤ)⟧) (ht : Triangle.mk u x w ∈ distTriang _) :
    letI := derived_monoidal_structure R
    ∀ [F.Monoidal], (∀ N, DerivedCategory.IsGE N 1 → (A ⊗ N).IsGE 1) →
    IsZero ((DerivedCategory.homologyFunctor D 1).obj ((ihom (F.obj A)).obj (𝟙_ _))) := by
  let := derived_monoidal_structure R
  let := derived_symmetric_monoidal_tensor R
  let := derivedSheafMonoidalClosedData R
  intro mon hA
  let M := SheafOfModules.{u} (ringCatSheaf R)
  let Q := DerivedCategory.Q (C := M)
  obtain ⟨pX⟩ := derivedQ_exactPairing_of_bounded_finite_locally_free R X (-1) 0 hX hx
  obtain ⟨pY⟩ := derivedQ_exactPairing_of_bounded_finite_locally_free R Y (-1) 0 hY hy
  refine dualPullbackTensorVanishing (X' := Q.obj ((sheafCochainDual R).obj (op X)))
    (Y' := Q.obj ((sheafCochainDual R).obj (op Y))) F hF ?_
    (derivedSheafTensorRight_triangulated R) u x w ht hA ?_ ?_
  · obtain ⟨e⟩ := derivedMonoidalUnit_nonempty_iso R
    let i := e ≪≫ ((DerivedCategory.singleFunctorIsoCompQ M 0).app (𝟙_ M)).symm
    exact DerivedCategory.TStructure.t.isLE_of_iso i.symm 0
  · simpa using boundedSheafDualLE R Y (-1) 0 hY hy
  · let P := Y⟦(-1 : ℤ)⟧
    have hp : ∀ i, (i < 0 ∨ 1 < i) → IsZero (P.X i) := fun i hi =>
      hY (i + -1) (by omega)
    have hf : ∀ i, 0 ≤ i → i ≤ 1 → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (P.X i) :=
      fun i hi hi' => hy (i + -1) (by omega) (by omega)
    obtain ⟨p⟩ := derivedQ_exactPairing_of_bounded_finite_locally_free R P 0 1 hp hf
    have hiso := monoidalInternalDualComparison_isIso F (Q.obj P)
      (Q.obj ((sheafCochainDual R).obj (op P)))
    let e := F.mapIso ((Q.commShiftIso (-1 : ℤ)).app Y)
    let i := ((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory D))).mapIso e.op ≪≫
      (asIso (monoidalInternalDualComparison F (Q.obj P))).symm
    have hb := hF _ (show ((ihom (Q.obj P)).obj (𝟙_ _)).IsLE 0 by
      simpa using boundedSheafDualLE R P 0 1 hp hf)
    exact IsZero.of_iso ((DerivedCategory.isLE_iff _ 0).mp hb 1 (by omega))
      ((DerivedCategory.homologyFunctor D 1).mapIso i)

end HodgeAtoms.Stack
