module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions

public section

open CategoryTheory HomologicalComplex MonoidalCategory Limits
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

attribute [local instance] HasDerivedCategory.standard

/-- Every term of the native cochain tensor unit over the sheaf of rings is flat,
for every small site and sheaf of commutative rings satisfying the derived-category
hypotheses. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.unit_flat_terms"]
theorem unit_flat_terms :
    ∀ i : ℤ,
      Flat R
        ((HomologicalComplex.tensorUnit (SheafOfModules (ringCatSheaf R))
          (ComplexShape.up ℤ)).X i) := by
  intro i
  let A := SheafOfModules (ringCatSheaf R)
  let z : A := HasZeroObject.zero.choose
  have hunit : Flat R (SheafOfModules.unit (ringCatSheaf R)) := by
    change exactFunctor A A (tensorUnitLeft A)
    apply (exactFunctor A A).prop_of_iso (leftUnitorNatIso A).symm
    exact (CategoryTheory.exactFunctor_iff (C := A) (D := A) (𝟭 A)).2
      ⟨by infer_instance, by infer_instance⟩
  by_cases hi : i = 0
  · subst i
    simpa [HomologicalComplex.tensorUnit] using hunit
  · have hzero : Flat R z := by
      let F : A ⥤ A := tensorLeft z
      change exactFunctor A A F
      have hF : IsZero F := by
        apply Functor.isZero
        intro X
        have hcur : IsZero ((curriedTensor A).obj z) :=
          (curriedTensor A).map_isZero (isZero_zero A)
        exact hcur.obj X
      let : PreservesLimits F := by
        constructor
        intro J
        exact F.preservesLimitsOfShape_of_isZero hF J
      let : PreservesColimits F := by
        constructor
        intro J
        exact F.preservesColimitsOfShape_of_isZero hF J
      exact (CategoryTheory.exactFunctor_iff (C := A) (D := A) F).2
        ⟨inferInstance, inferInstance⟩
    have hz : IsZero ((HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)).X i) := by
      dsimp [HomologicalComplex.tensorUnit]
      exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ A) i hi
    have e : ((HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)).X i) ≅ z :=
      hz.iso (isZero_zero A)
    exact (exactFunctor A A).prop_of_iso ((tensoringLeft A).mapIso e.symm) hzero

end
