module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

attribute [local instance] HasDerivedCategory.standard

/-- The degree-n term of the native direct-sum total tensor of two complexes with
termwise flat module sheaves is flat. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.tensor_flat_terms"]
theorem tensor_flat_terms
    (K G : CochainComplex (SheafOfModules (ringCatSheaf R)) ℤ)
    (hK : ∀ i, Flat R (K.X i)) (hG : ∀ i, Flat R (G.X i)) (n : ℤ) :
    Flat R ((HomologicalComplex.tensorObj K G).X n) := by
  have summands_flat (i j : ℤ) : Flat R (K.X i ⊗ G.X j) := by
    let T : SheafOfModules (ringCatSheaf R) ⥤ SheafOfModules (ringCatSheaf R) :=
      tensorLeft (G.X j) ⋙ tensorLeft (K.X i)
    have hKi : PreservesFiniteLimits (tensorLeft (K.X i)) := (hK i).1
    have hKc : PreservesFiniteColimits (tensorLeft (K.X i)) := (hK i).2
    have hGi : PreservesFiniteLimits (tensorLeft (G.X j)) := (hG j).1
    have hGc : PreservesFiniteColimits (tensorLeft (G.X j)) := (hG j).2
    let := hKi
    let := hKc
    let := hGi
    let := hGc
    have hT : exactFunctor _ _ T := by
      rw [exactFunctor_iff]
      exact ⟨by infer_instance, by infer_instance⟩
    exact (exactFunctor _ _).prop_of_iso (tensorLeftTensor (K.X i) (G.X j)).symm hT
  -- Exact countable coproducts of tensor functors compute tensor with the coproduct.
  have coproduct_flat {ι : Type} [Countable ι]
      (F : ι → SheafOfModules (ringCatSheaf R))
      (hF : ∀ i, Flat R (F i)) : Flat R (∐ F) := by
    let M := SheafOfModules (ringCatSheaf R)
    let T : Discrete ι ⥤ M ⥤ M := Discrete.functor F ⋙ tensoringLeft M
    let D : M ⥤ Discrete ι ⥤ M := T.flip
    have hD : exactFunctor M (Discrete ι ⥤ M) D := by
      rw [exactFunctor_iff]
      constructor
      · apply preservesFiniteLimits_of_evaluation
        intro i
        change PreservesFiniteLimits (tensorLeft (F i.as))
        exact (hF i.as).1
      · apply preservesFiniteColimits_of_evaluation
        intro i
        change PreservesFiniteColimits (tensorLeft (F i.as))
        exact (hF i.as).2
    let Ccolim : (Discrete ι ⥤ M) ⥤ M := colim (J := Discrete ι) (C := M)
    have hC : exactFunctor (Discrete ι ⥤ M) M Ccolim := by
      rw [exactFunctor_iff]
      let : CategoryTheory.HasExactColimitsOfShape (Discrete ι) M :=
        CategoryTheory.CountableAB4.ofShape ι
      constructor
      · exact CategoryTheory.HasExactColimitsOfShape.preservesFiniteLimits
      · change PreservesFiniteColimits (colim (J := Discrete ι) (C := M))
        infer_instance
    have hcomp : exactFunctor M M (D ⋙ Ccolim) := by
      have hD₁ : PreservesFiniteLimits D := hD.1
      have hD₂ : PreservesFiniteColimits D := hD.2
      have hC₁ : PreservesFiniteLimits Ccolim := hC.1
      have hC₂ : PreservesFiniteColimits Ccolim := hC.2
      let := hD₁
      let := hD₂
      let := hC₁
      let := hC₂
      rw [exactFunctor_iff]
      exact ⟨by infer_instance, by infer_instance⟩
    let : PreservesColimitsOfShape (Discrete ι) (tensoringLeft M) :=
      preservesColimitsOfShape_of_evaluation _ _ (fun X => by
        change PreservesColimitsOfShape (Discrete ι) (tensorRight X)
        infer_instance)
    -- These native functor-category comparisons already include naturality.
    have hcmp : tensorLeft (∐ F) ≅ D ⋙ Ccolim :=
      (preservesColimitIso (tensoringLeft M) (Discrete.functor F)) ≪≫
        colimitFlipIsoCompColim D
    exact (exactFunctor _ _).prop_of_iso hcmp.symm hcomp
  -- The native total-complex term is definitionally this degree-fiber coproduct.
  change Flat R (∐ (fun p : {p : ℤ × ℤ // p.1 + p.2 = n} =>
    K.X p.1.1 ⊗ G.X p.1.2))
  exact coproduct_flat _ (fun p => summands_flat p.1.1 p.1.2)

end
