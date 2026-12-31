module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Stalk

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- The generic point of an integral scheme factors through every nonempty open subset. -/
theorem range_fromSpecStalk_genericPoint_subset {X : Scheme.{u}} [IsIntegral X] (V : X.Opens)
    [Nonempty V] : Set.range (X.fromSpecStalk (genericPoint X)) ⊆ V := by
  have hη : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
  rw [Scheme.range_fromSpecStalk]
  exact fun y hy => hy.mem_open V.isOpen hη

/-- If a morphism of integral schemes is an isomorphism over a nonempty open subset, the generic
point of the target lifts to a dense point of the source. -/
theorem exists_dense_genericLift {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (r : Y ⟶ X)
    (V : X.Opens) [Nonempty V] [IsIso (r ∣_ V)] :
    ∃ q : Spec (.of X.functionField) ⟶ Y, q ≫ r = X.fromSpecStalk (genericPoint X) ∧
      DenseRange q := by
  have hr : Set.range (X.fromSpecStalk (genericPoint X)) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact range_fromSpecStalk_genericPoint_subset V
  let a : Spec (.of X.functionField) ⟶ V := IsOpenImmersion.lift V.ι _ hr
  have ha : a ≫ V.ι = X.fromSpecStalk (genericPoint X) := IsOpenImmersion.lift_fac _ _ hr
  have hq : (a ≫ inv (r ∣_ V) ≫ (r ⁻¹ᵁ V).ι) ≫ r = X.fromSpecStalk (genericPoint X) := by
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, ha]
  refine ⟨a ≫ inv (r ∣_ V) ≫ (r ⁻¹ᵁ V).ι, hq, ?_⟩
  have hne : Nonempty (r ⁻¹ᵁ V) := ‹Nonempty V›.map (inv (r ∣_ V))
  have hintV : IsIntegral (r ⁻¹ᵁ V).toScheme := isIntegral_of_isOpenImmersion (r ⁻¹ᵁ V).ι
  obtain ⟨o, ho⟩ : ∃ o : (Spec (.of X.functionField) : Scheme.{u}),
      X.fromSpecStalk (genericPoint X) o = genericPoint X :=
    ⟨IsLocalRing.closedPoint X.functionField, Scheme.fromSpecStalk_closedPoint⟩
  let z := inv (r ∣_ V) (a o)
  have hz : z = genericPoint (r ⁻¹ᵁ V).toScheme := by
    refine (r ∣_ V).homeomorph.injective ?_
    refine (genericPoint_eq_of_isOpenImmersion (r ∣_ V)).symm ▸ ?_
    refine V.ι.isOpenEmbedding.injective ?_
    rw [genericPoint_eq_of_isOpenImmersion V.ι]
    have h1 : (r ∣_ V).homeomorph z = a o :=
      (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun k : V.toScheme ⟶ V => k _)
        (IsIso.inv_hom_id (r ∣_ V)))
    rw [h1, ← Scheme.Hom.comp_apply, ha]
    exact ho
  have hmem : genericPoint Y ∈ Set.range (a ≫ inv (r ∣_ V) ≫ (r ⁻¹ᵁ V).ι) := by
    refine ⟨o, ?_⟩
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    change (r ⁻¹ᵁ V).ι z = _
    rw [hz, genericPoint_eq_of_isOpenImmersion (r ⁻¹ᵁ V).ι]
  have hg : closure {genericPoint Y} = (Set.univ : Set Y) := genericPoint_spec Y
  exact dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset
    (hg.symm.le.trans (closure_mono (Set.singleton_subset_iff.mpr hmem))))

/-- A dense point over the generic point restricts to a dense point over an open subset. -/
theorem exists_dense_restrict {X Y : Scheme.{u}} [IsIntegral X] (r : Y ⟶ X)
    (q : Spec (.of X.functionField) ⟶ Y) (hq : q ≫ r = X.fromSpecStalk (genericPoint X))
    (hd : DenseRange q) (W : X.Opens) [Nonempty W] :
    ∃ q' : Spec (.of X.functionField) ⟶ (r ⁻¹ᵁ W).toScheme, q' ≫ (r ⁻¹ᵁ W).ι = q ∧
      DenseRange q' := by
  have hr : Set.range q ⊆ Set.range (r ⁻¹ᵁ W).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    refine range_fromSpecStalk_genericPoint_subset W ⟨t, ?_⟩
    rw [← hq, Scheme.Hom.comp_apply]
  refine ⟨IsOpenImmersion.lift (r ⁻¹ᵁ W).ι q hr, IsOpenImmersion.lift_fac _ _ hr, ?_⟩
  refine (hd.preimage (r ⁻¹ᵁ W).ι.isOpenEmbedding.isOpenMap).mono ?_
  rintro y ⟨t, ht⟩
  refine ⟨t, (r ⁻¹ᵁ W).ι.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac, ht]

end HodgeAtoms
