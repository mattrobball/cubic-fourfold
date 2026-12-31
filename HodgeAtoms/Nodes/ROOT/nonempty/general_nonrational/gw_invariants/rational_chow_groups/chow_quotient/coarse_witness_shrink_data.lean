module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.LinearAlgebra.Basis.Semilinear

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Shrink a dominant morphism `g₀ : A₀ ⟶ B₀` of nonempty integral affine schemes to
nonempty integral affine open subschemes `A'`, `B'` whose image in `B₀` avoids a given
closed subset `Z` not containing the generic point of `B₀`, with `A'` the full inverse
image of `B'` under `g₀`, the restricted map `g'`, and the same function-field degree.
Step of `genericFibreCoarseWitnessPreimage`. -/
@[blueprint "coarse_witness_shrink_data"]
theorem shrinkCoarseWitnessData {A₀ B₀ : Scheme.{u}} [AlgebraicGeometry.IsIntegral A₀] [AlgebraicGeometry.IsIntegral B₀]
    (g₀ : A₀ ⟶ B₀) [IsDominant g₀] (hAaff : IsAffine A₀) (hBaff : IsAffine B₀)
    (hAne : Nonempty A₀) (hBne : Nonempty B₀)
    (Z : Set B₀) (hZ : IsClosed Z) (hZgen : genericPoint B₀ ∉ Z)
    (d : ℕ)
    (hdeg : (letI : Algebra B₀.functionField A₀.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap g₀).hom.toAlgebra;
      Module.finrank B₀.functionField A₀.functionField = d)) :
    ∃ (A' B' : Scheme.{u}) (g' : A' ⟶ B') (_ : AlgebraicGeometry.IsIntegral A') (_ : AlgebraicGeometry.IsIntegral B')
      (_ : IsDominant g') (iA : A' ⟶ A₀) (iB : B' ⟶ B₀),
      IsAffine A' ∧ Nonempty A' ∧ IsAffine B' ∧ Nonempty B' ∧
      IsOpenImmersion iA ∧ IsOpenImmersion iB ∧ IsDominant iA ∧ IsDominant iB ∧
      iA ≫ g₀ = g' ≫ iB ∧
      (∀ y : B', iB y ∉ Z) ∧
      (∀ a : A₀, (∃ y : B', g₀ a = iB y) → ∃ a' : A', iA a' = a) ∧
      (letI : Algebra B'.functionField A'.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g').hom.toAlgebra;
        Module.finrank B'.functionField A'.functionField = d) := by
  haveI : IsAffine A₀ := hAaff
  haveI : IsAffine B₀ := hBaff
  have dense_of_generic_mem : ∀ {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (V : X.Opens),
      genericPoint X ∈ V → Dense (V : Set X) := by
    intro X _ V hV
    rw [dense_iff_closure_eq]
    have hsub : closure ({genericPoint X} : Set X) ⊆ closure (V : Set X) :=
      closure_mono (Set.singleton_subset_iff.mpr hV)
    have hgen : closure ({genericPoint X} : Set X) = Set.univ := genericPoint_spec X
    rw [hgen] at hsub
    exact Set.eq_univ_of_univ_subset hsub
  obtain ⟨U, hUaff, hgenU, hUZ⟩ := exists_isAffineOpen_mem_and_subset
    (X := B₀) (x := genericPoint B₀) (U := ⟨Zᶜ, hZ.isOpen_compl⟩) hZgen
  have hgenA : g₀ (genericPoint A₀) ∈ U := by
    rw [Scheme.Hom.genericPoint_eq_of_isDominant]
    exact hgenU
  have hgenA' : genericPoint A₀ ∈ g₀ ⁻¹ᵁ U := hgenA
  have hB'ne : Nonempty U.toScheme := ⟨⟨genericPoint B₀, hgenU⟩⟩
  have hA'ne : Nonempty (g₀ ⁻¹ᵁ U).toScheme := ⟨⟨genericPoint A₀, hgenA'⟩⟩
  haveI : Nonempty U.toScheme := hB'ne
  haveI : Nonempty (g₀ ⁻¹ᵁ U).toScheme := hA'ne
  have hA'int : AlgebraicGeometry.IsIntegral (g₀ ⁻¹ᵁ U).toScheme :=
    isIntegral_of_isOpenImmersion (g₀ ⁻¹ᵁ U).ι
  have hB'int : AlgebraicGeometry.IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  haveI : AlgebraicGeometry.IsIntegral (g₀ ⁻¹ᵁ U).toScheme := hA'int
  haveI : AlgebraicGeometry.IsIntegral U.toScheme := hB'int
  haveI : IsAffineHom g₀ := isAffineHom_of_isAffine g₀
  have hA'aff : IsAffine (g₀ ⁻¹ᵁ U).toScheme := hUaff.preimage g₀
  have hB'aff : IsAffine U.toScheme := hUaff
  have hdenseU : Dense (U : Set B₀) := dense_of_generic_mem U hgenU
  have hdenseA : Dense ((g₀ ⁻¹ᵁ U) : Set A₀) := dense_of_generic_mem _ hgenA'
  have hg'dom : IsDominant (morphismRestrict g₀ U) :=
    (isDominant_morphismRestrict_iff g₀ hdenseU).mpr inferInstance
  haveI : IsDominant (morphismRestrict g₀ U) := hg'dom
  have hiAdom : IsDominant (g₀ ⁻¹ᵁ U).ι := Opens.isDominant_ι hdenseA
  have hiBdom : IsDominant U.ι := Opens.isDominant_ι hdenseU
  haveI : IsDominant (g₀ ⁻¹ᵁ U).ι := hiAdom
  haveI : IsDominant U.ι := hiBdom
  have hsq : (g₀ ⁻¹ᵁ U).ι ≫ g₀ = morphismRestrict g₀ U ≫ U.ι :=
    (morphismRestrict_ι g₀ U).symm
  have hfin : (letI : Algebra (U.toScheme.functionField) ((g₀ ⁻¹ᵁ U).toScheme.functionField) :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap
        (morphismRestrict g₀ U)).hom.toAlgebra;
      Module.finrank (U.toScheme.functionField)
        ((g₀ ⁻¹ᵁ U).toScheme.functionField) = d) := by
    let : Algebra B₀.functionField A₀.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap g₀).hom.toAlgebra
    let : Algebra (U.toScheme.functionField) ((g₀ ⁻¹ᵁ U).toScheme.functionField) :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap
        (morphismRestrict g₀ U)).hom.toAlgebra
    let σQ : B₀.functionField ≃+* U.toScheme.functionField :=
      (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap U.ι)).commRingCatIsoToRingEquiv
    let σP : A₀.functionField ≃+* (g₀ ⁻¹ᵁ U).toScheme.functionField :=
      (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap
        (g₀ ⁻¹ᵁ U).ι)).commRingCatIsoToRingEquiv
    have hcomm_ff : ∀ x : B₀.functionField,
        AlgebraicGeometry.Scheme.Hom.functionFieldMap
            (morphismRestrict g₀ U) (σQ x) =
          σP (AlgebraicGeometry.Scheme.Hom.functionFieldMap g₀ x) := by
      intro x
      have hff : AlgebraicGeometry.Scheme.Hom.functionFieldMap
            (morphismRestrict g₀ U ≫ U.ι) =
          AlgebraicGeometry.Scheme.Hom.functionFieldMap
            ((g₀ ⁻¹ᵁ U).ι ≫ g₀) := by simp only [morphismRestrict_ι g₀ U]
      rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp] at hff
      exact congrArg (fun φ : B₀.functionField ⟶
        (g₀ ⁻¹ᵁ U).toScheme.functionField => φ x) hff
    have : RingHomInvPair σQ.toRingHom σQ.symm.toRingHom :=
      ⟨RingHom.ext fun x => σQ.symm_apply_apply x, RingHom.ext fun x => σQ.apply_symm_apply x⟩
    have : RingHomInvPair σQ.symm.toRingHom σQ.toRingHom :=
      ⟨RingHom.ext fun x => σQ.apply_symm_apply x, RingHom.ext fun x => σQ.symm_apply_apply x⟩
    let eLin : A₀.functionField ≃ₛₗ[σQ.toRingHom]
        (g₀ ⁻¹ᵁ U).toScheme.functionField :=
      { toFun := σP
        invFun := σP.symm
        left_inv := σP.left_inv
        right_inv := σP.right_inv
        map_add' := σP.map_add
        map_smul' := fun r x => by
          change σP (AlgebraicGeometry.Scheme.Hom.functionFieldMap g₀ r * x) =
            AlgebraicGeometry.Scheme.Hom.functionFieldMap
              (morphismRestrict g₀ U) (σQ r) * σP x
          rw [map_mul, hcomm_ff] }
    exact eLin.finrank_eqₛₗ.symm.trans hdeg
  refine ⟨(g₀ ⁻¹ᵁ U).toScheme, U.toScheme, morphismRestrict g₀ U,
    hA'int, hB'int, hg'dom, (g₀ ⁻¹ᵁ U).ι, U.ι,
    hA'aff, hA'ne, hB'aff, hB'ne, inferInstance, inferInstance, hiAdom, hiBdom, hsq,
    ?_, ?_, hfin⟩
  · intro y
    exact hUZ y.property
  · intro a ha
    obtain ⟨y, hy⟩ := ha
    have haU : a ∈ g₀ ⁻¹ᵁ U := by
      have hya : U.ι y ∈ U := y.property
      have : g₀ a ∈ U := by
        rw [hy]
        exact hya
      exact this
    refine ⟨⟨a, haU⟩, ?_⟩
    exact Scheme.Opens.ι_apply _ _

end HodgeAtoms.Stack
