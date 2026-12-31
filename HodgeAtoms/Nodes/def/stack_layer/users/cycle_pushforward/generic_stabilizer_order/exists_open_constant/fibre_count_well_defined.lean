module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For a locally quasi-finite morphism `p : I ⟶ T`, the geometric points of `I` over a common
geometric point of `T` are counted the same way: lifts of two algebraically closed points over the
same point of `T` are in bijection (the residue-field extensions are finite, and maps into an
algebraically closed field are in bijection with field embeddings). -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.fibre_count_well_defined"]
theorem fibre_count_well_defined {I T : Scheme.{u}} (p : I ⟶ T) [LocallyQuasiFinite p]
    (K₁ K₂ : Type u) [Field K₁] [IsAlgClosed K₁] [Field K₂] [IsAlgClosed K₂]
    (g₁ : Spec (.of K₁) ⟶ T) (g₂ : Spec (.of K₂) ⟶ T) (h : g₁ default = g₂ default) :
    Nonempty ({σ : Spec (.of K₁) ⟶ I // σ ≫ p = g₁} ≃
      {σ : Spec (.of K₂) ⟶ I // σ ≫ p = g₂}) := by
  have fiberEquiv : ∀ (x : I) (K : Type u) [Field K] (γ : T.residueField (p x) ⟶ .of K),
      Nonempty ({σ : {σ : Spec (.of K) ⟶ I // σ ≫ p = Spec.map γ ≫ T.fromSpecResidueField _} //
          σ.1 default = x} ≃
        {φ : I.residueField x ⟶ .of K // p.residueFieldMap x ≫ φ = γ}) := by
    intro x K _ γ
    have comm (φ : I.residueField x ⟶ .of K) :
        (Spec.map φ ≫ I.fromSpecResidueField x) ≫ p =
          Spec.map (p.residueFieldMap x ≫ φ) ≫ T.fromSpecResidueField _ := by
      simp [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    refine ⟨Equiv.symm (Equiv.ofBijective (fun φ => ⟨⟨Spec.map φ.1 ≫ I.fromSpecResidueField x,
      by rw [comm, φ.2]⟩, Scheme.fromSpecResidueField_apply x _⟩) ⟨?_, ?_⟩)⟩
    · intro φ ψ h
      have h' : Spec.map φ.1 ≫ I.fromSpecResidueField x = Spec.map ψ.1 ≫ I.fromSpecResidueField x :=
        congrArg (fun z => z.1.1) h
      rw [cancel_mono] at h'
      exact Subtype.ext (Spec.map_injective h')
    · rintro ⟨⟨σ, hσ⟩, hx⟩
      obtain ⟨⟨y, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField K I).symm.surjective σ
      have hy : y = x := by rw [← hx]; exact (Scheme.fromSpecResidueField_apply y _).symm
      subst hy
      refine ⟨⟨φ, ?_⟩, rfl⟩
      have : Spec.map (p.residueFieldMap y ≫ φ) ≫ T.fromSpecResidueField _ =
          Spec.map γ ≫ T.fromSpecResidueField _ := by
        rw [← comm]; exact hσ
      rw [cancel_mono] at this
      exact Spec.map_injective this
  obtain ⟨⟨s, γ₁⟩, rfl⟩ := (Scheme.SpecToEquivOfField K₁ T).symm.surjective g₁
  obtain ⟨⟨s', γ₂⟩, rfl⟩ := (Scheme.SpecToEquivOfField K₂ T).symm.surjective g₂
  have h1 : (Spec.map γ₁ ≫ T.fromSpecResidueField s) default = s :=
    Scheme.fromSpecResidueField_apply s _
  have h2 : (Spec.map γ₂ ≫ T.fromSpecResidueField s') default = s' :=
    Scheme.fromSpecResidueField_apply s' _
  obtain rfl : s = s' := h1.symm.trans (h.trans h2)
  refine ⟨(Equiv.sigmaFiberEquiv (fun σ => σ.1 default)).symm.trans
    (Equiv.trans (Equiv.sigmaCongrRight fun x => Classical.choice ?_)
      (Equiv.sigmaFiberEquiv (fun σ => σ.1 default)))⟩
  by_cases hx : p x = s
  · subst hx
    letI : Algebra (T.residueField (p x)) (I.residueField x) :=
      (p.residueFieldMap x).hom.toAlgebra
    have key (K : Type u) [Field K] [IsAlgClosed K] (γ : T.residueField (p x) ⟶ .of K) :
        Nonempty ({φ : I.residueField x ⟶ .of K // p.residueFieldMap x ≫ φ = γ} ≃
          Field.Emb (T.residueField (p x)) (I.residueField x)) := by
      have hfin : Module.Finite (T.residueField (p x)) (I.residueField x) :=
        p.finite_residueField x
      letI : Algebra (T.residueField (p x)) K := γ.hom.toAlgebra
      refine ⟨Equiv.trans ?_ (Field.embEquivOfIsAlgClosed _ _ K).symm⟩
      exact
        { toFun := fun φ => { φ.1.hom with commutes' := fun r => congr($(φ.2).hom r) }
          invFun := fun ψ => ⟨CommRingCat.ofHom ψ.toRingHom, by ext r; exact ψ.commutes r⟩
          left_inv := fun φ => rfl
          right_inv := fun ψ => rfl }
    obtain ⟨e₁⟩ := fiberEquiv x K₁ γ₁
    obtain ⟨e₂⟩ := fiberEquiv x K₂ γ₂
    obtain ⟨k₁⟩ := key K₁ γ₁
    obtain ⟨k₂⟩ := key K₂ γ₂
    exact ⟨e₁.trans (k₁.trans (k₂.symm.trans e₂.symm))⟩
  · have aux (K : Type u) [Field K] (γ : T.residueField s ⟶ .of K) :
        IsEmpty {σ : {σ : Spec (.of K) ⟶ I //
          σ ≫ p = (Scheme.SpecToEquivOfField K T).symm ⟨s, γ⟩} // σ.1 default = x} := by
      refine ⟨fun ⟨⟨σ, hσ⟩, hxx⟩ => hx ?_⟩
      have := congr($hσ default)
      rw [← hxx]
      exact (Scheme.Hom.comp_apply σ p default).symm.trans
        (this.trans (Scheme.fromSpecResidueField_apply s _))
    have := aux K₁ γ₁
    have := aux K₂ γ₂
    exact ⟨Equiv.equivOfIsEmpty _ _⟩

end HodgeAtoms.Stack.IntegralSubstack
