module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.EssentialImage

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Two-object form of the trace-pair comparison: the bijectivity of `f ↦ R f ≫ tᵢ` is needed
only at the two target objects `H₁` and `H₂`. -/
@[blueprint "HodgeAtoms.Stack.tracePairIso_of_two"]
theorem tracePairIso_of_two
    {C : Type*} [Category C] {D : Type*} [Category D] (R : C ⥤ D) {K : D}
    {H₁ H₂ : C} (t₁ : R.obj H₁ ⟶ K) (t₂ : R.obj H₂ ⟶ K)
    (h₁H₁ : Function.Bijective (fun f : H₁ ⟶ H₁ => R.map f ≫ t₁))
    (h₁H₂ : Function.Bijective (fun f : H₂ ⟶ H₁ => R.map f ≫ t₁))
    (h₂H₁ : Function.Bijective (fun f : H₁ ⟶ H₂ => R.map f ≫ t₂))
    (h₂H₂ : Function.Bijective (fun f : H₂ ⟶ H₂ => R.map f ≫ t₂)) :
    ∃! b : H₁ ≅ H₂, R.map b.hom ≫ t₂ = t₁ := by
  obtain ⟨b, hb⟩ := h₂H₁.2 t₁
  obtain ⟨b', hb'⟩ := h₁H₂.2 t₂
  have hbb' : b ≫ b' = 𝟙 H₁ := by
    apply h₁H₁.1
    simp only [Functor.map_comp, Functor.map_id, Category.assoc, Category.id_comp, hb', hb]
  have hb'b : b' ≫ b = 𝟙 H₂ := by
    apply h₂H₂.1
    simp only [Functor.map_comp, Functor.map_id, Category.assoc, Category.id_comp, hb, hb']
  let e : H₁ ≅ H₂ := ⟨b, b', hbb', hb'b⟩
  refine ⟨e, hb, ?_⟩
  intro c hc
  have hhom : c.hom = b := h₂H₁.1 (by
    change R.map c.hom ≫ t₂ = R.map b ≫ t₂
    rw [hc]
    exact hb.symm)
  exact Iso.ext hhom

/-- At one source `X` isomorphic to `L.obj Y`, the transported trace property follows from the
property at `Y`. -/
@[blueprint "HodgeAtoms.Stack.traceProperty_transport_at"]
theorem traceProperty_transport_at
    {C D : Type*} [Category C] [Category D]
    (R : C ⥤ D) (L : C ⥤ C) [L.IsEquivalence] {K : D} {H : C}
    (t : R.obj H ⟶ K) (φ : L ⋙ R ≅ R)
    {X Y : C} (e : L.obj Y ≅ X)
    (hY : Function.Bijective (fun f : Y ⟶ H => R.map f ≫ t)) :
    Function.Bijective
      (fun g : X ⟶ L.obj H => R.map g ≫ (φ.hom.app H ≫ t)) := by
  let hFF : L.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful L
  let fwd : (X ⟶ L.obj H) → (Y ⟶ H) := fun g => hFF.preimage (e.hom ≫ g)
  let bwd : (Y ⟶ H) → (X ⟶ L.obj H) := fun f => e.inv ≫ L.map f
  have hfwd_bwd : Function.RightInverse bwd fwd := by
    intro f
    dsimp [bwd, fwd]
    rw [← Category.assoc, e.hom_inv_id, Category.id_comp, hFF.preimage_map]
  have hbwd_fwd : Function.LeftInverse bwd fwd := by
    intro g
    dsimp [bwd, fwd]
    rw [hFF.map_preimage, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hfwd : Function.Bijective fwd := by
    constructor
    · intro g₁ g₂ h
      have h' := congrArg bwd h
      rwa [hbwd_fwd g₁, hbwd_fwd g₂] at h'
    · intro f
      exact ⟨bwd f, hfwd_bwd f⟩
  let isoRXRY : R.obj X ≅ R.obj Y := (R.mapIso e.symm) ≪≫ φ.app Y
  let ePost : (R.obj Y ⟶ K) ≃ (R.obj X ⟶ K) :=
    { toFun := fun z => isoRXRY.hom ≫ z
      invFun := fun z => isoRXRY.inv ≫ z
      left_inv := fun z => by
        dsimp only
        rw [← Category.assoc, isoRXRY.inv_hom_id, Category.id_comp]
      right_inv := fun z => by
        dsimp only
        rw [← Category.assoc, isoRXRY.hom_inv_id, Category.id_comp] }
  have hEq : (fun g : X ⟶ L.obj H => R.map g ≫ (φ.hom.app H ≫ t)) =
      ePost ∘ (fun f : Y ⟶ H => R.map f ≫ t) ∘ fwd := by
    funext g
    let f := fwd g
    have hg : g = e.inv ≫ L.map f := (hbwd_fwd g).symm
    calc R.map g ≫ (φ.hom.app H ≫ t)
        = R.map (e.inv ≫ L.map f) ≫ (φ.hom.app H ≫ t) := by rw [hg]
      _ = (R.map e.inv ≫ R.map (L.map f)) ≫ (φ.hom.app H ≫ t) := by
            rw [Functor.map_comp]
      _ = R.map e.inv ≫ ((R.map (L.map f) ≫ φ.hom.app H) ≫ t) := by
            simp only [Category.assoc]
      _ = R.map e.inv ≫ ((φ.hom.app Y ≫ R.map f) ≫ t) := by
            rw [show R.map (L.map f) ≫ φ.hom.app H = φ.hom.app Y ≫ R.map f from by
              simpa only [Functor.comp_map] using φ.hom.naturality f]
      _ = ePost (R.map f ≫ t) := by
            dsimp [ePost, isoRXRY]
            simp only [Category.assoc]
  rw [hEq]
  exact ePost.bijective.comp ((hY).comp hfwd)

end HodgeAtoms.Stack
