module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_pair_iso
public import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.EssentialImage

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Transporting a trace along a natural isomorphism `L ⋙ R ≅ R`, with `L` an equivalence, keeps
property (i) of the trace-pair comparison: the map `f ↦ R f ≫ t` remains bijective at every
object, and the resulting trace on `L.obj H` is compared with the original trace by a unique
isomorphism. -/
@[blueprint "HodgeAtoms.Stack.traceProperty_transport"]
theorem traceProperty_transport
    {C D : Type*} [Category C] [Category D]
    (R : C ⥤ D) (L : C ⥤ C) [L.IsEquivalence]
    {K : D} {H : C} (t : R.obj H ⟶ K) (φ : L ⋙ R ≅ R)
    (h : ∀ X : C, Function.Bijective (fun f : X ⟶ H => R.map f ≫ t)) :
    (∀ X : C, Function.Bijective
      (fun f : X ⟶ L.obj H => R.map f ≫ (φ.hom.app H ≫ t))) ∧
    ∃! b : L.obj H ≅ H, R.map b.hom ≫ t = φ.hom.app H ≫ t := by
  have htrans : ∀ X : C, Function.Bijective
      (fun f : X ⟶ L.obj H => R.map f ≫ (φ.hom.app H ≫ t)) := by
    intro X
    let Y := L.objPreimage X
    let e : L.obj Y ≅ X := L.objObjPreimageIso X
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
    exact ePost.bijective.comp ((h Y).comp hfwd)
  refine ⟨htrans, ?_⟩
  exact tracePairIso R (φ.hom.app H ≫ t) t htrans h

end HodgeAtoms.Stack
