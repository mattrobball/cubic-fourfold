module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.adjunction_split_unit_hom_descent
public import Mathlib.CategoryTheory.Adjunction.Mates

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/-- Identify the descent equation on a kernel pair with the unit equation
using the right mate of its specified pullback comparison. -/
@[blueprint "adjunction_kernel_pair_hom_descent"]
theorem adjunctionKernelPairHomDescent {C D T : Type*} [Category* C] [Category* D] [Category* T]
    {L : C ⥤ D} {R : D ⥤ C} {a b : D ⥤ T} {Rb : T ⥤ D}
    (adj : L ⊣ R) (adjB : b ⊣ Rb) (θ : L ⋙ a ≅ L ⋙ b)
    (E K : C) (s : SplitMono (adj.unit.app K))
    (hδ : Mono ((mateEquiv adj adjB θ.inv).app (L.obj K))) :
    Function.Injective (fun v : E ⟶ K => L.map v) ∧
      ∀ w : L.obj E ⟶ L.obj K, (∃ v : E ⟶ K, L.map v = w) ↔
        a.map w ≫ θ.hom.app K = θ.hom.app E ≫ b.map w := by
  obtain ⟨injective, image⟩ := adjunctionSplitUnitHomDescent adj E K s
  refine ⟨injective, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨v, rfl⟩
    exact θ.hom.naturality v
  · intro hw
    apply (image w).2
    let δ := mateEquiv adj adjB θ.inv
    have unit (X : C) : L.map (adj.unit.app X) ≫ δ.app (L.obj X) =
        adjB.unit.app (L.obj X) ≫ Rb.map (θ.inv.app X) :=
      unit_mateEquiv adj adjB θ.inv X
    have natural : L.map (R.map w) ≫ δ.app (L.obj K) =
        δ.app (L.obj E) ≫ Rb.map (a.map w) := δ.naturality w
    have hw' : θ.inv.app E ≫ a.map w = b.map w ≫ θ.inv.app K := by
      apply (cancel_mono (θ.hom.app K)).1
      rw [Category.assoc, hw, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp,
        Category.assoc, Iso.inv_hom_id_app]
      exact (Category.comp_id (b.map w)).symm
    have : Mono (δ.app (L.obj K)) := hδ
    apply (cancel_mono (δ.app (L.obj K))).1
    rw [Adjunction.homEquiv_unit, L.map_comp, Category.assoc, natural, ← Category.assoc, unit,
      Category.assoc, ← Rb.map_comp, hw', Rb.map_comp, ← Category.assoc]
    rw [adjB.unit_naturality w, Category.assoc, ← unit, ← Category.assoc]

end HodgeAtoms
