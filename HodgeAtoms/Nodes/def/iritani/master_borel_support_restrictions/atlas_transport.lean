module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homeomorph.Lemmas

public section

open CategoryTheory

namespace HodgeAtoms

/-- A finite collection of product charts over the base transports along a
homeomorphism of that base, without any choice of coordinates in the fibre. -/
theorem finite_atlas_comp_homeomorph
    {Y B Z P : Type} [TopologicalSpace Y] [TopologicalSpace B]
    [TopologicalSpace Z] [TopologicalSpace P] (f : C(Y, B)) (g : C(Y, Z))
    (e : B ≃ₜ Z) (he : ∀ x, e (f x) = g x)
    (m : ℕ) (U : Fin m → Set B) (ho : ∀ i, IsOpen (U i)) (hc : (⋃ i, U i) = Set.univ)
    (ht : ∀ i, ∃ a : TopCat.of (f ⁻¹' U i) ≅ TopCat.of (U i × P),
      ∀ x, ((a.hom x).1 : B) = f x.val) :
    ∃ V : Fin m → Set Z, (∀ i, IsOpen (V i)) ∧ (⋃ i, V i) = Set.univ ∧
      ∀ i, ∃ a : TopCat.of (g ⁻¹' V i) ≅ TopCat.of (V i × P),
        ∀ x, ((a.hom x).1 : Z) = g x.val := by
  refine ⟨fun i => e '' U i, fun i => e.isOpenMap _ (ho i), ?_, ?_⟩
  · rw [← Set.image_iUnion, hc, Set.image_univ, Set.range_eq_univ.mpr e.surjective]
  intro i
  obtain ⟨a, ha⟩ := ht i
  have eq : g ⁻¹' (e '' U i) = f ⁻¹' U i := by
    ext y
    change g y ∈ e '' U i ↔ f y ∈ U i
    rw [← he]
    exact Set.ext_iff.mp (e.preimage_image (U i)) (f y)
  let b := Homeomorph.setCongr eq
  let c := (e.image (U i)).prodCongr (Homeomorph.refl P)
  refine ⟨TopCat.isoOfHomeo (b.trans ((TopCat.homeoOfIso a).trans c)), ?_⟩
  intro x
  change e ((a.hom (b x)).1 : B) = g x.val
  rw [ha, he]
  rfl

end HodgeAtoms
