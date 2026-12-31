module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Category.TopCat.Basic

public section

open CategoryTheory

namespace HodgeAtoms

universe u

/-- Local products with homeomorphic fibres over a compact base give a finite
trivializing cover with any one chosen model fibre. -/
@[blueprint "finite_cover_of_fibre_charts"]
theorem finite_cover_of_fibre_charts {X B : Type u} [TopologicalSpace X]
    [TopologicalSpace B] [CompactSpace B] (p : C(X, B)) (F : Type u) [TopologicalSpace F]
    (hEh : ∀ z : B, ∃ U : Set B, IsOpen U ∧ z ∈ U ∧
      ∃ e : ↥(p ⁻¹' U) ≃ₜ (↥U × ↥(p ⁻¹' {z})), ∀ y, (e y).1.val = p y.val)
    (hFiber : ∀ z : B, Nonempty (F ≃ₜ
      {x : X // p x = z})) :
    ∃ (m : ℕ) (U : Fin m → Set (B)),
      (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = Set.univ ∧
      ∀ i, ∃ e : TopCat.of ((TopCat.ofHom (p)).hom ⁻¹' U i) ≅
          TopCat.of (U i × TopCat.of (F)),
        ∀ x, ((e.hom x).1 : B) = p x.val := by
  classical
  choose U hUopen hzU e he using hEh
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U (fun z => hUopen z)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hzU y⟩)
  refine ⟨s.card, fun i => U (s.equivFin.symm i).1, fun i => hUopen _, ?_, fun i => ?_⟩
  · apply Set.eq_univ_of_forall
    intro y
    have hy : y ∈ ⋃ z ∈ s, U z := hs (Set.mem_univ y)
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp hy
    apply Set.mem_iUnion.mpr
    exact ⟨s.equivFin ⟨z, hz⟩, by simpa using hyz⟩
  · set z : B := (s.equivFin.symm i).1 with hzdef
    obtain ⟨eF⟩ := hFiber z
    let eFib : ↥(p ⁻¹' {z}) ≃ₜ
        {x : X // p x = z} :=
      { toFun := fun x => ⟨x.1, Set.mem_singleton_iff.mp x.2⟩
        invFun := fun x => ⟨x.1, Set.mem_singleton_iff.mpr x.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl
        continuous_toFun := Continuous.subtype_mk continuous_subtypeVal _
        continuous_invFun := Continuous.subtype_mk continuous_subtypeVal _ }
    let eTot : ↥(p ⁻¹' U z) ≃ₜ
        (↥(U z) × F) :=
      (e z).trans ((Homeomorph.refl _).prodCongr (eFib.trans eF.symm))
    refine ⟨{ hom := TopCat.ofHom ⟨eTot, eTot.continuous⟩
              inv := TopCat.ofHom ⟨eTot.symm, eTot.continuous_symm⟩
              hom_inv_id := ?_
              inv_hom_id := ?_ }, fun x => ?_⟩
    · apply ConcreteCategory.hom_ext
      intro x
      exact eTot.left_inv x
    · apply ConcreteCategory.hom_ext
      intro x
      exact eTot.right_inv x
    · exact he z x

end HodgeAtoms
