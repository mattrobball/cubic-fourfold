module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.complex_dual_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The dual of an isomorphism of complexes is an isomorphism. -/
theorem bigJFixed_dual_map_isIso {M : StackInGroupoids.{0}} {A B : D[M]} (f : A ⟶ B)
    (h : IsIso f) : IsIso (complexDualMap f) :=
  ⟨⟨complexDualMap (inv f),
    by rw [← complexDualMap_comp, IsIso.inv_hom_id, complexDualMap_id],
    by rw [← complexDualMap_comp, IsIso.hom_inv_id, complexDualMap_id]⟩⟩

/-- If maps into a complex exhibit it as a direct sum, their duals exhibit its dual as a
direct sum. -/
theorem bigJFixed_dual_desc_lift {M : StackInGroupoids.{0}} {n : ℕ} {X : Fin n → D[M]}
    {S : D[M]} (c : ∀ k, X k ⟶ S) (h : IsIso (biproduct.desc c)) :
    IsIso (biproduct.lift fun k => complexDualMap (c k)) := by
  obtain ⟨e, -, he⟩ := bigJFixed_complexDual_sum X
  have hd := bigJFixed_dual_map_isIso (biproduct.desc c) h
  have key : (biproduct.lift fun k => complexDualMap (c k)) =
      complexDualMap (biproduct.desc c) ≫ e.inv := by
    refine biproduct.hom_ext _ _ fun k => ?_
    rw [biproduct.lift_π, Category.assoc, ← he k, Iso.inv_hom_id_assoc, ← complexDualMap_comp,
      biproduct.ι_desc]
  rw [key]
  infer_instance

/-- **The dual of a retract of direct sums, coordinate by coordinate.** Let `s` be a
section of `Dm` between two complexes that are direct sums along `uF` and `m`, and suppose
that on each coordinate `s` and `Dm` restrict to a section `Pi k` of `Pr k`. Then the duals
are direct sums by the dual coordinates, moved to any chosen models `N k`, `Z k` of the
dual summands, and in these coordinates the dual of `s` and the dual of `Dm` are the maps
`Qr k` and `Qi k` that model the duals of `Pi k` and `Pr k`. -/
theorem bigJFixed_dual_retract_split {M : StackInGroupoids.{0}} {n : ℕ}
    {KW Ω0 G GX : D[M]} {Fk Ak N Z : Fin n → D[M]}
    (uF : ∀ k, Fk k ⟶ KW) (φ : Ω0 ≅ KW) (s : KW ⟶ GX) (Dm : GX ⟶ KW) (φG : G ≅ GX)
    (m : ∀ k, Ak k ⟶ GX) (Pi : ∀ k, Fk k ⟶ Ak k) (Pr : ∀ k, Ak k ⟶ Fk k)
    (C1 : ∀ k, uF k ≫ s = Pi k ≫ m k) (C2 : ∀ k, m k ≫ Dm = Pr k ≫ uF k)
    (ν : ∀ k, N k ≅ complexDual (Fk k)) (κ : ∀ k, Z k ≅ complexDual (Ak k))
    (Qr : ∀ k, Z k ⟶ N k) (Qi : ∀ k, N k ⟶ Z k)
    (hQr : ∀ k, Qr k ≫ (ν k).hom = (κ k).hom ≫ complexDualMap (Pi k))
    (hQi : ∀ k, Qi k ≫ (κ k).hom = (ν k).hom ≫ complexDualMap (Pr k))
    (hF : IsIso (biproduct.desc uF)) (hA : IsIso (biproduct.desc m)) :
    ∃ (pT : ∀ k, complexDual Ω0 ⟶ N k) (ρ : ∀ k, complexDual G ⟶ Z k),
      (∀ k, pT k ≫ (ν k).hom = complexDualMap (uF k ≫ φ.inv)) ∧
      (∀ k, ρ k ≫ (κ k).hom = complexDualMap (m k ≫ φG.inv)) ∧
      IsIso (biproduct.lift pT) ∧ IsIso (biproduct.lift ρ) ∧
      (∀ k, complexDualMap (φ.hom ≫ s ≫ φG.inv) ≫ pT k = ρ k ≫ Qr k) ∧
      (∀ k, complexDualMap (φG.hom ≫ Dm ≫ φ.inv) ≫ ρ k = pT k ≫ Qi k) := by
  let pT := fun k => complexDualMap (uF k ≫ φ.inv) ≫ (ν k).inv
  let ρ := fun k => complexDualMap (m k ≫ φG.inv) ≫ (κ k).inv
  have h1 : ∀ k, pT k ≫ (ν k).hom = complexDualMap (uF k ≫ φ.inv) := fun k => by
    simp only [pT, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h2 : ∀ k, ρ k ≫ (κ k).hom = complexDualMap (m k ≫ φG.inv) := fun k => by
    simp only [ρ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have iT : IsIso (biproduct.lift pT) := by
    have := bigJFixed_dual_map_isIso φ.inv inferInstance
    have := bigJFixed_dual_desc_lift uF hF
    have key : biproduct.lift pT = complexDualMap φ.inv ≫
        (biproduct.lift fun k => complexDualMap (uF k)) ≫
        (biproduct.mapIso fun k => (ν k).symm).hom := by
      refine biproduct.hom_ext _ _ fun k => ?_
      simp only [pT, biproduct.lift_π, Category.assoc, biproduct.mapIso_hom, biproduct.map_π,
        biproduct.lift_π_assoc, Iso.symm_hom, complexDualMap_comp]
    rw [key]
    infer_instance
  have iK : IsIso (biproduct.lift ρ) := by
    have := bigJFixed_dual_map_isIso φG.inv inferInstance
    have := bigJFixed_dual_desc_lift m hA
    have key : biproduct.lift ρ = complexDualMap φG.inv ≫
        (biproduct.lift fun k => complexDualMap (m k)) ≫
        (biproduct.mapIso fun k => (κ k).symm).hom := by
      refine biproduct.hom_ext _ _ fun k => ?_
      simp only [ρ, biproduct.lift_π, Category.assoc, biproduct.mapIso_hom, biproduct.map_π,
        biproduct.lift_π_assoc, Iso.symm_hom, complexDualMap_comp]
    rw [key]
    infer_instance
  refine ⟨pT, ρ, h1, h2, iT, iK, fun k => ?_, fun k => ?_⟩
  · have L : complexDualMap (φ.hom ≫ s ≫ φG.inv) ≫ pT k ≫ (ν k).hom =
        complexDualMap (Pi k ≫ m k ≫ φG.inv) := by
      rw [h1 k, ← complexDualMap_comp]
      congr 1
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, C1 k, Category.assoc]
    have R : (ρ k ≫ Qr k) ≫ (ν k).hom = complexDualMap (Pi k ≫ m k ≫ φG.inv) := by
      rw [Category.assoc, hQr k, ← Category.assoc, h2 k, ← complexDualMap_comp]
    exact (cancel_mono (ν k).hom).mp ((Category.assoc _ _ _).trans (L.trans R.symm))
  · have L : complexDualMap (φG.hom ≫ Dm ≫ φ.inv) ≫ ρ k ≫ (κ k).hom =
        complexDualMap (Pr k ≫ uF k ≫ φ.inv) := by
      rw [h2 k, ← complexDualMap_comp]
      congr 1
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, C2 k, Category.assoc]
    have R : (pT k ≫ Qi k) ≫ (κ k).hom = complexDualMap (Pr k ≫ uF k ≫ φ.inv) := by
      rw [Category.assoc, hQi k, ← Category.assoc, h1 k, ← complexDualMap_comp]
    exact (cancel_mono (κ k).hom).mp ((Category.assoc _ _ _).trans (L.trans R.symm))

end HodgeAtoms.Stack
