module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.complex_dual_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.functor_seed_family

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Put the seed last in the ordered dual sum, retaining the formulas for
every projected obstruction arrow. -/
theorem bigJFixed_seed_dual_components {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] {M : StackInGroupoids.{0}}
    (H : C ⥤ D[M]) [H.Additive] {n : ℕ}
    {X₀ : C} {X : Fin n → C} (Z : Fin (n + 1) → D[M])
    (c₀ : complexDual (Z (Fin.last n)) ≅ H.obj X₀)
    (c : ∀ j : Fin n, complexDual (Z j.castSucc) ≅ H.obj (X j)) :
    ∃ Θ : H.obj (X₀ ⊞ ⨁ X) ≅ complexDual (⨁ Z),
    ∀ {T : C} {T' : D[M]} (f₀ : X₀ ⟶ T) (f : ∀ j, X j ⟶ T) (g : H.obj T ⟶ T'),
      let v := Θ.inv ≫ H.map (biprod.desc f₀ (biproduct.desc f)) ≫ g
      complexDualMap (biproduct.π Z (Fin.last n)) ≫ v = c₀.hom ≫ H.map f₀ ≫ g ∧
      ∀ j : Fin n, complexDualMap (biproduct.π Z j.castSucc) ≫ v = (c j).hom ≫ H.map (f j) ≫ g := by
  obtain ⟨e,he⟩ := bigJFixed_functor_seed_family H (P := fun j => complexDual (Z j)) c₀ c
  obtain ⟨d,hd,_⟩ := bigJFixed_complexDual_sum Z
  refine ⟨e.symm ≪≫ d,?_⟩
  intro T T' f₀ f g v
  let ψ : ∀ j, complexDual (Z j) ⟶ T' :=
    Fin.lastCases (motive := fun j => complexDual (Z j) ⟶ T') (c₀.hom ≫ H.map f₀ ≫ g)
      (fun j => (c j).hom ≫ H.map (f j) ≫ g)
  have h₀ : ψ (Fin.last n) = c₀.hom ≫ H.map f₀ ≫ g := Fin.lastCases_last ..
  have h : ∀ j : Fin n, ψ j.castSucc = (c j).hom ≫ H.map (f j) ≫ g :=
    fun j => Fin.lastCases_castSucc ..
  have eq (j) : complexDualMap (biproduct.π Z j) ≫ v = ψ j := by
    unfold v
    rw [← hd, Iso.trans_inv, Iso.symm_inv,Category.assoc d.inv,he f₀ f g ψ h₀ h,
      Category.assoc,d.hom_inv_id_assoc,biproduct.ι_desc]
  exact ⟨(eq _).trans h₀,fun j => (eq _).trans (h j)⟩
end HodgeAtoms.Stack
