module
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_action
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.monomial_pair.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.homology
import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback.api
public import Mathlib.Analysis.Complex.Basic
public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Clearing the denominator of a character at two on degree-zero homology. -/
theorem bigJFixed_node_scalar (M : StackOver (Spec (CommRingCat.of ℂ)))
    (t : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶
      (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))).X)
    (ht : ∀ χ : Fin 1 → ℤ, (Scheme.Γ.map t.left.op) (splitTorusMonomial (Spec (CommRingCat.of ℂ)) χ) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ χ 0))
    (X : DerivedCategory (DifferentialStackModules M.X)) (b : Fin 1 →₀ ℤ) :
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules M.X) 0
    let f := M.toBase.vcomp (schemeStackMap t.left)
    (2 ^ (-b 0).toNat : ℕ) • H.map (derivedUnitAction (Z := M.X) (dmMonomialEndo f b) X) =
      (2 ^ (b 0).toNat : ℕ) • 𝟙 (H.obj X) := by
  intro H f
  set n := 2 ^ (-b 0).toNat with hn_def
  set m := 2 ^ (b 0).toNat with hm_def
  have hnm : (n : ℂ) * (2 : ℂ) ^ (b 0) = (m : ℂ) := by
    rw [hn_def, hm_def]
    have e1 : ((2 ^ (-b 0).toNat : ℕ) : ℂ) = (2 : ℂ) ^ ((-b 0).toNat : ℤ) := by
      push_cast
      rw [zpow_natCast]
    have e2 : ((2 ^ (b 0).toNat : ℕ) : ℂ) = (2 : ℂ) ^ ((b 0).toNat : ℤ) := by
      push_cast
      rw [zpow_natCast]
    rw [e1, e2, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
    congr 1
    omega
  let a := dmMonomialEndo f b
  have ha : n • a = m • 𝟙 _ := by
    apply dmMonomialEndo_nsmul_eq_of_pullback
    intro U j
    unfold f
    let x := (U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))
    let z := (M.toBase.app ⟨j.1⟩).toFunctor.obj x
    have hobj :
        (((M.toBase.vcomp (schemeStackMap t.left)).app ⟨j.1⟩).toFunctor.obj x) =
          ((schemeStackMap t.left).app ⟨j.1⟩).toFunctor.obj z := rfl
    rw [hobj,schemeStackMap_point_down_as,op_comp,Functor.map_comp]
    have eq := congrArg ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv) hnm
    have eq' : n • (Scheme.Γ.map t.left.op) (splitTorusMonomial (Spec (CommRingCat.of ℂ)) b) =
        m • 1 := by
      rw [ht,nsmul_eq_mul,nsmul_eq_mul,mul_one]
      simpa only [map_mul,map_natCast] using eq
    have eq'' := congrArg (Scheme.Γ.map z.down.as.op) eq'
    rw [map_nsmul,map_nsmul,map_one] at eq''
    exact eq''
  let Y := H.obj X
  have eq : n • ((λ_ Y).inv ≫ (a ▷ Y) ≫ (λ_ Y).hom) = m • 𝟙 Y := by
    erw [← Preadditive.comp_nsmul,← Preadditive.nsmul_comp,← nsmul_whiskerRight,ha,
      nsmul_whiskerRight,MonoidalCategory.id_whiskerRight,Preadditive.nsmul_comp,
      Preadditive.comp_nsmul,Category.id_comp,Iso.inv_hom_id]
  erw [homologyFunctor_map_derivedUnitAction]
  exact eq
end HodgeAtoms.Stack
