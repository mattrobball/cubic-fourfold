module
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_action
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.monomial_pair.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.homology
import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Separation from the trivial character implies pairwise separation
by applying the hypothesis to the quotient character. -/
theorem bigJFixed_separating_pair {S : Scheme.{0}}
    (t : Over.mk (𝟙 S) ⟶ (splitTorusOver S (ULift.{0} (Fin 1))).X)
    (ht : ∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) - 1))
    (χ ψ : TauCeti.SplitTorus.characterGroup (Fin 1)) (ne : χ ≠ ψ) :
    IsUnit ((Scheme.Γ.map t.left.op) (splitTorusMonomial S χ) -
      (Scheme.Γ.map t.left.op) (splitTorusMonomial S ψ)) := by
  have h := ht (χ / ψ) (div_ne_one.mpr ne)
  have k := (IsUnit.of_mul_eq_one _ (splitTorusMonomial_mul_neg S ψ)).map (Scheme.Γ.map t.left.op).hom
  have hm : splitTorusMonomial S (χ / ψ) * splitTorusMonomial S ψ = splitTorusMonomial S χ := by
    let R := ULift.{0} ℤ
    let idx := ULift.{0} (Fin 1)
    let Λ := TauCeti.SplitTorus.characterGroup idx
    let G := TauCeti.SplitTorus.groupScheme R idx
    let e : G.X.left ≅ Spec (CommRingCat.of (MonoidAlgebra R Λ)) :=
      eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left R Λ)
    let F := ((Scheme.Γ.map (Limits.pullback.fst G.X.hom (specULiftZIsTerminal.from S)).op).hom).comp
      ((Scheme.Γ.map e.hom.op).hom.comp (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R Λ))).inv.hom)
    let w (x : TauCeti.SplitTorus.characterGroup (Fin 1)) :=
      TauCeti.SplitTorus.weightCharacter (fun i : idx => x i.down)
    have eq : w (χ / ψ) * w ψ = w χ := by
      apply Multiplicative.toAdd.injective
      change (w (χ / ψ)).toAdd + (w ψ).toAdd = (w χ).toAdd
      apply Finsupp.ext
      intro i
      simp only [w, Finsupp.add_apply, TauCeti.SplitTorus.toAdd_weightCharacter]
      change ((χ.toAdd i.down - ψ.toAdd i.down) + ψ.toAdd i.down) = χ.toAdd i.down
      exact sub_add_cancel _ _
    change F (MonoidAlgebra.single (w (χ / ψ)) 1) * F (MonoidAlgebra.single (w ψ) 1) =
      F (MonoidAlgebra.single (w χ) 1)
    rw [← map_mul F, MonoidAlgebra.single_mul_single, one_mul, eq]
  have hu := h.mul k
  rw [sub_mul,one_mul,← map_mul (Scheme.Γ.map t.left.op).hom,hm] at hu
  exact hu

end HodgeAtoms.Stack
