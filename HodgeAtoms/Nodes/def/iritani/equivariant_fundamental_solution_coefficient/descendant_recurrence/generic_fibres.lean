module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.epi_of_residue_field_pullbacks_epi.fibre_naturality
public import TauCeti.AlgebraicGeometry.VectorBundle.Reduced
import TauCeti.LinearAlgebra.TensorProduct.Separation
import StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.Basic
import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.FibreDimension
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibreSeparableTheorem

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MonoidalCategory TensorProduct

set_option backward.isDefEq.respectTransparency false in
/-- On a reduced scheme generic residue fields detect maps into a vector bundle. -/
theorem hom_eq_zero_of_generic_fibres {X : Scheme.{0}} [IsReduced X]
    (E : FiniteLocallyFreeSheaf X) {M : X.Modules} [M.IsQuasicoherent]
    (s : M ⟶ E.obj) (hs : ∀ x ∈ genericPoints X,
      (Scheme.Modules.pullback (X.fromSpecResidueField x)).map s = 0) : s = 0 := by
  have hd : Dense (genericPoints X) := by
    intro x
    obtain ⟨y,hy,h⟩ := Stacks.exists_mem_genericPoints_specializes x
    exact h.mem_closed isClosed_closure (subset_closure hy)
  apply E.hom_eq_zero_of_stalkₗ_eq_zero hd
  intro x hx
  let : Field (X.presheaf.stalk x) :=
    (Stacks.AlgebraicGeometry.isField_stalk_of_isMax
      (Stacks.Chow.isMax_of_mem_genericPoints (W := X) ⟨x,hx⟩)).toField
  apply LinearMap.ext
  intro m
  change s.stalkₗ x m = 0
  by_contra h
  apply TauCeti.tmul_ne_zero (R := X.presheaf.stalk x)
    (one_ne_zero (α := X.residueField x)) h
  apply (Scheme.Modules.residueFieldPullbackSectionsEquiv x E.obj).injective
  have hh := residueFieldPullbackSectionsEquiv_lTensor_stalkₗ M E.obj s x
    ((1 : X.residueField x) ⊗ₜ[X.presheaf.stalk x] m)
  rw [LinearMap.lTensor_tmul,hs x hx] at hh
  rw [map_zero]
  exact hh


end HodgeAtoms.Stack
