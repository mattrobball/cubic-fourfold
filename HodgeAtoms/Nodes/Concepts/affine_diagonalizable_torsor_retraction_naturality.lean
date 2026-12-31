module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.affine_diagonalizable_torsor_retraction

public noncomputable section

open TauCeti
open scoped TensorProduct

namespace HodgeAtoms

variable (R Λ : Type*) [CommSemiring R] [Monoid Λ] {A B : Type*}
  [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Algebra B A] [IsScalarTower R B A] [Module.FaithfullyFlat B A]
  [ComoduleAlgebra R (MonoidAlgebra R Λ) A]
variable (hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants R (MonoidAlgebra R Λ) A)
variable (hg : Function.Injective (ComoduleAlgebra.galoisMap B hB))

/-- The retraction intertwines changes of affine base and comodule morphisms. -/
@[blueprint "affine_diagonalizable_torsor_retraction_naturality"]
theorem affineDiagonalizableTorsorRetractionNaturality {A' B' : Type*}
    [CommRing A'] [CommRing B'] [Algebra R A'] [Algebra R B'] [Algebra B' A']
    [IsScalarTower R B' A'] [Module.FaithfullyFlat B' A']
    [ComoduleAlgebra R (MonoidAlgebra R Λ) A']
    (hB' : ∀ b : B', algebraMap B' A' b ∈ ComoduleAlgebra.coinvariants R (MonoidAlgebra R Λ) A')
    (hg' : Function.Injective (ComoduleAlgebra.galoisMap B' hB'))
    (v : Comodule.Hom R (MonoidAlgebra R Λ) A A') (u : B →+* B')
    (comm : ∀ b, v (algebraMap B A b) = algebraMap B' A' (u b)) (a : A) :
    u ((affineDiagonalizableTorsorRetraction R Λ hB hg).val a) =
      (affineDiagonalizableTorsorRetraction R Λ hB' hg').val (v a) := by
  apply FaithfulSMul.algebraMap_injective B' A'
  rw [← comm, (affineDiagonalizableTorsorRetraction R Λ hB hg).property.1,
    (affineDiagonalizableTorsorRetraction R Λ hB' hg').property.1, v.map_weightProj]

end HodgeAtoms
