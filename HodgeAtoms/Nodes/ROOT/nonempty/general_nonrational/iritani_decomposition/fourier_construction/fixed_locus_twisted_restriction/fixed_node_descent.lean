module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_project
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Restrict the differential of the ambient node value to the fixed target.
Here k splits the cotangent map of the inclusion, and z is its tangent projection.
The ambient evaluation identity comes from the family obstruction arrow. -/
theorem bigJFixed_fixed_nodeDescent
    {X F Q S D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hQ : IsDeligneMumford Q)
    (hS : IsAlgebraicStack S) (hD : IsAlgebraicStack D)
    {x : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f : F.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : Q.toSchPseudofunctor ⟶ D.toSchPseudofunctor} (i : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (u : Q.toSchPseudofunctor ⟶ F.toSchPseudofunctor) (d : D.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (e : i ≫ x ≅ f ≫ 𝟙 S.toSchPseudofunctor)
    (dt : u ≫ f ≅ q ≫ d)
    (AX : RelativeDmCotangentPresentation x) (AF : RelativeDmCotangentPresentation f)
    (L : RelativeDmCotangentPresentation q)
    {K : D[X]} {J : D[F]} (φX : K ≅ AX.cotangentObject hX hS) (φF : J ≅ AF.cotangentObject hF hS)
    {U V Y₀ Y₁ Y₂ G : D[Q]} (P : Retract Y₀ U) (R : Retract (Y₁ ⊞ Y₂) V)
    (a : U ⟶ V) (ha : a ≫ R.r ≫ R.i = P.r ≫ P.i ≫ a)
    (v : V ⟶ (dmStackDerivedPullback (u ≫ i) hX hQ).obj (complexDual K))
    (w₂ : Y₂ ⟶ (dmStackDerivedPullback u hF hQ).obj (complexDual J))
    (z : (dmStackDerivedPullback (u ≫ i) hX hQ).obj (complexDual K) ⟶
      (dmStackDerivedPullback u hF hQ).obj (complexDual J))
    (hv : R.r ≫ biprod.snd ≫ w₂ = v ≫ z)
    (k : (dmStackDerivedPullback u hF hQ).obj J ⟶ (dmStackDerivedPullback (u ≫ i) hX hQ).obj K)
    (hk : pullbackToDual hQ hF u J ≫ complexDualMap z = k ≫ pullbackToDual hQ hX (u ≫ i) K)
    (hsplit : k ≫ (dmStackDerivedPullback (u ≫ i) hX hQ).map φX.hom ≫
        (dmDerivedPullbackCompIso i u hX hF hQ).hom.app (AX.cotangentObject hX hS) ≫
        (dmStackDerivedPullback u hF hQ).map
          (RelativeDmCotangentDescent hX hF hS hS x f i (𝟙 S.toSchPseudofunctor) e AX AF).val =
      (dmStackDerivedPullback u hF hQ).map φF.hom)
    (Θ : G ≅ complexDual Y₀) (ψ : complexDual U ⟶ L.cotangentObject hQ hD)
    (ψ₀ : G ⟶ L.cotangentObject hQ hD)
    (hψ : Θ.inv ≫ ψ₀ = complexDualMap P.r ≫ ψ)
    (amb : ∀ c : (u ≫ i) ≫ x ≅ q ≫ (d ≫ 𝟙 S.toSchPseudofunctor),
      pullbackToDual hQ hX (u ≫ i) K ≫ complexDualMap (a ≫ v) ≫ ψ =
        (dmStackDerivedPullback (u ≫ i) hX hQ).map φX.hom ≫
          (RelativeDmCotangentDescent hX hQ hS hD x q (u ≫ i) (d ≫ 𝟙 S.toSchPseudofunctor) c AX L).val) :
    (pullbackToDual hQ hF u J ≫ complexDualMap w₂ ≫
      complexDualMap ((P.i ≫ a ≫ R.r) ≫ biprod.snd) ≫ Θ.inv) ≫ ψ₀ =
      (dmStackDerivedPullback u hF hQ).map φF.hom ≫
        (RelativeDmCotangentDescent hF hQ hS hD f q u d dt AF L).val := by
  refine (bigJFixed_armProject P R a ha v w₂ z hv k _ _ hk Θ ψ ψ₀ hψ).trans ?_
  have paste := relativeDmCotangentDescent_comp hX hF hQ hS hS hD
    (e := e) (e' := dt) AX AF L
  rw [amb (Bicategory.associator u i x ≪≫ Bicategory.whiskerLeftIso u e ≪≫
    (Bicategory.associator u f _).symm ≪≫ Bicategory.whiskerRightIso dt _ ≪≫
    Bicategory.associator q d _), paste, ← hsplit]
  simp only [Category.assoc]

end HodgeAtoms.Stack
