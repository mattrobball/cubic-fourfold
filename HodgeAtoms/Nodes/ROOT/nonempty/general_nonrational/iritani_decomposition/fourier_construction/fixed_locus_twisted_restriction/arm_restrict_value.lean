module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_project
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- A marked evaluation whose projection to the fixed target kills the moving
summand descends to the fixed summand of the arm. -/
theorem bigJFixed_arm_restrict_value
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
    (l : J ⟶ (dmStackDerivedPullback i hX hF).obj K)
    (hl : l ≫ (dmStackDerivedPullback i hX hF).map φX.hom ≫
      (RelativeDmCotangentDescent hX hF hS hS x f i (𝟙 _) e AX AF).val = φF.hom)
    {U Y₀ : D[Q]} (P : Retract Y₀ U)
    (v : U ⟶ (dmStackDerivedPullback (u ≫ i) hX hQ).obj (complexDual K))
    (ψ : complexDual U ⟶ L.cotangentObject hQ hD)
    (amb : ∀ c : (u ≫ i) ≫ x ≅ q ≫ (d ≫ 𝟙 S.toSchPseudofunctor),
      pullbackToDual hQ hX (u ≫ i) K ≫ complexDualMap v ≫ ψ =
        (dmStackDerivedPullback (u ≫ i) hX hQ).map φX.hom ≫
          (RelativeDmCotangentDescent hX hQ hS hD x q (u ≫ i) (d ≫ 𝟙 S.toSchPseudofunctor) c AX L).val) :
    let H := dmStackDerivedPullback u hF hQ
    let c := dmDerivedPullbackCompIso i u hX hF hQ
    let out := c.hom.app (complexDual K) ≫ H.map (dualPullback hX hF i K ≫ complexDualMap l)
    (𝟙 U - P.r ≫ P.i) ≫ v ≫ out = 0 →
    pullbackToDual hQ hF u J ≫ complexDualMap (P.i ≫ v ≫ out) ≫ complexDualMap P.r ≫ ψ =
      H.map φF.hom ≫ (RelativeDmCotangentDescent hF hQ hS hD f q u d dt AF L).val := by
  intro H c out hv
  have he : P.r ≫ P.i ≫ v ≫ out = v ≫ out := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, sub_eq_zero] at hv
    exact hv.symm
  have hk := bigJFixed_nodeDual hX hF hQ u i l
  have hs := bigJFixed_nodeSplit hX hF hQ u i l φX φF _ hl
  have paste := relativeDmCotangentDescent_comp hX hF hQ hS hS hD
    (e := e) (e' := dt) AX AF L
  rw [← Category.assoc (complexDualMap _), ← complexDualMap_comp, he,
    complexDualMap_comp v, Category.assoc, reassoc_of% hk]
  erw [amb (Bicategory.associator u i x ≪≫
      Bicategory.whiskerLeftIso u e ≪≫ (Bicategory.associator u f _).symm ≪≫
      Bicategory.whiskerRightIso dt _ ≪≫ Bicategory.associator q d _), paste]
  dsimp only [H]
  rw [← hs]
  simp only [Category.assoc]
  rfl
end HodgeAtoms.Stack
