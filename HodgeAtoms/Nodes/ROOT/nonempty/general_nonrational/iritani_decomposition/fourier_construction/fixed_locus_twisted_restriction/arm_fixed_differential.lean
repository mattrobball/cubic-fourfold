module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_restrict_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.connected_arm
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

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "baseAlg" => (schemeStack_isDeligneMumford S₀).isAlgebraicStack
local notation "dm(" X ")" => schemeStack_isDeligneMumford X

/-- The fixed part of the arm theory computes the differential of the marked
evaluation to the fixed target. Keep the prescribed splitting and section map. -/
theorem bigJFixed_arm_fixed_differential {B A : StackOver S₀}
    (hB : IsSeparatedDMFiniteType B) {n : ℤ} (hA : SmoothAlgebraicStackOfDimension A n)
    (i : StackOver.Hom B A) (E : RelativePerfectObstructionTheory i.left hB.1 hA.1)
    (F : Over S₀) [Smooth F.hom]
    (ev : B.toOver.left.toSchPseudofunctor ⟶ (schemeStack F.left).toSchPseudofunctor)
    (P : RelativeDmCotangentPresentation (schemeStackMap F.hom))
    {U : D[schemeStack F.left]} (φ : U ≅ P.cotangentObject dm(F.left) baseAlg)
    (dt : ev ≫ schemeStackMap F.hom ≅ i.left ≫ A.toBase)
    {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    {y : Y.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor}
    (j : (schemeStack F.left).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (e : j ≫ y ≅ schemeStackMap F.hom ≫ 𝟙 (schemeStack S₀).toSchPseudofunctor)
    (T : RelativeDmCotangentPresentation y)
    {K : D[Y]} (φY : K ≅ T.cotangentObject hY baseAlg)
    (l : U ⟶ (dmStackDerivedPullback j hY dm(F.left)).obj K)
    (hl : l ≫ (dmStackDerivedPullback j hY dm(F.left)).map φY.hom ≫
      (RelativeDmCotangentDescent hY dm(F.left) baseAlg baseAlg y (schemeStackMap F.hom)
        j (𝟙 _) e T P).val = φ.hom)
    {R V X M : D[B.toOver.left]} (N : Retract X V)
    (v : V ⟶ (dmStackDerivedPullback (ev ≫ j) hY hB.1).obj (complexDual K))
    (Θ : R ≅ complexDual V)
    (L : RelativeDmCotangentPresentation i.left) (hL : E.presentation = L)
    (α : R ⟶ L.cotangentObject hB.1 hA.1)
    (k : DerivedCategory.Q.obj E.resolution ≅ complexDual X ⊞ M)
    (b : M ⟶ L.cotangentObject hB.1 hA.1)
    (hk : HEq E.morphism (k.hom ≫ biprod.desc ((complexDualMap N.r ≫ Θ.inv) ≫ α) b))
    (amb : ∀ c : (ev ≫ j) ≫ y ≅ i.left ≫ (A.toBase ≫ 𝟙 (schemeStack S₀).toSchPseudofunctor),
      pullbackToDual hB.1 hY (ev ≫ j) K ≫ complexDualMap v ≫ Θ.inv ≫ α =
        (dmStackDerivedPullback (ev ≫ j) hY hB.1).map φY.hom ≫
          (RelativeDmCotangentDescent hY hB.1 baseAlg hA.1 y i.left (ev ≫ j)
            (A.toBase ≫ 𝟙 _) c T L).val) :
    let H := dmStackDerivedPullback ev dm(F.left) hB.1
    let C := dmDerivedPullbackCompIso j ev hY dm(F.left) hB.1
    let out := C.hom.app (complexDual K) ≫ H.map (dualPullback hY dm(F.left) j K ≫ complexDualMap l)
    (𝟙 V - N.r ≫ N.i) ≫ v ≫ out = 0 →
    pullbackToDual hB.1 dm(F.left) ev U ≫ complexDualMap (N.i ≫ v ≫ out) ≫
        ((biprod.inl : complexDual X ⟶ complexDual X ⊞ M) ≫ k.inv ≫ E.morphism) =
      H.map φ.hom ≫ (RelativeDmCotangentDescent dm(F.left) hB.1 baseAlg hA.1
        (schemeStackMap F.hom) i.left ev A.toBase dt P E.presentation).val := by
  intro H C out hv
  subst L
  have hd := biprod.inl_desc ((complexDualMap N.r ≫ Θ.inv) ≫ α) b
  erw [eq_of_heq hk, k.inv_hom_id_assoc,
    hd, Category.assoc (complexDualMap N.r)]
  exact bigJFixed_arm_restrict_value hY dm(F.left) hB.1 baseAlg hA.1 j ev A.toBase e dt
    T P E.presentation φY φ l hl N v (Θ.inv ≫ α) amb hv
end HodgeAtoms.Stack
