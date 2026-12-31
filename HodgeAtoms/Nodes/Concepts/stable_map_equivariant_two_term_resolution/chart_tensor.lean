module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.section_pair_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.chart_scalar

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))
local notation "R(" X ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
variable {X Y : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf p V hX hY).obj (op W))

/-- On affine charts, a tensor comparison evaluating on pure tensors as multiplication
by the pulled-back section is a bijection. -/
theorem chartTensorBijectiveOfPure (hV : IsAffineEtaleObject V) (hW : IsAffineEtaleObject W)
    (M : SheafOfModules.{1} (O(X))) (hM : M.IsQuasicoherent) :
    let φ := inducedEtaleRingedToposMorphism p hX hY
    let B := (modulePullback _ _ φ).obj M
    let S := (R(Y)).obj.obj (op W)
    let R := (R(X)).obj.obj (op V)
    ∀ {A N : Type 1} [AddCommGroup A] [Module R A] [AddCommGroup N]
      (e : A ≃+ S) (_ : ∀ a x, e ((show R from chartRingSection X V a) • x) =
        (show S from chartRingSection Y W (globalFunctionsMap s.1.hom a)) * e x)
      (v : N ≃+ B.val.obj (op W))
      (m : A ⊗[R] M.val.obj (op V) → N) (_ : ∀ x y, m (x + y) = m x + m y)
      (_ : ∀ a x, v (m (a ⊗ₜ[R] x)) = e a • etaleSectionPullbackPub p hX hY M V W s x),
      Function.Bijective m := by
  intro φ B S R A N _ _ _ e he v m hm ht
  obtain ⟨r,hr⟩ := affineChartRingEquiv X V
  obtain ⟨t,hᵣ⟩ := affineChartRingEquiv Y W
  refine bijectiveOfChartScalars r t (globalFunctionsMap s.1.hom)
    (etaleSectionPullbackPub p hX hY M V W s) (etaleSectionPullbackPub_add p hX hY M V W s)
    ?_ ?_ e ?_ v m hm ht
  · intro a x
    rw [hr, hᵣ]
    exact etaleSectionPullbackPub_smul p hX hY M V W s a x
  · intro Q _ _ g hg hsm
    simp only [hr, hᵣ] at hsm ⊢
    with_unfolding_all exact etaleSectionPullback_existsUnique p hX hY M hM V hV W hW s Q g hg hsm
  · intro a x
    rw [hr, hᵣ]
    exact he a x

end HodgeAtoms
