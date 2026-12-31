module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

section General

universe w

private theorem sheafIso_app_surjective {C : Type*} [Category C] {J : GrothendieckTopology C}
    {A B : Sheaf J (Type w)} (E : A ⟶ B) [IsIso E] (U : Cᵒᵖ) (q : B.obj.obj U) :
    ∃ q0, E.hom.app U q0 = q := by
  have h := congrArg (fun z : B ⟶ B => z.hom.app U) (IsIso.inv_hom_id E)
  exact ⟨(inv E).hom.app U q, ConcreteCategory.congr_hom h q⟩

private theorem isIso_of_comp_eq {C : Type*} [Category C] {P Q A A' B : C}
    (f : A ⟶ A') [IsIso f] (t : A' ⟶ B) (c : P ≅ A) (d : P ≅ Q) (e : Q ≅ B)
    (key : f ≫ t = c.inv ≫ d.hom ≫ e.hom) : IsIso t := by
  have h : IsIso (f ≫ t) := by rw [key]; infer_instance
  exact IsIso.of_isIso_comp_left f t

variable {X Y Z : StackInGroupoids.{u}}
  (φ : StackInGroupoids.Hom Y X) (δ : StackInGroupoids.Hom Z Y)
  (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
  (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))

private noncomputable def pastedIso :
    (modulePullback _ _ (inducedEtaleRingedToposMorphism (δ.vcomp φ) hX hZ)).obj M ≅
      (modulePullback _ _ (inducedEtaleRingedToposMorphism δ hY hZ)).obj
        ((modulePullback _ _ (inducedEtaleRingedToposMorphism φ hX hY)).obj M) :=
  (modulePullbackTwoIso (etaleRingedToposCompositionIso φ δ hX hY hZ)).app M ≪≫
    (modulePullbackCompIso (inducedEtaleRingedToposMorphism φ hX hY)
      (inducedEtaleRingedToposMorphism δ hY hZ)).app M

private theorem pastedIso_inv_value (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (s : (sectionPairPresheaf φ V hX hY).obj (op W))
    (q : (sectionPairPresheaf δ W hY hZ).obj (op U)) (m : M.val.obj (op V)) :
    ((pastedIso φ δ hX hY hZ M).inv.val.app (op U)).hom
        (modulePullbackPointValue (inducedEtaleRingedToposMorphism δ hY hZ) _
          ((sectionPairsToEtaleInverseImage hY hZ δ W).hom.app (op U) q)
          (modulePullbackPointValue (inducedEtaleRingedToposMorphism φ hX hY) M
            ((sectionPairsToEtaleInverseImage hX hY φ V).hom.app (op W) s) m)) =
      modulePullbackPointValue (inducedEtaleRingedToposMorphism (δ.vcomp φ) hX hZ) M
        ((sectionPairsToEtaleInverseImage hX hZ (δ.vcomp φ) V).hom.app (op U)
          (etaleCompositeSectionPair φ δ hX hY hZ V W U s q)) m := by
  rw [← etaleSectionPullbackPub_eq_pointValue, ← etaleSectionPullbackPub_eq_pointValue,
    ← etaleSectionPullbackPub_eq_pointValue]
  have h := etaleSectionPullbackPub_comp_pub φ δ hX hY hZ M V W U s q m
  refine (congrArg (fun z => ((pastedIso φ δ hX hY hZ M).inv.val.app (op U)).hom z)
    h.symm).trans ?_
  exact congrArg (fun b => (b.val.app (op U)).hom
    (etaleSectionPullbackPub (δ.vcomp φ) hX hZ M V U
      (etaleCompositeSectionPair φ δ hX hY hZ V W U s q) m)) (pastedIso φ δ hX hY hZ M).hom_inv_id

private theorem twoCell_value {φ₁ φ₂ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (γ : φ₁ ≅ φ₂) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (t : (sectionPairPresheaf φ₂ V hX hZ).obj (op U)) (m : M.val.obj (op V)) :
    (((modulePullbackTwoIso (etaleRingedToposTwoCellIso hX hZ γ)).app M).hom.val.app (op U)).hom
        (modulePullbackPointValue (inducedEtaleRingedToposMorphism φ₁ hX hZ) M
          ((sectionPairsToEtaleInverseImage hX hZ φ₁ V).hom.app (op U)
            ⟨t.1, t.2 ≪≫ Bicategory.whiskerLeftIso U.v γ.symm⟩) m) =
      modulePullbackPointValue (inducedEtaleRingedToposMorphism φ₂ hX hZ) M
        ((sectionPairsToEtaleInverseImage hX hZ φ₂ V).hom.app (op U) t) m := by
  refine (congrArg (fun z => (((modulePullbackTwoIso
    (etaleRingedToposTwoCellIso hX hZ γ)).app M).hom.val.app (op U)).hom z)
    (etaleSectionPullbackPub_eq_pointValue φ₁ hX hZ M V U
      ⟨t.1, t.2 ≪≫ Bicategory.whiskerLeftIso U.v γ.symm⟩ m).symm).trans ?_
  exact (etaleSectionPullbackPub_twoIso_pub hX hZ γ M V U t m).trans
    (etaleSectionPullbackPub_eq_pointValue φ₂ hX hZ M V U t m)

/-- A criterion for a map out of an iterated module pullback to be invertible, by its
values at section pairs. -/
theorem isIso_of_pastedPair_values {ψ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (γ : (show Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor from δ.vcomp φ) ≅ ψ)
    (Mn : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    (Mk : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))
    (An : (modulePullback _ _ (inducedEtaleRingedToposMorphism φ hX hY)).obj M ≅ Mn)
    (Ak : (modulePullback _ _ (inducedEtaleRingedToposMorphism ψ hX hZ)).obj M ≅ Mk)
    (τ : (modulePullback _ _ (inducedEtaleRingedToposMorphism δ hY hZ)).obj Mn ⟶ Mk)
    (hδ : ∀ W, IsIso (sectionPairsToEtaleInverseImage hY hZ δ W))
    (H : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
      (p : ((inducedEtaleRingedToposMorphism φ hX hY).geometric.L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op W))
      (q : (sectionPairPresheaf δ W hY hZ).obj (op U)),
      ∃ (s : (sectionPairPresheaf φ V hX hY).obj (op W))
        (t : (sectionPairPresheaf ψ V hX hZ).obj (op U)),
        (sectionPairsToEtaleInverseImage hX hY φ V).hom.app (op W) s = p ∧
        etaleCompositeSectionPair φ δ hX hY hZ V W U s q =
          ⟨t.1, t.2 ≪≫ Bicategory.whiskerLeftIso U.v γ.symm⟩ ∧
        ∀ m : M.val.obj (op V),
          (τ.val.app (op U)).hom
            (modulePullbackPointValue (inducedEtaleRingedToposMorphism δ hY hZ) Mn
              ((sectionPairsToEtaleInverseImage hY hZ δ W).hom.app (op U) q)
              ((An.hom.val.app (op W)).hom
                (modulePullbackPointValue (inducedEtaleRingedToposMorphism φ hX hY) M
                  ((sectionPairsToEtaleInverseImage hX hY φ V).hom.app (op W) s) m))) =
            (Ak.hom.val.app (op U)).hom
              (modulePullbackPointValue (inducedEtaleRingedToposMorphism ψ hX hZ) M
                ((sectionPairsToEtaleInverseImage hX hZ ψ V).hom.app (op U) t) m)) :
    IsIso τ := by
  refine isIso_of_comp_eq
    ((modulePullback _ _ (inducedEtaleRingedToposMorphism δ hY hZ)).map An.hom) τ
    (pastedIso φ δ hX hY hZ M)
    ((modulePullbackTwoIso (etaleRingedToposTwoCellIso hX hZ γ)).app M) Ak ?_
  refine modulePullback_modulePullback_hom_ext _ _ M _ _ _ fun V W U p q m => ?_
  have := hδ W
  obtain ⟨q0, rfl⟩ := sheafIso_app_surjective
    (sectionPairsToEtaleInverseImage hY hZ δ W) (op U) q
  obtain ⟨s, t, rfl, hst, hval⟩ := H V W U p q0
  have h1 := modulePullbackPointValue_naturality (inducedEtaleRingedToposMorphism δ hY hZ) An.hom
    ((sectionPairsToEtaleInverseImage hY hZ δ W).hom.app (op U) q0)
    (modulePullbackPointValue (inducedEtaleRingedToposMorphism φ hX hY) M
      ((sectionPairsToEtaleInverseImage hX hY φ V).hom.app (op W) s) m)
  have h2 := pastedIso_inv_value φ δ hX hY hZ M V W U s q0 m
  rw [hst] at h2
  have h3 := twoCell_value hX hZ M γ V U t m
  exact ((congrArg (fun z => (τ.val.app (op U)).hom z) h1).trans (hval m)).trans
    ((congrArg (fun z => (Ak.hom.val.app (op U)).hom
      ((((modulePullbackTwoIso (etaleRingedToposTwoCellIso hX hZ γ)).app M).hom.val.app
        (op U)).hom z)) h2).trans
      (congrArg (fun z => (Ak.hom.val.app (op U)).hom z) h3)).symm

end General

end HodgeAtoms.Stack
