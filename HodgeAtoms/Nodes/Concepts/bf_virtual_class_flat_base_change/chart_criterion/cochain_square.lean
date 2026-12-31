module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.two_comp

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {X Y W Z : StackInGroupoids.{u}}
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing W)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z)))]

/-- A two-commutative square of Deligne-Mumford stacks acts compatibly on derived and
termwise cochain pullbacks. -/
theorem dmPullbackCochain_square
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (t : StackInGroupoids.Hom W X) (k : StackInGroupoids.Hom Z W)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hW : IsDeligneMumford W) (hZ : IsDeligneMumford Z)
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (k.vcomp t) (g.vcomp f))
    (K : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X))) ℤ) :
    let F := inducedEtaleRingedToposMorphism f hX hY
    let G := inducedEtaleRingedToposMorphism g hY hZ
    let T := inducedEtaleRingedToposMorphism t hX hW
    let K₁ := inducedEtaleRingedToposMorphism k hW hZ
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ T).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ T).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ K₁).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ K₁).choose_spec.2
    let m := (modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso t k hX hW hZ) ≪≫
        modulePullbackCompIso.{u + 1} T K₁).symm ≪≫
      modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hX hZ a) ≪≫
      modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso f g hX hY hZ) ≪≫
      modulePullbackCompIso.{u + 1} F G
    (dmDerivedPullbackCompIso t k hX hW hZ).inv.app (DerivedCategory.Q.obj K) ≫
      (dmEtaleDerivedTwoMorphism hX hZ a).hom.app (DerivedCategory.Q.obj K) ≫
      (dmDerivedPullbackCompIso f g hX hY hZ).hom.app (DerivedCategory.Q.obj K) ≫
      (dmStackDerivedPullback g hY hZ).map ((ringedToposPullbackCochainComparison _ _ F).app K) ≫
      (ringedToposPullbackCochainComparison _ _ G).app
        (((modulePullback _ _ F).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
    (dmStackDerivedPullback k hW hZ).map ((ringedToposPullbackCochainComparison _ _ T).app K) ≫
      (ringedToposPullbackCochainComparison _ _ K₁).app
        (((modulePullback _ _ T).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      DerivedCategory.Q.map ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K) := by
  intro F G T K₁ m
  let J := inducedEtaleRingedToposMorphism (k.vcomp t) hX hZ
  let mFG := modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hX hZ a) ≪≫
    modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso f g hX hY hZ) ≪≫
    modulePullbackCompIso.{u + 1} F G
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose_spec.2
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose_spec.2
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ T).choose
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ T).choose_spec.2
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ K₁).choose
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ K₁).choose_spec.2
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ J).choose
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ J).choose_spec.2
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp T K₁)).choose
  let _ := (modulePullback_preserves_kflat_and_quasi_iso _ _
    (RingedToposMorphism.comp T K₁)).choose_spec.2
  apply (cancel_epi ((dmDerivedPullbackCompIso t k hX hW hZ).hom.app (DerivedCategory.Q.obj K))).mp
  have hpaste := dmPullbackCochain_paste f g hX hY hZ a K
  have htk := ringedToposPullbackCochainComparison_two_comp T K₁ J
    (etaleRingedToposCompositionIso t k hX hW hZ) K
  have hcomp := congrArg (fun i => i.hom.app (DerivedCategory.Q.obj K))
    (dmDerivedPullbackCompIso_eq t k hX hW hZ)
  simp only [Iso.trans_hom, NatTrans.comp_app] at hcomp
  have hlhs :
      (dmDerivedPullbackCompIso t k hX hW hZ).hom.app (DerivedCategory.Q.obj K) ≫
        (dmDerivedPullbackCompIso t k hX hW hZ).inv.app (DerivedCategory.Q.obj K) ≫
        (dmEtaleDerivedTwoMorphism hX hZ a).hom.app (DerivedCategory.Q.obj K) ≫
        (dmDerivedPullbackCompIso f g hX hY hZ).hom.app (DerivedCategory.Q.obj K) ≫
        (dmStackDerivedPullback g hY hZ).map ((ringedToposPullbackCochainComparison _ _ F).app K) ≫
        (ringedToposPullbackCochainComparison _ _ G).app
          (((modulePullback _ _ F).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      (ringedToposPullbackCochainComparison _ _ J).app K ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex mFG (ComplexShape.up ℤ)).hom.app K) := by
    rw [← Category.assoc ((dmDerivedPullbackCompIso t k hX hW hZ).hom.app _),
      Iso.hom_inv_id_app, Category.id_comp]
    exact hpaste
  have htk' :
      (dmDerivedPullbackCompIso t k hX hW hZ).hom.app (DerivedCategory.Q.obj K) ≫
        (dmStackDerivedPullback k hW hZ).map ((ringedToposPullbackCochainComparison _ _ T).app K) ≫
        (ringedToposPullbackCochainComparison _ _ K₁).app
          (((modulePullback _ _ T).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      (ringedToposPullbackCochainComparison _ _ J).app K ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex
            (modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso t k hX hW hZ))
            (ComplexShape.up ℤ)).hom.app K) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso
            (modulePullbackCompIso.{u + 1} T K₁).symm (ComplexShape.up ℤ)).inv.app K) := by
    erw [hcomp, Category.assoc]
    exact htk
  have hglue : ∀ {E : Type (u + 2)} [Category.{u + 1} E]
      {D : Type (u + 2)} [Category.{u + 1} D]
      (Q : E ⥤ D)
      {P R S : D} {U V W₁ W' : E}
      {a₀ : P ⟶ R} {b₀ : R ⟶ S} {c₀ : S ⟶ Q.obj W₁} {r₀ : P ⟶ Q.obj U}
      (α : U ⟶ V) (β : V ⟶ W₁) (γ : W₁ ⟶ W') (δ : U ⟶ W'),
      a₀ ≫ b₀ ≫ c₀ = r₀ ≫ Q.map α ≫ Q.map β →
      α ≫ β ≫ γ = δ →
      a₀ ≫ b₀ ≫ c₀ ≫ Q.map γ = r₀ ≫ Q.map δ := by
    intro E _ D _ Q P R S U V W₁ W' a₀ b₀ c₀ r₀ α β γ δ h1 h2
    have hstep := congrArg (· ≫ Q.map γ) h1
    simp only [Category.assoc] at hstep
    rw [hstep, ← Q.map_comp, ← Q.map_comp, h2]
  have hrhs := hglue DerivedCategory.Q
    ((NatIso.mapHomologicalComplex
      (modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso t k hX hW hZ))
      (ComplexShape.up ℤ)).hom.app K)
    ((Functor.mapHomologicalComplexCompIso
      (modulePullbackCompIso.{u + 1} T K₁).symm (ComplexShape.up ℤ)).inv.app K)
    ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K)
    ((NatIso.mapHomologicalComplex mFG (ComplexShape.up ℤ)).hom.app K)
    htk' (by
      ext n : 1
      simp only [m, mFG, HomologicalComplex.comp_f, NatIso.mapHomologicalComplex_hom_app_f,
        Functor.mapHomologicalComplexCompIso_inv_app_f, Iso.symm_inv,
        Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, NatTrans.comp_app,
        Category.assoc, Iso.hom_inv_id_app_assoc])
  exact hlhs.trans hrhs.symm

end HodgeAtoms.Stack
