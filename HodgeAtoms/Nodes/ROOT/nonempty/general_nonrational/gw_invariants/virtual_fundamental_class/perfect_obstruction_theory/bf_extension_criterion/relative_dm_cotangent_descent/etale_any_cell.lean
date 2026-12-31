module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left

public section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Ps" Z:max => StackInGroupoids.toSchPseudofunctor Z

section coherence
variable {𝓑 : Type*} [Bicategory 𝓑]

theorem pastedCell_etale {U X B : 𝓑} (j : U ⟶ X) (p : X ⟶ B) (q : U ⟶ B)
    (e : j ≫ p ≅ q ≫ 𝟙 B) :
    (α_ (𝟙 U) j p ≪≫ whiskerLeftIso (𝟙 U) (ρ_ (j ≫ p)).symm ≪≫
      (α_ (𝟙 U) (j ≫ p) (𝟙 B)).symm ≪≫
      whiskerRightIso (λ_ (j ≫ p) ≪≫ (e ≪≫ ρ_ q) ≪≫ (ρ_ q).symm) (𝟙 B) ≪≫
      α_ q (𝟙 B) (𝟙 B)) ≪≫ whiskerLeftIso q (λ_ (𝟙 B)) =
    whiskerRightIso (λ_ j) p ≪≫ e := by
  apply Iso.ext
  simp

theorem pastedCell_inverse {X S : 𝓑} (q q' : X ⟶ S) (t : q ≅ q') :
    (α_ (𝟙 X) (𝟙 X) q ≪≫ whiskerLeftIso (𝟙 X) (λ_ q ≪≫ t ≪≫ (ρ_ q').symm) ≪≫
      (α_ (𝟙 X) q' (𝟙 S)).symm ≪≫
      whiskerRightIso (λ_ q' ≪≫ t.symm ≪≫ (ρ_ q).symm) (𝟙 S) ≪≫
      α_ q (𝟙 S) (𝟙 S)) ≪≫ whiskerLeftIso q (λ_ (𝟙 S)) =
    whiskerRightIso (λ_ (𝟙 X)) q ≪≫ (λ_ q ≪≫ (ρ_ q).symm) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  have h : (λ_ (𝟙 X)).hom ▷ q = (α_ (𝟙 X) (𝟙 X) q).hom ≫ (λ_ (𝟙 X ≫ q)).hom := by
    rw [leftUnitor_comp, Iso.hom_inv_id_assoc]
  rw [h]
  simp

end coherence

section isIso

theorem identityCell_comp_isIso {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S) {q q' : Ps X ⟶ Ps S} (t : q ≅ q')
    (A : RelativeDmCotangentPresentation q) (C : RelativeDmCotangentPresentation q') :
    IsIso ((dmStackDerivedPullback (𝟙 (Ps X)) hX hX).map
        (RelativeDmCotangentDescent hX hX hS hS q q' (𝟙 (Ps X)) (𝟙 (Ps S))
          (λ_ q ≪≫ t ≪≫ (ρ_ q').symm) A C).val ≫
      (RelativeDmCotangentDescent hX hX hS hS q' q (𝟙 (Ps X)) (𝟙 (Ps S))
          (λ_ q' ≪≫ t.symm ≪≫ (ρ_ q).symm) C A).val) := by
  have hp := (relativeDmCotangent_pasting hX hX hX hS hS hS (𝟙 (Ps X)) (𝟙 (Ps S))
    (𝟙 (Ps X)) (𝟙 (Ps S)) (λ_ q ≪≫ t ≪≫ (ρ_ q').symm) (λ_ q' ≪≫ t.symm ≪≫ (ρ_ q).symm) A C A).2.1
  have hb := relativeDmCotangentDescent_val_congr_bottom _ _ _ A A hX hX hS hS
    (pastedCell_inverse q q' t)
  have hl := relativeDmCotangentDescent_val_congr_left (𝟙 (Ps X) ≫ 𝟙 (Ps X)) (𝟙 (Ps S)) _ A A hX hX hS hS
    (α := λ_ (𝟙 (Ps X))) (e' := λ_ q ≪≫ (ρ_ q).symm) rfl
  have hi := relativeDmCotangentIdentityDescent_isIso hX hS q A A
  have hw := hp.symm.trans (hb.trans hl.symm)
  have hr : IsIso ((dmEtaleDerivedTwoMorphism hX hX (λ_ (𝟙 (Ps X)))).hom.app
      (A.cotangentObject hX hS) ≫
      (RelativeDmCotangentDescent hX hX hS hS q q (𝟙 (Ps X)) (𝟙 (Ps S))
        (λ_ q ≪≫ (ρ_ q).symm) A A).val) := IsIso.comp_isIso' inferInstance hi
  rw [← hw] at hr
  exact IsIso.of_isIso_comp_left ((dmDerivedPullbackCompIso (𝟙 (Ps X)) (𝟙 (Ps X)) hX hX hX).hom.app
    (A.cotangentObject hX hS)) _

theorem identityCell_isIso {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S) {q q' : Ps X ⟶ Ps S} (t : q ≅ q')
    (A : RelativeDmCotangentPresentation q) (C : RelativeDmCotangentPresentation q') :
    IsIso (RelativeDmCotangentDescent hX hX hS hS q q' (𝟙 (Ps X)) (𝟙 (Ps S))
      (λ_ q ≪≫ t ≪≫ (ρ_ q').symm) A C).val := by
  let I : dmStackDerivedPullback (𝟙 (Ps X)) hX hX ≅ 𝟭 _ := dmDerivedPullbackIdentityIso X hX
  let u := (RelativeDmCotangentDescent hX hX hS hS q q' (𝟙 (Ps X)) (𝟙 (Ps S))
      (λ_ q ≪≫ t ≪≫ (ρ_ q').symm) A C).val
  let v := (RelativeDmCotangentDescent hX hX hS hS q' q (𝟙 (Ps X)) (𝟙 (Ps S))
      (λ_ q' ≪≫ t.symm ≪≫ (ρ_ q).symm) C A).val
  have h1 : IsIso ((dmStackDerivedPullback (𝟙 (Ps X)) hX hX).map u ≫ v) :=
    identityCell_comp_isIso hX hS t A C
  have h2 : IsIso ((dmStackDerivedPullback (𝟙 (Ps X)) hX hX).map v ≫ u) :=
    identityCell_comp_isIso hX hS t.symm C A
  have hse : IsSplitEpi u := IsSplitEpi.mk' ⟨inv ((dmStackDerivedPullback _ hX hX).map v ≫ u) ≫
    (dmStackDerivedPullback _ hX hX).map v, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  have hm : Mono ((dmStackDerivedPullback (𝟙 (Ps X)) hX hX).map u) := mono_of_mono _ v
  have hm' : Mono u := by
    have hn := I.hom.naturality u
    have : u = I.inv.app _ ≫ (dmStackDerivedPullback (𝟙 (Ps X)) hX hX).map u ≫ I.hom.app _ := by
      rw [hn]; exact (Iso.inv_hom_id_app_assoc I _ _).symm
    rw [this]
    infer_instance
  exact isIso_of_mono_of_isSplitEpi u

/-- GAP L1 -/
theorem etaleCotangent_isIso_anyCell
    {X U B : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (p : Ps X ⟶ Ps B) (pU : Ps U ⟶ Ps B)
    (j : Ps U ⟶ Ps X) (hj : IsRepresentableWith (HoldsViaSome @Etale) j)
    (e : j ≫ p ≅ pU ≫ 𝟙 (Ps B))
    (A : RelativeDmCotangentPresentation p) (C : RelativeDmCotangentPresentation pU) :
    IsIso (RelativeDmCotangentDescent hX hU hB hB p pU j (𝟙 (Ps B)) e A C).val := by
  let A₀ : RelativeDmCotangentPresentation (j ≫ p) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hU hB A.base
  let u := (RelativeDmCotangentDescent hX hU hB hB p (j ≫ p) j (𝟙 (Ps B))
    (ρ_ (j ≫ p)).symm A A₀).val
  let v := (RelativeDmCotangentDescent hU hU hB hB (j ≫ p) pU (𝟙 (Ps U)) (𝟙 (Ps B))
    (λ_ (j ≫ p) ≪≫ (e ≪≫ ρ_ pU) ≪≫ (ρ_ pU).symm) A₀ C).val
  have hu : IsIso u := relativeDmCotangent_etale_isIso hX hU hB p j hj A A₀
  have hv : IsIso v := identityCell_isIso hU hB (e ≪≫ ρ_ pU) A₀ C
  have hp := (relativeDmCotangent_pasting hX hU hU hB hB hB j (𝟙 (Ps B)) (𝟙 (Ps U)) (𝟙 (Ps B))
    (ρ_ (j ≫ p)).symm (λ_ (j ≫ p) ≪≫ (e ≪≫ ρ_ pU) ≪≫ (ρ_ pU).symm) A A₀ C).2.1
  have hb := relativeDmCotangentDescent_val_congr_bottom _ _ _ A C hX hU hB hB
    (pastedCell_etale j p pU e)
  have hl := relativeDmCotangentDescent_val_congr_left (𝟙 (Ps U) ≫ j) (𝟙 (Ps B)) _ A C hX hU hB hB
    (α := λ_ j) (e' := e) rfl
  have hw := hl.trans (hb.symm.trans hp)
  have hr : IsIso ((dmDerivedPullbackCompIso j (𝟙 (Ps U)) hX hU hU).hom.app
      (A.cotangentObject hX hB) ≫ (dmStackDerivedPullback (𝟙 (Ps U)) hU hU).map u ≫ v) :=
    IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' (Functor.map_isIso _ _) hv)
  rw [← hw] at hr
  exact IsIso.of_isIso_comp_left ((dmEtaleDerivedTwoMorphism hX hU (λ_ j)).hom.app
    (A.cotangentObject hX hB)) _

end isIso

end HodgeAtoms.Stack
