module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
public import Mathlib.Algebra.Homology.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullbackComp_exists.monoidal.canonical.direct_image_eps
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullbackComp_exists.monoidal.canonical.direct_image_comp_eps
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullbackComp_exists.monoidal.canonical.direct_image_mu
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullbackComp_exists.monoidal.canonical.direct_image_comp_mu
import HodgeAtoms.Nodes.Concepts.monoidal_adjunction.conjugate_iso_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso.api
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed


public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u w

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Abstract canonical term form, unit part. -/
@[blueprint "HodgeAtoms.dmModulePullbackComp_exists_monoidal_canonical_aux_term_eps"]
theorem dmModulePullbackComp_exists_monoidal_canonical_aux_term_eps
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (φg : Sheaf.RingedToposMorphism R S) (φf : Sheaf.RingedToposMorphism S T)
    (φfg : Sheaf.RingedToposMorphism R T)
    (t : Sheaf.RingedToposMorphism.Iso φfg (φg.comp φf)) :
    letI := Sheaf.modulePullbackMonoidal R S φg
    letI := Sheaf.modulePullbackMonoidal S T φf
    letI := Sheaf.modulePullbackMonoidal R T φfg
    Functor.LaxMonoidal.ε
      (Sheaf.modulePullback R S φg ⋙ Sheaf.modulePullback S T φf) ≫
        ((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
      ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
        (Sheaf.modulePullbackDirectImageAdjunction S T φf))).symm
      ((Sheaf.moduleDirectImageTwoIso t).symm ≪≫
        (Sheaf.moduleDirectImageCompIso φg φf).symm)).hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) =
      Functor.LaxMonoidal.ε (Sheaf.modulePullback R T φfg) := by
  let β' : Sheaf.moduleDirectImage φfg ≅
      Sheaf.moduleDirectImage φf ⋙ Sheaf.moduleDirectImage φg :=
    (Sheaf.moduleDirectImageTwoIso t).symm ≪≫ (Sheaf.moduleDirectImageCompIso φg φf).symm
  letI := Sheaf.modulePullbackMonoidal R S φg
  letI := Sheaf.modulePullbackMonoidal S T φf
  letI := Sheaf.modulePullbackMonoidal R T φfg
  letI := Sheaf.moduleDirectImageLaxMonoidal R S φg
  letI := Sheaf.moduleDirectImageLaxMonoidal S T φf
  letI := Sheaf.moduleDirectImageLaxMonoidal R T φfg
  letI : (Sheaf.moduleDirectImage φf ⋙ Sheaf.moduleDirectImage φg).LaxMonoidal :=
    Functor.LaxMonoidal.comp (Sheaf.moduleDirectImage φf) (Sheaf.moduleDirectImage φg)
  have heTwo : (Sheaf.moduleDirectImageLaxMonoidal R T φfg).ε ≫
        (Sheaf.moduleDirectImageTwoIso t).inv.app
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf T))) =
      (Sheaf.moduleDirectImageLaxMonoidal R T (φg.comp φf)).ε := by
    have h1 := Sheaf.moduleDirectImageTwoIso_ε t
    apply (cancel_mono ((Sheaf.moduleDirectImageTwoIso t).hom.app
      (𝟙_ (SheafOfModules.{w} (ringCatSheaf T))))).1
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact h1.symm
  have heComp : (Sheaf.moduleDirectImageLaxMonoidal R T (φg.comp φf)).ε ≫
        (Sheaf.moduleDirectImageCompIso φg φf).inv.app
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf T))) =
      (Sheaf.moduleDirectImageLaxMonoidal R S φg).ε ≫
        (Sheaf.moduleDirectImage φg).map (Sheaf.moduleDirectImageLaxMonoidal S T φf).ε := by
    have h1 := Sheaf.moduleDirectImageCompIso_ε φg φf
    apply (cancel_mono ((Sheaf.moduleDirectImageCompIso φg φf).hom.app
      (𝟙_ (SheafOfModules.{w} (ringCatSheaf T))))).1
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact h1.symm
  have he : Functor.LaxMonoidal.ε (Sheaf.moduleDirectImage φfg) ≫
        β'.hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf T))) =
      Functor.LaxMonoidal.ε (Sheaf.moduleDirectImage φf ⋙ Sheaf.moduleDirectImage φg) := by
    have e1 : β'.hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf T))) =
        (Sheaf.moduleDirectImageTwoIso t).inv.app
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf T))) ≫
          (Sheaf.moduleDirectImageCompIso φg φf).inv.app
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf T))) := rfl
    rw [e1, ← Category.assoc, heTwo, heComp]
    exact (Functor.LaxMonoidal.comp_ε (Sheaf.moduleDirectImage φf)
      (Sheaf.moduleDirectImage φg)).symm
  exact @Adjunction.conjugateIso_ε_of_right_ε _ _ _ _ _ _ _ _ _ _
      ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
        (Sheaf.modulePullbackDirectImageAdjunction S T φf))
      (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
      (Functor.LaxMonoidal.comp (Sheaf.moduleDirectImage φf) (Sheaf.moduleDirectImage φg))
      (Sheaf.moduleDirectImageLaxMonoidal R T φfg) _
      (Sheaf.modulePullbackMonoidal R T φfg)
      (Adjunction.comp_leftAdjointOplaxMonoidal_η
        (Sheaf.modulePullbackDirectImageAdjunction R S φg)
        (Sheaf.modulePullbackDirectImageAdjunction S T φf) rfl rfl) rfl β' he

/-- Abstract canonical term form, tensor part. -/
@[blueprint "HodgeAtoms.dmModulePullbackComp_exists_monoidal_canonical_aux_term_mu"]
theorem dmModulePullbackComp_exists_monoidal_canonical_aux_term_mu
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (φg : Sheaf.RingedToposMorphism R S) (φf : Sheaf.RingedToposMorphism S T)
    (φfg : Sheaf.RingedToposMorphism R T)
    (t : Sheaf.RingedToposMorphism.Iso φfg (φg.comp φf)) :
    letI := Sheaf.modulePullbackMonoidal R S φg
    letI := Sheaf.modulePullbackMonoidal S T φf
    letI := Sheaf.modulePullbackMonoidal R T φfg
    ∀ X Y : SheafOfModules.{w} (ringCatSheaf R),
      Functor.LaxMonoidal.μ
          (Sheaf.modulePullback R S φg ⋙ Sheaf.modulePullback S T φf) X Y ≫
          ((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
      ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
        (Sheaf.modulePullbackDirectImageAdjunction S T φf))).symm
      ((Sheaf.moduleDirectImageTwoIso t).symm ≪≫
        (Sheaf.moduleDirectImageCompIso φg φf).symm)).hom.app (X ⊗ Y) =
        (((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
      ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
        (Sheaf.modulePullbackDirectImageAdjunction S T φf))).symm
      ((Sheaf.moduleDirectImageTwoIso t).symm ≪≫
        (Sheaf.moduleDirectImageCompIso φg φf).symm)).hom.app X ⊗ₘ ((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
      ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
        (Sheaf.modulePullbackDirectImageAdjunction S T φf))).symm
      ((Sheaf.moduleDirectImageTwoIso t).symm ≪≫
        (Sheaf.moduleDirectImageCompIso φg φf).symm)).hom.app Y) ≫
          Functor.LaxMonoidal.μ (Sheaf.modulePullback R T φfg) X Y := by
  let β' : Sheaf.moduleDirectImage φfg ≅
      Sheaf.moduleDirectImage φf ⋙ Sheaf.moduleDirectImage φg :=
    (Sheaf.moduleDirectImageTwoIso t).symm ≪≫ (Sheaf.moduleDirectImageCompIso φg φf).symm
  letI := Sheaf.modulePullbackMonoidal R S φg
  letI := Sheaf.modulePullbackMonoidal S T φf
  letI := Sheaf.modulePullbackMonoidal R T φfg
  letI := Sheaf.moduleDirectImageLaxMonoidal R S φg
  letI := Sheaf.moduleDirectImageLaxMonoidal S T φf
  letI := Sheaf.moduleDirectImageLaxMonoidal R T φfg
  letI : (Sheaf.moduleDirectImage φf ⋙ Sheaf.moduleDirectImage φg).LaxMonoidal :=
    Functor.LaxMonoidal.comp (Sheaf.moduleDirectImage φf) (Sheaf.moduleDirectImage φg)
  have hμTwo : ∀ X Y : SheafOfModules.{w} (ringCatSheaf T),
      (Sheaf.moduleDirectImageLaxMonoidal R T φfg).μ X Y ≫
          (Sheaf.moduleDirectImageTwoIso t).inv.app (X ⊗ Y) =
        ((Sheaf.moduleDirectImageTwoIso t).inv.app X ⊗ₘ
          (Sheaf.moduleDirectImageTwoIso t).inv.app Y) ≫
          (Sheaf.moduleDirectImageLaxMonoidal R T (φg.comp φf)).μ X Y := by
    intro X Y
    apply (cancel_mono ((Sheaf.moduleDirectImageTwoIso t).hom.app (X ⊗ Y))).1
    simp only [Category.assoc, Iso.inv_hom_id_app, Sheaf.moduleDirectImageTwoIso_μ,
      Category.comp_id]
    simp only [← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id_app,
      MonoidalCategory.tensorHom_id, id_whiskerRight, Category.id_comp]
  have hμComp : ∀ X Y : SheafOfModules.{w} (ringCatSheaf T),
      (Sheaf.moduleDirectImageLaxMonoidal R T (φg.comp φf)).μ X Y ≫
          (Sheaf.moduleDirectImageCompIso φg φf).inv.app (X ⊗ Y) =
        ((Sheaf.moduleDirectImageCompIso φg φf).inv.app X ⊗ₘ
          (Sheaf.moduleDirectImageCompIso φg φf).inv.app Y) ≫
          ((Sheaf.moduleDirectImageLaxMonoidal R S φg).μ
              ((Sheaf.moduleDirectImage φf).obj X) ((Sheaf.moduleDirectImage φf).obj Y) ≫
            (Sheaf.moduleDirectImage φg).map
              ((Sheaf.moduleDirectImageLaxMonoidal S T φf).μ X Y)) := by
    intro X Y
    apply (cancel_mono ((Sheaf.moduleDirectImageCompIso φg φf).hom.app (X ⊗ Y))).1
    simp only [Category.assoc, Iso.inv_hom_id_app, Sheaf.moduleDirectImageCompIso_μ,
      Category.comp_id]
    simp only [← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id_app,
      MonoidalCategory.tensorHom_id, id_whiskerRight, Category.id_comp]
  have hμ : ∀ X Y : SheafOfModules.{w} (ringCatSheaf T),
      Functor.LaxMonoidal.μ (Sheaf.moduleDirectImage φfg) X Y ≫ β'.hom.app (X ⊗ Y) =
        (β'.hom.app X ⊗ₘ β'.hom.app Y) ≫
          Functor.LaxMonoidal.μ (Sheaf.moduleDirectImage φf ⋙ Sheaf.moduleDirectImage φg) X Y := by
    intro X Y
    have e1 : ∀ Z : SheafOfModules.{w} (ringCatSheaf T), β'.hom.app Z =
        (Sheaf.moduleDirectImageTwoIso t).inv.app Z ≫
          (Sheaf.moduleDirectImageCompIso φg φf).inv.app Z := fun Z => rfl
    rw [e1 (X ⊗ Y), ← Category.assoc, hμTwo X Y, Category.assoc, hμComp X Y,
      ← Category.assoc, tensorHom_comp_tensorHom, e1 X, e1 Y,
      Functor.LaxMonoidal.comp_μ]
  intro X Y
  exact @Adjunction.conjugateIso_μ_of_right_μ _ _ _ _ _ _ _ _ _ _
      ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
        (Sheaf.modulePullbackDirectImageAdjunction S T φf))
      (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
      (Functor.LaxMonoidal.comp (Sheaf.moduleDirectImage φf) (Sheaf.moduleDirectImage φg))
      (Sheaf.moduleDirectImageLaxMonoidal R T φfg) _
      (Sheaf.modulePullbackMonoidal R T φfg)
      (fun X Y => Adjunction.comp_leftAdjointOplaxMonoidal_δ
        (Sheaf.modulePullbackDirectImageAdjunction R S φg)
        (Sheaf.modulePullbackDirectImageAdjunction S T φf)
        (fun _ _ => rfl) (fun _ _ => rfl) X Y)
      (fun _ _ => rfl) β' hμ X Y

/-- Abstract canonical term form: the composition isomorphism of module pullbacks obtained
as the conjugate mate of the direct-image comparison along an invertible 2-morphism is
monoidal. -/
@[blueprint "HodgeAtoms.dmModulePullbackComp_exists_monoidal_canonical_aux_term"]
theorem dmModulePullbackComp_exists_monoidal_canonical_aux_term
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (φg : Sheaf.RingedToposMorphism R S) (φf : Sheaf.RingedToposMorphism S T)
    (φfg : Sheaf.RingedToposMorphism R T)
    (t : Sheaf.RingedToposMorphism.Iso φfg (φg.comp φf)) :
    letI := Sheaf.modulePullbackMonoidal R S φg
    letI := Sheaf.modulePullbackMonoidal S T φf
    letI := Sheaf.modulePullbackMonoidal R T φfg
    NatTrans.IsMonoidal ((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
      ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
        (Sheaf.modulePullbackDirectImageAdjunction S T φf))).symm
      ((Sheaf.moduleDirectImageTwoIso t).symm ≪≫
        (Sheaf.moduleDirectImageCompIso φg φf).symm)).hom := by
  letI := Sheaf.modulePullbackMonoidal R S φg
  letI := Sheaf.modulePullbackMonoidal S T φf
  letI := Sheaf.modulePullbackMonoidal R T φfg
  exact ⟨dmModulePullbackComp_exists_monoidal_canonical_aux_term_eps φg φf φfg t,
    dmModulePullbackComp_exists_monoidal_canonical_aux_term_mu φg φf φfg t⟩

/-- Abstract canonical form: a composition isomorphism of module pullbacks whose
direct-image mate recovers a given invertible 2-morphism is monoidal. -/
@[blueprint "HodgeAtoms.dmModulePullbackComp_exists_monoidal_canonical_aux"]
theorem dmModulePullbackComp_exists_monoidal_canonical_aux
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (φg : Sheaf.RingedToposMorphism R S) (φf : Sheaf.RingedToposMorphism S T)
    (φfg : Sheaf.RingedToposMorphism R T)
    (t : Sheaf.RingedToposMorphism.Iso φfg (φg.comp φf))
    (θ : Sheaf.modulePullback R S φg ⋙ Sheaf.modulePullback S T φf ≅
      Sheaf.modulePullback R T φfg)
    (hθ : ∀ M : SheafOfModules.{w} (ringCatSheaf T),
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).map
        ((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
          ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
            (Sheaf.modulePullbackDirectImageAdjunction S T φf)) θ).hom.app M) =
        t.toGeometricIso.beta.hom.app
          ((SheafOfModules.toSheaf (ringCatSheaf T) ⋙
            sheafCompose H (forget AddCommGrpCat.{w})).obj M)) :
    letI := Sheaf.modulePullbackMonoidal R S φg
    letI := Sheaf.modulePullbackMonoidal S T φf
    letI := Sheaf.modulePullbackMonoidal R T φfg
    NatTrans.IsMonoidal θ.hom := by
  let β' : Sheaf.moduleDirectImage φfg ≅
      Sheaf.moduleDirectImage φf ⋙ Sheaf.moduleDirectImage φg :=
    (Sheaf.moduleDirectImageTwoIso t).symm ≪≫ (Sheaf.moduleDirectImageCompIso φg φf).symm
  let θc : Sheaf.modulePullback R S φg ⋙ Sheaf.modulePullback S T φf ≅
      Sheaf.modulePullback R T φfg :=
    (conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
      ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
        (Sheaf.modulePullbackDirectImageAdjunction S T φf))).symm β'
  have hθeq : θ = θc := by
    apply (conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
      ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
        (Sheaf.modulePullbackDirectImageAdjunction S T φf))).injective
    have hβ : conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
        ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
          (Sheaf.modulePullbackDirectImageAdjunction S T φf)) θc = β' :=
      Equiv.apply_symm_apply _ _
    rw [hβ]
    apply Iso.ext
    apply NatTrans.ext
    funext M
    apply (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).map_injective
    rw [hθ M]
    simp only [β', Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp,
      Sheaf.moduleDirectImageTwoIso_inv_app_underlying,
      Sheaf.moduleDirectImageCompIso_inv_app_underlying, Category.comp_id]
  subst hθeq
  exact dmModulePullbackComp_exists_monoidal_canonical_aux_term φg φf φfg t

end HodgeAtoms
