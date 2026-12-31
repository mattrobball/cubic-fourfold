module

public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso.api

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u w

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The mate of the comparison `(φg ≫ φf)^* ≅ φf^* φg^*`, transported along an invertible
2-morphism, is the corresponding comparison of module direct images. -/
private theorem modulePullbackCompIso_symm_mate
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (φg : Sheaf.RingedToposMorphism R S) (φf : Sheaf.RingedToposMorphism S T)
    (φfg : Sheaf.RingedToposMorphism R T)
    (t : Sheaf.RingedToposMorphism.Iso φfg (φg.comp φf)) :
    (conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
        ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
          (Sheaf.modulePullbackDirectImageAdjunction S T φf))
        (Sheaf.modulePullbackTwoIso.{w} t ≪≫ Sheaf.modulePullbackCompIso.{w} φg φf).symm).hom =
      (Sheaf.moduleDirectImageTwoIso t).inv ≫ (Sheaf.moduleDirectImageCompIso φg φf).inv := by
  rw [conjugateIsoEquiv_apply_hom, Iso.symm_hom, Iso.trans_inv,
    ← conjugateEquiv_comp (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
      (Sheaf.modulePullbackDirectImageAdjunction R T (φg.comp φf))
      ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
        (Sheaf.modulePullbackDirectImageAdjunction S T φf))]
  have h₁ : conjugateEquiv (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
      (Sheaf.modulePullbackDirectImageAdjunction R T (φg.comp φf))
      (Sheaf.modulePullbackTwoIso.{w} t).inv = (Sheaf.moduleDirectImageTwoIso t).inv := by
    rw [← conjugateIsoEquiv_apply_inv, Sheaf.modulePullbackTwoIso_def, Equiv.apply_symm_apply]
  have h₂ : conjugateEquiv (Sheaf.modulePullbackDirectImageAdjunction R T (φg.comp φf))
      ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
        (Sheaf.modulePullbackDirectImageAdjunction S T φf))
      (Sheaf.modulePullbackCompIso.{w} φg φf).inv = (Sheaf.moduleDirectImageCompIso φg φf).inv := by
    rw [Sheaf.modulePullbackCompIso_def, Iso.symm_inv]
    unfold Adjunction.leftAdjointCompIso
    rw [← conjugateIsoEquiv_apply_hom, Equiv.apply_symm_apply, Iso.symm_hom]
  rw [h₁, h₂]

/-- A comparison of module pullbacks whose mate is, on underlying sheaves, the direct-image
comparison of an invertible 2-morphism is the canonical one. -/
private theorem eq_modulePullbackCompIso_of_mate
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (φg : Sheaf.RingedToposMorphism R S) (φf : Sheaf.RingedToposMorphism S T)
    (φfg : Sheaf.RingedToposMorphism R T)
    (t : Sheaf.RingedToposMorphism.Iso φfg (φg.comp φf))
    (θ : Sheaf.modulePullback R S φg ⋙ Sheaf.modulePullback S T φf ≅ Sheaf.modulePullback R T φfg)
    (h : ∀ M : SheafOfModules.{w} (ringCatSheaf T),
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map
        ((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
          ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
            (Sheaf.modulePullbackDirectImageAdjunction S T φf)) θ).hom.app M) =
        t.toGeometricIso.beta.hom.app ((SheafOfModules.toSheaf (ringCatSheaf T) ⋙
          sheafCompose H (forget AddCommGrpCat.{w})).obj M)) :
    θ = (Sheaf.modulePullbackTwoIso.{w} t ≪≫ Sheaf.modulePullbackCompIso.{w} φg φf).symm := by
  apply (conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R T φfg)
    ((Sheaf.modulePullbackDirectImageAdjunction R S φg).comp
      (Sheaf.modulePullbackDirectImageAdjunction S T φf))).injective
  apply Iso.ext
  rw [modulePullbackCompIso_symm_mate φg φf φfg t]
  apply NatTrans.ext
  funext M
  apply (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})).map_injective
  refine (h M).trans ?_
  rw [NatTrans.comp_app, Functor.map_comp, Sheaf.moduleDirectImageTwoIso_inv_app_underlying,
    Sheaf.moduleDirectImageCompIso_inv_app_underlying]
  exact (Category.comp_id _).symm

unseal dmModulePullback in
/-- The composition isomorphism of module pullbacks along maps of Deligne–Mumford stacks is the
comparison of the étale module pullback of a composite with the composite of the pullbacks. -/
theorem dmModulePullbackComp_eq_etaleModuleCompIso {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W) :
    dmModulePullbackComp f g hY hZ hW = (etaleModuleCompIso g f hW hZ hY).symm :=
  (eq_modulePullbackCompIso_of_mate (inducedEtaleRingedToposMorphism g hW hZ)
    (inducedEtaleRingedToposMorphism f hZ hY) (inducedEtaleRingedToposMorphism (f.vcomp g) hW hY)
    (etaleRingedToposCompositionIso g f hW hZ hY) (dmModulePullbackComp f g hY hZ hW)
    (dmModulePullbackComp_exists f g hY hZ hW).choose_spec.2).trans
    (congrArg Iso.symm (etaleModuleCompIso_eq g f hW hZ hY).symm)

/-- The mate of the comparison of module pullbacks along an invertible 2-morphism is the
comparison of the module direct images. -/
private theorem modulePullbackTwoIso_mate
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {φ ψ : Sheaf.RingedToposMorphism R S} (t : Sheaf.RingedToposMorphism.Iso φ ψ) :
    conjugateEquiv (Sheaf.modulePullbackDirectImageAdjunction R S ψ)
      (Sheaf.modulePullbackDirectImageAdjunction R S φ) (Sheaf.modulePullbackTwoIso.{w} t).hom =
      (Sheaf.moduleDirectImageTwoIso t).hom := by
  rw [Sheaf.modulePullbackTwoIso_def]
  have h := congrArg Iso.inv ((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R S φ)
    (Sheaf.modulePullbackDirectImageAdjunction R S ψ)).apply_symm_apply
      (Sheaf.moduleDirectImageTwoIso t).symm)
  first
  | exact h
  | (rw [← conjugateIsoEquiv_apply_hom, Equiv.apply_symm_apply])
  | simp

unseal dmModulePullback in
/-- The pullback–direct-image adjunction of a map of Deligne–Mumford stacks is the one of the
induced morphism of ringed topoi. -/
private theorem dmModulePullbackAdj_eq {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) :
    dmModulePullbackAdj g hX hY =
      @id (dmModulePullback g hX hY ⊣
          Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY))
        (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hY)) := by
  delta dmModulePullbackAdj
  exact Eq.refl _

unseal dmModulePullback in
/-- The mate of the comparison of module pullbacks along a 2-isomorphism is the comparison of the
module direct images. -/
theorem etalePullbackTwoIso_mate {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) {f g : StackInGroupoids.Hom Y X}
    (η : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Y.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) f g) :
    conjugateEquiv (dmModulePullbackAdj g hX hY) (dmModulePullbackAdj f hX hY)
        (etalePullbackTwoIso hX hY η).hom =
      (Sheaf.moduleDirectImageTwoIso (etaleRingedToposTwoCellIso hX hY η)).hom :=
  (congrArg₂ (fun a b => conjugateEquiv a b (etalePullbackTwoIso hX hY η).hom)
    (dmModulePullbackAdj_eq g hX hY) (dmModulePullbackAdj_eq f hX hY)).trans
    (modulePullbackTwoIso_mate (etaleRingedToposTwoCellIso hX hY η))

unseal dmModulePullback in
/-- The inverse of the composition isomorphism of module pullbacks at a module, in terms of the
comparison of the étale module pullbacks. -/
private theorem dmModulePullbackComp_inv_app_eq {Y Z W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (g : StackInGroupoids.Hom Z W)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing W.toSchPseudofunctor))) :
    (dmModulePullbackComp f g hY hZ hW).inv.app M =
      (etaleModuleCompIso g f hW hZ hY).hom.app M := by
  rw [dmModulePullbackComp_eq_etaleModuleCompIso]
  rfl

unseal dmModulePullback in
/-- The composition isomorphism of module pullbacks is natural in the second map along
2-isomorphisms. -/
theorem dmModulePullbackComp_inv_whiskerLeft {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {f₁ f₂ : StackInGroupoids.Hom Y X} (α : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Y.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) f₁ f₂)
    (g : StackInGroupoids.Hom Z Y) (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    (etalePullbackTwoIso hX hZ
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g α)).hom.app M ≫
        (dmModulePullbackComp g f₂ hZ hY hX).inv.app M =
      (dmModulePullbackComp g f₁ hZ hY hX).inv.app M ≫
        (dmModulePullback g hY hZ).map ((etalePullbackTwoIso hX hY α).hom.app M) := by
  rw [dmModulePullbackComp_inv_app_eq g f₁ hZ hY hX, dmModulePullbackComp_inv_app_eq g f₂ hZ hY hX]
  exact congrArg (fun e => e.hom.app M) (etalePullbackCompIso_whiskerLeft hX hY hZ α g)

unseal dmModulePullback in
/-- The composition isomorphism of module pullbacks is natural in the first map along
2-isomorphisms. -/
theorem dmModulePullbackComp_inv_whiskerRight {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (f : StackInGroupoids.Hom Y X) {g₁ g₂ : StackInGroupoids.Hom Z Y}
    (β : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Z.toSchPseudofunctor)
      (G := Y.toSchPseudofunctor)) g₁ g₂)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    (etalePullbackTwoIso hX hZ
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β f)).hom.app M ≫
        (dmModulePullbackComp g₂ f hZ hY hX).inv.app M =
      (dmModulePullbackComp g₁ f hZ hY hX).inv.app M ≫
        (etalePullbackTwoIso hY hZ β).hom.app ((dmModulePullback f hX hY).obj M) := by
  rw [dmModulePullbackComp_inv_app_eq g₁ f hZ hY hX, dmModulePullbackComp_inv_app_eq g₂ f hZ hY hX]
  exact congrArg (fun e => e.hom.app M) (etalePullbackCompIso_whiskerRight hX hY hZ f β)

unseal dmModulePullback in
/-- The composition isomorphisms of module pullbacks are associative. -/
theorem dmModulePullbackComp_inv_associator {W X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (hW : IsDeligneMumford W) (t : StackInGroupoids.Hom Y X) (r : StackInGroupoids.Hom Z Y)
    (q : StackInGroupoids.Hom W Z) (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    (dmModulePullbackComp (q.vcomp r) t hW hY hX).inv.app M ≫
        (dmModulePullbackComp q r hW hZ hY).inv.app ((dmModulePullback t hX hY).obj M) =
      (etalePullbackTwoIso hX hW (Pseudofunctor.StrongTrans.associator q r t)).hom.app M ≫
        (dmModulePullbackComp q (r.vcomp t) hW hZ hX).inv.app M ≫
          (dmModulePullback q hZ hW).map ((dmModulePullbackComp r t hZ hY hX).inv.app M) := by
  rw [dmModulePullbackComp_inv_app_eq (q.vcomp r) t hW hY hX, dmModulePullbackComp_inv_app_eq q r hW hZ hY,
    dmModulePullbackComp_inv_app_eq q (r.vcomp t) hW hZ hX, dmModulePullbackComp_inv_app_eq r t hZ hY hX]
  exact etalePullbackCompIso_assoc hX hY hZ hW t r q M

unseal dmModulePullback in
/-- The comparison of module pullbacks along a 2-isomorphism is that of the induced isomorphism
of morphisms of ringed topoi. -/
theorem etalePullbackTwoIso_eq {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) {f g : StackInGroupoids.Hom Y X}
    (η : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Y.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) f g) :
    etalePullbackTwoIso hX hY η =
      Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hX hY η) := by
  rfl

end HodgeAtoms
