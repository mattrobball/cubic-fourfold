module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import StacksFrontier.AlgebraicGeometry.Spaces.ChangeOfBigSite
import StacksFrontier.CategoryTheory.Adjunction.MateTransport
import StacksFrontier.CategoryTheory.Sites.AbelianSectionsTransport
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SealedSheafification
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u


/-- The Grothendieck topology on the universe-lifted Zariski site of a scheme
(the topology induced along the AsSmall equivalence from the opens topology)
is subcanonical: representables are sheaves, transported along the equivalence
from the subcanonical opens topology. -/
theorem asSmallOpens_subcanonical (S : Scheme.{u}) :
    ((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse.inducedTopology
      (Opens.grothendieckTopology S)).Subcanonical := by
  haveI : (Opens.grothendieckTopology S).Subcanonical :=
    Stacks.CategoryTheory.opens_subcanonical S.toTopCat
  refine GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun V => ?_
  let e : S.Opens ≌ AsSmall.{u + 1} S.Opens := AsSmall.equiv
  let F := e.inverse
  have hF : F.FullyFaithful :=
    { preimage := fun f => e.functor.map f, map_preimage := fun f => rfl,
      preimage_map := fun f => rfl }
  let α : yoneda.obj V ≅ F.op ⋙ uliftYoneda.{u + 1}.obj (F.obj V) :=
    NatIso.ofComponents
      (fun W => (((hF.homEquiv : (W.unop ⟶ V) ≃ (F.obj W.unop ⟶ F.obj V))).trans
        Equiv.ulift.symm).toIso) (by
        intro W W' t
        ext ⟨g⟩ <;> simp [hF.homEquiv_apply, CategoryTheory.Functor.map_comp])
  have hK : Presieve.IsSheaf (Opens.grothendieckTopology S)
      (uliftYoneda.{u + 1}.obj (F.obj V)) :=
    Presieve.isSheaf_comp_uliftFunctor _
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj (F.obj V)))
  exact (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mp
    ((Presheaf.isSheaf_of_iso_iff α).mpr
    ((CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mpr
      (F.op_comp_isSheaf_of_types
        (J := F.inducedTopology (Opens.grothendieckTopology S))
        (K := Opens.grothendieckTopology S) (G :=
        (⟨uliftYoneda.{u + 1}.obj (F.obj V),
          (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mpr hK⟩ :
          Sheaf (Opens.grothendieckTopology S) (Type (u + 1)))))))

/-- The inverse of the direct-image comparison of the geometric iso underlying
an invertible ring-compatible 2-cell between the lifted Zariski ringed-topos
morphism of a composite and the composite of the lifts acts as the identity
on sections, viewed under the canonical precomposition identifications of
both direct-image functors with the same precomposition functor: a section
is determined by the representable map it induces, whose value is forced by
subsingleton of sections of the representable at itself. -/
private theorem zariskiBetaInv_apply_eq {T₀ T₁ T₂ : Scheme.{u}} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (z : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
    (X : Sheaf ((AsSmall.equiv : T₀.Opens ≌ AsSmall.{u + 1} T₀.Opens).inverse.inducedTopology
      (Opens.grothendieckTopology T₀)) (Type (u + 1)))
    (U : (AsSmall.{u + 1} T₂.Opens)ᵒᵖ)
    (x : (((Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).geometric.R.obj X).obj.obj U)) :
    (z.toGeometricIso.beta.inv.app X).hom.app U x = x := by
  let e0 : T₀.Opens ≌ AsSmall.{u + 1} T₀.Opens := AsSmall.equiv
  let e1 : T₁.Opens ≌ AsSmall.{u + 1} T₁.Opens := AsSmall.equiv
  let e2 : T₂.Opens ≌ AsSmall.{u + 1} T₂.Opens := AsSmall.equiv
  let J0 : GrothendieckTopology (AsSmall.{u + 1} T₀.Opens) :=
    e0.inverse.inducedTopology (Opens.grothendieckTopology T₀)
  let J1 : GrothendieckTopology (AsSmall.{u + 1} T₁.Opens) :=
    e1.inverse.inducedTopology (Opens.grothendieckTopology T₁)
  let J2 : GrothendieckTopology (AsSmall.{u + 1} T₂.Opens) :=
    e2.inverse.inducedTopology (Opens.grothendieckTopology T₂)
  let Ff : AsSmall.{u + 1} T₁.Opens ⥤ AsSmall.{u + 1} T₀.Opens :=
    e1.inverse ⋙ TopologicalSpace.Opens.map f.base ⋙ e0.functor
  let Fg : AsSmall.{u + 1} T₂.Opens ⥤ AsSmall.{u + 1} T₁.Opens :=
    e2.inverse ⋙ TopologicalSpace.Opens.map g.base ⋙ e1.functor
  let Ffg : AsSmall.{u + 1} T₂.Opens ⥤ AsSmall.{u + 1} T₀.Opens :=
    e2.inverse ⋙ TopologicalSpace.Opens.map (f ≫ g).base ⋙ e0.functor
  haveI : (TopologicalSpace.Opens.map f.base ⋙ e0.functor).IsContinuous
      (Opens.grothendieckTopology T₁) J0 :=
    Functor.isContinuous_comp _ _ (Opens.grothendieckTopology T₁)
      (Opens.grothendieckTopology T₀) J0
  haveI : (TopologicalSpace.Opens.map g.base ⋙ e1.functor).IsContinuous
      (Opens.grothendieckTopology T₂) J1 :=
    Functor.isContinuous_comp _ _ (Opens.grothendieckTopology T₂)
      (Opens.grothendieckTopology T₁) J1
  haveI : (TopologicalSpace.Opens.map (f ≫ g).base ⋙ e0.functor).IsContinuous
      (Opens.grothendieckTopology T₂) J0 :=
    Functor.isContinuous_comp _ _ (Opens.grothendieckTopology T₂)
      (Opens.grothendieckTopology T₀) J0
  haveI : Ff.IsContinuous J1 J0 :=
    Functor.isContinuous_comp _ _ J1 (Opens.grothendieckTopology T₁) J0
  haveI : Fg.IsContinuous J2 J1 :=
    Functor.isContinuous_comp _ _ J2 (Opens.grothendieckTopology T₂) J1
  haveI : Ffg.IsContinuous J2 J0 :=
    Functor.isContinuous_comp _ _ J2 (Opens.grothendieckTopology T₂) J0
  let W : AsSmall.{u + 1} T₀.Opens := Ffg.obj U.unop
  let hx : X.obj.obj (op W) := x
  haveI : J0.Subcanonical := asSmallOpens_subcanonical T₀
  let Y : Sheaf J0 (Type (u + 1)) :=
    ⟨uliftYoneda.{u + 1}.obj W,
      (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mpr
        (Presieve.isSheaf_comp_uliftFunctor _
          (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
            (yoneda.obj W)))⟩
  let η : Y ⟶ X := ObjectProperty.homMk (CategoryTheory.uliftYonedaEquiv.{u + 1}.symm hx)
  have hη : η.hom.app (op W) (ULift.up (𝟙 W)) = hx := by
    have h := (CategoryTheory.uliftYonedaEquiv.{u + 1}).apply_symm_apply hx
    rw [CategoryTheory.uliftYonedaEquiv_apply] at h
    exact h
  let idsec : (((Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).geometric.R.obj Y).obj.obj U) :=
    ULift.up (𝟙 W)
  have hcompη : (((Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).geometric.R.map η).hom.app U idsec) = x := by
    show (((Fg.sheafPushforwardContinuous (Type (u + 1)) J2 J1).map
        ((Ff.sheafPushforwardContinuous (Type (u + 1)) J1 J0).map η)).hom.app U idsec) = x
    rw [Functor.sheafPushforwardContinuous_map_hom_app,
      Functor.sheafPushforwardContinuous_map_hom_app]
    exact hη
  have hfgη : (((zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)).geometric.R.map η).hom.app U
      idsec) = x := by
    show (((Ffg.sheafPushforwardContinuous (Type (u + 1)) J2 J0).map η).hom.app U idsec) = x
    rw [Functor.sheafPushforwardContinuous_map_hom_app]
    exact hη
  have hmid : ((z.toGeometricIso.beta.inv.app Y).hom.app U idsec) = idsec := by
    haveI : Subsingleton (W ⟶ W) :=
      ⟨fun a b => by cases a; cases b; exact congrArg ULift.up (Subsingleton.elim _ _)⟩
    haveI : Subsingleton (((zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)).geometric.R.obj
        Y).obj.obj U) :=
      inferInstanceAs (Subsingleton (ULift (W ⟶ W)))
    exact Subsingleton.elim _ _
  have happ := congrArg (fun φ => φ.hom.app U idsec) (z.toGeometricIso.beta.inv.naturality η)
  have happ' : ((z.toGeometricIso.beta.inv.app X).hom.app U
        (((Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).geometric.R.map η).hom.app U idsec)) =
      (((zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)).geometric.R.map η).hom.app U
        ((z.toGeometricIso.beta.inv.app Y).hom.app U idsec)) := happ
  rw [hcompη, hmid, hfgη] at happ'
  exact happ'

/-- Sections of the presheaf lift of the inverse pushforward-composition
comparison are the identity: the comparison is the identity on sections and
the lift applies it sectionwise through ULift. -/
private theorem nativeZariskiPresheafLift_map_pushforwardComp_inv_app
    {T₀ T₁ T₂ : Scheme.{u}} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) (Y : T₀.Modules)
    (U : (AsSmall.{u + 1} T₂.Opens)ᵒᵖ)
    (s : ((nativeZariskiPresheafLift T₂).obj
      ((Scheme.Modules.pushforward (f ≫ g)).obj Y)).obj U) :
    ((nativeZariskiPresheafLift T₂).map
      ((Scheme.Modules.pushforwardComp f g).inv.app Y)).app U s = s := by
  show ULift.up (((Scheme.Modules.pushforwardComp f g).inv.app Y).val.app
    (op ((AsSmall.equiv : T₂.Opens ≌ AsSmall.{u + 1} T₂.Opens).inverse.obj U.unop)) s.down) = s
  exact (congrArg ULift.up (Scheme.Modules.Hom.app_apply _ _ _).symm).trans
    ((congrArg ULift.up
      (ConcreteCategory.congr_hom
        (Scheme.Modules.pushforwardComp_inv_app_app f g _) s.down)).trans
      (ULift.up_down s))

/-- The lifted module map for the inverse pushforward-composition comparison
fixes the unit sections: it is the sheafification of the presheaf lift map,
which is the identity on sections. -/
private theorem nativeZariskiModuleLift_map_pushforwardComp_inv_unit_app
    {T₀ T₁ T₂ : Scheme.{u}} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) (Y : T₀.Modules)
    (U : (AsSmall.{u + 1} T₂.Opens)ᵒᵖ)
    (s : ((nativeZariskiPresheafLift T₂).obj
      ((Scheme.Modules.pushforward (f ≫ g)).obj Y)).obj U) :
    ((nativeZariskiModuleLift T₂).map
        ((Scheme.Modules.pushforwardComp f g).inv.app Y)).val.app U
        (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app ((nativeZariskiPresheafLift T₂).obj ((Scheme.Modules.pushforward (f ≫ g)).obj Y))).app U s) =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app ((nativeZariskiPresheafLift T₂).obj ((Scheme.Modules.pushforward f ⋙ Scheme.Modules.pushforward g).obj Y))).app U (((nativeZariskiPresheafLift T₂).map ((Scheme.Modules.pushforwardComp f g).inv.app Y)).app U s)) := by
  have hnat := (PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.naturality
    ((nativeZariskiPresheafLift T₂).map ((Scheme.Modules.pushforwardComp f g).inv.app Y))
  have happ := congrArg (fun φ => φ.app U s) hnat
  simp only [NatTrans.comp_app, PresheafOfModules.comp_app, ModuleCat.comp_apply,
    Functor.id_map, Functor.id_obj] at happ
  exact happ.symm
/-- The presheaf direct-image comparison for the native Zariski lift is the
identity on sections. -/
private theorem nativeZariskiPresheafLift_pushforward_choose_app_eq
    {X S : Scheme.{u}} (h : X ⟶ S) (M : X.Modules) (U : (AsSmall.{u + 1} S.Opens)ᵒᵖ)
    (s : ((nativeZariskiPresheafLift S).obj ((Scheme.Modules.pushforward h).obj M)).obj U) :
    (((nativeZariskiPresheafLift_pushforward h).choose.hom.app M).app U s) = s :=
  eq_of_heq ((nativeZariskiPresheafLift_pushforward h).choose_spec M U s)

/-- The direct-image comparison for `g`, as an equality on unit sections. -/
private theorem nativeZariskiModuleLift_pushforward_g_app
    {T₀ T₁ T₂ : Scheme.{u}} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) (Y : T₀.Modules)
    (U : (AsSmall.{u + 1} T₂.Opens)ᵒᵖ)
    (s : ((nativeZariskiPresheafLift T₂).obj
      ((Scheme.Modules.pushforward f ⋙ Scheme.Modules.pushforward g).obj Y)).obj U) :
    ((nativeZariskiModuleLift_pushforward g).choose.hom.app ((Scheme.Modules.pushforward f).obj Y)).val.app U (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app ((nativeZariskiPresheafLift T₂).obj ((Scheme.Modules.pushforward f ⋙ Scheme.Modules.pushforward g).obj Y))).app U s) =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app ((nativeZariskiPresheafLift T₁).obj ((Scheme.Modules.pushforward f).obj Y))).app (((AsSmall.equiv : T₂.Opens ≌ AsSmall.{u + 1} T₂.Opens).inverse ⋙ TopologicalSpace.Opens.map g.base ⋙ (AsSmall.equiv : T₁.Opens ≌ AsSmall.{u + 1} T₁.Opens).functor).op.obj U) (((nativeZariskiPresheafLift_pushforward g).choose.hom.app ((Scheme.Modules.pushforward f).obj Y)).app U s)) := by
  have hspec := (nativeZariskiModuleLift_pushforward g).choose_spec
  dsimp only at hspec
  exact eq_of_heq (hspec _ U s)

/-- The direct-image comparison for `f`, as an equality on unit sections. -/
private theorem nativeZariskiModuleLift_pushforward_f_app
    {T₀ T₁ T₂ : Scheme.{u}} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) (Y : T₀.Modules)
    (U : (AsSmall.{u + 1} T₂.Opens)ᵒᵖ)
    (s : ((nativeZariskiPresheafLift T₁).obj ((Scheme.Modules.pushforward f).obj Y)).obj
      (((AsSmall.equiv : T₂.Opens ≌ AsSmall.{u + 1} T₂.Opens).inverse ⋙ TopologicalSpace.Opens.map g.base ⋙ (AsSmall.equiv : T₁.Opens ≌ AsSmall.{u + 1} T₁.Opens).functor).op.obj U)) :
    ((nativeZariskiModuleLift_pushforward f).choose.hom.app Y).val.app (((AsSmall.equiv : T₂.Opens ≌ AsSmall.{u + 1} T₂.Opens).inverse ⋙ TopologicalSpace.Opens.map g.base ⋙ (AsSmall.equiv : T₁.Opens ≌ AsSmall.{u + 1} T₁.Opens).functor).op.obj U) (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app ((nativeZariskiPresheafLift T₁).obj ((Scheme.Modules.pushforward f).obj Y))).app (((AsSmall.equiv : T₂.Opens ≌ AsSmall.{u + 1} T₂.Opens).inverse ⋙ TopologicalSpace.Opens.map g.base ⋙ (AsSmall.equiv : T₁.Opens ≌ AsSmall.{u + 1} T₁.Opens).functor).op.obj U) s) =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app ((nativeZariskiPresheafLift T₀).obj Y)).app (((AsSmall.equiv : T₁.Opens ≌ AsSmall.{u + 1} T₁.Opens).inverse ⋙ TopologicalSpace.Opens.map f.base ⋙ (AsSmall.equiv : T₀.Opens ≌ AsSmall.{u + 1} T₀.Opens).functor).op.obj (((AsSmall.equiv : T₂.Opens ≌ AsSmall.{u + 1} T₂.Opens).inverse ⋙ TopologicalSpace.Opens.map g.base ⋙ (AsSmall.equiv : T₁.Opens ≌ AsSmall.{u + 1} T₁.Opens).functor).op.obj U)) (((nativeZariskiPresheafLift_pushforward f).choose.hom.app Y).app (((AsSmall.equiv : T₂.Opens ≌ AsSmall.{u + 1} T₂.Opens).inverse ⋙ TopologicalSpace.Opens.map g.base ⋙ (AsSmall.equiv : T₁.Opens ≌ AsSmall.{u + 1} T₁.Opens).functor).op.obj U) s)) := by
  have hspec := (nativeZariskiModuleLift_pushforward f).choose_spec
  dsimp only at hspec
  exact eq_of_heq (hspec Y _ s)

/-- The direct-image 2-cell comparison for `z` is the identity on sections:
by construction it is the inverse of the direct-image comparison of the
geometric iso underlying `z`, which is the identity by
`zariskiBetaInv_apply_eq`. -/
private theorem moduleDirectImageTwoIso_apply_eq
    {T₀ T₁ T₂ : Scheme.{u}} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (z : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
    (Y : T₀.Modules) (U : (AsSmall.{u + 1} T₂.Opens)ᵒᵖ)
    (t : (((Sheaf.moduleDirectImage
        (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f))).obj
      ((nativeZariskiModuleLift T₀).obj Y)).val.obj U)) :
    ((Sheaf.moduleDirectImageTwoIso z).hom.app
      ((nativeZariskiModuleLift T₀).obj Y)).val.app U t = t := by
  show (z.toGeometricIso.beta.inv.app
    ((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
        (zariskiLiftedCommRingSheaf.{u, u + 1} T₀).1) ⋙
      CategoryTheory.sheafCompose _
        (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj
      ((nativeZariskiModuleLift T₀).obj Y))).hom.app U t = t
  exact zariskiBetaInv_apply_eq f g z
    ((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
        (zariskiLiftedCommRingSheaf.{u, u + 1} T₀).1) ⋙
      CategoryTheory.sheafCompose _
        (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj
      ((nativeZariskiModuleLift T₀).obj Y)) U t

/-- The direct-image composition comparison is the identity on sections. -/
private theorem moduleDirectImageCompIso_apply_eq
    {T₀ T₁ T₂ : Scheme.{u}} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) (Y : T₀.Modules)
    (U : (AsSmall.{u + 1} T₂.Opens)ᵒᵖ)
    (t : (((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ⋙
      (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g))).obj
      ((nativeZariskiModuleLift T₀).obj Y)).val.obj U) :
    ((Sheaf.moduleDirectImageCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).hom.app
      ((nativeZariskiModuleLift T₀).obj Y)).val.app U t = t :=
  rfl

/-- Composition coherence for the ordinary direct-image comparison of the
native Zariski module lift: the comparison for a composite is the composite
of the comparisons for the factors, transported along the scheme
pushforward-composition isomorphism and the direct-image comparison
isomorphisms for ringed-topos morphisms (composition and the 2-cell `z`). -/
private theorem nativeZariskiModuleLift_pushforward_comp_app {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (z : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
    (Y : T₀.Modules) :
    (nativeZariskiModuleLift_pushforward (f ≫ g)).choose.hom.app Y =
      (nativeZariskiModuleLift T₂).map ((Scheme.Modules.pushforwardComp f g).inv.app Y) ≫
        (nativeZariskiModuleLift_pushforward g).choose.hom.app
          ((Scheme.Modules.pushforward f).obj Y) ≫
        (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map
          ((nativeZariskiModuleLift_pushforward f).choose.hom.app Y) ≫
        (((Sheaf.moduleDirectImageCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ≪≫
          Sheaf.moduleDirectImageTwoIso z).hom.app ((nativeZariskiModuleLift T₀).obj Y)) := by
  have hspec_fg := (nativeZariskiModuleLift_pushforward (f ≫ g)).choose_spec
  dsimp only at hspec_fg
  refine Stacks.PresheafOfModules.sheafification_hom_ext ?_
  ext U s
  simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply]
  refine Eq.trans (eq_of_heq (hspec_fg Y U s)) ?_
  rw [nativeZariskiPresheafLift_pushforward_choose_app_eq]
  show (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app ((nativeZariskiPresheafLift T₀).obj Y)).app (((AsSmall.equiv : T₂.Opens ≌ AsSmall.{u + 1} T₂.Opens).inverse ⋙ TopologicalSpace.Opens.map (f ≫ g).base ⋙ (AsSmall.equiv : T₀.Opens ≌ AsSmall.{u + 1} T₀.Opens).functor).op.obj U) s) =
    (((Sheaf.moduleDirectImageCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ≪≫ Sheaf.moduleDirectImageTwoIso z).hom.app ((nativeZariskiModuleLift T₀).obj Y)).val.app U
      (((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map
        ((nativeZariskiModuleLift_pushforward f).choose.hom.app Y)).val.app U
        (((nativeZariskiModuleLift_pushforward g).choose.hom.app ((Scheme.Modules.pushforward f).obj Y)).val.app U (((nativeZariskiModuleLift T₂).map ((Scheme.Modules.pushforwardComp f g).inv.app Y)).val.app U (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app ((nativeZariskiPresheafLift T₂).obj ((Scheme.Modules.pushforward (f ≫ g)).obj Y))).app U s))))
  simp only [Iso.trans_hom, SheafOfModules.comp_val, NatTrans.comp_app,
    PresheafOfModules.comp_app, ModuleCat.comp_apply]
  rw [moduleDirectImageTwoIso_apply_eq, moduleDirectImageCompIso_apply_eq]
  show (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app ((nativeZariskiPresheafLift T₀).obj Y)).app (((AsSmall.equiv : T₂.Opens ≌ AsSmall.{u + 1} T₂.Opens).inverse ⋙ TopologicalSpace.Opens.map (f ≫ g).base ⋙ (AsSmall.equiv : T₀.Opens ≌ AsSmall.{u + 1} T₀.Opens).functor).op.obj U) s) =
    ((nativeZariskiModuleLift_pushforward f).choose.hom.app Y).val.app _ (((nativeZariskiModuleLift_pushforward g).choose.hom.app ((Scheme.Modules.pushforward f).obj Y)).val.app U (((nativeZariskiModuleLift T₂).map ((Scheme.Modules.pushforwardComp f g).inv.app Y)).val.app U (((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app ((nativeZariskiPresheafLift T₂).obj ((Scheme.Modules.pushforward (f ≫ g)).obj Y))).app U s)))
  rw [nativeZariskiModuleLift_map_pushforwardComp_inv_unit_app]
  rw [nativeZariskiModuleLift_pushforward_g_app]
  exact ((congrArg _
      (nativeZariskiPresheafLift_map_pushforwardComp_inv_app f g Y U s).symm).trans
    (congrArg _
      (nativeZariskiPresheafLift_pushforward_choose_app_eq g _ U _).symm)).trans
    ((congrArg _
      (nativeZariskiPresheafLift_pushforward_choose_app_eq f Y _ _).symm).trans
      (nativeZariskiModuleLift_pushforward_f_app f g Y U _).symm)

/-- Composition coherence for the mate comparing the native Zariski module lift
with scheme pullback: for every invertible 2-cell `z` from the lifted Zariski
ringed-topos morphism of a composite to the composite of the factors, and every
module on the final scheme, the comparison for the composite is the 2-cell
comparison, then the module-pullback composition comparison, then the comparison
for g, then the pullback along the lifted morphism of f of the comparison for f,
then the native lift of the scheme pullback-composition isomorphism. -/
@[blueprint "native_zariski_lift_pullback_comp"]
theorem nativeZariskiLift_pullback_comp {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (z : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
    (M : T₂.Modules) :
    (nativeZariskiLift_pullback (f ≫ g)).app M =
      (Sheaf.modulePullbackTwoIso.{u + 1} z).hom.app ((nativeZariskiModuleLift T₂).obj M) ≫
        (Sheaf.modulePullbackCompIso.{u + 1}
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).hom.app
          ((nativeZariskiModuleLift T₂).obj M) ≫
        (Sheaf.modulePullback.{u + 1} _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).map
          ((nativeZariskiLift_pullback g).app M) ≫
        (nativeZariskiLift_pullback f).app ((Scheme.Modules.pullback g).obj M) ≫
        (nativeZariskiModuleLift T₀).map ((Scheme.Modules.pullbackComp f g).hom.app M) := by
  -- The scheme adjunction for the composite, transported along the pullback-
  -- and pushforward-composition isomorphisms, is the adjunction for `f ≫ g`:
  -- the two isomorphisms are conjugate to each other.
  have hSfg : (((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction f)).ofNatIsoLeft
        (Scheme.Modules.pullbackComp f g)).ofNatIsoRight
        (Scheme.Modules.pushforwardComp f g) =
      Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g) := by
    apply Adjunction.ext
    ext X : 1
    funext X
    simp only [Adjunction.ofNatIsoRight_unit, Adjunction.ofNatIsoLeft_unit,
      NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.comp_obj]
    rw [Category.assoc,
      (Scheme.Modules.pushforwardComp f g).hom.naturality
        ((Scheme.Modules.pullbackComp f g).hom.app X),
      ← Scheme.Modules.conjugateEquiv_pullbackComp_inv f g,
      ← Category.assoc, unit_conjugateEquiv]
    simp [← Functor.map_comp]
  -- The conjugate of the composite pullback comparison (2-cell then
  -- composition) is the composite direct-image comparison.
  have hconj2 : conjugateEquiv
        ((Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).comp
          (Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
        (Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)))
        (((Sheaf.modulePullbackCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).symm ≪≫
          (Sheaf.modulePullbackTwoIso z).symm).inv) =
      ((Sheaf.moduleDirectImageCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ≪≫
        Sheaf.moduleDirectImageTwoIso z).hom := by
    have hTwo : conjugateEquiv
          (Sheaf.modulePullbackDirectImageAdjunction _ _
            (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
              (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
          (Sheaf.modulePullbackDirectImageAdjunction _ _
            (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)))
          (Sheaf.modulePullbackTwoIso z).hom =
        (Sheaf.moduleDirectImageTwoIso z).hom := by
      have h := congrArg Iso.hom (Equiv.apply_symm_apply
        (conjugateIsoEquiv
          (Sheaf.modulePullbackDirectImageAdjunction _ _
            (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
              (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
          (Sheaf.modulePullbackDirectImageAdjunction _ _
            (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))))
        (Sheaf.moduleDirectImageTwoIso z))
      simpa [Sheaf.modulePullbackTwoIso_def] using h
    have hComp : conjugateEquiv
          ((Sheaf.modulePullbackDirectImageAdjunction _ _
            (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).comp
            (Sheaf.modulePullbackDirectImageAdjunction _ _
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
          (Sheaf.modulePullbackDirectImageAdjunction _ _
            (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
              (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
          (Sheaf.modulePullbackCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).hom =
        (Sheaf.moduleDirectImageCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).hom := by
      simp only [Sheaf.modulePullbackCompIso_def, Iso.symm_hom]
      exact Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _
    have hinv : (((Sheaf.modulePullbackCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).symm ≪≫
          (Sheaf.modulePullbackTwoIso z).symm).inv) =
        (Sheaf.modulePullbackTwoIso z).hom ≫
          (Sheaf.modulePullbackCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).hom := rfl
    rw [hinv, ← conjugateEquiv_comp, hComp, hTwo]
    rfl
  -- The sheaf adjunction for the composite ringed-topos morphism, transported
  -- along the pullback comparisons and their conjugate direct-image
  -- comparisons, is the adjunction for the lifted morphism of `f ≫ g`.
  have hHfg : ((((Sheaf.modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).comp (Sheaf.modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} f))).ofNatIsoLeft (((Sheaf.modulePullbackCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).symm ≪≫
          (Sheaf.modulePullbackTwoIso z).symm))).ofNatIsoRight (((Sheaf.moduleDirectImageCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ≪≫
          Sheaf.moduleDirectImageTwoIso z))) =
      (Sheaf.modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))) := by
    apply Adjunction.ext
    ext Y : 1
    funext Y
    simp only [Adjunction.ofNatIsoRight_unit, Adjunction.ofNatIsoLeft_unit,
      NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.comp_obj]
    rw [Category.assoc,
      (((Sheaf.moduleDirectImageCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ≪≫
          Sheaf.moduleDirectImageTwoIso z).hom).naturality
        (((Sheaf.modulePullbackCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).symm ≪≫
          (Sheaf.modulePullbackTwoIso z).symm).hom.app Y),
      ← hconj2, ← Category.assoc, unit_conjugateEquiv]
    simp [← Functor.map_comp]
  -- The native pullback comparisons are mates of the direct-image comparisons.
  have hmate_g : mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g)
        (Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g))
        (TwoSquare.mk _ _ _ _ (nativeZariskiLift_pullback g)) =
      TwoSquare.mk _ _ _ _ (nativeZariskiModuleLift_pushforward g).choose.hom :=
    nativeZariskiLift_pullback_mateEquiv _
  have hmate_f : mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
        (Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f))
        (TwoSquare.mk _ _ _ _ (nativeZariskiLift_pullback f)) =
      TwoSquare.mk _ _ _ _ (nativeZariskiModuleLift_pushforward f).choose.hom :=
    nativeZariskiLift_pullback_mateEquiv _
  -- The right-hand composite of the goal, as a two-square, is the conjugate
  -- of the horizontal composite of the two factor squares.
  set αgoal : TwoSquare (nativeZariskiModuleLift T₂)
      (Scheme.Modules.pullback (f ≫ g))
      (Sheaf.modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)))
      (nativeZariskiModuleLift T₀) :=
    TwoSquare.mk _ _ _ _ (Functor.whiskerLeft (nativeZariskiModuleLift T₂)
        (((Sheaf.modulePullbackCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).symm ≪≫
          (Sheaf.modulePullbackTwoIso z).symm).inv) ≫
      ((TwoSquare.vComp (TwoSquare.mk _ _ _ _ (nativeZariskiLift_pullback g))
          (TwoSquare.mk _ _ _ _ (nativeZariskiLift_pullback f)))) ≫
        Functor.whiskerRight (Scheme.Modules.pullbackComp f g).hom
          (nativeZariskiModuleLift T₀)) with hαgoaldef
  have hαgoal : ∀ a : T₂.Modules, αgoal.app a =
      ((Sheaf.modulePullbackCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).symm ≪≫
          (Sheaf.modulePullbackTwoIso z).symm).inv.app
        ((nativeZariskiModuleLift T₂).obj a) ≫
        ((TwoSquare.vComp (TwoSquare.mk _ _ _ _ (nativeZariskiLift_pullback g))
            (TwoSquare.mk _ _ _ _ (nativeZariskiLift_pullback f))).app a) ≫
        (nativeZariskiModuleLift T₀).map ((Scheme.Modules.pullbackComp f g).hom.app a) := by
    intro a
    simp [hαgoaldef, TwoSquare.vComp, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  -- The mate of the goal composite is the direct-image comparison for `f ≫ g`.
  have hβ : ∀ Y : T₀.Modules,
      (TwoSquare.mk _ _ _ _ (nativeZariskiModuleLift_pushforward (f ≫ g)).choose.hom).app Y =
        (nativeZariskiModuleLift T₂).map
          ((Scheme.Modules.pushforwardComp f g).inv.app Y) ≫
          (mateEquiv
            (((Scheme.Modules.pullbackPushforwardAdjunction g).comp
              (Scheme.Modules.pullbackPushforwardAdjunction f)).ofNatIsoLeft
              (Scheme.Modules.pullbackComp f g))
            (((Sheaf.modulePullbackDirectImageAdjunction _ _
                (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).comp
              (Sheaf.modulePullbackDirectImageAdjunction _ _
                (zariskiLiftedRingedToposMorphism.{u, u + 1} f))).ofNatIsoLeft
              (((Sheaf.modulePullbackCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
                  (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).symm ≪≫
                (Sheaf.modulePullbackTwoIso z).symm))) αgoal).app Y ≫
          ((Sheaf.moduleDirectImageCompIso (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
              (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ≪≫
            Sheaf.moduleDirectImageTwoIso z).hom.app
            ((nativeZariskiModuleLift T₀).obj Y) := by
    intro Y
    rw [Stacks.CategoryTheory.mateEquiv_ofNatIsoLeft _ _ _ _ _ _ hαgoal, mateEquiv_hcomp, hmate_f, hmate_g]
    have hcompapp : ((TwoSquare.hComp (TwoSquare.mk _ _ _ _
            (nativeZariskiModuleLift_pushforward f).choose.hom)
          (TwoSquare.mk _ _ _ _
            (nativeZariskiModuleLift_pushforward g).choose.hom)).app Y) =
        (nativeZariskiModuleLift_pushforward g).choose.hom.app
            ((Scheme.Modules.pushforward f).obj Y) ≫
          (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map
            ((nativeZariskiModuleLift_pushforward f).choose.hom.app Y) := by
      simp [TwoSquare.hComp, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    rw [hcompapp]
    exact nativeZariskiModuleLift_pushforward_comp_app f g z Y
  have hmateGoal : mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
        (Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))) αgoal =
      TwoSquare.mk _ _ _ _ (nativeZariskiModuleLift_pushforward (f ≫ g)).choose.hom := by
    rw [← hSfg, ← hHfg]
    exact (Stacks.CategoryTheory.mateEquiv_ofNatIsoRight _ _ _ _ _ _ hβ).symm
  have hmateFg : mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
        (Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)))
        (TwoSquare.mk _ _ _ _ (nativeZariskiLift_pullback (f ≫ g))) =
      TwoSquare.mk _ _ _ _ (nativeZariskiModuleLift_pushforward (f ≫ g)).choose.hom :=
    nativeZariskiLift_pullback_mateEquiv _
  have hsq : αgoal =
      TwoSquare.mk _ _ _ _ (nativeZariskiLift_pullback (f ≫ g)) :=
    (mateEquiv _ _).injective (hmateGoal.trans hmateFg.symm)
  have hcomp := congrArg (fun α => α.app M) hsq
  rw [← hcomp]
  simp [hαgoaldef, TwoSquare.vComp, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    CategoryTheory.Category.assoc]


end HodgeAtoms.Stack
