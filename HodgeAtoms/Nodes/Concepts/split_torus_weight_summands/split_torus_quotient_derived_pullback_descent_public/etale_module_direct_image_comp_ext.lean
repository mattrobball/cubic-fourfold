module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_assoc.beta
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.module_direct_image_comp_of_underlying

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Small" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Etale

set_option backward.isDefEq.respectTransparency false in
/-- Test a module direct-image comparison on two successive section pairs. -/
theorem etaleModuleDirectImage_comp_ext {W P X : StackInGroupoids.{u}}
    (g : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (f : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hW : IsDeligneMumford W)
    (A : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))
    (B N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.toSchPseudofunctor)))
    (d : A ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hP hW)).obj B)
    (c : B ⟶ N)
    (L : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (y : L ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (g.vcomp f) hX hW)).obj N)
    (z : L ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hX hP)).obj A) :
    let φf := inducedEtaleRingedToposMorphism f hX hP
    let φg := inducedEtaleRingedToposMorphism g hP hW
    let Rf := Sheaf.moduleDirectImage φf
    let Rg := Sheaf.moduleDirectImage φg
    let τ := etaleRingedToposCompositionIso f g hX hP hW
    (∀ (U : Small X) (x : L.val.obj (op U)) (V : Small P) (W₀ : Small W) (s : (sectionPairPresheaf f U hX hP).obj (op V))
        (t : (sectionPairPresheaf g V hP hW).obj (op W₀)),
      let Y : (sectionPairFunctor (g.vcomp f) hX hW).obj U ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj N := y.val.app (op U) x
      let Z : (sectionPairFunctor f hX hP).obj U ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj A := z.val.app (op U) x
      let w : (sectionPairFunctor g hP hW).obj V ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj B :=
        d.val.app (op V) (Z.hom.app (op V) s)
      Y.hom.app (op W₀) (etaleCompositeSectionPair f g hX hP hW U V W₀ s t) =
        c.val.app (op W₀) (w.hom.app (op W₀) t)) →
    y ≫ (Sheaf.moduleDirectImageTwoIso τ).inv.app N ≫
      (Sheaf.moduleDirectImageCompIso φf φg).inv.app N =
    z ≫ Rf.map d ≫ Rf.map (Rg.map c) := by
  have test (A' : Sheaf (etaleTopology P.toSchPseudofunctor) (Type (u + 1)))
      (B' F : Sheaf (etaleTopology W.toSchPseudofunctor) (Type (u + 1)))
      (D : A' ⟶ (inducedEtaleRingedToposMorphism g hP hW).geometric.R.obj B')
      (C : B' ⟶ F) (U : Small X) (Y : (sectionPairFunctor (g.vcomp f) hX hW).obj U ⟶ F)
      (Z : (sectionPairFunctor f hX hP).obj U ⟶ A')
      (e : ∀ (V : Small P) (W₀ : Small W) (s : (sectionPairPresheaf f U hX hP).obj (op V))
          (t : (sectionPairPresheaf g V hP hW).obj (op W₀)),
        Y.hom.app (op W₀) (etaleCompositeSectionPair f g hX hP hW U V W₀ s t) =
          C.hom.app (op W₀) ((show (sectionPairFunctor g hP hW).obj V ⟶ B' from
            D.hom.app (op V) (Z.hom.app (op V) s)).hom.app (op W₀) t)) :
      ((etaleRingedToposCompositionIso f g hX hP hW).toGeometricIso.beta.hom.app F).hom.app (op U) Y =
        ((inducedEtaleRingedToposMorphism f hX hP).geometric.R.map
          (D ≫ (inducedEtaleRingedToposMorphism g hP hW).geometric.R.map C)).hom.app (op U) Z := by
    apply Sheaf.hom_ext
    ext Vo s
    apply Sheaf.hom_ext
    ext Wo t
    exact (etaleRingedToposCompositionIso_beta_apply f g hX hP hW F U Y Vo.unop s Wo.unop t).trans
      (e Vo.unop Wo.unop s t)
  refine fun he => moduleDirectImage_comp_of_underlying
    (inducedEtaleRingedToposMorphism f hX hP) (inducedEtaleRingedToposMorphism g hP hW)
    (inducedEtaleRingedToposMorphism (g.vcomp f) hX hW)
    (etaleRingedToposCompositionIso f g hX hP hW) L A B N d c y z ?_
  intro Uo x
  let DP := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
    (structureSheafCommRing P.toSchPseudofunctor)) ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})
  let DW := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
    (structureSheafCommRing W.toSchPseudofunctor)) ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})
  exact test (DP.obj A) (DW.obj B) (DW.obj N) (DP.map d) (DW.map c) Uo.unop
    (y.val.app Uo x) (z.val.app Uo x) (he Uo.unop x)

end HodgeAtoms.Stack
