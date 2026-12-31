module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.module_maps.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Over arbitrary sites, two families of sections of a direct image that evaluate on a test to
the native pullbacks of the sections of two quasicoherent sheaves are carried to each other by
the direct image of a morphism of the sheaves. -/
theorem chartFlatTransport_map_of_sites
    {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type 1)] [HasWeakSheafify K (Type 1)]
    {R : Sheaf J CommRingCat.{1}} {T : Sheaf K CommRingCat.{1}}
    {v : Sheaf.RingedToposMorphism R T} {B : C} {V : D}
    {rel rel' : v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj B)) ≅
      (presheafToSheaf K (Type 1)).obj (yoneda.obj V)}
    {U U' : Scheme.{0}} {h : U' = U} {project : D ⥤ Over U'}
    {G : QuasicoherentSheaf U' ⥤ SheafOfModules.{1} (ringCatSheaf T)}
    {ev : G ⋙ SheafOfModules.toSheaf (ringCatSheaf T) ⋙ sheafToPresheaf _ AddCommGrpCat.{1} ≅
      (SheafOfModules.isQuasicoherent U'.ringCatSheaf).ι ⋙ Scheme.bigPresheafFunctor U' ⋙
        PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf U').obj ⋙
        (Functor.whiskeringLeft _ _ _).obj project.op ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{1, 0}}
    {H : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf T)}
    (hH : H = (h ▸ G : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf T)))
    {N M : QuasicoherentSheaf U} (φ : N ⟶ M) (hrel : rel = rel') {W : U.Opens}
    {o o' : IsOpenImmersion (project.obj V).hom}
    {r r' : HEq (project.obj V).hom.opensRange W}
    {a : N.obj.val.obj (op W) → ((Sheaf.moduleDirectImage.{1} v).obj (H.obj N)).val.obj (op B)}
    {a' : M.obj.val.obj (op W) → ((Sheaf.moduleDirectImage.{1} v).obj (H.obj M)).val.obj (op B)}
    (hs : ∀ s, (ev.hom.app (h.symm ▸ N)).app (op V)
      ((eqToHom (congrArg (fun N => N.val.obj (op V))
        ((congrArg (fun F => F.obj N) hH).trans
          (chartTransportModuleObj h G N))))
        (chartFlatModuleSection R T v B V rel (H.obj N) (a s))) =
      ULift.up (chartNativeFlatOpenSection h (project.obj V) N W o r s))
    (hs' : ∀ s, (ev.hom.app (h.symm ▸ M)).app (op V)
      ((eqToHom (congrArg (fun N => N.val.obj (op V))
        ((congrArg (fun F => F.obj M) hH).trans
          (chartTransportModuleObj h G M))))
        (chartFlatModuleSection R T v B V rel' (H.obj M) (a' s))) =
      ULift.up (chartNativeFlatOpenSection h (project.obj V) M W o' r' s))
    (s : N.obj.val.obj (op W)) :
    ((Sheaf.moduleDirectImage.{1} v).map (H.map φ)).val.app (op B) (a s) =
      a' (φ.hom.val.app (op W) s) := by
  subst hrel hH
  let l := (ev.app (h.symm ▸ M)).app (op V)
  let c := eqToIso (congrArg (fun P => P.val.obj (op V)) (chartTransportModuleObj h G M))
  apply (chartFlatModuleSection_bijective R T v B V rel _).1
  rw [chartFlatModuleSection_map]
  apply (ConcreteCategory.bijective_of_isIso c.hom).1
  apply (ConcreteCategory.bijective_of_isIso l.hom).1
  exact (chartFlatModel_native_map h project G ev φ V W o r s _ (hs s)).trans (hs' _).symm

end HodgeAtoms.Stack
