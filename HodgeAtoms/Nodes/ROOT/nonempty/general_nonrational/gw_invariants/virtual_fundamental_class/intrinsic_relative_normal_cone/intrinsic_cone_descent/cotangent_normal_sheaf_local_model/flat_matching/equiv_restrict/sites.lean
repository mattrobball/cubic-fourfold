module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.natural.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.equiv_restrict.steps

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Over arbitrary sites, bijections of lifted sections on two nested opens commute with
restriction once evaluation on tests is native pullback and a map of the tests carries the
tautological point of one comparison to that of the other. -/
theorem chartFlatEval_restrict_of_sites
    {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type 1)] [HasWeakSheafify K (Type 1)]
    (R : Sheaf J CommRingCat.{1}) (T : Sheaf K CommRingCat.{1})
    (v : Sheaf.RingedToposMorphism R T) {B B' : C} (g : B' ⟶ B) {V V' : D} (f : V' ⟶ V)
    (rel : v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj B)) ≅
      (presheafToSheaf K (Type 1)).obj (yoneda.obj V))
    (rel' : v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj B')) ≅
      (presheafToSheaf K (Type 1)).obj (yoneda.obj V'))
    (hpt : (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj B))).obj.map f.op
        (rel.inv.hom.app (op V) ((toSheafify K (yoneda.obj V)).app (op V) (𝟙 V))) =
      (v.geometric.L.map ((presheafToSheaf J (Type 1)).map (yoneda.map g))).hom.app (op V')
        (rel'.inv.hom.app (op V') ((toSheafify K (yoneda.obj V')).app (op V') (𝟙 V'))))
    {U U' : Scheme.{0}} (h : U' = U) (project : D ⥤ Over U')
    (M : QuasicoherentSheaf U) (flat : SheafOfModules.{1} (ringCatSheaf T))
    (real : SheafOfModules.{1} (ringCatSheaf T))
    (flatEq : flat = real) {W W' : U.Opens} (i : W' ⟶ W)
    (o : IsOpenImmersion (project.obj V).hom) (o' : IsOpenImmersion (project.obj V').hom)
    (r : HEq (project.obj V).hom.opensRange W) (r' : HEq (project.obj V').hom.opensRange W')
    {L L' : Type 1}
    (j : real.val.obj (op V) → L) (j' : real.val.obj (op V') → L')
    (up : (Scheme.Modules.bigPresheaf (h.symm ▸ M : QuasicoherentSheaf U').obj).obj
        (op (project.obj V)) → L) (down : L → (Scheme.Modules.bigPresheaf (h.symm ▸ M : QuasicoherentSheaf U').obj).obj
        (op (project.obj V)))
    (up' : (Scheme.Modules.bigPresheaf (h.symm ▸ M : QuasicoherentSheaf U').obj).obj
        (op (project.obj V')) → L') (down' : L' → (Scheme.Modules.bigPresheaf (h.symm ▸ M : QuasicoherentSheaf U').obj).obj
        (op (project.obj V')))
    (hd : ∀ x, down (up x) = x) (hd' : ∀ x, down' (up' x) = x)
    (hj : ∀ z, j' (real.val.map f.op z) =
      up' ((Scheme.Modules.bigPresheaf (h.symm ▸ M : QuasicoherentSheaf U').obj).map
        (project.map f).op (down (j z))))
    {Rz : U.Opensᵒᵖ ⥤ RingCat.{0}} (Pz : PresheafOfModules.{1} Rz)
    (u : Pz.obj (op W) → ((Sheaf.moduleDirectImage.{1} v).obj flat).val.obj (op B))
    (u' : Pz.obj (op W') → ((Sheaf.moduleDirectImage.{1} v).obj flat).val.obj (op B'))
    (hu : ∀ y, u' (Pz.map i.op y) = ((Sheaf.moduleDirectImage.{1} v).obj flat).val.map g.op (u y))
    (e : ULift.{1} (M.obj.val.obj (op W)) ≃ Pz.obj (op W))
    (e' : ULift.{1} (M.obj.val.obj (op W')) ≃ Pz.obj (op W'))
    (hs : ∀ s, j
      ((eqToHom (congrArg (fun N => N.val.obj (op V)) flatEq))
        (chartFlatModuleSection R T v B V rel flat (u (e (ULift.up s))))) =
      up (chartNativeFlatOpenSection h (project.obj V) M W o r s))
    (hs' : ∀ s, j'
      ((eqToHom (congrArg (fun N => N.val.obj (op V')) flatEq))
        (chartFlatModuleSection R T v B' V' rel' flat (u' (e' (ULift.up s))))) =
      up' (chartNativeFlatOpenSection h (project.obj V') M W' o' r' s))
    (s : M.obj.val.obj (op W)) :
    e' (ULift.up (M.obj.val.map i.op s)) = Pz.map i.op (e (ULift.up s)) := by
  exact chartFlatEval_restrict up down up' down' hd hd' u (chartFlatModuleSection R T v B V rel flat)
    (fun x => (eqToHom (congrArg (fun N => N.val.obj (op V)) flatEq)) x)
    j
    u' (chartFlatModuleSection R T v B' V' rel' flat)
    (fun x => (eqToHom (congrArg (fun N => N.val.obj (op V')) flatEq)) x)
    j'
    e (chartNativeFlatOpenSection h (project.obj V) M W o r)
    e' (chartNativeFlatOpenSection h (project.obj V') M W' o' r')
    (fun x => Pz.map i.op x) (fun x => ((Sheaf.moduleDirectImage.{1} v).obj flat).val.map g.op x)
    (fun x => flat.val.map f.op x) (fun x => real.val.map f.op x)
    (fun x => M.obj.val.map i.op x)
    (fun x => (Scheme.Modules.bigPresheaf (h.symm ▸ M : QuasicoherentSheaf U').obj).map
      (project.map f).op x)
    hu (fun x => (chartFlatModuleSection_natural R T v g f rel rel' flat hpt x).symm)
    (moduleSection_eqToHom_map flatEq f)
    hj
    (chartNativeFlatOpenSection_restrict_transport h (project.map f) M i o o' r r')
    (chartNativeFlatOpenSection_bijective h (project.obj V') M W' o' r').1 hs hs' s

set_option backward.isDefEq.respectTransparency false in
/-- On the big flat slice, evaluation of the realization of a quasicoherent module commutes with
restriction of tests. -/
theorem flatSliceEval_restrict {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (q : AsSmall.{1} F.CoGrothendieck) :
    let real := flatSlice_vectorModuleRealization F site q
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let project := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q).base
    let ev := real.choose_spec.choose_spec.2.choose
    ∀ (M : QuasicoherentSheaf (down.obj q).base.left) {V V' : Over q} (f : V' ⟶ V)
      (z : (real.choose_spec.choose.obj M).val.obj (op V)),
      (ev.hom.app M).app (op V') ((real.choose_spec.choose.obj M).val.map f.op z) =
        ULift.up ((Scheme.Modules.bigPresheaf M.obj).map (project.map f).op
          ((ev.hom.app M).app (op V) z).down) := by
  intro real down project ev M V V' f z
  exact flatRealizationEval_restrict project real.choose_spec.choose ev M f z

end HodgeAtoms.Stack
