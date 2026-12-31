module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized_preserving_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.chart_actions.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import StacksFrontier.AlgebraicGeometry.Spaces.AlgebraPullbackChartSectionTranspose

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open scoped AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory


private theorem ratio_scalar_comparison {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (s : globalFunctions V.V.obj) :
    (structureSheafComparison X).hom.hom.app (op V)
      ((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op V) s) =
      (toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor ⋙
        forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op V) s := by
  have hr := structurePresheaf_isSheaf X
  have hc := Presheaf.isSheaf_of_isSheaf_comp (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) hr
  let ir := isoSheafify _ hr
  let ic := isoSheafify _ hc
  rw [← isoSheafify_hom _ hc, ← isoSheafify_hom _ hr]
  apply (ConcreteCategory.bijective_of_isIso (ir.inv.app (op V))).injective
  refine (structureSheafComparison_hom_inv_app_apply hX hr hc V (ic.hom.app (op V) s)).trans ?_
  exact (Iso.hom_inv_id_apply (ic.app (op V)) s).trans
    (Iso.hom_inv_id_apply (ir.app (op V)) s).symm

private theorem ratio_smul_of_chart_pair {X Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom X Y) (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (P : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (p : (sectionPairPresheaf q V hY hX).obj (op W)) :
    let N := (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj M
    let L := (SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj P
    let φ := inducedEtaleRingedToposMorphism q hY hX
    let U := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    let U' := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    ∀ (η : N ⟶ (Sheaf.moduleDirectImage φ).obj P)
      (u₀ : U.obj N ⟶ φ.geometric.R.obj (U'.obj P)) (_ : HEq u₀ (U.map η))
      (x y : M.val.obj (op V)) (s : globalFunctions V.V.obj),
      x = (show (structureSheaf Y.toSchPseudofunctor).obj.obj (op V) from
        (toSheafify (etaleTopology Y.toSchPseudofunctor) (structurePresheaf Y.toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op V) s) • y →
      (show L.val.obj (op W) from (u₀.hom.app (op V) x).hom.app (op W) p) =
        (show (structureSheaf X.toSchPseudofunctor).obj.obj (op W) from
          (toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor ⋙
            forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op W) (globalFunctionsMap p.1.hom s)) •
        (show L.val.obj (op W) from (u₀.hom.app (op V) y).hom.app (op W) p) := by
  intro N L φ U U' η u₀ hu x y s h
  let ev := fun t : ((Sheaf.moduleDirectImage φ).obj P).val.obj (op V) =>
    show P.val.obj (op W) from (show (sectionPairFunctor q hY hX).obj V ⟶ U'.obj P
      from t).hom.app (op W) p
  have hev (z : M.val.obj (op V)) :
      (show P.val.obj (op W) from (u₀.hom.app (op V) z).hom.app (op W) p) =
        ev (η.val.app (op V) z) := by
    have hP := Functor.congr_obj (Sheaf.moduleDirectImage_comp_underlying φ) P
    have he := Stacks.CategoryTheory.Sheaf.hom_app_heq rfl hP.symm hu (op V) z
    exact eq_of_heq (Stacks.CategoryTheory.Sheaf.hom_app_heq rfl rfl he (op W) p)
  let r : (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj (op V) :=
    (toSheafify (etaleTopology Y.toSchPseudofunctor) (structurePresheaf Y.toSchPseudofunctor)).app
      (op V) s
  have hx : (show N.val.obj (op V) from x) = r • (show N.val.obj (op V) from y) := by
    rw [← ratio_scalar_comparison hY V s] at h
    exact h
  refine (hev x).trans ?_
  refine (congrArg ev (congrArg (η.val.app (op V)) hx)).trans ?_
  refine (congrArg ev (map_smul (η.val.app (op V)).hom r (show N.val.obj (op V) from y))).trans ?_
  refine ((chartPair_moduleOperations q hY hX V W p P).2 s (η.val.app (op V) y)).trans ?_
  let r' : (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op W) :=
    (toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)).app
      (op W) (globalFunctionsMap p.1.hom s)
  refine (congrArg (fun t : P.val.obj (op W) => r' • t) (hev y).symm).trans ?_
  rw [← ratio_scalar_comparison hX W]
  have hi := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (structureSheafComparison X).hom_inv_id)
      (op W)) r'
  exact congrArg (fun t : (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op W) =>
    t • (show P.val.obj (op W) from (u₀.hom.app (op V) y).hom.app (op W) p)) hi.symm


/-- Invert sheafification after cancelling the second section. -/
private theorem ratio_cancel_scalar {X : StackInGroupoids.{u}}
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (P : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (x y : P.val.obj (op W))
    (r s : globalFunctions W.V.obj)
    (hc : Function.Injective (fun a : (structureSheaf X.toSchPseudofunctor).obj.obj (op W) =>
      a • y)) :
    let u := (toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op W)
    x = (show (structureSheaf X.toSchPseudofunctor).obj.obj (op W) from u r) • y →
    x = (show (structureSheaf X.toSchPseudofunctor).obj.obj (op W) from u s) • y → r = s := by
  intro u hr hs
  have h : u r = u s := hc (hr.symm.trans hs)
  let e := isoSheafify _ (structurePresheaf_isSheaf X)
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app (op W))).injective
  rw [show e.hom = _ from isoSheafify_hom _ (structurePresheaf_isSheaf X)]
  exact h

private theorem ratio_transport_heq {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} {B : C} {A : D} {f : A ⟶ F.obj B} {g : A ⟶ G.obj B}
    {h : F = G} (hg : g = f ≫ (eqToIso h).hom.app B) :
    HEq g f := by
  subst G
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id] at hg
  exact heq_of_eq hg

section
open CategoryTheory.Sheaf
universe w
variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

attribute [local irreducible] modulePullbackDirectImageAdjunction

private theorem ratio_unit_heq (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let P := (modulePullback R S φ).obj M
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    ∃ η : M ⟶ (moduleDirectImage φ).obj P, HEq (modulePullbackUnitOnTypes φ M) (U.map η) := by
  intro P U
  refine ⟨(modulePullbackDirectImageAdjunction R S φ).unit.app M, ?_⟩
  exact ratio_transport_heq (h := moduleDirectImage_comp_underlying φ) (B := P)
    (modulePullbackUnitOnTypes_apply φ M)

end

private theorem ratio_section_pair_core {X Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom X Y) (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (P : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (p : (sectionPairPresheaf q V hY hX).obj (op W))
    (x y : M.val.obj (op V)) (r : globalFunctions V.V.obj)
    (s : globalFunctions W.V.obj) :
    let N := (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj M
    let L := (SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj P
    let φ := inducedEtaleRingedToposMorphism q hY hX
    let U := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    let U' := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    ∀ (η : N ⟶ (Sheaf.moduleDirectImage φ).obj P)
      (u₀ : U.obj N ⟶ φ.geometric.R.obj (U'.obj P)) (_ : HEq u₀ (U.map η))
      (x' y' : L.val.obj (op W)),
      HEq ((u₀.hom.app (op V) x).hom.app (op W) p) x' →
      HEq ((u₀.hom.app (op V) y).hom.app (op W) p) y' →
      x = (show (structureSheaf Y.toSchPseudofunctor).obj.obj (op V) from
        (toSheafify (etaleTopology Y.toSchPseudofunctor) (structurePresheaf Y.toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op V) r) • y →
      x' = (show (structureSheaf X.toSchPseudofunctor).obj.obj (op W) from
        (toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op W) s) • y' →
      Function.Injective (fun a : (structureSheaf X.toSchPseudofunctor).obj.obj (op W) => a • y') →
      s = globalFunctionsMap p.1.hom r := by
  intro N L φ U U' η u₀ hu x' y' hx hy h h' hc
  have hm := ratio_smul_of_chart_pair q hY hX M P V W p η u₀ hu x y r h
  refine ratio_cancel_scalar W L x' y' s _ hc h' ?_
  have hx' : (show L.val.obj (op W) from (u₀.hom.app (op V) x).hom.app (op W) p) = x' :=
    eq_of_heq hx
  have hy' : (show L.val.obj (op W) from (u₀.hom.app (op V) y).hom.app (op W) p) = y' :=
    eq_of_heq hy
  rw [← hx', ← hy']
  exact hm


theorem ratio_section_pair_compare {X Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom X Y) (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (p : (sectionPairPresheaf q V hY hX).obj (op W))
    (x y : M.val.obj (op V)) (r : globalFunctions V.V.obj)
    (s : globalFunctions W.V.obj) :
    let N := (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj M
    let φ := inducedEtaleRingedToposMorphism q hY hX
    let u₀ := Sheaf.modulePullbackUnitOnTypes φ N
    let L := rationalSectionPullbackTarget q hX hY M
    ∀ (x' y' : L.val.obj (op W)),
      HEq ((u₀.hom.app (op V) x).hom.app (op W) p) x' →
      HEq ((u₀.hom.app (op V) y).hom.app (op W) p) y' →
      x = (show (structureSheaf Y.toSchPseudofunctor).obj.obj (op V) from
        (toSheafify (etaleTopology Y.toSchPseudofunctor) (structurePresheaf Y.toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op V) r) • y →
      x' = (show (structureSheaf X.toSchPseudofunctor).obj.obj (op W) from
        (toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op W) s) • y' →
      Function.Injective (fun a : (structureSheaf X.toSchPseudofunctor).obj.obj (op W) => a • y') →
      s = globalFunctionsMap p.1.hom r := by
  intro N φ u₀ L
  obtain ⟨η, hη⟩ := ratio_unit_heq φ N
  exact ratio_section_pair_core q hY hX M (Sheaf.modulePullback _ _ φ |>.obj N)
    V W p x y r s η u₀ hη

end HodgeAtoms.Stack
