module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_sections_of_vertical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.etale_square
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.ThickeningPushoutModuleCharts
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

variable {A B : Spaces.AlgSpace.{u}}

/-- The sealed module pullback along a map of spaces is the module pullback. -/
private noncomputable def modPbDefIso (q : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))) :
    (spModPbDef q).obj N ≅ (spModPb q).obj N :=
  eqToIso (Functor.congr_obj (spModPbDef_eq q) N)

private theorem iso_inv_hom_app {R : Sheaf (etaleTopology (ofAlgSpace A).toSchPseudofunctor)
      RingCat.{u + 1}} {F G : SheafOfModules.{u + 1} R} (i : F ≅ G)
    (U : (AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)ᵒᵖ)
    (y : ↥(G.val.obj U)) : i.hom.val.app U (i.inv.val.app U y) = y := by
  rw [← Stacks.Root.SheafOfModules.comp_val_app_apply, i.inv_hom_id,
    Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply]

private theorem iso_hom_inv_app {R : Sheaf (etaleTopology (ofAlgSpace A).toSchPseudofunctor)
      RingCat.{u + 1}} {F G : SheafOfModules.{u + 1} R} (i : F ≅ G)
    (U : (AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)ᵒᵖ)
    (y : ↥(F.val.obj U)) : i.inv.val.app U (i.hom.val.app U y) = y :=
  iso_inv_hom_app i.symm U y

/-- A chart section of the pullback of `N` along `q`, viewed as a section of the sealed
pullback of an isomorphic module `N'` along an equal map `q'`. -/
noncomputable def chartWrap {N N' : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))}
    (β : N ≅ N') {q q' : A ⟶ B} (h : q = q') (y : chartSections ((spModPb q).obj N)) :
    chartSections ((spModPbDef q').obj N') :=
  (modPbDefIso q' N').inv.val.app (op (identityChart A))
    (((spModPb q').map β.hom).val.app (op (identityChart A))
      (((spCongr h).hom.app N).val.app (op (identityChart A)) y))

private theorem chartWrap_hom {N N' : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))}
    (β : N ≅ N') {q q' : A ⟶ B} (h : q = q') (y : chartSections ((spModPb q).obj N)) :
    (modPbDefIso q' N').hom.val.app (op (identityChart A)) (chartWrap β h y) =
      ((spModPb q').map β.hom).val.app (op (identityChart A))
        (((spCongr h).hom.app N).val.app (op (identityChart A)) y) := by
  rw [chartWrap, iso_inv_hom_app]

theorem chartWrap_bijective {N N' : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))}
    (β : N ≅ N') {q q' : A ⟶ B} (h : q = q') : Function.Bijective (chartWrap β h) := by
  have key : ∀ {F G : SheafOfModules.{u + 1} (ringCatSheaf (spRing A))} (i : F ≅ G),
      Function.Bijective (fun y : ↥(F.val.obj (op (identityChart A))) =>
        i.hom.val.app (op (identityChart A)) y) := fun i =>
    ⟨Function.LeftInverse.injective (iso_hom_inv_app i _),
      Function.RightInverse.surjective (iso_inv_hom_app i _)⟩
  have hb := (key (modPbDefIso q' N').symm).comp
    ((key ((spModPb q').mapIso β)).comp (key ((spCongr h).app N)))
  refine (congrArg Function.Bijective (funext fun y => ?_)).mp hb
  rw [chartWrap]
  rfl

theorem chartWrap_add {N N' : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))}
    (β : N ≅ N') {q q' : A ⟶ B} (h : q = q') (y w : chartSections ((spModPb q).obj N)) :
    chartWrap β h (y + w) = chartWrap β h y + chartWrap β h w := by
  rw [chartWrap, chartWrap, chartWrap, map_add, map_add, map_add]

theorem chartWrap_smul {N N' : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))}
    (β : N ≅ N') {q q' : A ⟶ B} (h : q = q')
    (b : (ringCatSheaf (spRing A)).obj.obj (op (identityChart A)))
    (y : chartSections ((spModPb q).obj N)) :
    chartWrap β h (b • y) = b • chartWrap β h y := by
  rw [chartWrap, chartWrap]
  refine (congrArg _ (congrArg _
    ((((spCongr h).hom.app N).val.app (op (identityChart A))).hom.map_smul b y))).trans ?_
  refine (congrArg _ ((((spModPb q').map β.hom).val.app (op (identityChart A))).hom.map_smul
    b _)).trans ?_
  exact ((modPbDefIso q' N').inv.val.app (op (identityChart A))).hom.map_smul b _

theorem chartWrap_sum {N N' : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))}
    (β : N ≅ N') {q q' : A ⟶ B} (h : q = q') {ι : Type*} (s : Finset ι)
    (y : ι → chartSections ((spModPb q).obj N)) :
    chartWrap β h (∑ i ∈ s, y i) = ∑ i ∈ s, chartWrap β h (y i) :=
  map_sum (AddMonoidHom.mk' (chartWrap β h) (chartWrap_add β h)) y s

private theorem modPbDefIso_injective (q : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B)))
    {x y : chartSections ((spModPbDef q).obj N)}
    (h : (modPbDefIso q N).hom.val.app (op (identityChart A)) x =
      (modPbDefIso q N).hom.val.app (op (identityChart A)) y) : x = y :=
  Function.LeftInverse.injective (iso_hom_inv_app (modPbDefIso q N) _) h

/-- Wrapping a pulled-back section gives the sealed pullback of the compared section. -/
theorem chartWrap_pullback {N N' : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))}
    (β : N ≅ N') {q q' : A ⟶ B} (h : q = q') (z : chartSections N) :
    chartWrap β h (spSectionPullback q z) =
      spSectionPullbackDef q' (β.hom.val.app (op (identityChart B)) z) := by
  subst h
  apply modPbDefIso_injective
  rw [chartWrap_hom, spCongr_refl_app]
  exact ((spSectionPullbackDef_hom q _).trans (spSectionPullback_naturality q β.hom z)).symm

/-- Pullback of chart sections along a map of spaces is natural in the module. -/
private theorem spPull_naturality {W : Spaces.AlgSpace.{u}}
    {N N' : SheafOfModules.{u + 1} (ringCatSheaf (spRing W))} (β : N ⟶ N')
    (q : A ⟶ B) (r : B ⟶ W) (y : chartSections ((spModPb r).obj N)) :
    ((spModPb (q ≫ r)).map β).val.app (op (identityChart A)) (spPull N q rfl y) =
      spPull N' q rfl (((spModPb r).map β).val.app (op (identityChart B)) y) := by
  rw [spPull_eq, spPull_eq, spCongr_refl_app, spCongr_refl_app,
    spSectionPullback_naturality]
  exact sections_square ((spCompIso q r).inv.naturality β).symm (op (identityChart A))
    (spSectionPullback q y)

private theorem spCompApp_hom_eq {W : Spaces.AlgSpace.{u}}
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (q : A ⟶ B) {r : B ⟶ W} {qr : A ⟶ W} (hd : q ≫ r = qr)
    (x : chartSections ((spModPbDef r).obj N)) :
    (modPbDefIso qr N).hom.val.app (op (identityChart A)) (spCompApp N q hd x) =
      spPull N q hd ((modPbDefIso r N).hom.val.app (op (identityChart B)) x) :=
  (spCompApp_hom N q hd x).trans (spPull_eq N q hd _).symm

/-- Wrapping commutes with pullback of chart sections along a map of spaces. -/
theorem chartWrap_pull {W : Spaces.AlgSpace.{u}}
    {N N' : SheafOfModules.{u + 1} (ringCatSheaf (spRing W))} (β : N ≅ N')
    (d : A ⟶ B) {q q' : B ⟶ W} {r r' : A ⟶ W} (h : q = q') (hd : d ≫ q = r) (h' : r = r')
    (hd' : d ≫ q' = r') (y : chartSections ((spModPb q).obj N)) :
    chartWrap β h' (spPull N d hd y) = spCompApp N' d hd' (chartWrap β h y) := by
  subst h hd h'
  apply modPbDefIso_injective
  rw [chartWrap_hom, spCompApp_hom_eq, chartWrap_hom, spCongr_refl_app,
    spCongr_refl_app]
  exact spPull_naturality β.hom d q y

/-- Two successive sealed restrictions are one restriction along the composite. -/
theorem spCompApp_comp {W C : Spaces.AlgSpace.{u}}
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (q : A ⟶ B) (r : B ⟶ C) {t : C ⟶ W} {rt : B ⟶ W} {qr : A ⟶ C} {qrt : A ⟶ W}
    (hr : r ≫ t = rt) (hq : q ≫ rt = qrt) (hc : q ≫ r = qr) (ht : qr ≫ t = qrt)
    (z : chartSections ((spModPbDef t).obj N)) :
    spCompApp N q hq (spCompApp N r hr z) = spCompApp N qr ht z := by
  apply modPbDefIso_injective
  rw [spCompApp_hom_eq, spCompApp_hom_eq, spCompApp_hom_eq]
  exact spPull_comp N q r hr hq hc ht _

theorem spCompApp_add {W : Spaces.AlgSpace.{u}}
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (q : A ⟶ B) {r : B ⟶ W} {qr : A ⟶ W} (hd : q ≫ r = qr)
    (x y : chartSections ((spModPbDef r).obj N)) :
    spCompApp N q hd (x + y) = spCompApp N q hd x + spCompApp N q hd y := by
  apply modPbDefIso_injective
  rw [map_add, spCompApp_hom_eq, spCompApp_hom_eq, spCompApp_hom_eq, map_add]
  exact spPull_add N q hd _ _

/-- Sealed restriction of chart sections is linear along pullback of functions. -/
theorem spCompApp_smul {W : Spaces.AlgSpace.{u}}
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (q : A ⟶ B) {r : B ⟶ W} {qr : A ⟶ W} (hd : q ≫ r = qr) (g : globalFunctions B.obj)
    (x : chartSections ((spModPbDef r).obj N)) :
    spCompApp N q hd (chartFunction B g • x) =
      chartFunction A (globalFunctionsMap q.hom g) • spCompApp N q hd x := by
  apply modPbDefIso_injective
  refine (spCompApp_hom_eq N q hd _).trans ?_
  refine (congrArg (spPull N q hd)
    (((modPbDefIso r N).hom.val.app (op (identityChart B))).hom.map_smul _ x)).trans ?_
  refine (spPull_smul N q hd g _).trans ?_
  refine Eq.trans ?_
    (((modPbDefIso qr N).hom.val.app (op (identityChart A))).hom.map_smul _ _).symm
  exact congrArg (_ • ·) (spCompApp_hom_eq N q hd x).symm

theorem spCompApp_sum {W : Spaces.AlgSpace.{u}}
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (q : A ⟶ B) {r : B ⟶ W} {qr : A ⟶ W} (hd : q ≫ r = qr) {ι : Type*} (s : Finset ι)
    (x : ι → chartSections ((spModPbDef r).obj N)) :
    spCompApp N q hd (∑ i ∈ s, x i) = ∑ i ∈ s, spCompApp N q hd (x i) :=
  map_sum (AddMonoidHom.mk' (spCompApp N q hd) (spCompApp_add N q hd)) x s

end HodgeAtoms.Stack
