module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.chart_transport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.pullback_naturality.mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app

/-!
# Naturality of chart étale section transport along chart arrows
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Charts" X => InducedCategory
  (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The canonical 2-isomorphism comparing `(schemeStackMap h).vcomp U.toX` with `V.toX`
for a chart arrow `f : V ⟶ U` and its induced scheme map `h : V.U ⟶ U.U`. -/
def chartArrowToXCell {X : AlgSpace.{u}} {V U : Charts X} (f : V ⟶ U) :
    let h : V.U ⟶ U.U := AlgSpace.ofScheme.preimage (V.chart.inv ≫ f.hom.φ ≫ U.chart.hom)
    Cell(schemeStack V.U, ofAlgSpace X; (schemeStackMap h).vcomp U.toX, V.toX) := by
  intro h
  have hh : AlgSpace.ofScheme.map h ≫ U.chart.inv = V.chart.inv ≫ f.hom.φ := by
    rw [AlgSpace.ofScheme.map_preimage]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h1 : (schemeStackMap h).vcomp (HodgeAtoms.Stack.ofPresheafHom U.chart.inv.hom) =
      (HodgeAtoms.Stack.ofPresheafHom V.chart.inv.hom).vcomp
        (HodgeAtoms.Stack.ofPresheafHom f.hom.φ.hom) := by
    have hL : (schemeStackMap h).vcomp (HodgeAtoms.Stack.ofPresheafHom U.chart.inv.hom) =
        HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map h ≫ U.chart.inv).hom :=
      (ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj V.U)
        (B := AlgSpace.ofScheme.obj U.U) (C := U.object.V)
        (AlgSpace.ofScheme.map h).hom U.chart.inv.hom).symm
    have hR : (HodgeAtoms.Stack.ofPresheafHom V.chart.inv.hom).vcomp
        (HodgeAtoms.Stack.ofPresheafHom f.hom.φ.hom) =
        HodgeAtoms.Stack.ofPresheafHom (V.chart.inv ≫ f.hom.φ).hom :=
      (ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj V.U)
        (B := V.object.V) (C := U.object.V) V.chart.inv.hom f.hom.φ.hom).symm
    rw [hL, hR, hh]
  refine (Pseudofunctor.StrongTrans.associator (schemeStackMap h)
      (HodgeAtoms.Stack.ofPresheafHom U.chart.inv.hom) U.object.v).symm ≪≫
    eqToIso (congrArg (·.vcomp U.object.v) h1) ≪≫
    Pseudofunctor.StrongTrans.associator (HodgeAtoms.Stack.ofPresheafHom V.chart.inv.hom)
      (HodgeAtoms.Stack.ofPresheafHom f.hom.φ.hom) U.object.v ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
      (HodgeAtoms.Stack.ofPresheafHom V.chart.inv.hom) f.hom.iso.symm

/-- The inverse of the geometric comparison on the top open is evaluation
at the pair corresponding to the identity of the top chart. -/
theorem chartMate_geometric_top {V U : Scheme.{u}} (h : V ⟶ U)
    (F : Sheaf (etaleTopology (schemeStack V).toSchPseudofunctor) (Type (u+1)))
    (x : (sectionPairFunctor (schemeStackMap h) (SDM U) (SDM V)).obj (TopChart U) ⟶ F) :
    let c := Classical.choose (schemeEtaleZariskiOpenPullback h)
    let q : (sectionPairPresheaf (schemeStackMap h) (TopChart U) (SDM U) (SDM V)).obj
        (op (TopChart V)) := ((c.inv.app ⊤).app (op (TopChart V))) (𝟙 (TopChart V))
    let eU : U.Opens ≌ AsSmall.{u + 1} U.Opens := AsSmall.equiv
    ((schemeEtaleZariskiRingedSquare h).choose.toGeometricIso.beta.inv.app F).hom.app
      (op (eU.functor.obj ⊤)) x = x.hom.app (op (TopChart V)) q := by
  intro c q eU
  let z : F.obj.obj (op (TopChart V)) :=
    ((schemeEtaleZariskiRingedSquare h).choose.toGeometricIso.beta.inv.app F).hom.app
      (op (eU.functor.obj ⊤)) x
  have hβ_inv : ((schemeEtaleZariskiRingedSquare h).choose.toGeometricIso.beta.hom.app
      F).hom.app (op (eU.functor.obj ⊤)) z = x :=
    ConcreteCategory.congr_hom (CC := fun T => T) (congrArg (fun φ => φ.hom.app (op (eU.functor.obj ⊤)))
      (((schemeEtaleZariskiRingedSquare h).choose.toGeometricIso.beta.app
        F).inv_hom_id)) x
  have hβ_spec := (schemeEtaleZariskiRingedSquare h).choose_spec F (eU.functor.obj ⊤) z
  have hx_eq : x.hom = (c.hom.app ⊤) ≫ (yonedaEquiv (F := F.obj)).symm z := by
    have h1 := congrArg InducedCategory.Hom.hom (hβ_inv.symm.trans hβ_spec)
    exact h1
  have hz_eq : x.hom.app (op (TopChart V)) q = z := by
    rw [hx_eq]
    have hci : ((c.hom.app ⊤).app (op (TopChart V))) q = 𝟙 (TopChart V) :=
      ConcreteCategory.congr_hom (CC := fun T => T) (congrArg (fun η => η.app (op (TopChart V)))
        (c.inv_hom_id_app ⊤)) (𝟙 (TopChart V))
    change ((yonedaEquiv (F := F.obj)).symm z).app (op (TopChart V)) (((c.hom.app ⊤).app (op (TopChart V))) q) = z
    rw [hci]
    exact (yonedaEquiv (F := F.obj)).apply_symm_apply z
  exact hz_eq.symm

/-- The inverse comparison sends iterated section pullback to pullback at the composite pair. -/
theorem etalePullbackCell_inv_eval
    {X Y Z : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (w : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    {g : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (l : g ≅ Pseudofunctor.StrongTrans.vcomp m w)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (T : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (s : (sectionPairPresheaf w V hX hY).obj (op U))
    (t : (sectionPairPresheaf m U hY hZ).obj (op T)) (x : ↥(M.val.obj (op V))) :
    ((etalePullbackCell hX hY hZ w m l).inv.app M).val.app (op T)
      (etaleSectionPullbackPub m hY hZ ((etalePullback hX hY w).obj M) U T t
        (etaleSectionPullbackPub w hX hY M V U s x)) =
        (etaleSectionPullbackPub g hX hZ M V T
          ⟨(etaleCompositeSectionPair w m hX hY hZ V U T s t).1,
            (etaleCompositeSectionPair w m hX hY hZ V U T s t).2 ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v l.symm⟩ x) := by
  have he := etalePullbackCell_eval hX hY hZ w m l M V U T s t x
  let C := etalePullbackCell hX hY hZ w m l
  exact (congrArg ((C.inv.app M).val.app (op T)) he.symm).trans
    (congrArg (fun k => k.val.app (op T)
      (etaleSectionPullbackPub g hX hZ M V T
        ⟨(etaleCompositeSectionPair w m hX hY hZ V U T s t).1,
          (etaleCompositeSectionPair w m hX hY hZ V U T s t).2 ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v l.symm⟩ x))
      (C.hom_inv_id_app M))

/-- The geometric direct image on the Zariski top chart reads a module map
on the corresponding étale object. -/
theorem etaleZariskiDirectImage_map_top (U : Scheme.{u})
    {M N : DifferentialStackModules (schemeStack U)} (f : M ⟶ N)
    (y : M.val.obj (op (TopChart U))) :
    let eU : U.Opens ≌ AsSmall.{u + 1} U.Opens := AsSmall.equiv
    let flat := SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
      sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    (((etaleZariskiRingedToposMorphism U).geometric.R.map (flat.map f)).hom.app
      (op (eU.functor.obj ⊤))) (cast (etaleZariskiDirectImage_obj_eq_top U M ⊤).symm y) =
    f.val.app (op (TopChart U)) y := by
  intro eU flat
  exact (Sheaf.moduleDirectImage_map_app (etaleZariskiRingedToposMorphism U) f
    (op (eU.functor.obj ⊤)) (cast (etaleZariskiDirectImage_obj_eq_top U M ⊤).symm y)).symm

/-- Evaluation of the adjoint morphism reads the original map on the pulled section. -/
theorem etaleEvalPub_mate_section {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (M : DifferentialStackModules X) (N : DifferentialStackModules Y)
    (Φ : (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hY)).obj M ⟶ N)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (p : (sectionPairPresheaf g U hX hY).obj (op V)) (y : M.val.obj (op U)) :
    let adj := Sheaf.modulePullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism g hX hY)
    etaleEvalPub g hX hY (adj.homEquiv M N Φ) U V p y =
      Φ.val.app (op V) (etaleSectionPullbackPub g hX hY M U V p y) := by
  intro adj
  rw [etaleSectionPullback_apply]
  exact etaleEvalPub_naturality_pub g hX hY (𝟙 M) Φ (adj.unit.app M) (adj.homEquiv M N Φ)
    ((Category.id_comp _).trans (adj.homEquiv_unit M N Φ)) U V p y

set_option cleanup.letToHave false in
/-- On the top open the action of a map into the direct image is evaluation
at the pair corresponding to the identity on the top chart. -/
theorem chartMateSection_top_evalPub {V U : Scheme.{u}} (h : V ⟶ U)
    (MU : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (MV : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing V)))
    (m : MU ⟶ (Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).obj MV)
    (y : MU.val.obj (op (TopChart U))) :
    let c := Classical.choose (schemeEtaleZariskiOpenPullback h)
    let q : (sectionPairPresheaf (schemeStackMap h) (TopChart U) (SDM U) (SDM V)).obj
        (op (TopChart V)) := ((c.inv.app ⊤).app (op (TopChart V))) (𝟙 (TopChart V))
    cast (etaleZariskiDirectImage_obj_eq_top V MV ⊤)
      (chartMateSection h m
        ⊤ (cast (etaleZariskiDirectImage_obj_eq_top U MU ⊤).symm y)) =
      etaleEvalPub (schemeStackMap h) (SDM U) (SDM V) m (TopChart U) (TopChart V) q y := by
  dsimp only
  have hz_eq := (chartMate_geometric_top h ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing V)) ⋙
        sheafCompose (etaleTopology (schemeStack V).toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj MV)
      ((((etaleZariskiRingedToposMorphism U).geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
        sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map m)).hom.app
      (op ((AsSmall.equiv : U.Opens ≌ AsSmall.{u + 1} U.Opens).functor.obj ⊤))) (cast (etaleZariskiDirectImage_obj_eq_top U MU ⊤).symm y))).symm
  have hx_val := etaleZariskiDirectImage_map_top U m y
  have heval :=
    (congrArg (fun k : (sectionPairFunctor (schemeStackMap h) (SDM U) (SDM V)).obj (TopChart U) ⟶ (SheafOfModules.toSheaf (ringCatSheaf (EtaleRing V)) ⋙
        sheafCompose (etaleTopology (schemeStack V).toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj MV => k.hom.app (op (TopChart V))
        (((Classical.choose (schemeEtaleZariskiOpenPullback h)).inv.app ⊤).app (op (TopChart V)) (𝟙 (TopChart V)))) hx_val).trans
      (etaleEvalPub_apply (schemeStackMap h) (SDM U) (SDM V) m (TopChart U) (TopChart V)
        (((Classical.choose (schemeEtaleZariskiOpenPullback h)).inv.app ⊤).app (op (TopChart V)) (𝟙 (TopChart V))) y).symm
  have hdef := (chartMateSection_def h (P := MU) (Q := MV) m ⊤ (cast (etaleZariskiDirectImage_obj_eq_top U MU ⊤).symm y))
  have hall := hz_eq.symm.trans heval
  have hend := hdef.trans hall
  have hcast := congrArg (cast (etaleZariskiDirectImage_obj_eq_top V MV ⊤)) hend
  exact hcast.trans (cast_eq _ _)

set_option cleanup.letToHave false in
/-- On global sections over `⊤`, `chartMateSection` of the adjunction mate of a morphism `Φ`
out of the étale pullback evaluates `Φ` on the étale section pullback along the canonical
section pair of `schemeEtaleZariskiOpenPullback`. -/
theorem chartMateSection_top_eq_eval {V U : Scheme.{u}} (h : V ⟶ U)
    (MU : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (MV : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing V)))
    (Φ : (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).obj MU ⟶ MV)
    (y : MU.val.obj (op (TopChart U))) :
    let c := Classical.choose (schemeEtaleZariskiOpenPullback h)
    let q : (sectionPairPresheaf (schemeStackMap h) (TopChart U) (SDM U) (SDM V)).obj
        (op (TopChart V)) := ((c.inv.app ⊤).app (op (TopChart V))) (𝟙 (TopChart V))
    cast (etaleZariskiDirectImage_obj_eq_top V MV ⊤)
      (chartMateSection h ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).homEquiv MU MV Φ)
        ⊤ (cast (etaleZariskiDirectImage_obj_eq_top U MU ⊤).symm y)) =
      Φ.val.app (op (TopChart V))
        (etaleSectionPullbackPub (schemeStackMap h) (SDM U) (SDM V) MU (TopChart U)
          (TopChart V) q y) := by
  dsimp only
  have ht := chartMateSection_top_evalPub h MU MV ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).homEquiv MU MV Φ) y
  have hnat := etaleEvalPub_mate_section (schemeStackMap h) (SDM U) (SDM V) MU MV Φ
    (TopChart U) (TopChart V)
        (((Classical.choose (schemeEtaleZariskiOpenPullback h)).inv.app ⊤).app (op (TopChart V)) (𝟙 (TopChart V))) y
  exact ht.trans hnat

set_option cleanup.letToHave false in
/-- Pulling back a section of an étale module on `X` to `U` and transporting along a chart arrow
`f : V ⟶ U` via `chartMateSection` of the canonical pullback comparison agrees with restricting
in `M` along `f.hom` and pulling back directly to `V`. -/
theorem etaleSectionPullbackPub_chartArrow_compat {X : AlgSpace.{u}}
    (M : DifferentialStackModules (ofAlgSpace X)) {V U : Charts X} (f : V ⟶ U)
    (s : M.val.obj (op U.object)) :
    let hX := algebraicSpace_isDeligneMumford X
    let h : V.U ⟶ U.U := AlgSpace.ofScheme.preimage (V.chart.inv ≫ f.hom.φ ≫ U.chart.hom)
    let MU := (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism U.toX hX (SDM U.U))).obj M
    let MV := (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism V.toX hX (SDM V.U))).obj M
    let Φ : (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U.U) (SDM V.U))).obj MU ⟶ MV :=
      (etalePullbackCell (Y := schemeStack U.U) (Z := schemeStack V.U) hX (SDM U.U) (SDM V.U) U.toX (schemeStackMap h)
        (chartArrowToXCell f).symm).inv.app M
    cast (etaleZariskiDirectImage_obj_eq_top V.U MV ⊤)
      (chartMateSection h ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U.U) (SDM V.U))).homEquiv MU MV Φ) ⊤
        (cast (etaleZariskiDirectImage_obj_eq_top U.U MU ⊤).symm
          (etaleSectionPullbackPub U.toX hX (SDM U.U) M U.object (TopChart U.U)
            (chartTopSectionPair X U) s))) =
      etaleSectionPullbackPub V.toX hX (SDM V.U) M V.object (TopChart V.U)
        (chartTopSectionPair X V) (M.val.map f.hom.op s) := by
  intro hX h MU MV Φ
  have hm := (chartMateSection_top_eq_eval h MU MV Φ (etaleSectionPullbackPub U.toX hX (SDM U.U) M U.object (TopChart U.U) (chartTopSectionPair X U) s))
  let c := Classical.choose (schemeEtaleZariskiOpenPullback h)
  let q : (sectionPairPresheaf (schemeStackMap h) (TopChart U.U) (SDM U.U) (SDM V.U)).obj
      (op (TopChart V.U)) := ((c.inv.app ⊤).app (op (TopChart V.U))) (𝟙 (TopChart V.U))
  let compPair : (sectionPairPresheaf V.toX U.object hX (SDM V.U)).obj (op (TopChart V.U)) :=
    ⟨(etaleCompositeSectionPair U.toX (schemeStackMap h) hX (SDM U.U) (SDM V.U) U.object
        (TopChart U.U) (TopChart V.U) (chartTopSectionPair X U) q).1,
      (etaleCompositeSectionPair U.toX (schemeStackMap h) hX (SDM U.U) (SDM V.U) U.object
        (TopChart U.U) (TopChart V.U) (chartTopSectionPair X U) q).2 ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TopChart V.U).v
          (chartArrowToXCell f)⟩
  have hstep1 := etalePullbackCell_inv_eval (Y := schemeStack U.U) (Z := schemeStack V.U) hX (SDM U.U) (SDM V.U) U.toX (schemeStackMap h)
    (chartArrowToXCell f).symm M U.object (TopChart U.U) (TopChart V.U)
    (chartTopSectionPair X U) q s
  have hpair_eq : compPair =
      ((sectionPairFunctor V.toX hX (SDM V.U)).map f.hom).hom.app (op (TopChart V.U))
        (chartTopSectionPair X V) := by
    refine spSectionPair_ext (A := AlgSpace.ofScheme.obj V.U) (B := X) V.toX U.object (TopChart V.U) ?_
    rw [sectionPairFunctor_map_fst]
    change (etaleCompositeSectionPair U.toX (schemeStackMap h) hX (SDM U.U) (SDM V.U) U.object
      (TopChart U.U) (TopChart V.U) (chartTopSectionPair X U) q).1 =
      (chartTopSectionPair X V).1 ≫ f.hom.φ
    rw [etaleCompositeSectionPair_fst, chartTopSectionPair_fst, chartTopSectionPair_fst]
    have hq1 : q.1 = AlgSpace.ofScheme.map (morphismRestrict h ⊤) := by
      have hspec := (schemeEtaleZariskiOpenPullback h).choose_spec ⊤ (op (TopChart V.U))
        (𝟙 (TopChart V.U))
      exact hspec.trans (Category.id_comp _)
    rw [hq1, ← Category.assoc, ← Functor.map_comp]
    have hmr : morphismRestrict h ⊤ ≫ (U.U.restrictFunctor.obj ⊤).hom =
        (V.U.restrictFunctor.obj ⊤).hom ≫ h := by
      change morphismRestrict h ⊤ ≫ (⊤ : U.U.Opens).ι = (⊤ : V.U.Opens).ι ≫ h
      exact AlgebraicGeometry.morphismRestrict_ι h ⊤
    rw [hmr, Functor.map_comp, Category.assoc]
    have hh : AlgSpace.ofScheme.map h ≫ U.chart.inv = V.chart.inv ≫ f.hom.φ := by
      rw [AlgSpace.ofScheme.map_preimage]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hh, Category.assoc]
  have hcomp := congrArg (fun r => etaleSectionPullbackPub V.toX hX (SDM V.U) M U.object
    (TopChart V.U) r s) hpair_eq
  have hfull := hm.trans (hstep1.trans hcomp)
  have hfin := hfull.trans (etaleSectionPullbackPub_map_chart V.toX hX (SDM V.U) M f.hom (TopChart V.U)
    (chartTopSectionPair X V) s).symm
  exact hfin

end HodgeAtoms.Stack
