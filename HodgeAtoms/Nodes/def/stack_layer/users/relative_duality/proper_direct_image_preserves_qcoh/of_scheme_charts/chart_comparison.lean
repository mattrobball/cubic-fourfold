module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.chart_pair_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.chart_actions.api

public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w u

private theorem chartModulesIso {C D : Type*} [Category C] [Category D]
    {J : GrothendieckTopology D} {R : Sheaf J RingCat.{w}}
    (F G : C ⥤ SheafOfModules.{w} R)
    (t : ∀ M W, (F.obj M).val.obj W → (G.obj M).val.obj W)
    (hb : ∀ M W, Function.Bijective (t M W))
    (ha : ∀ M W x y, t M W (x + y) = t M W x + t M W y)
    (hs : ∀ M W (r : R.obj.obj W) x, t M W (r • x) = r • t M W x)
    (hr : ∀ M {W W'} (k : W ⟶ W') x, t M W' ((F.obj M).val.map k x) =
      (G.obj M).val.map k (t M W x))
    (hn : ∀ {M N} (k : M ⟶ N) W x, t N W ((F.map k).val.app W x) =
      (G.map k).val.app W (t M W x)) :
    Nonempty (F ≅ G) := by
  let e (M : C) (W : Dᵒᵖ) : (F.obj M).val.obj W ≅ (G.obj M).val.obj W :=
    (LinearEquiv.ofBijective
      (show (F.obj M).val.obj W →ₗ[R.obj.obj W] (G.obj M).val.obj W from
        { toFun := t M W
          map_add' := ha M W
          map_smul' := hs M W }) (hb M W)).toModuleIso
  let i (M : C) : F.obj M ≅ G.obj M :=
    (SheafOfModules.fullyFaithfulForget R).preimageIso
      (PresheafOfModules.isoMk (M₁ := (F.obj M).val) (M₂ := (G.obj M).val) (e M)
        (fun _ _ k => ModuleCat.hom_ext (LinearMap.ext (hr M k))))
  exact ⟨NatIso.ofComponents i (by
    intro M N k
    ext W x
    exact hn k W x)⟩

private theorem chartScalar
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (Z : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
    (M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (r : globalFunctions Z.V.obj)
    (x : M.val.obj (op ((sliceChartFunctor hX U).obj Z).left)) :
    let Y := (ofAlgSpace U.V).toSchPseudofunctor
    let W := ((sliceChartFunctor hX U).obj Z).left
    let N := (normalChartSliceModules hX U).obj (M.over U)
    (show (ringCatSheaf (structureSheafCommRing Y)).obj.obj (op Z)
      from (toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op Z) r) •
        (show N.val.obj (op Z) from x) =
      (show (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op W)
        from (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op W) r) • x := by
  intro Y W N
  have hx := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
    (structurePresheaf_isSheaf X)
  have hy := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
    (structurePresheaf_isSheaf (ofAlgSpace U.V))
  let a := isoSheafify _ hx
  let b := isoSheafify _ hy
  have h : (normalChartSliceStructureIso hX U).inv.hom.app (op Z) (b.hom.app (op Z) r) =
      a.hom.app (op W) r := by
    apply (ConcreteCategory.bijective_of_isIso (a.inv.app (op W))).injective
    exact (normalChartSliceStructureIso_inv_inv_app_apply hX U hx hy Z _).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app b.hom_inv_id (op Z)) r).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app a.hom_inv_id (op W)) r).symm)
  exact congrArg (fun z : (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj
    (op W) => z • x) h

private theorem chartDirectImage_ext
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (W : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (x y : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj M).val.obj (op W)) :
    let H := (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})).obj M
    (∀ Z (p : (sectionPairFunctor f hS hX |>.obj W).obj.obj Z),
      (show (sectionPairFunctor f hS hX).obj W ⟶ H from x).hom.app Z p =
      (show (sectionPairFunctor f hS hX).obj W ⟶ H from y).hom.app Z p) → x = y := by
  intro H h
  exact InducedCategory.hom_ext (NatTrans.ext (funext fun Z =>
    ConcreteCategory.hom_ext (CC := fun X => X) _ _ (h Z)))

private theorem chartScalar_eval
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
    (Z : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
    (p : (sectionPairPresheaf (algebraicSpaceStackMap s.1) W
      (algebraicSpace_isDeligneMumford V.V) (algebraicSpace_isDeligneMumford U.V)).obj (op Z))
    (l : (sectionPairPresheaf f ((sliceChartFunctor hS V).obj W).left hS hX).obj
      (op ((sliceChartFunctor hX U).obj Z).left)) (hl : l.1 = p.1) :
    let RX := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    let RS := ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)
    let F := sliceChartFunctor hS V
    let E := sliceChartFunctor hX U
    let A := SheafOfModules.overFunctor.{u+1} RX U ⋙ normalChartSliceModules hX U
    let B := SheafOfModules.overFunctor.{u+1} RS V ⋙ normalChartSliceModules hS V
    let I := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)
    let g := algebraicSpaceStackMap s.1
    let hV := algebraicSpace_isDeligneMumford V.V
    let hU := algebraicSpace_isDeligneMumford U.V
    let J := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hV hU)
    let P := sectionPairFunctor f hS hX
    let Q := sectionPairFunctor g hV hU
    let H := SheafOfModules.toSheaf RX ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})
    let K := SheafOfModules.toSheaf (ringCatSheaf
    (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor)) ⋙
    sheafCompose _ (forget AddCommGrpCat.{u+1})
    ∀ (M : SheafOfModules.{u+1} RX)
      (t : (B.obj (I.obj M)).val.obj (op W) → (J.obj (A.obj M)).val.obj (op W)),
      (∀ x, (show Q.obj W ⟶ K.obj (A.obj M) from t x).hom.app (op Z) p =
        (show P.obj (F.obj W).left ⟶ H.obj M from x).hom.app (op (E.obj Z).left) l) →
      ∀ (r : (ringCatSheaf (structureSheafCommRing (ofAlgSpace V.V).toSchPseudofunctor)).obj.obj (op W)) x,
      (show Q.obj W ⟶ K.obj (A.obj M) from t (r • x)).hom.app (op Z) p =
        (show Q.obj W ⟶ K.obj (A.obj M) from r • t x).hom.app (op Z) p := by
  intro RX RS F E A B I g hV hU J P Q H K M t ht r x
  have hv := Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
    (structurePresheaf_isSheaf (ofAlgSpace V.V))
  obtain ⟨r, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((isoSheafify _ hv).hom.app (op W))).surjective r
  refine (ht _).trans ?_
  refine (congrArg (fun z : P.obj (F.obj W).left ⟶ H.obj M =>
    z.hom.app (op (E.obj Z).left) l) (chartScalar hS V W (I.obj M) r x)).trans ?_
  refine ((chartPair_moduleOperations f hS hX (F.obj W).left
    (E.obj Z).left l M).2 r x).trans ?_
  refine Eq.trans ?_ ((chartPair_moduleOperations g hV hU W Z p
    (A.obj M)).2 r (t x)).symm
  refine Eq.trans ?_ (chartScalar hX U Z M (globalFunctionsMap p.1.hom r)
    ((show Q.obj W ⟶ K.obj (A.obj M) from t x).hom.app (op Z) p)).symm
  exact congrArg₂ (fun (a : Z.V ⟶ W.V) (z : M.val.obj (op (E.obj Z).left)) =>
    (show (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj
      (op (E.obj Z).left) from
      (toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)).app
        (op (E.obj Z).left) (globalFunctionsMap a.hom r)) • z) hl (ht x).symm

private theorem chartReindex_smul
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U)) :
    let RX := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    let RS := ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)
    let F := sliceChartFunctor hS V
    let E := sliceChartFunctor hX U
    let A := SheafOfModules.overFunctor.{u+1} RX U ⋙ normalChartSliceModules hX U
    let B := SheafOfModules.overFunctor.{u+1} RS V ⋙ normalChartSliceModules hS V
    let I := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)
    let g := algebraicSpaceStackMap s.1
    let hV := algebraicSpace_isDeligneMumford V.V
    let hU := algebraicSpace_isDeligneMumford U.V
    let J := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hV hU)
    let P := sectionPairFunctor f hS hX
    let Q := sectionPairFunctor g hV hU
    let H := SheafOfModules.toSheaf RX ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})
    let K := SheafOfModules.toSheaf (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u+1})
    ∀ q : ∀ W, (Q.obj W).obj ⟶ E.op ⋙ (Over.forget U).op ⋙ (P.obj (F.obj W).left).obj,
    let t (M : SheafOfModules.{u+1} RX) (W : (AlgebraicSpaceEtaleObject
        (ofAlgSpace V.V).toSchPseudofunctor)ᵒᵖ)
        (x : ((I ⋙ B).obj M).val.obj W) :
        ((A ⋙ J).obj M).val.obj W :=
      show Q.obj W.unop ⟶ K.obj (A.obj M) from ObjectProperty.homMk (q W.unop ≫ Functor.whiskerLeft E.op
        (Functor.whiskerLeft (Over.forget U).op
          (show P.obj (F.obj W.unop).left ⟶ H.obj M from x).hom))
    (∀ W Z (x : (Q.obj W).obj.obj (op Z)), ((q W).app (op Z) x).1 = x.1) →
    (∀ M W (r : (ringCatSheaf (structureSheafCommRing
      (ofAlgSpace V.V).toSchPseudofunctor)).obj.obj W) x, t M W (r • x) = r • t M W x) := by
  intro RX RS F E A B I g hV hU J P Q H K q t hq M W r x
  refine chartDirectImage_ext g hV hU (A.obj M) W.unop
    (t M W (r • x)) (r • t M W x) (fun Z p => ?_)
  have hh := chartScalar_eval f hS hX V U s W.unop Z.unop p ((q W.unop).app Z p)
    (hq W.unop Z.unop p) M
  refine hh (t M W) ?_ r x
  intro v
  exact Eq.refl ((show P.obj (F.obj W.unop).left ⟶ H.obj M from v).hom.app
    (op (E.obj Z.unop).left) ((q W.unop).app Z p))

private theorem chartReindex_linear
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U)) :
    let RX := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    let RS := ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)
    let F := sliceChartFunctor hS V
    let E := sliceChartFunctor hX U
    let A := SheafOfModules.overFunctor.{u+1} RX U ⋙ normalChartSliceModules hX U
    let B := SheafOfModules.overFunctor.{u+1} RS V ⋙ normalChartSliceModules hS V
    let I := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)
    let g := algebraicSpaceStackMap s.1
    let hV := algebraicSpace_isDeligneMumford V.V
    let hU := algebraicSpace_isDeligneMumford U.V
    let J := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hV hU)
    let P := sectionPairFunctor f hS hX
    let Q := sectionPairFunctor g hV hU
    let H := SheafOfModules.toSheaf RX ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})
    let K := SheafOfModules.toSheaf (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u+1})
    ∀ q : ∀ W, (Q.obj W).obj ⟶ E.op ⋙ (Over.forget U).op ⋙ (P.obj (F.obj W).left).obj,
    let t (M : SheafOfModules.{u+1} RX) (W : (AlgebraicSpaceEtaleObject
        (ofAlgSpace V.V).toSchPseudofunctor)ᵒᵖ)
        (x : ((I ⋙ B).obj M).val.obj W) :
        ((A ⋙ J).obj M).val.obj W :=
      show Q.obj W.unop ⟶ K.obj (A.obj M) from ObjectProperty.homMk (q W.unop ≫ Functor.whiskerLeft E.op
        (Functor.whiskerLeft (Over.forget U).op
          (show P.obj (F.obj W.unop).left ⟶ H.obj M from x).hom))
    (∀ W Z (x : (Q.obj W).obj.obj (op Z)), ((q W).app (op Z) x).1 = x.1) →
    (∀ M W x y, t M W (x + y) = t M W x + t M W y) ∧
    (∀ M W (r : (ringCatSheaf (structureSheafCommRing
      (ofAlgSpace V.V).toSchPseudofunctor)).obj.obj W) x, t M W (r • x) = r • t M W x) := by
  intro RX RS F E A B I g hV hU J P Q H K q t hq
  constructor
  · intro M W x y
    refine chartDirectImage_ext g hV hU (A.obj M) W.unop
      (t M W (x + y)) (t M W x + t M W y) (fun Z p => ?_)
    exact ((chartPair_moduleOperations f hS hX (F.obj W.unop).left
      (E.obj Z.unop).left ((q W.unop).app Z p) M).1 x y).trans
        ((chartPair_moduleOperations g hV hU W.unop Z.unop p (A.obj M)).1
          (t M W x) (t M W y)).symm
  · exact chartReindex_smul f hS hX V U s q hq

private theorem chartReindex_natural
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U)) :
    let RX := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    let RS := ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)
    let F := sliceChartFunctor hS V
    let E := sliceChartFunctor hX U
    let A := SheafOfModules.overFunctor.{u+1} RX U ⋙ normalChartSliceModules hX U
    let B := SheafOfModules.overFunctor.{u+1} RS V ⋙ normalChartSliceModules hS V
    let I := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)
    let g := algebraicSpaceStackMap s.1
    let hV := algebraicSpace_isDeligneMumford V.V
    let hU := algebraicSpace_isDeligneMumford U.V
    let J := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hV hU)
    let P := sectionPairFunctor f hS hX
    let Q := sectionPairFunctor g hV hU
    let H := SheafOfModules.toSheaf RX ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})
    let K := SheafOfModules.toSheaf (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u+1})
    ∀ q : ∀ W, (Q.obj W).obj ⟶ E.op ⋙ (Over.forget U).op ⋙ (P.obj (F.obj W).left).obj,
    let t (M : SheafOfModules.{u+1} RX) (W : (AlgebraicSpaceEtaleObject
        (ofAlgSpace V.V).toSchPseudofunctor)ᵒᵖ)
        (x : ((I ⋙ B).obj M).val.obj W) :
        ((A ⋙ J).obj M).val.obj W :=
      show Q.obj W.unop ⟶ K.obj (A.obj M) from ObjectProperty.homMk (q W.unop ≫ Functor.whiskerLeft E.op
        (Functor.whiskerLeft (Over.forget U).op
          (show P.obj (F.obj W.unop).left ⟶ H.obj M from x).hom))
    (∀ {W W'} (k : W ⟶ W'), (Q.map k).hom ≫ q W' =
        q W ≫ Functor.whiskerLeft E.op (Functor.whiskerLeft (Over.forget U).op
          (P.map (F.map k).left).hom)) →
    (∀ M {W W'} (k : W ⟶ W') x, t M W' (((I ⋙ B).obj M).val.map k x) =
      ((A ⋙ J).obj M).val.map k (t M W x)) ∧
    (∀ {M N} (k : M ⟶ N) W x, t N W (((I ⋙ B).map k).val.app W x) =
      ((A ⋙ J).map k).val.app W (t M W x)) := by
  intro RX RS F E A B I g hV hU J P Q H K q t hn
  constructor
  · intro M W W' k x
    refine chartDirectImage_ext g hV hU (A.obj M) W'.unop
      (t M W' (((I ⋙ B).obj M).val.map k x)) (((A ⋙ J).obj M).val.map k (t M W x))
      (fun Z p => ?_)
    let z : P.obj (F.obj W.unop).left ⟶ H.obj M := x
    exact congrArg (z.hom.app (op (E.obj Z.unop).left))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hn k.unop).symm Z) p)
  · intro M N k W x
    refine chartDirectImage_ext g hV hU (A.obj N) W.unop
      (t N W (((I ⋙ B).map k).val.app W x)) (((A ⋙ J).map k).val.app W (t M W x))
      (fun Z p => ?_)
    exact (congrArg (fun z : P.obj (F.obj W.unop).left ⟶ H.obj N =>
        z.hom.app (op (E.obj Z.unop).left) ((q W.unop).app Z p))
      (Sheaf.moduleDirectImage_map_app (inducedEtaleRingedToposMorphism f hS hX)
        k (op (F.obj W.unop).left) x)).trans
      (congrArg (fun z : Q.obj W.unop ⟶ K.obj (A.obj N) => z.hom.app Z p)
        (Sheaf.moduleDirectImage_map_app (inducedEtaleRingedToposMorphism g hV hU)
          (A.map k) W (t M W x))).symm

/-- Cartesian base change of the ordinary module direct image to an étale chart. -/
theorem stackProperDirectImageChartComparison
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    (hcart : ∀ Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      Function.Bijective (fun a : Z ⟶ U => (sectionPairPresheaf f V hS hX).map a.op s)) :
    Nonempty (
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)) ⋙
        (SheafOfModules.overFunctor
          (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) V) ⋙
        (normalChartSliceModules hS V)
      ≅
      ((SheafOfModules.overFunctor
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U) ⋙
        (normalChartSliceModules hX U)) ⋙
        (Sheaf.moduleDirectImage
          (inducedEtaleRingedToposMorphism (algebraicSpaceStackMap s.1)
            (algebraicSpace_isDeligneMumford _) (algebraicSpace_isDeligneMumford _)))) := by
  obtain ⟨q, hq, hn, hb⟩ := chartPairComparison f hS hX V U s hcart
  let RX := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let RS := ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)
  let F := sliceChartFunctor hS V
  let E := sliceChartFunctor hX U
  let A := SheafOfModules.overFunctor.{u+1} RX U ⋙ normalChartSliceModules hX U
  let B := SheafOfModules.overFunctor.{u+1} RS V ⋙ normalChartSliceModules hS V
  let I := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)
  let g := algebraicSpaceStackMap s.1
  let hV := algebraicSpace_isDeligneMumford V.V
  let hU := algebraicSpace_isDeligneMumford U.V
  let J := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hV hU)
  let P := sectionPairFunctor f hS hX
  let Q := sectionPairFunctor g hV hU
  let H := SheafOfModules.toSheaf RX ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})
  let K := SheafOfModules.toSheaf (ringCatSheaf
    (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor)) ⋙
    sheafCompose _ (forget AddCommGrpCat.{u+1})
  let t (M : SheafOfModules.{u+1} RX) (W : (AlgebraicSpaceEtaleObject
      (ofAlgSpace V.V).toSchPseudofunctor)ᵒᵖ)
      (x : ((I ⋙ B).obj M).val.obj W) :
      ((A ⋙ J).obj M).val.obj W :=
    show Q.obj W.unop ⟶ K.obj (A.obj M) from ObjectProperty.homMk (q W.unop ≫ Functor.whiskerLeft E.op
      (Functor.whiskerLeft (Over.forget U).op
        (show P.obj (F.obj W.unop).left ⟶ H.obj M from x).hom))
  have lin := chartReindex_linear f hS hX V U s q hq
  have nat := chartReindex_natural f hS hX V U s q hn
  refine chartModulesIso (R := ringCatSheaf (structureSheafCommRing
    (ofAlgSpace V.V).toSchPseudofunctor)) (I ⋙ B) (A ⋙ J) t ?_ lin.1 lin.2 nat.1 nat.2
  · intro M W
    let e := fullyFaithfulSheafToPresheaf (etaleTopology X.toSchPseudofunctor)
      (Type (u+1))
    let d := fullyFaithfulSheafToPresheaf (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
      (Type (u+1))
    exact (d.homEquiv (X := Q.obj W.unop) (Y := K.obj (A.obj M))).symm.bijective.comp
      ((hb W.unop (H.obj M).obj).comp
        (e.homEquiv (X := P.obj (F.obj W.unop).left) (Y := H.obj M)).bijective)

end HodgeAtoms.Stack
