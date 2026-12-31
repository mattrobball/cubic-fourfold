module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalTestRestrictCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalTestRestrictCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.chartOverlapBase
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option backward.isDefEq.respectTransparency false in
private theorem etaleModuleCell_paste
    {X Y Z W : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (w : StackInGroupoids.Hom Y X)
    (m : StackInGroupoids.Hom Z Y)
    {g : StackInGroupoids.Hom Z X} (l : Cell(Z, X; g, m.vcomp w))
    (t : StackInGroupoids.Hom W Z)
    {m' : StackInGroupoids.Hom W Y} (μ : Cell(W, Y; m', t.vcomp m))
    {g' : StackInGroupoids.Hom W X} (θ : Cell(W, X; g', t.vcomp g))
    (l' : Cell(W, X; g', m'.vcomp w))
    (h : l' ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ w ≪≫
        Pseudofunctor.StrongTrans.associator t m w =
      θ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t l)
    (M : Mod[X]) :
    ((etaleModuleTwoIso l' hX hW).hom.app M ≫
        (etaleModuleCompIso w m' hX hY hW).hom.app M) ≫
      ((etaleModuleTwoIso μ hY hW).hom.app ((P(E[w, hX, hY])).obj M) ≫
        (etaleModuleCompIso m t hY hZ hW).hom.app ((P(E[w, hX, hY])).obj M)) =
    ((etaleModuleTwoIso θ hX hW).hom.app M ≫
        (etaleModuleCompIso g t hX hZ hW).hom.app M) ≫
      (P(E[t, hZ, hW])).map
        ((etaleModuleTwoIso l hX hZ).hom.app M ≫
          (etaleModuleCompIso w m hX hY hZ).hom.app M) := by
  have hpaste := HodgeAtoms.Stack.etalePullbackCell_paste hX hY hZ hW
    w m l t μ θ l' h M
  rw [HodgeAtoms.Stack.etalePullbackCell_hom_app, HodgeAtoms.Stack.etalePullbackCell_hom_app,
    HodgeAtoms.Stack.etalePullbackCell_hom_app, HodgeAtoms.Stack.etalePullbackCell_hom_app] at hpaste
  dsimp only [HodgeAtoms.Stack.etalePullback] at hpaste
  unfold HodgeAtoms.dmModulePullback at hpaste
  rw [HodgeAtoms.etalePullbackTwoIso_eq, HodgeAtoms.etalePullbackTwoIso_eq,
    HodgeAtoms.etalePullbackTwoIso_eq, HodgeAtoms.etalePullbackTwoIso_eq,
    ← etaleModuleTwoIso_eq, ← etaleModuleTwoIso_eq, ← etaleModuleTwoIso_eq,
    ← etaleModuleTwoIso_eq] at hpaste
  exact hpaste

theorem nodalLineAtTest_comp_square
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (line : Mod[X]) (U : NodalSchemeChart f)
    {T W : Scheme.{u}} (p : W ⟶ T) (k : T ⟶ U.curve) :
  let μ : Cell(schemeStack W, schemeStack U.curve;
      schemeStackMap (p ≫ k), (schemeStackMap p).vcomp (schemeStackMap k)) :=
    eqToIso (schemeStackMap_comp_eq p k)
  let θ : Cell(schemeStack W, X;
      (schemeStackMap (p ≫ k)).vcomp U.toCurve,
      (schemeStackMap p).vcomp ((schemeStackMap k).vcomp U.toCurve)) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ U.toCurve ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap p) (schemeStackMap k) U.toCurve
  let C := etaleModuleTwoIso μ DM[U.curve] DM[W] ≪≫
    etaleModuleCompIso (schemeStackMap k) (schemeStackMap p) DM[U.curve] DM[T] DM[W]
  (etaleModuleCompIso U.toCurve (schemeStackMap (p ≫ k)) hX DM[U.curve] DM[W]).hom.app line ≫
      C.hom.app ((P(E[U.toCurve, hX, DM[U.curve]])).obj line) =
    ((etaleModuleTwoIso θ hX DM[W]).hom.app line ≫
      (etaleModuleCompIso ((schemeStackMap k).vcomp U.toCurve) (schemeStackMap p)
        hX DM[T] DM[W]).hom.app line) ≫
      (P(E[schemeStackMap p, DM[T], DM[W]])).map
        ((etaleModuleCompIso U.toCurve (schemeStackMap k) hX DM[U.curve] DM[T]).hom.app line) := by
  intro μ θ C
  let l : Cell(schemeStack T, X; (schemeStackMap k).vcomp U.toCurve,
      (schemeStackMap k).vcomp U.toCurve) :=
    @Iso.refl _ Pseudofunctor.StrongTrans.homCategory _
  let l' : Cell(schemeStack W, X; (schemeStackMap (p ≫ k)).vcomp U.toCurve,
      (schemeStackMap (p ≫ k)).vcomp U.toCurve) :=
    @Iso.refl _ Pseudofunctor.StrongTrans.homCategory _
  have hcoh :
      l' ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ U.toCurve ≪≫
        Pseudofunctor.StrongTrans.associator (schemeStackMap p) (schemeStackMap k) U.toCurve =
      θ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap p) l := by
    apply Iso.ext
    simp only [l, l', θ, Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerLeft_id, Category.id_comp, Category.assoc]
    congr 1
    exact (Category.comp_id
      (Pseudofunctor.StrongTrans.associator (schemeStackMap p) (schemeStackMap k) U.toCurve).hom).symm
  have hpaste := etaleModuleCell_paste
    (X := X) (Y := schemeStack U.curve) (Z := schemeStack T) (W := schemeStack W)
    hX DM[U.curve] DM[T] DM[W]
    U.toCurve (schemeStackMap k) l (schemeStackMap p) μ θ l' hcoh line
  have hl' : etaleModuleTwoIso l' hX DM[W] = Iso.refl _ :=
    etaleModuleTwoIso_refl ((schemeStackMap (p ≫ k)).vcomp U.toCurve) hX DM[W]
  have hl : etaleModuleTwoIso l hX DM[T] = Iso.refl _ :=
    etaleModuleTwoIso_refl ((schemeStackMap k).vcomp U.toCurve) hX DM[T]
  rw [hl', hl] at hpaste
  simp only [Iso.refl_hom, NatTrans.id_app, Category.id_comp] at hpaste
  simpa only [C, Iso.trans_hom, NatTrans.comp_app] using hpaste

private theorem nodalLineAtTest_comp_pullback
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (line : Mod[X]) (U : NodalSchemeChart f)
    (bU : (P(E[U.toCurve, hX, DM[U.curve]])).obj line ≅ U.etaleLine)
    {T W : Scheme.{u}} (p : W ⟶ T) (k : T ⟶ U.curve) :
    nodalLineAtTest hX line U bU (p ≫ k) ≫
        ((etaleModuleTwoIso (eqToIso (schemeStackMap_comp_eq p k)) DM[U.curve] DM[W] ≪≫
          etaleModuleCompIso (schemeStackMap k) (schemeStackMap p)
            DM[U.curve] DM[T] DM[W]).hom.app U.etaleLine) =
      (etaleModuleTwoIso
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (eqToIso (schemeStackMap_comp_eq p k)) U.toCurve ≪≫
            Pseudofunctor.StrongTrans.associator (schemeStackMap p) (schemeStackMap k) U.toCurve)
          hX DM[W]).hom.app line ≫
        (etaleModuleCompIso ((schemeStackMap k).vcomp U.toCurve) (schemeStackMap p)
          hX DM[T] DM[W]).hom.app line ≫
        (P(E[schemeStackMap p, DM[T], DM[W]])).map (nodalLineAtTest hX line U bU k) := by
  let μ : Cell(schemeStack W, schemeStack U.curve;
      schemeStackMap (p ≫ k), (schemeStackMap p).vcomp (schemeStackMap k)) :=
    eqToIso (schemeStackMap_comp_eq p k)
  let θ : Cell(schemeStack W, X;
      (schemeStackMap (p ≫ k)).vcomp U.toCurve,
      (schemeStackMap p).vcomp ((schemeStackMap k).vcomp U.toCurve)) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ U.toCurve ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap p) (schemeStackMap k) U.toCurve
  let C := etaleModuleTwoIso μ DM[U.curve] DM[W] ≪≫
    etaleModuleCompIso (schemeStackMap k) (schemeStackMap p) DM[U.curve] DM[T] DM[W]
  have hnat := C.hom.naturality bU.hom
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [nodalLineAtTest_def, nodalLineAtTest_def, Functor.map_comp, Category.assoc]
  change (etaleModuleCompIso U.toCurve (schemeStackMap (p ≫ k)) hX DM[U.curve] DM[W]).hom.app line ≫
      (P(E[schemeStackMap (p ≫ k), DM[U.curve], DM[W]])).map bU.hom ≫ C.hom.app U.etaleLine = _
  rw [hnat, ← Category.assoc]
  have hpaste' := nodalLineAtTest_comp_square hX line U p k
  dsimp only at hpaste'
  rw [hpaste', Category.assoc, Category.assoc]

private theorem nodalTestRestrictCell_paste_coh
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (U V : NodalSchemeChart f)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve))
    {W : Scheme.{u}} (p : W ⟶ T) :
    nodalTestRestrictCell U V p k_U k_V e ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (eqToIso (schemeStackMap_comp_eq p k_V)) V.toCurve ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap p) (schemeStackMap k_V) V.toCurve =
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (eqToIso (schemeStackMap_comp_eq p k_U)) U.toCurve ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap p) (schemeStackMap k_U) U.toCurve) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap p) e := by
  let μV : Cell(schemeStack W, schemeStack V.curve;
      schemeStackMap (p ≫ k_V), (schemeStackMap p).vcomp (schemeStackMap k_V)) :=
    eqToIso (schemeStackMap_comp_eq p k_V)
  rw [nodalTestRestrictCell_def]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Category.assoc]
  have hcancel :
      (Pseudofunctor.StrongTrans.associator (schemeStackMap p) (schemeStackMap k_V) V.toCurve).inv ≫
        Bicategory.whiskerRight (B := SchPseudofunctor.{u}) μV.inv V.toCurve ≫
        Bicategory.whiskerRight (B := SchPseudofunctor.{u}) μV.hom V.toCurve ≫
          (Pseudofunctor.StrongTrans.associator (schemeStackMap p) (schemeStackMap k_V) V.toCurve).hom =
        𝟙 _ := by
    have hw :
        Bicategory.whiskerRight (B := SchPseudofunctor.{u}) μV.inv V.toCurve ≫
          Bicategory.whiskerRight (B := SchPseudofunctor.{u}) μV.hom V.toCurve = 𝟙 _ := by
      simpa only [Bicategory.whiskerRightIso_inv, Bicategory.whiskerRightIso_hom] using
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μV V.toCurve).inv_hom_id
    rw [reassoc_of% hw, Iso.inv_hom_id]
  dsimp only [μV] at hcancel
  congr 1; congr 1
  rw [hcancel]
  exact Category.comp_id _

private theorem nodalLineAtTest_twoIso_comp_pullback
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (line : Mod[X]) (U V : NodalSchemeChart f)
    (bV : (P(E[V.toCurve, hX, DM[V.curve]])).obj line ≅ V.etaleLine)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve))
    {W : Scheme.{u}} (p : W ⟶ T) :
    (etaleModuleTwoIso (nodalTestRestrictCell U V p k_U k_V e) hX DM[W]).hom.app line ≫
        nodalLineAtTest hX line V bV (p ≫ k_V) ≫
        ((etaleModuleTwoIso (eqToIso (schemeStackMap_comp_eq p k_V)) DM[V.curve] DM[W] ≪≫
          etaleModuleCompIso (schemeStackMap k_V) (schemeStackMap p)
            DM[V.curve] DM[T] DM[W]).hom.app V.etaleLine) =
      (etaleModuleTwoIso
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (eqToIso (schemeStackMap_comp_eq p k_U)) U.toCurve ≪≫
            Pseudofunctor.StrongTrans.associator (schemeStackMap p) (schemeStackMap k_U) U.toCurve)
          hX DM[W]).hom.app line ≫
        (etaleModuleCompIso ((schemeStackMap k_U).vcomp U.toCurve) (schemeStackMap p)
          hX DM[T] DM[W]).hom.app line ≫
        (P(E[schemeStackMap p, DM[T], DM[W]])).map
          ((etaleModuleTwoIso e hX DM[T]).hom.app line ≫ nodalLineAtTest hX line V bV k_V) := by
  have hpaste := etaleModuleCell_paste
    (X := X) (Y := schemeStack V.curve) (Z := schemeStack T) (W := schemeStack W)
    hX DM[V.curve] DM[T] DM[W]
    V.toCurve (schemeStackMap k_V) e (schemeStackMap p)
    (eqToIso (schemeStackMap_comp_eq p k_V))
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (eqToIso (schemeStackMap_comp_eq p k_U)) U.toCurve ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap p) (schemeStackMap k_U) U.toCurve)
    (nodalTestRestrictCell U V p k_U k_V e)
    (nodalTestRestrictCell_paste_coh U V T k_U k_V e p) line
  have hnat1 := (etaleModuleTwoIso (eqToIso (schemeStackMap_comp_eq p k_V))
    DM[V.curve] DM[W]).hom.naturality bV.hom
  have hnat2 := (etaleModuleCompIso (schemeStackMap k_V) (schemeStackMap p)
    DM[V.curve] DM[T] DM[W]).hom.naturality bV.hom
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat2
  simp only [Category.assoc] at hpaste
  rw [nodalLineAtTest_def, nodalLineAtTest_def, Iso.trans_hom, NatTrans.comp_app,
    Category.assoc, reassoc_of% hnat1, hnat2, reassoc_of% hpaste]
  simp only [Functor.map_comp, Category.assoc]

theorem nodalLineAtTest_twoIso_comp_square
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (line : Mod[X]) (U V : NodalSchemeChart f)
    (bV : (P(E[V.toCurve, hX, DM[V.curve]])).obj line ≅ V.etaleLine)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve))
    {W : Scheme.{u}} (p : W ⟶ T) :
  let μU : Cell(schemeStack W, schemeStack U.curve;
      schemeStackMap (p ≫ k_U), (schemeStackMap p).vcomp (schemeStackMap k_U)) :=
    eqToIso (schemeStackMap_comp_eq p k_U)
  let μV : Cell(schemeStack W, schemeStack V.curve;
      schemeStackMap (p ≫ k_V), (schemeStackMap p).vcomp (schemeStackMap k_V)) :=
    eqToIso (schemeStackMap_comp_eq p k_V)
  let θU : Cell(schemeStack W, X;
      (schemeStackMap (p ≫ k_U)).vcomp U.toCurve,
      (schemeStackMap p).vcomp ((schemeStackMap k_U).vcomp U.toCurve)) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μU U.toCurve ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap p) (schemeStackMap k_U) U.toCurve
  let CV := etaleModuleTwoIso μV DM[V.curve] DM[W] ≪≫
    etaleModuleCompIso (schemeStackMap k_V) (schemeStackMap p) DM[V.curve] DM[T] DM[W]
  let L_iso := (etaleModuleTwoIso θU hX DM[W] ≪≫
    etaleModuleCompIso ((schemeStackMap k_U).vcomp U.toCurve) (schemeStackMap p)
      hX DM[T] DM[W]).app line
  let R_iso := CV.app V.etaleLine
  ((etaleModuleTwoIso (nodalTestRestrictCell U V p k_U k_V e) hX DM[W]).hom.app line ≫
      nodalLineAtTest hX line V bV (p ≫ k_V)) ≫ R_iso.hom =
    L_iso.hom ≫
      (P(E[schemeStackMap p, DM[T], DM[W]])).map
        ((etaleModuleTwoIso e hX DM[T]).hom.app line ≫ nodalLineAtTest hX line V bV k_V) := by
    intro μU μV θU CV L_iso R_iso
    rw [Category.assoc]
    simpa only [L_iso, R_iso, CV, Iso.app_hom, Iso.trans_hom, NatTrans.comp_app,
      Category.assoc] using
      nodalLineAtTest_twoIso_comp_pullback hX line U V bV T k_U k_V e p

/-- The same source and target comparison isomorphisms intertwine each of the two nodal transition composites on a restricted test with the pullback of the corresponding original composite. -/
theorem nodalLineAtTest_pullback_square
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (τ : NodalLineTransitions f) (line : Mod[X])
    (U V : NodalSchemeChart f)
    (bU : (P(E[U.toCurve,hX,DM[U.curve]])).obj line ≅ U.etaleLine)
    (bV : (P(E[V.toCurve,hX,DM[V.curve]])).obj line ≅ V.etaleLine)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve))
    {W : Scheme.{u}} (p : W ⟶ T) :
    ∃ (L_iso : (P(E[(schemeStackMap (p ≫ k_U)).vcomp U.toCurve,hX,DM[W]])).obj line ≅
          (P(E[schemeStackMap p,DM[T],DM[W]])).obj
            ((P(E[(schemeStackMap k_U).vcomp U.toCurve,hX,DM[T]])).obj line))
      (R_iso : (P(E[schemeStackMap (p ≫ k_V),DM[V.curve],DM[W]])).obj V.etaleLine ≅
          (P(E[schemeStackMap p,DM[T],DM[W]])).obj
            ((P(E[schemeStackMap k_V,DM[V.curve],DM[T]])).obj V.etaleLine)),
      (nodalLineAtTest hX line U bU (p ≫ k_U) ≫
          (τ.trans U V W _ _ (nodalTestRestrictCell U V p k_U k_V e)).hom) ≫ R_iso.hom =
        L_iso.hom ≫
          (P(E[schemeStackMap p, DM[T], DM[W]])).map
            (nodalLineAtTest hX line U bU k_U ≫ (τ.trans U V T k_U k_V e).hom) ∧
      ((etaleModuleTwoIso (nodalTestRestrictCell U V p k_U k_V e) hX DM[W]).hom.app line ≫
          nodalLineAtTest hX line V bV (p ≫ k_V)) ≫ R_iso.hom =
        L_iso.hom ≫
          (P(E[schemeStackMap p, DM[T], DM[W]])).map
            ((etaleModuleTwoIso e hX DM[T]).hom.app line ≫ nodalLineAtTest hX line V bV k_V) := by
  let μU : Cell(schemeStack W, schemeStack U.curve;
      schemeStackMap (p ≫ k_U), (schemeStackMap p).vcomp (schemeStackMap k_U)) :=
    eqToIso (schemeStackMap_comp_eq p k_U)
  let μV : Cell(schemeStack W, schemeStack V.curve;
      schemeStackMap (p ≫ k_V), (schemeStackMap p).vcomp (schemeStackMap k_V)) :=
    eqToIso (schemeStackMap_comp_eq p k_V)
  let θU : Cell(schemeStack W, X;
      (schemeStackMap (p ≫ k_U)).vcomp U.toCurve,
      (schemeStackMap p).vcomp ((schemeStackMap k_U).vcomp U.toCurve)) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μU U.toCurve ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap p) (schemeStackMap k_U) U.toCurve
  let CV := etaleModuleTwoIso μV DM[V.curve] DM[W] ≪≫
    etaleModuleCompIso (schemeStackMap k_V) (schemeStackMap p) DM[V.curve] DM[T] DM[W]
  let L_iso := (etaleModuleTwoIso θU hX DM[W] ≪≫
    etaleModuleCompIso ((schemeStackMap k_U).vcomp U.toCurve) (schemeStackMap p)
      hX DM[T] DM[W]).app line
  let R_iso := CV.app V.etaleLine
  have hLHS :
      (nodalLineAtTest hX line U bU (p ≫ k_U) ≫
          (τ.trans U V W _ _ (nodalTestRestrictCell U V p k_U k_V e)).hom) ≫ R_iso.hom =
        L_iso.hom ≫
          (P(E[schemeStackMap p, DM[T], DM[W]])).map
            (nodalLineAtTest hX line U bU k_U ≫ (τ.trans U V T k_U k_V e).hom) := by
    rw [Category.assoc, nodalTestRestrictCell_def, τ.naturality U V p k_U k_V e]
    change nodalLineAtTest hX line U bU (p ≫ k_U) ≫
        (((etaleModuleTwoIso μU DM[U.curve] DM[W] ≪≫
            etaleModuleCompIso (schemeStackMap k_U) (schemeStackMap p)
              DM[U.curve] DM[T] DM[W]).hom.app U.etaleLine) ≫
          (P(E[schemeStackMap p, DM[T], DM[W]])).map (τ.trans U V T k_U k_V e).hom ≫
          R_iso.inv) ≫ R_iso.hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Category.assoc]
    rw [nodalLineAtTest_comp_pullback hX line U bU p k_U, Functor.map_comp]
    simp only [L_iso, Iso.app_hom, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
    rfl
  have hRHS :
      ((etaleModuleTwoIso (nodalTestRestrictCell U V p k_U k_V e) hX DM[W]).hom.app line ≫
          nodalLineAtTest hX line V bV (p ≫ k_V)) ≫ R_iso.hom =
        L_iso.hom ≫
          (P(E[schemeStackMap p, DM[T], DM[W]])).map
            ((etaleModuleTwoIso e hX DM[T]).hom.app line ≫ nodalLineAtTest hX line V bV k_V) :=
    nodalLineAtTest_twoIso_comp_square hX line U V bV T k_U k_V e p
  exact ⟨L_iso, R_iso, hLHS, hRHS⟩

/-- For nodal line transitions and two chart comparisons, compatibility after restricting a test pair along any scheme map is equivalent to equality of the pullbacks of the two original composites. -/
theorem nodalLineAtTest_compat_pullback
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (τ : NodalLineTransitions f) (line : Mod[X])
    (U V : NodalSchemeChart f)
    (bU : (P(E[U.toCurve,hX,DM[U.curve]])).obj line ≅ U.etaleLine)
    (bV : (P(E[V.toCurve,hX,DM[V.curve]])).obj line ≅ V.etaleLine)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve))
    {W : Scheme.{u}} (p : W ⟶ T) :
    (P(E[schemeStackMap p,DM[T],DM[W]])).map
        (nodalLineAtTest hX line U bU k_U ≫ (τ.trans U V T k_U k_V e).hom) =
      (P(E[schemeStackMap p,DM[T],DM[W]])).map
        ((etaleModuleTwoIso e hX DM[T]).hom.app line ≫ nodalLineAtTest hX line V bV k_V) ↔
    nodalLineAtTest hX line U bU (p ≫ k_U) ≫
        (τ.trans U V W _ _ (nodalTestRestrictCell U V p k_U k_V e)).hom =
      (etaleModuleTwoIso (nodalTestRestrictCell U V p k_U k_V e) hX DM[W]).hom.app line ≫
        nodalLineAtTest hX line V bV (p ≫ k_V) := by
  obtain ⟨L_iso, R_iso, hLHS, hRHS⟩ :=
    nodalLineAtTest_pullback_square hX τ line U V bU bV T k_U k_V e p
  constructor
  · intro h
    apply (cancel_mono R_iso.hom).mp
    rw [hLHS, hRHS, h]
  · intro h
    apply (cancel_epi L_iso.hom).mp
    rw [← hLHS, ← hRHS, h]

end HodgeAtoms
