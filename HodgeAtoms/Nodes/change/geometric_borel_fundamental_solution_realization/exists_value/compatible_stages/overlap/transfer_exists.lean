module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.transfer
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.cartesian
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

variable (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
  [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
  {r : ℕ} (ρ : GTor(r) ⟶ T) {v d : ℤ} (a c : EdidinGrahamStablePair (K := ℂ) r v d)
  (O : StablePairOverlap a c)
  (Ya : Over a.pair.quotient.left) (Yc : Over c.pair.quotient.left)


/-- Two associated bundles with the same fibre become isomorphic after pullback to the overlap of
the two stable pairs, compatibly with their quotient charts. -/
theorem exists_isOverlapBundleTransfer
    (yra : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map a.pair.quotient.hom).obj Ya)))
    (yrc : StackOver.Hom (c.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map c.pair.quotient.hom).obj Yc)))
    (hya : ∀ V, ((yra.left.app V).toFunctor).IsEquivalence)
    (hyc : ∀ V, ((yrc.left.app V).toFunctor).IsEquivalence)
    (hba : yra.left.vcomp (schemeStackMap Ya.hom) = (StackOver.twoFibreProductSnd (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action) a.classifying).left)
    (hbc : yrc.left.vcomp (schemeStackMap Yc.hom) = (StackOver.twoFibreProductSnd (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action) c.classifying).left) :
    ∃ ψ : pullback Ya.hom O.fst.left ≅ pullback Yc.hom O.snd.left,
      IsOverlapBundleTransfer X T ρ a c O Ya Yc yra yrc ψ := by
  have mkCart : ∀ {K₀ M₀ : StackInGroupoids.{0}} {Y₀ B₀ W₀ : Scheme.{0}}
      {pM : StackInGroupoids.Hom M₀ (schemeStack B₀)}
      {fM : StackInGroupoids.Hom K₀ M₀}
      {fW : StackInGroupoids.Hom K₀ (schemeStack W₀)}
      {yr : StackInGroupoids.Hom M₀ (schemeStack Y₀)}
      {hY : Y₀ ⟶ B₀} {hW : W₀ ⟶ B₀},
      IsTwoCartesian fM fW pM (schemeStackMap hW) →
      (∀ V, ((yr.app V).toFunctor).IsEquivalence) →
      yr.vcomp (schemeStackMap hY) = pM →
      IsTwoCartesian (fM.vcomp yr) fW (schemeStackMap hY) (schemeStackMap hW) := by
    intro K₀ M₀ Y₀ B₀ W₀ pM fM fW yr hY hW hSq hyr hb
    have hyrF : yr.IsFiberwiseEquiv :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff yr).2 fun V => hyr ⟨op V⟩
    let idB : StackInGroupoids.Hom (schemeStack B₀) (schemeStack B₀) :=
      𝟙 (schemeStack B₀).toSchPseudofunctor
    have hRight : IsTwoCartesian yr pM (schemeStackMap hY) idB := by
      let θ : Iso (C := (M₀.toSchPseudofunctor ⟶ (schemeStack B₀).toSchPseudofunctor))
          (yr.vcomp (schemeStackMap hY)) (pM.vcomp idB) :=
        eqToIso hb ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) pM).symm
      refine isTwoCartesian_of_isFiberwiseEquiv hyrF
        (StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack B₀)) θ.hom.as ?_
      intro V
      rw [← Pseudofunctor.StrongTrans.isoApp_hom]
      infer_instance
    exact isTwoCartesian_of_iso_bottom
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (schemeStackMap hW))
      (isTwoCartesian_paste_left hRight hSq rfl rfl)
  have hpt : ∀ {A₀ B₀ : Scheme.{0}} (f : A₀ ⟶ B₀) (V : Scheme.{0})
      (x : (schemeStack A₀).toSchPseudofunctor.obj ⟨op V⟩),
      (((schemeStackMap f).app ⟨op V⟩).toFunctor.obj x).down.as = x.down.as ≫ f := by
    intro A₀ B₀ f V x
    rw [HodgeAtoms.schemeStackMap_def]
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj (yoneda.map f) x
  let q := stackActionQuotientForget GTor(r)
    (schemeActionEquivariantChowStack T X.over ρ).stack
    (schemeActionEquivariantChowStack T X.over ρ).action
  let K : StackInGroupoids.{0} := (a.common c q).X
  let Pa : Scheme.{0} := pullback Ya.hom O.fst.left
  let Pc : Scheme.{0} := pullback Yc.hom O.snd.left
  let fw : StackInGroupoids.Hom K (schemeStack O.W.left) :=
    (a.commonToOverlap c q).left.vcomp O.chart.left
  let fa : StackInGroupoids.Hom K (schemeStack Ya.left) :=
    (a.commonFst c q).left.vcomp yra.left
  let fc : StackInGroupoids.Hom K (schemeStack Yc.left) :=
    (a.commonSnd c q).left.vcomp yrc.left
  have hCartA : IsTwoCartesian fa fw (schemeStackMap Ya.hom) (schemeStackMap O.fst.left) :=
    mkCart (commonFst_commonToOverlap_isTwoCartesian a c O q) hya hba
  have hCartC : IsTwoCartesian fc fw (schemeStackMap Yc.hom) (schemeStackMap O.snd.left) :=
    mkCart (commonSnd_commonToOverlap_isTwoCartesian a c O q) hyc hbc
  have hPullA : IsTwoCartesian
      (schemeStackMap (pullback.fst Ya.hom O.fst.left))
      (schemeStackMap (pullback.snd Ya.hom O.fst.left))
      (schemeStackMap Ya.hom) (schemeStackMap O.fst.left) :=
    schemePullbackIsTwoCartesian (IsPullback.of_hasPullback Ya.hom O.fst.left)
  have hPullC : IsTwoCartesian
      (schemeStackMap (pullback.fst Yc.hom O.snd.left))
      (schemeStackMap (pullback.snd Yc.hom O.snd.left))
      (schemeStackMap Yc.hom) (schemeStackMap O.snd.left) :=
    schemePullbackIsTwoCartesian (IsPullback.of_hasPullback Yc.hom O.snd.left)
  obtain ⟨ea, hea, ⟨ia, -⟩, ⟨ja, -⟩⟩ := exists_apex_equivalence_both_edges hCartA hPullA
  obtain ⟨ec, hec, ⟨ic, -⟩, ⟨jc, -⟩⟩ := exists_apex_equivalence_both_edges hCartC hPullC
  have hea_snd : ∀ (V : Scheme.{0}) (y : K.toSchPseudofunctor.obj ⟨op V⟩),
      ((ea.app ⟨op V⟩).toFunctor.obj y).down.as ≫ pullback.snd Ya.hom O.fst.left =
        ((fw.app ⟨op V⟩).toFunctor.obj y).down.as := by
    intro V y
    have h := Pseudofunctor.ofPresheaf.eq_of_hom ((ia.app ⟨op V⟩).toNatTrans.app y)
    exact (hpt (pullback.snd Ya.hom O.fst.left) V ((ea.app ⟨op V⟩).toFunctor.obj y)).symm.trans h
  have hea_fst : ∀ (V : Scheme.{0}) (y : K.toSchPseudofunctor.obj ⟨op V⟩),
      ((ea.app ⟨op V⟩).toFunctor.obj y).down.as ≫ pullback.fst Ya.hom O.fst.left =
        ((fa.app ⟨op V⟩).toFunctor.obj y).down.as := by
    intro V y
    have h := Pseudofunctor.ofPresheaf.eq_of_hom ((ja.app ⟨op V⟩).toNatTrans.app y)
    exact (hpt (pullback.fst Ya.hom O.fst.left) V ((ea.app ⟨op V⟩).toFunctor.obj y)).symm.trans h
  have hec_snd : ∀ (V : Scheme.{0}) (y : K.toSchPseudofunctor.obj ⟨op V⟩),
      ((ec.app ⟨op V⟩).toFunctor.obj y).down.as ≫ pullback.snd Yc.hom O.snd.left =
        ((fw.app ⟨op V⟩).toFunctor.obj y).down.as := by
    intro V y
    have h := Pseudofunctor.ofPresheaf.eq_of_hom ((ic.app ⟨op V⟩).toNatTrans.app y)
    exact (hpt (pullback.snd Yc.hom O.snd.left) V ((ec.app ⟨op V⟩).toFunctor.obj y)).symm.trans h
  have hec_fst : ∀ (V : Scheme.{0}) (y : K.toSchPseudofunctor.obj ⟨op V⟩),
      ((ec.app ⟨op V⟩).toFunctor.obj y).down.as ≫ pullback.fst Yc.hom O.snd.left =
        ((fc.app ⟨op V⟩).toFunctor.obj y).down.as := by
    intro V y
    have h := Pseudofunctor.ofPresheaf.eq_of_hom ((jc.app ⟨op V⟩).toNatTrans.app y)
    exact (hpt (pullback.fst Yc.hom O.snd.left) V ((ec.app ⟨op V⟩).toFunctor.obj y)).symm.trans h
  let eaL : K.toSchPseudofunctor ⟶ (schemeStack Pa).toSchPseudofunctor := ea
  let ecL : K.toSchPseudofunctor ⟶ (schemeStack Pc).toSchPseudofunctor := ec
  have : ∀ U, (eaL.app U).toFunctor.IsEquivalence := fun U => hea U.as
  have : ∀ U, (ecL.app U).toFunctor.IsEquivalence := fun U => hec U.as
  let Ea := eaL.equivalenceOfIsEquivalence
  let Ec := ecL.equivalenceOfIsEquivalence
  let φ : (schemeStack Pa).toSchPseudofunctor ⟶ (schemeStack Pc).toSchPseudofunctor :=
    Ea.inv ≫ ecL
  let φ' : (schemeStack Pc).toSchPseudofunctor ⟶ (schemeStack Pa).toSchPseudofunctor :=
    Ec.inv ≫ eaL
  let ψhom : Pa ⟶ Pc := yoneda.preimage (homOfStrongTrans φ)
  let ψinv : Pc ⟶ Pa := yoneda.preimage (homOfStrongTrans φ')
  have hφφ' : Iso (C := ((schemeStack Pa).toSchPseudofunctor ⟶ (schemeStack Pa).toSchPseudofunctor))
      (φ ≫ φ') (𝟙 (schemeStack Pa).toSchPseudofunctor) :=
    Bicategory.associator Ea.inv ecL (Ec.inv ≫ eaL) ≪≫
      Bicategory.whiskerLeftIso Ea.inv
        ((Bicategory.associator ecL Ec.inv eaL).symm ≪≫
          Bicategory.whiskerRightIso Ec.unit.symm eaL ≪≫
          Bicategory.leftUnitor eaL) ≪≫
      Ea.counit
  have hφ'φ : Iso (C := ((schemeStack Pc).toSchPseudofunctor ⟶ (schemeStack Pc).toSchPseudofunctor))
      (φ' ≫ φ) (𝟙 (schemeStack Pc).toSchPseudofunctor) :=
    Bicategory.associator Ec.inv eaL (Ea.inv ≫ ecL) ≪≫
      Bicategory.whiskerLeftIso Ec.inv
        ((Bicategory.associator eaL Ea.inv ecL).symm ≪≫
          Bicategory.whiskerRightIso Ea.unit.symm ecL ≪≫
          Bicategory.leftUnitor ecL) ≪≫
      Ec.counit
  have hhom_inv : ψhom ≫ ψinv = 𝟙 Pa := by
    apply yoneda.map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, yoneda.map_preimage,
      yoneda.map_preimage, ← homOfStrongTrans_functorial.2.1 φ φ',
      homOfStrongTrans_functorial.2.2 hφφ']
    exact homOfStrongTrans_functorial.1 (yoneda.obj Pa)
  have hinv_hom : ψinv ≫ ψhom = 𝟙 Pc := by
    apply yoneda.map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, yoneda.map_preimage,
      yoneda.map_preimage, ← homOfStrongTrans_functorial.2.1 φ' φ,
      homOfStrongTrans_functorial.2.2 hφ'φ]
    exact homOfStrongTrans_functorial.1 (yoneda.obj Pc)
  let ψ : Pa ≅ Pc := ⟨ψhom, ψinv, hhom_inv, hinv_hom⟩
  have hact : ∀ (V : Scheme.{0}) (y : K.toSchPseudofunctor.obj ⟨op V⟩),
      ((ea.app ⟨op V⟩).toFunctor.obj y).down.as ≫ ψhom =
        ((ec.app ⟨op V⟩).toFunctor.obj y).down.as := by
    intro V y
    have h1 : ((ea.app ⟨op V⟩).toFunctor.obj y).down.as ≫ ψhom =
        (homOfStrongTrans φ).app (op V) ((ea.app ⟨op V⟩).toFunctor.obj y).down.as := by
      change (yoneda.map ψhom).app (op V) _ = _
      rw [yoneda.map_preimage]
    rw [h1, homOfStrongTrans_app]
    have h2 : (⟨⟨((ea.app ⟨op V⟩).toFunctor.obj y).down.as⟩⟩ :
        (schemeStack Pa).toSchPseudofunctor.obj ⟨op V⟩) = (ea.app ⟨op V⟩).toFunctor.obj y := by
      rcases (ea.app ⟨op V⟩).toFunctor.obj y with ⟨⟨p⟩⟩
      rfl
    rw [h2]
    change Pseudofunctor.ofPresheaf.objEquiv (op V)
        ((ecL.app ⟨op V⟩).toFunctor.obj ((Ea.inv.app ⟨op V⟩).toFunctor.obj
          ((eaL.app ⟨op V⟩).toFunctor.obj y))) =
      Pseudofunctor.ofPresheaf.objEquiv (op V) ((ecL.app ⟨op V⟩).toFunctor.obj y)
    exact (Pseudofunctor.ofPresheaf.eq_of_hom
      ((ecL.app ⟨op V⟩).toFunctor.map
        ((Ea.unit.hom.as.app ⟨op V⟩).toNatTrans.app y))).symm
  refine ⟨ψ, isOverlapBundleTransfer_iff.2 ⟨?_, ?_⟩⟩
  · have : (ea.app ⟨op Pa⟩).toFunctor.IsEquivalence := hea (op Pa)
    let y₀ : K.toSchPseudofunctor.obj ⟨op Pa⟩ :=
      (ea.app ⟨op Pa⟩).toFunctor.objPreimage
        (⟨⟨𝟙 Pa⟩⟩ : (schemeStack Pa).toSchPseudofunctor.obj ⟨op Pa⟩)
    have hy₀ : ((ea.app ⟨op Pa⟩).toFunctor.obj y₀).down.as = 𝟙 Pa :=
      Pseudofunctor.ofPresheaf.eq_of_hom
        ((ea.app ⟨op Pa⟩).toFunctor.objObjPreimageIso
          (⟨⟨𝟙 Pa⟩⟩ : (schemeStack Pa).toSchPseudofunctor.obj ⟨op Pa⟩)).hom
    calc ψ.hom ≫ pullback.snd Yc.hom O.snd.left
        = (𝟙 Pa ≫ ψhom) ≫ pullback.snd Yc.hom O.snd.left := by rw [Category.id_comp]
      _ = (((ea.app ⟨op Pa⟩).toFunctor.obj y₀).down.as ≫ ψhom) ≫ pullback.snd Yc.hom O.snd.left := by
          rw [hy₀]
      _ = ((ec.app ⟨op Pa⟩).toFunctor.obj y₀).down.as ≫ pullback.snd Yc.hom O.snd.left := by
          rw [hact Pa y₀]
      _ = ((fw.app ⟨op Pa⟩).toFunctor.obj y₀).down.as := hec_snd Pa y₀
      _ = ((ea.app ⟨op Pa⟩).toFunctor.obj y₀).down.as ≫ pullback.snd Ya.hom O.fst.left :=
          (hea_snd Pa y₀).symm
      _ = 𝟙 Pa ≫ pullback.snd Ya.hom O.fst.left := by rw [hy₀]
      _ = pullback.snd Ya.hom O.fst.left := Category.id_comp _
  · intro V y p hp1 hp2
    have hp : p = ((ea.app ⟨op V⟩).toFunctor.obj y).down.as :=
      pullback.hom_ext (hp1.trans (hea_fst V y).symm) (hp2.trans (hea_snd V y).symm)
    rw [hp, ← Category.assoc]
    exact (congrArg (· ≫ pullback.fst Yc.hom O.snd.left) (hact V y)).trans (hec_fst V y)

end HodgeAtoms.Stack
