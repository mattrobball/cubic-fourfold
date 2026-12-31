module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.presentationCechMap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import StacksFrontier.AlgebraicGeometry.Spaces.AffineBaseChangeLocal

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- **The levels of the Čech nerve of a product.** If `B = D ×_S Y` and the atlas of `B` is the fibre
product of the atlases of `D` and `Y` over that of `S`, then each level of the Čech nerve of `B` is the
fibre product of the levels of the Čech nerves of `D` and `Y` over that of `S`. -/
theorem productCech_level_isPullback {S Y : Scheme.{0}} {B D : StackInGroupoids.{0}}
    (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D) (hS : IsAlgebraicStack (schemeStack S))
    {y : Y ⟶ S} {d : StackInGroupoids.Hom D (schemeStack S)} {π : StackInGroupoids.Hom B D}
    {v : StackInGroupoids.Hom B (schemeStack Y)} (_ : IsTwoCartesian v π (schemeStackMap y) d)
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    (aD : SmoothAtlas D.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (m : aB.U ⟶ A.source.U) (em : SchemeMap m ≫ A.source.map ≅ aB.map ≫ v)
    (k : aB.U ⟶ aD.U) (ek : SchemeMap k ≫ aD.map ≅ aB.map ≫ π)
    (l : aD.U ⟶ A.base.U) (el : SchemeMap l ≫ A.base.map ≅ aD.map ≫ d)
    (_ : IsPullback m k A.chartMap l) :
    let f := presentationCechMap (SDM Y) hS A
    let fπ := smoothAtlasCechMap π hB hD aD aB k ek
    let c := smoothAtlasCechMap v hB (SDM Y).isAlgebraicStack A.source aB m em
    let c₀ := smoothAtlasCechMap d hD hS A.base aD l el
    c ≫ f = fπ ≫ c₀ → ∀ n : SemiSimplexCategoryᵒᵖ,
      IsPullback (c.app n).hom (fπ.app n).hom (f.app n).hom (c₀.app n).hom := by
  have hcart : IsTwoCartesian v π (schemeStackMap y) d := by assumption
  have hpb : IsPullback m k A.chartMap l := by assumption
  dsimp only
  intro hc n
  let f := presentationCechMap (SDM Y) hS A
  let fπ := smoothAtlasCechMap π hB hD aD aB k ek
  let c := smoothAtlasCechMap v hB (SDM Y).isAlgebraicStack A.source aB m em
  let c₀ := smoothAtlasCechMap d hD hS A.base aD l el
  have hc' : c ≫ f = fπ ≫ c₀ := hc
  show IsPullback (c.app n).hom (fπ.app n).hom (f.app n).hom (c₀.app n).hom
  let cellV : v ≫ 𝟙 (schemeStack Y).toSchPseudofunctor ≅ 𝟙 B.toSchPseudofunctor ≫ v :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) v).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) v).symm
  let cellY : schemeStackMap y ≫ 𝟙 (schemeStack S).toSchPseudofunctor ≅
      𝟙 (schemeStack Y).toSchPseudofunctor ≫ schemeStackMap y :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (schemeStackMap y)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (schemeStackMap y)).symm
  let cellPi : π ≫ 𝟙 D.toSchPseudofunctor ≅ 𝟙 B.toSchPseudofunctor ≫ π :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) π).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) π).symm
  let cellD : d ≫ 𝟙 (schemeStack S).toSchPseudofunctor ≅
      𝟙 D.toSchPseudofunctor ≫ d :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) d).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) d).symm
  obtain ⟨_, vc⟩ :=
    relativeCechSquareSourceMap_hasPoints (SDM Y).isAlgebraicStack hB
      (𝟙 (schemeStack Y).toSchPseudofunctor) (𝟙 B.toSchPseudofunctor)
      (stackIdentity_isRepresentable (schemeStack Y)) (stackIdentity_isRepresentable B)
      v v cellV A.source aB m em
  obtain ⟨_, vf⟩ :=
    relativeCechSquareSourceMap_hasPoints hS (SDM Y).isAlgebraicStack
      (𝟙 (schemeStack S).toSchPseudofunctor)
      (𝟙 (schemeStack Y).toSchPseudofunctor)
      (stackIdentity_isRepresentable (schemeStack S))
      (stackIdentity_isRepresentable (schemeStack Y))
      (schemeStackMap y) (schemeStackMap y) cellY A.base A.source A.chartMap A.chartComm
  obtain ⟨_, vfπ⟩ :=
    relativeCechSquareSourceMap_hasPoints hD hB
      (𝟙 D.toSchPseudofunctor) (𝟙 B.toSchPseudofunctor)
      (stackIdentity_isRepresentable D) (stackIdentity_isRepresentable B)
      π π cellPi aD aB k ek
  obtain ⟨_, vc₀⟩ :=
    relativeCechSquareSourceMap_hasPoints hS hD
      (𝟙 (schemeStack S).toSchPseudofunctor)
      (𝟙 D.toSchPseudofunctor)
      (stackIdentity_isRepresentable (schemeStack S))
      (stackIdentity_isRepresentable D)
      d d cellD A.base aD l el
  rw [relativeCechSquareHasPoints_iff] at vc vf vfπ vc₀
  have hw : (c.app n).hom ≫ (f.app n).hom = (fπ.app n).hom ≫ (c₀.app n).hom := by
    have h := congrArg (fun mm => (mm.app n).hom) hc'
    simpa using h
  refine Stacks.CategoryTheory.isPullback_of_existsUnique_app hw ?_
  intro V yPt dPt heq
  let J := Fin (n.unop.len + 1)
  let MS := (relativeCechAlgebraicSpaceModels hS
    (𝟙 (schemeStack S).toSchPseudofunctor)
    (stackIdentity_isRepresentable (schemeStack S)) A.base n).1.2
  let MX := (relativeCechAlgebraicSpaceModels (SDM Y).isAlgebraicStack
    (𝟙 (schemeStack Y).toSchPseudofunctor)
    (stackIdentity_isRepresentable (schemeStack Y)) A.source n).1.2
  let MD := (relativeCechAlgebraicSpaceModels hD (𝟙 D.toSchPseudofunctor)
    (stackIdentity_isRepresentable D) aD n).1.2
  let MB := (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
    (stackIdentity_isRepresentable B) aB n).1.2
  let MBA := (relativeCechAlgebraicSpaceModels hB (𝟙 B.toSchPseudofunctor)
    (stackIdentity_isRepresentable B) aB n).1.1
  have mapPoint : ∀ {F G F' G' H H' : SchPseudofunctor.{0}}
      {φ : F ⟶ G} {φ' : F' ⟶ G'} {ψ : G' ⟶ G} {ψ' : F' ⟶ F}
      {t : H ⟶ G} {t' : H' ⟶ G'} {b : H' ⟶ H}
      (comm : ψ' ≫ φ ≅ φ' ≫ ψ) (eb : b ≫ t ≅ t' ≫ ψ)
      {y₁ y₂ : (relativeCechLevel.{1, 0, 0, 1} J φ' t').obj ⟨V⟩}
      (α : y₁ ≅ y₂),
      relativeCechSquarePoint.{1, 0, 0, 1} comm eb J ⟨V⟩ y₁ ≅
        relativeCechSquarePoint.{1, 0, 0, 1} comm eb J ⟨V⟩ y₂ := by
    intro F G F' G' H H' φ φ' ψ ψ' t t' b comm eb y₁ y₂ α
    rw [relativeCechSquarePoint_eq, relativeCechSquarePoint_eq]
    let αL : y₁.fst ≅ y₂.fst :=
      ⟨α.hom.fst, α.inv.fst, congrArg CategoricalPullback.Hom.fst α.hom_inv_id,
        congrArg CategoricalPullback.Hom.fst α.inv_hom_id⟩
    let αR : y₁.snd ≅ y₂.snd :=
      ⟨α.hom.snd, α.inv.snd, congrArg CategoricalPullback.Hom.snd α.hom_inv_id,
        congrArg CategoricalPullback.Hom.snd α.inv_hom_id⟩
    refine CategoricalPullback.mkIso ((ψ'.app ⟨V⟩).toFunctor.mapIso αL)
      ⟨fun i => (b.app ⟨V⟩).toFunctor.map (αR.hom i),
       fun i => (b.app ⟨V⟩).toFunctor.map (αR.inv i),
       funext fun i => by
         change (b.app ⟨V⟩).toFunctor.map (αR.hom i) ≫ (b.app ⟨V⟩).toFunctor.map (αR.inv i) = 𝟙 _
         rw [← Functor.map_comp]
         exact (congrArg _ (congrFun αR.hom_inv_id i)).trans ((b.app ⟨V⟩).toFunctor.map_id _),
       funext fun i => by
         change (b.app ⟨V⟩).toFunctor.map (αR.inv i) ≫ (b.app ⟨V⟩).toFunctor.map (αR.hom i) = 𝟙 _
         rw [← Functor.map_comp]
         exact (congrArg _ (congrFun αR.inv_hom_id i)).trans ((b.app ⟨V⟩).toFunctor.map_id _)⟩ ?_
    funext i
    let cW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨V⟩)
    let eW := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eb ⟨V⟩)
    have hnatC := cW.hom.naturality α.hom.fst
    have hnatE := eW.inv.naturality (α.hom.snd i)
    have hwα : (φ'.app ⟨V⟩).toFunctor.map α.hom.fst ≫ y₂.iso.hom i =
        y₁.iso.hom i ≫ (t'.app ⟨V⟩).toFunctor.map (α.hom.snd i) := congrFun α.hom.w i
    dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    change (φ.app ⟨V⟩).toFunctor.map ((ψ'.app ⟨V⟩).toFunctor.map α.hom.fst) ≫
        (cW.hom.app y₂.fst ≫ (ψ.app ⟨V⟩).toFunctor.map (y₂.iso.hom i) ≫ eW.inv.app (y₂.snd i)) =
      (cW.hom.app y₁.fst ≫ (ψ.app ⟨V⟩).toFunctor.map (y₁.iso.hom i) ≫ eW.inv.app (y₁.snd i)) ≫
        (t.app ⟨V⟩).toFunctor.map ((b.app ⟨V⟩).toFunctor.map (α.hom.snd i))
    rw [← Category.assoc]
    erw [hnatC]
    rw [Category.assoc, Category.assoc]
    apply congrArg (cW.hom.app y₁.fst ≫ ·)
    rw [← Category.assoc]
    change ((ψ.app ⟨V⟩).toFunctor.map ((φ'.app ⟨V⟩).toFunctor.map α.hom.fst) ≫
        (ψ.app ⟨V⟩).toFunctor.map (y₂.iso.hom i)) ≫ eW.inv.app (y₂.snd i) =
      ((ψ.app ⟨V⟩).toFunctor.map (y₁.iso.hom i) ≫ eW.inv.app (y₁.snd i)) ≫
        (t.app ⟨V⟩).toFunctor.map ((b.app ⟨V⟩).toFunctor.map (α.hom.snd i))
    rw [← Functor.map_comp, hwα, Functor.map_comp, Category.assoc]
    erw [hnatE]
    rw [Category.assoc]
    rfl
  let Zy := (MX.inv.app ⟨V⟩).toFunctor.obj ⟨⟨yPt⟩⟩
  let Zd := (MD.inv.app ⟨V⟩).toFunctor.obj ⟨⟨dPt⟩⟩
  have eqOfSchemeHom : ∀ {T : Scheme.{0}} {a : ↥((schemeStack T).toSchPseudofunctor.obj ⟨V⟩)}
      {b : ↥((schemeStack T).toSchPseudofunctor.obj ⟨V⟩)}, (a ⟶ b) → a = b :=
    fun {T a b} f => ULift.ext (Discrete.ext (Discrete.eq_of_hom f))
  have eqOfYonedaHom : ∀ {U : Scheme.{0}}
      {a : ↥((Pseudofunctor.ofPresheaf (yoneda.obj U)).obj ⟨V⟩)}
      {b : ↥((Pseudofunctor.ofPresheaf (yoneda.obj U)).obj ⟨V⟩)},
      (a ⟶ b) → a.down.as = b.down.as :=
    fun {U a b} f => Discrete.eq_of_hom f
  let ZyIso : ∀ i, Zy.fst ≅ (A.source.map.app ⟨V⟩).toFunctor.obj (Zy.snd i) :=
    fun i => ⟨Zy.iso.hom i, Zy.iso.inv i, congrFun Zy.iso.hom_inv_id i,
      congrFun Zy.iso.inv_hom_id i⟩
  let ZdIso : ∀ i, Zd.fst ≅ (aD.map.app ⟨V⟩).toFunctor.obj (Zd.snd i) :=
    fun i => ⟨Zd.iso.hom i, Zd.iso.inv i, congrFun Zd.iso.hom_inv_id i,
      congrFun Zd.iso.inv_hom_id i⟩
  let hfIso : (MS.inv.app ⟨V⟩).toFunctor.obj ⟨⟨(f.app n).hom.app V yPt⟩⟩ ≅
      relativeCechSquarePoint.{1, 0, 0, 1} cellY A.chartComm J ⟨V⟩ Zy :=
    ((vf n V).1 yPt).some
  let hc₀Iso : (MS.inv.app ⟨V⟩).toFunctor.obj ⟨⟨(c₀.app n).hom.app V dPt⟩⟩ ≅
      relativeCechSquarePoint.{1, 0, 0, 1} cellD el J ⟨V⟩ Zd :=
    ((vc₀ n V).1 dPt).some
  let αS : relativeCechSquarePoint.{1, 0, 0, 1} cellY A.chartComm J ⟨V⟩ Zy ≅
      relativeCechSquarePoint.{1, 0, 0, 1} cellD el J ⟨V⟩ Zd :=
    hfIso.symm ≪≫ eqToIso (congrArg (fun p => (MS.inv.app ⟨V⟩).toFunctor.obj ⟨⟨p⟩⟩) heq) ≪≫
      hc₀Iso
  rw [relativeCechSquarePoint_eq, relativeCechSquarePoint_eq] at αS
  have eq1 : ((schemeStackMap y).app ⟨V⟩).toFunctor.obj Zy.fst =
      (d.app ⟨V⟩).toFunctor.obj Zd.fst :=
    eqOfSchemeHom αS.hom.fst
  have eq2 : ∀ i, (Zy.snd i).down.as ≫ A.chartMap = (Zd.snd i).down.as ≫ l :=
    fun i => eqOfYonedaHom (αS.hom.snd i)
  let uB : ∀ _ : J, (V.unop ⟶ aB.U) :=
    fun i => hpb.lift ((Zy.snd i).down.as) ((Zd.snd i).down.as) (eq2 i)
  have huBm : ∀ i, uB i ≫ m = (Zy.snd i).down.as := fun i => hpb.lift_fst _ _ _
  have huBk : ∀ i, uB i ≫ k = (Zd.snd i).down.as := fun i => hpb.lift_snd _ _ _
  have hcellPi : ∀ x : B.toSchPseudofunctor.obj ⟨V⟩,
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellPi ⟨V⟩)).hom.app x = 𝟙 _ := by
    intro x
    have hrho : (((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) π).hom.as.app ⟨V⟩).toNatTrans.app x)
        = 𝟙 _ := rfl
    have hlam : (((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) π).inv.as.app ⟨V⟩).toNatTrans.app x)
        = 𝟙 _ := rfl
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    change ((((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) π).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) π).symm).hom.as.app ⟨V⟩).toNatTrans.app x)
      = 𝟙 _
    rw [Iso.trans_hom, Iso.symm_hom]
    change (((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) π).hom.as.app ⟨V⟩).toNatTrans.app x) ≫
      (((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) π).inv.as.app ⟨V⟩).toNatTrans.app x) = 𝟙 _
    rw [hrho, hlam, Category.comp_id]
  obtain ⟨cell, hE⟩ := hcart.exists_lift_isEquivalence
  set L := ((TauCeti.Stack.twoFiberProduct.lift (schemeStackMap y) d v π cell).app ⟨V⟩).toFunctor with hLdef
  haveI : L.IsEquivalence := hE V
  haveI : L.EssSurj := Functor.IsEquivalence.essSurj
  let eS : ((schemeStackMap y).app ⟨V⟩).toFunctor.obj Zy.fst ≅
      (d.app ⟨V⟩).toFunctor.obj Zd.fst := eqToIso eq1
  let bW := L.objPreimage ⟨Zy.fst, Zd.fst, eS⟩
  let isoL : L.obj bW ≅ ⟨Zy.fst, Zd.fst, eS⟩ := L.objObjPreimageIso _
  let βv : (v.app ⟨V⟩).toFunctor.obj bW ≅ Zy.fst :=
    ⟨isoL.hom.fst, isoL.inv.fst, congrArg CategoricalPullback.Hom.fst isoL.hom_inv_id,
      congrArg CategoricalPullback.Hom.fst isoL.inv_hom_id⟩
  let βπ : (π.app ⟨V⟩).toFunctor.obj bW ≅ Zd.fst :=
    ⟨isoL.hom.snd, isoL.inv.snd, congrArg CategoricalPullback.Hom.snd isoL.hom_inv_id,
      congrArg CategoricalPullback.Hom.snd isoL.inv_hom_id⟩
  have hmEq : ∀ i, ((SchemeMap m).app ⟨V⟩).toFunctor.obj ⟨⟨uB i⟩⟩ = Zy.snd i :=
    fun i => ULift.ext (Discrete.ext (huBm i))
  have hkEq : ∀ i, ((SchemeMap k).app ⟨V⟩).toFunctor.obj ⟨⟨uB i⟩⟩ = Zd.snd i :=
    fun i => ULift.ext (Discrete.ext (huBk i))
  let isoV : ∀ i, (v.app ⟨V⟩).toFunctor.obj ((aB.map.app ⟨V⟩).toFunctor.obj ⟨⟨uB i⟩⟩) ≅
      Zy.fst :=
    fun i => ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp em ⟨V⟩)).app ⟨⟨uB i⟩⟩).symm ≪≫
      (A.source.map.app ⟨V⟩).toFunctor.mapIso (eqToIso (hmEq i)) ≪≫ (ZyIso i).symm
  let isoπ : ∀ i, (π.app ⟨V⟩).toFunctor.obj ((aB.map.app ⟨V⟩).toFunctor.obj ⟨⟨uB i⟩⟩) ≅
      Zd.fst :=
    fun i => ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ek ⟨V⟩)).app ⟨⟨uB i⟩⟩).symm ≪≫
      (aD.map.app ⟨V⟩).toFunctor.mapIso (eqToIso (hkEq i)) ≪≫ (ZdIso i).symm
  let MBi : ∀ i, L.obj ((aB.map.app ⟨V⟩).toFunctor.obj ⟨⟨uB i⟩⟩) ≅ ⟨Zy.fst, Zd.fst, eS⟩ :=
    fun i => CategoricalPullback.mkIso (isoV i) (isoπ i)
      (HodgeAtoms.schemeStack_hom_subsingleton _ _ _)
  let isoB : ∀ i, bW ≅ (aB.map.app ⟨V⟩).toFunctor.obj ⟨⟨uB i⟩⟩ :=
    fun i => (L.preimageIso (MBi i ≪≫ isoL.symm)).symm
  have hπmap : ∀ i, (π.app ⟨V⟩).toFunctor.map (isoB i).hom = βπ.hom ≫ (isoπ i).inv := by
    intro i
    have h1 : L.map (isoB i).hom = (MBi i ≪≫ isoL.symm).inv := by
      show L.map (L.preimageIso (MBi i ≪≫ isoL.symm)).inv = _
      rw [Functor.preimageIso_inv, Functor.map_preimage]
    have h2 := congrArg CategoricalPullback.Hom.snd h1
    simp only [hLdef, TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
      TauCeti.Stack.twoFiberProduct.liftApp_map_snd, Iso.trans_inv,
      CategoricalPullback.mkIso_inv_snd] at h2
    exact h2
  let Zb : (relativeCechLevel.{1, 0, 0, 1} J (𝟙 B.toSchPseudofunctor) aB.map).obj ⟨V⟩ :=
    CategoricalPullback.mk bW
      (fun i => (⟨⟨uB i⟩⟩ : ↥((Pseudofunctor.ofPresheaf (yoneda.obj aB.U)).obj ⟨V⟩)))
      ⟨fun i => (isoB i).hom, fun i => (isoB i).inv,
        funext fun i => (isoB i).hom_inv_id, funext fun i => (isoB i).inv_hom_id⟩
  let ZbPt : MBA.obj.obj V :=
    ((MB.hom.app ⟨V⟩).toFunctor.obj Zb).down.as
  let unitB : (MB.inv.app ⟨V⟩).toFunctor.obj ⟨⟨ZbPt⟩⟩ ≅ Zb := by
    exact ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp MB.unit ⟨V⟩)).app Zb).symm
  have hcIsoZb : (MX.inv.app ⟨V⟩).toFunctor.obj ⟨⟨(c.app n).hom.app V ZbPt⟩⟩ ≅
      relativeCechSquarePoint.{1, 0, 0, 1} cellV em J ⟨V⟩ Zb :=
    (((vc n V).1 ZbPt).some) ≪≫ mapPoint cellV em unitB
  have isoSqV : relativeCechSquarePoint.{1, 0, 0, 1} cellV em J ⟨V⟩ Zb ≅ Zy := by
    rw [relativeCechSquarePoint_eq]
    exact CategoricalPullback.mkIso βv
      ⟨fun i => (eqToIso (hmEq i)).hom, fun i => (eqToIso (hmEq i)).inv,
        funext fun i => (eqToIso (hmEq i)).hom_inv_id,
        funext fun i => (eqToIso (hmEq i)).inv_hom_id⟩
      (funext fun i => HodgeAtoms.schemeStack_hom_subsingleton _ _ _)
  have cEq : (c.app n).hom.app V ZbPt = yPt :=
    eq_of_isomorphic_model_points MX V _ _ (hcIsoZb ≪≫ isoSqV)
  have isoSqPi : relativeCechSquarePoint.{1, 0, 0, 1} cellPi ek J ⟨V⟩ Zb ≅ Zd := by
    rw [relativeCechSquarePoint_eq]
    refine CategoricalPullback.mkIso βπ
      ⟨fun i => (eqToIso (hkEq i)).hom, fun i => (eqToIso (hkEq i)).inv,
        funext fun i => (eqToIso (hkEq i)).hom_inv_id,
        funext fun i => (eqToIso (hkEq i)).inv_hom_id⟩ ?_
    funext i
    change βπ.hom ≫ (ZdIso i).hom =
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellPi ⟨V⟩)).app bW).hom ≫
        (π.app ⟨V⟩).toFunctor.map (isoB i).hom ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ek ⟨V⟩)).app ⟨⟨uB i⟩⟩).inv) ≫
        (aD.map.app ⟨V⟩).toFunctor.map (eqToIso (hkEq i)).hom
    have hisoπ : (isoπ i).inv = (ZdIso i).hom ≫
        (aD.map.app ⟨V⟩).toFunctor.map (eqToHom (hkEq i).symm) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ek ⟨V⟩)).app ⟨⟨uB i⟩⟩).hom := by
      show (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ek ⟨V⟩)).app ⟨⟨uB i⟩⟩).symm ≪≫
        (aD.map.app ⟨V⟩).toFunctor.mapIso (eqToIso (hkEq i)) ≪≫ (ZdIso i).symm).inv = _
      simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, eqToIso.inv, Category.assoc]
    rw [hπmap i, Iso.app_hom, hcellPi bW, hisoπ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp, Category.comp_id,
      eqToIso.hom, ← Functor.map_comp, eqToHom_trans]
    rw [show eqToHom ((hkEq i).symm.trans (hkEq i)) = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hfπIsoZb : (MD.inv.app ⟨V⟩).toFunctor.obj ⟨⟨(fπ.app n).hom.app V ZbPt⟩⟩ ≅
      relativeCechSquarePoint.{1, 0, 0, 1} cellPi ek J ⟨V⟩ Zb :=
    (((vfπ n V).1 ZbPt).some) ≪≫ mapPoint cellPi ek unitB
  have fπEq : (fπ.app n).hom.app V ZbPt = dPt :=
    eq_of_isomorphic_model_points MD V _ _ (hfπIsoZb ≪≫ isoSqPi)
  refine ⟨ZbPt, ⟨cEq, fπEq⟩, ?_⟩
  intro ZbPt' hZ'
  let Z' := (MB.inv.app ⟨V⟩).toFunctor.obj ⟨⟨ZbPt'⟩⟩
  have hcIso' : (MX.inv.app ⟨V⟩).toFunctor.obj ⟨⟨(c.app n).hom.app V ZbPt'⟩⟩ ≅
      relativeCechSquarePoint.{1, 0, 0, 1} cellV em J ⟨V⟩ Z' :=
    ((vc n V).1 ZbPt').some
  have hfπIso' : (MD.inv.app ⟨V⟩).toFunctor.obj ⟨⟨(fπ.app n).hom.app V ZbPt'⟩⟩ ≅
      relativeCechSquarePoint.{1, 0, 0, 1} cellPi ek J ⟨V⟩ Z' :=
    ((vfπ n V).1 ZbPt').some
  let σY : relativeCechSquarePoint.{1, 0, 0, 1} cellV em J ⟨V⟩ Z' ≅ Zy :=
    hcIso'.symm ≪≫ eqToIso (congrArg (fun p => (MX.inv.app ⟨V⟩).toFunctor.obj ⟨⟨p⟩⟩) hZ'.1)
  let σD : relativeCechSquarePoint.{1, 0, 0, 1} cellPi ek J ⟨V⟩ Z' ≅ Zd :=
    hfπIso'.symm ≪≫ eqToIso (congrArg (fun p => (MD.inv.app ⟨V⟩).toFunctor.obj ⟨⟨p⟩⟩) hZ'.2)
  rw [relativeCechSquarePoint_eq] at σY
  rw [relativeCechSquarePoint_eq] at σD
  let isoFY : (v.app ⟨V⟩).toFunctor.obj Z'.fst ≅ Zy.fst :=
    ⟨σY.hom.fst, σY.inv.fst, congrArg CategoricalPullback.Hom.fst σY.hom_inv_id,
      congrArg CategoricalPullback.Hom.fst σY.inv_hom_id⟩
  let isoFP : (π.app ⟨V⟩).toFunctor.obj Z'.fst ≅ Zd.fst :=
    ⟨σD.hom.fst, σD.inv.fst, congrArg CategoricalPullback.Hom.fst σD.hom_inv_id,
      congrArg CategoricalPullback.Hom.fst σD.inv_hom_id⟩
  have hm' : ∀ i, (Z'.snd i).down.as ≫ m = (Zy.snd i).down.as :=
    fun i => eqOfYonedaHom (σY.hom.snd i)
  have hk' : ∀ i, (Z'.snd i).down.as ≫ k = (Zd.snd i).down.as :=
    fun i => eqOfYonedaHom (σD.hom.snd i)
  have hsnd' : ∀ i, (Z'.snd i).down.as = uB i := fun i =>
    hpb.hom_ext ((hm' i).trans (huBm i).symm) ((hk' i).trans (huBk i).symm)
  have hsend : ∀ i, Z'.snd i = ⟨⟨uB i⟩⟩ :=
    fun i => ULift.ext (Discrete.ext (hsnd' i))
  let Mγ : L.obj Z'.fst ≅ L.obj bW :=
    CategoricalPullback.mkIso (isoFY ≪≫ βv.symm) (isoFP ≪≫ βπ.symm)
      (HodgeAtoms.schemeStack_hom_subsingleton _ _ _)
  let γ : Z'.fst ≅ bW := L.preimageIso Mγ
  have hγsnd : (π.app ⟨V⟩).toFunctor.map γ.hom = isoFP.hom ≫ βπ.inv := by
    have h1 : L.map γ.hom = Mγ.hom := by
      show L.map (L.preimageIso Mγ).hom = _
      rw [Functor.preimageIso_hom, Functor.map_preimage]
    have h2 := congrArg CategoricalPullback.Hom.snd h1
    simp only [hLdef, TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
      TauCeti.Stack.twoFiberProduct.liftApp_map_snd, Iso.trans_hom,
      CategoricalPullback.mkIso_hom_snd] at h2
    exact h2
  have hγW : ∀ i, ((𝟙 B.toSchPseudofunctor : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor).app ⟨V⟩).toFunctor.map γ.hom ≫ (Zb.iso.hom i) =
      (Z'.iso.hom i) ≫
        (aB.map.app ⟨V⟩).toFunctor.map (eqToHom (hsend i)) := by
    intro i
    have hId : ((𝟙 B.toSchPseudofunctor : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor).app ⟨V⟩).toFunctor.map γ.hom = γ.hom := rfl
    rw [hId]
    apply L.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    apply CategoricalPullback.hom_ext
    · exact HodgeAtoms.schemeStack_hom_subsingleton _ _ _
    · change (π.app ⟨V⟩).toFunctor.map γ.hom ≫ (π.app ⟨V⟩).toFunctor.map (isoB i).hom =
        (π.app ⟨V⟩).toFunctor.map (Z'.iso.hom i) ≫
          (π.app ⟨V⟩).toFunctor.map ((aB.map.app ⟨V⟩).toFunctor.map (eqToHom (hsend i)))
      have hisoπ : (isoπ i).inv = (ZdIso i).hom ≫
          (aD.map.app ⟨V⟩).toFunctor.map (eqToHom (hkEq i).symm) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ek ⟨V⟩)).app ⟨⟨uB i⟩⟩).hom := by
        show (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ek ⟨V⟩)).app ⟨⟨uB i⟩⟩).symm ≪≫
          (aD.map.app ⟨V⟩).toFunctor.mapIso (eqToIso (hkEq i)) ≪≫ (ZdIso i).symm).inv = _
        simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, eqToIso.inv, Category.assoc]
      rw [hγsnd, hπmap i, hisoπ]
      have hwD := congrFun σD.hom.w i
      change isoFP.hom ≫ (ZdIso i).hom =
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellPi ⟨V⟩)).app Z'.fst).hom ≫
          (π.app ⟨V⟩).toFunctor.map (Z'.iso.hom i) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ek ⟨V⟩)).app (Z'.snd i)).inv) ≫
          (aD.map.app ⟨V⟩).toFunctor.map (σD.hom.snd i) at hwD
      rw [Iso.app_hom, hcellPi Z'.fst] at hwD
      have hsndinv : σD.hom.snd i ≫ σD.inv.snd i = 𝟙 _ :=
        congrFun (congrArg CategoricalPullback.Hom.snd σD.hom_inv_id) i
      have hπZ' : (π.app ⟨V⟩).toFunctor.map (Z'.iso.hom i) =
          isoFP.hom ≫ (ZdIso i).hom ≫ (aD.map.app ⟨V⟩).toFunctor.map (σD.inv.snd i) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ek ⟨V⟩)).app (Z'.snd i)).hom := by
        have h := congrArg (· ≫ (aD.map.app ⟨V⟩).toFunctor.map (σD.inv.snd i) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ek ⟨V⟩)).app (Z'.snd i)).hom) hwD
        simp only [Category.assoc, Category.id_comp, ← Functor.map_comp_assoc, hsndinv,
          CategoryTheory.Functor.map_id, Iso.inv_hom_id_assoc, Category.comp_id] at h
        have hmapid : (aD.map.app ⟨V⟩).toFunctor.map
            (𝟙 (((SchemeMap k).app ⟨V⟩).toFunctor.obj (Z'.snd i))) = 𝟙 _ :=
          CategoryTheory.Functor.map_id _ _
        rw [hmapid] at h
        erw [Category.id_comp] at h
        simp only [Iso.inv_hom_id, Category.comp_id] at h
        exact h.symm
      rw [hπZ']
      have hnat : (aD.map.app ⟨V⟩).toFunctor.map
            (((SchemeMap k).app ⟨V⟩).toFunctor.map (eqToHom (hsend i))) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ek ⟨V⟩)).app ⟨⟨uB i⟩⟩).hom =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ek ⟨V⟩)).app (Z'.snd i)).hom ≫
          (π.app ⟨V⟩).toFunctor.map ((aB.map.app ⟨V⟩).toFunctor.map (eqToHom (hsend i))) :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ek ⟨V⟩)).hom.naturality _
      have hsub : σD.inv.snd i ≫ ((SchemeMap k).app ⟨V⟩).toFunctor.map (eqToHom (hsend i)) =
          eqToHom (hkEq i).symm := Subsingleton.elim _ _
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id, ← hnat,
        ← Functor.map_comp_assoc, hsub]
  have levelIso : Z' ≅ Zb :=
    CategoricalPullback.mkIso γ
      ⟨fun i => (eqToIso (hsend i)).hom, fun i => (eqToIso (hsend i)).inv,
        funext fun i => (eqToIso (hsend i)).hom_inv_id,
        funext fun i => (eqToIso (hsend i)).inv_hom_id⟩
      (funext fun i => hγW i)
  exact eq_of_isomorphic_model_points MB V ZbPt' ZbPt (levelIso ≪≫ unitB.symm)

end HodgeAtoms.Stack
