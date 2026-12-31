module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.section_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_quotient_derived_comparison

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- The generator formula for an additive quotient pushforward intertwining two pairs
of slice endomorphisms implies compatibility with restriction along the site map. -/
theorem scalarCompatPushforwardRestriction
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} {sq : d ⟶ e}
    {g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e)}
    (hg : IsAdditiveQuotientPushforward J sq g)
    {U V : C} (f : V ⟶ U)
    (SdU : sliceQuotientObjects J d.left d.right d.hom U ⥤ sliceQuotientObjects J d.left d.right d.hom U)
    (SdV : sliceQuotientObjects J d.left d.right d.hom V ⥤ sliceQuotientObjects J d.left d.right d.hom V)
    (SeU : sliceQuotientObjects J e.left e.right e.hom U ⥤ sliceQuotientObjects J e.left e.right e.hom U)
    (SeV : sliceQuotientObjects J e.left e.right e.hom V ⥤ sliceQuotientObjects J e.left e.right e.hom V)
    (adU : (J.overPullback AddCommGrpCat U).obj d.left ⟶
      (J.overPullback AddCommGrpCat U).obj d.left)
    (bdU : (J.overPullback AddCommGrpCat U).obj d.right ⟶
      (J.overPullback AddCommGrpCat U).obj d.right)
    (cdU : (J.overPullback AddCommGrpCat U).map d.hom ≫ bdU =
      adU ≫ (J.overPullback AddCommGrpCat U).map d.hom)
    (adV : (J.overPullback AddCommGrpCat V).obj d.left ⟶
      (J.overPullback AddCommGrpCat V).obj d.left)
    (bdV : (J.overPullback AddCommGrpCat V).obj d.right ⟶
      (J.overPullback AddCommGrpCat V).obj d.right)
    (cdV : (J.overPullback AddCommGrpCat V).map d.hom ≫ bdV =
      adV ≫ (J.overPullback AddCommGrpCat V).map d.hom)
    (aeU : (J.overPullback AddCommGrpCat U).obj e.left ⟶
      (J.overPullback AddCommGrpCat U).obj e.left)
    (beU : (J.overPullback AddCommGrpCat U).obj e.right ⟶
      (J.overPullback AddCommGrpCat U).obj e.right)
    (ceU : (J.overPullback AddCommGrpCat U).map e.hom ≫ beU =
      aeU ≫ (J.overPullback AddCommGrpCat U).map e.hom)
    (aeV : (J.overPullback AddCommGrpCat V).obj e.left ⟶
      (J.overPullback AddCommGrpCat V).obj e.left)
    (beV : (J.overPullback AddCommGrpCat V).obj e.right ⟶
      (J.overPullback AddCommGrpCat V).obj e.right)
    (ceV : (J.overPullback AddCommGrpCat V).map e.hom ≫ beV =
      aeV ≫ (J.overPullback AddCommGrpCat V).map e.hom) :
    let GU := (g.toStrongTrans.app ⟨op U⟩).toFunctor
    let GV := (g.toStrongTrans.app ⟨op V⟩).toFunctor
    let natG := (g.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans
    let HdU := QuotientObject.pushforward (J := J.over U) adU bdU cdU
    let gen_dU (y : sliceQuotientObjects J d.left d.right d.hom U) (W : Over U)
        (p : y.torsor.sheaf.obj.obj (op W)) : (HdU.obj y).torsor.sheaf.obj.obj (op W) :=
      (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map adU)).hom.app (op W) p
    let HdV := QuotientObject.pushforward (J := J.over V) adV bdV cdV
    let gen_dV (y : sliceQuotientObjects J d.left d.right d.hom V) (W : Over V)
        (p : y.torsor.sheaf.obj.obj (op W)) : (HdV.obj y).torsor.sheaf.obj.obj (op W) :=
      (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map adV)).hom.app (op W) p
    let HeU := QuotientObject.pushforward (J := J.over U) aeU beU ceU
    let gen_eU (y : sliceQuotientObjects J e.left e.right e.hom U) (W : Over U)
        (p : y.torsor.sheaf.obj.obj (op W)) : (HeU.obj y).torsor.sheaf.obj.obj (op W) :=
      (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map aeU)).hom.app (op W) p
    let HeV := QuotientObject.pushforward (J := J.over V) aeV beV ceV
    let gen_eV (y : sliceQuotientObjects J e.left e.right e.hom V) (W : Over V)
        (p : y.torsor.sheaf.obj.obj (op W)) : (HeV.obj y).torsor.sheaf.obj.obj (op W) :=
      (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map aeV)).hom.app (op W) p
    ∀ (χdU : SdU ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ HdU) (χdV : SdV ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ HdV)
    (χeU : SeU ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ HeU) (χeV : SeV ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ HeV)
    (scU : SdU ⋙ GU ≅ GU ⋙ SeU) (scV : SdV ⋙ GV ≅ GV ⋙ SeV)
    (scalRes_d : SdU ⋙ QuotientObject.pullbackFunctor J d.left d.right d.hom f ≅
      QuotientObject.pullbackFunctor J d.left d.right d.hom f ⋙ SdV)
    (scalRes_e : SeU ⋙ QuotientObject.pullbackFunctor J e.left e.right e.hom f ≅
      QuotientObject.pullbackFunctor J e.left e.right e.hom f ⋙ SeV)
    (ed : HdU ⋙ QuotientObject.pullbackFunctor J d.left d.right d.hom f ≅
      QuotientObject.pullbackFunctor J d.left d.right d.hom f ⋙ HdV)
    (ee : HeU ⋙ QuotientObject.pullbackFunctor J e.left e.right e.hom f ≅
      QuotientObject.pullbackFunctor J e.left e.right e.hom f ⋙ HeV)
    (_hscU : ∀ (x : sliceQuotientObjects J d.left d.right d.hom U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (scU.hom.app x).toIso.hom.hom.hom.app (op W)
        (hg.sectionMap (SdU.obj x) W ((χdU.inv.app x).toIso.hom.hom.hom.app (op W) (gen_dU x W p))) =
        (χeU.inv.app (GU.obj x)).toIso.hom.hom.hom.app (op W) (gen_eU (GU.obj x) W (hg.sectionMap x W p)))
    (_hscV : ∀ (x : sliceQuotientObjects J d.left d.right d.hom V) (W : Over V) (p : x.torsor.sheaf.obj.obj (op W)),
      (scV.hom.app x).toIso.hom.hom.hom.app (op W)
        (hg.sectionMap (SdV.obj x) W ((χdV.inv.app x).toIso.hom.hom.hom.app (op W) (gen_dV x W p))) =
        (χeV.inv.app (GV.obj x)).toIso.hom.hom.hom.app (op W) (gen_eV (GV.obj x) W (hg.sectionMap x W p)))
    (x : sliceQuotientObjects J d.left d.right d.hom U)
    (_hed_inv : ∀ (W : Over V) (p : x.torsor.sheaf.obj.obj (op ((Over.map f).obj W))),
      (ed.inv.app x).toIso.hom.hom.hom.app (op W)
        (gen_dV ((QuotientObject.pullbackFunctor J d.left d.right d.hom f).obj x) W p) =
        gen_dU x ((Over.map f).obj W) p)
    (_hee_inv : ∀ (W : Over V) (p : (GU.obj x).torsor.sheaf.obj.obj (op ((Over.map f).obj W))),
      (ee.inv.app (GU.obj x)).toIso.hom.hom.hom.app (op W)
        (gen_eV ((QuotientObject.pullbackFunctor J e.left e.right e.hom f).obj (GU.obj x)) W p) =
        gen_eU (GU.obj x) ((Over.map f).obj W) p)
    (_hres_d :
      let pb := (QuotientObject.pullbackFunctor J d.left d.right d.hom f)
      let ρ := (Functor.rightUnitor pb ≪≫ (Functor.leftUnitor pb).symm).hom
      (𝟭 _).map (scalRes_d.hom.app x) ≫
          χdV.hom.app (pb.obj x) ≫ HdV.map (ρ.app x) =
        ρ.app (SdU.obj x) ≫ pb.map (χdU.hom.app x) ≫ ed.hom.app ((𝟭 _).obj x))
    (_hres_e :
      let pb := (QuotientObject.pullbackFunctor J e.left e.right e.hom f)
      let ρ := (Functor.rightUnitor pb ≪≫ (Functor.leftUnitor pb).symm).hom
      (𝟭 _).map (scalRes_e.hom.app (GU.obj x)) ≫
          χeV.hom.app (pb.obj (GU.obj x)) ≫ HeV.map (ρ.app (GU.obj x)) =
        ρ.app (SeU.obj (GU.obj x)) ≫ pb.map (χeU.hom.app (GU.obj x)) ≫ ee.hom.app ((𝟭 _).obj (GU.obj x))),
    GV.map (scalRes_d.hom.app x) ≫
        scV.hom.app ((QuotientObject.pullbackFunctor J d.left d.right d.hom f).obj x) ≫
        SeV.map (natG.app x) =
      natG.app (SdU.obj x) ≫
        (QuotientObject.pullbackFunctor J e.left e.right e.hom f).map (scU.hom.app x) ≫
        scalRes_e.hom.app (GU.obj x) := by
  refine fun χdU χdV χeU χeV scU scV rd re ed ee hU hV x hd he rdEq reEq => ?_
  exact sliceQuotient_scalarCompat_restriction
    (A := d.left) (B := d.right) (A' := e.left) (B' := e.right)
    (d := d.hom) (e := e.hom) f
    (g.toStrongTrans.app ⟨op U⟩).toFunctor (g.toStrongTrans.app ⟨op V⟩).toFunctor
    (g.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans
    (hg.sectionMap (U := U)) (hg.sectionMap (U := V))
    (fun {x y} u => hg.sectionMap_map (U := V) (y := x) (y' := y) u)
    (hg.sectionMap_res f)
    SdU SdV SeU SeV
    (QuotientObject.pushforward adU bdU cdU) (QuotientObject.pushforward adV bdV cdV)
    (QuotientObject.pushforward aeU beU ceU) (QuotientObject.pushforward aeV beV ceV)
    χdU χdV χeU χeV scU scV rd re ed ee
    (fun y W p => (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map adU)).hom.app (op W) p)
    (fun y W p => (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map adV)).hom.app (op W) p)
    (fun y W p => (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map aeU)).hom.app (op W) p)
    (fun y W p => (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over V)).map aeV)).hom.app (op W) p)
    (fun {x y} u => QuotientObject.pushforward_map_toMap aeV beV ceV (x := x) (y := y) u)
    hU hV x hd he
    (quotientScalarCompat_res_hom χdU χdV rd ed x rdEq)
    (quotientScalarCompat_res_hom χeU χeV re ee ((g.toStrongTrans.app ⟨op U⟩).toFunctor.obj x) reEq)

end HodgeAtoms.Stack
