module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_extension_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_extension
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}}

/-- The family of scalar comparison isomorphisms attached to scalar Picard
presentations. -/
abbrev ScalarComparisonFamily
    (X D : Type*) [Category* X] [Category* D]
    (T : X ⥤ Arrow (SheafOfModules.{w} O)) (Q : X ⥤ D)
    (H : X → PicardStackDiagram (Grothendieck (scalarMonoids O.obj)))
    (h : ∀ K, (H K).Transition)
    (η : ∀ K, (((H K).reindex
        (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor (h K))
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K))))) :=
  ∀ (K : X) (U : C) (s : O.obj.obj (op U)),
    ((H K).diagram.map ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show (SingleObj.star (O.obj.obj (op U))) ⟶
        SingleObj.star (O.obj.obj (op U)) from s)).toLoc).toFunctor ⋙
      ((η K).toStrongTrans.app ⟨op U⟩).toFunctor ≅
    ((η K).toStrongTrans.app ⟨op U⟩).toFunctor ⋙ moduleScalar (T.obj K).hom U s

/-- The generator laws for a family of scalar comparison isomorphisms. -/
@[blueprint "scalar_picard_generator_laws"]
structure ScalarPicardGeneratorLaws
    (X D : Type*) [Category* X] [Category* D]
    (T : X ⥤ Arrow (SheafOfModules.{w} O)) (Q : X ⥤ D)
    (H : X → PicardStackDiagram (Grothendieck (scalarMonoids O.obj)))
    (h : ∀ K, (H K).Transition)
    (η : ∀ K, (((H K).reindex
        (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor (h K))
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))))
    (σ : ScalarComparisonFamily X D T Q H h η) : Prop where
  out :
    let k := (multiplicativeScalarRestrictionSection O.obj).toFunctor
    let a (U : C) (s : O.obj.obj (op U)) : k.obj (op U) ⟶ k.obj (op U) :=
      (Grothendieck.ι (scalarMonoids O.obj) (op U)).map
        (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from s)
    let A (K : X) (U : C) (s : O.obj.obj (op U)) :=
      ((H K).diagram.map (a U s).toLoc).toFunctor
    let φ (K : X) (U : C) := ((η K).toStrongTrans.app ⟨op U⟩).toFunctor
    let gen (K : X) (U : C) (s : O.obj.obj (op U))
        (x : (H K).diagram.obj ⟨k.obj (op U)⟩)
        (W : Over U) (p : ((φ K U).obj x).torsor.sheaf.obj.obj (op W)) :=
      ((σ K U s).inv.app x).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen (T.obj K).hom U s ((φ K U).obj x) W p)
    ∀ K : X,
      (∀ U, ∃ e : a U 1 = 𝟙 _,
        let c : A K U 1 ≅ 𝟭 _ :=
          eqToIso (congrArg (fun (z : k.obj (op U) ⟶ k.obj (op U)) =>
            ((H K).diagram.map z.toLoc).toFunctor) e) ≪≫
          Cat.Hom.toNatIso ((H K).diagram.mapId ⟨k.obj (op U)⟩)
        ∀ x W p, ((φ K U).map (c.hom.app x)).toIso.hom.hom.hom.app (op W)
          (gen K U 1 x W p) = p) ∧
      (∀ (U : C) (s t : O.obj.obj (op U)), ∃ e : a U (s * t) = a U t ≫ a U s,
        let c : A K U (s * t) ≅ A K U t ⋙ A K U s :=
          eqToIso (congrArg (fun (z : k.obj (op U) ⟶ k.obj (op U)) =>
            ((H K).diagram.map z.toLoc).toFunctor) e) ≪≫
          Cat.Hom.toNatIso ((H K).diagram.mapComp (a U t).toLoc (a U s).toLoc)
        ∀ x W p, ((φ K U).map (c.hom.app x)).toIso.hom.hom.hom.app (op W)
          (gen K U (s * t) x W p) =
          gen K U s ((A K U t).obj x) W (gen K U t x W p)) ∧
      (∀ {U V : C} (f : V ⟶ U) (s : O.obj.obj (op U)),
        let r := k.map f.op
        let t := O.obj.map f.op s
        let R := ((H K).diagram.map r.toLoc).toFunctor
        let res := ((η K).toStrongTrans.naturality f.op.toLoc).inv.toNatTrans
        ∃ e : a U s ≫ r = r ≫ a V t,
          let c : A K U s ⋙ R ≅ R ⋙ A K V t :=
            (Cat.Hom.toNatIso ((H K).diagram.mapComp (a U s).toLoc r.toLoc)).symm ≪≫
            eqToIso (congrArg (fun (z : k.obj (op U) ⟶ k.obj (op V)) =>
              ((H K).diagram.map z.toLoc).toFunctor) e) ≪≫
            Cat.Hom.toNatIso ((H K).diagram.mapComp r.toLoc (a V t).toLoc)
          ∀ (x : (H K).diagram.obj ⟨k.obj (op U)⟩) (W : Over V)
            (p : ((φ K U).obj x).torsor.sheaf.obj.obj (op ((Over.map f).obj W))),
            ((φ K V).map (c.hom.app x)).toIso.hom.hom.hom.app (op W)
              ((res.app ((A K U s).obj x)).toIso.hom.hom.hom.app (op W)
                (gen K U s x ((Over.map f).obj W) p)) =
            gen K V t (R.obj x) W ((res.app x).toIso.hom.hom.hom.app (op W) p)) ∧
      ∀ (U : C) (s : O.obj.obj (op U)),
        let d' := (SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)
        letI := (H K).monoidal ⟨k.obj (op U)⟩
        letI : (A K U s).Monoidal := h K (a U s).toLoc
        let add (x y : (H K).diagram.obj ⟨k.obj (op U)⟩) (W : Over U)
            (p : ((φ K U).obj x).torsor.sheaf.obj.obj (op W))
            (q : ((φ K U).obj y).torsor.sheaf.obj.obj (op W)) :=
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (φ K U)
            ((η K).braided ⟨op U⟩).toMonoidal.toLaxMonoidal x y).toIso.hom.hom.hom.app
              (op W)
            (quotientPicardSection J d'.left d'.right d'.hom U
              ((φ K U).obj x) ((φ K U).obj y) W p q)
        ∀ x y W p q,
          ((φ K U).map (Functor.LaxMonoidal.μ (A K U s) x y)).toIso.hom.hom.hom.app (op W)
            (add ((A K U s).obj x) ((A K U s).obj y) W
              (gen K U s x W p) (gen K U s y W q)) =
          gen K U s (x ⊗ y) W (add x y W p q)

/-- The chain-level part of coherence for a scalar Picard extension: every chain
representative is compared with the additive quotient pushforward by a monoidal
modification which intertwines the scalar generators. -/
@[blueprint "scalar_picard_chain_condition"]
structure ScalarPicardChainCondition
    (X D : Type*) [Category* X] [Category* D]
    (T : X ⥤ Arrow (SheafOfModules.{w} O)) (Q : X ⥤ D)
    (H : X → PicardStackDiagram (Grothendieck (scalarMonoids O.obj)))
    (h : ∀ K, (H K).Transition)
    (η : ∀ K, (((H K).reindex
        (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor (h K))
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))))
    (σ : ScalarComparisonFamily X D T Q H h η)
    (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)) : Prop where
  out :
    let k := (multiplicativeScalarRestrictionSection O.obj).toFunctor
    let a (U : C) (s : O.obj.obj (op U)) : k.obj (op U) ⟶ k.obj (op U) :=
      (Grothendieck.ι (scalarMonoids O.obj) (op U)).map
        (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from s)
    let φ (K : X) (U : C) := ((η K).toStrongTrans.app ⟨op U⟩).toFunctor
    let gen (K : X) (U : C) (s : O.obj.obj (op U))
        (x : (H K).diagram.obj ⟨k.obj (op U)⟩)
        (W : Over U) (p : ((φ K U).obj x).torsor.sheaf.obj.obj (op W)) :=
      ((σ K U s).inv.app x).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen (T.obj K).hom U s ((φ K U).obj x) W p)
    ∀ {K L : X} (f : K ⟶ L),
      let d := (SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)
      let eArrow := (SheafOfModules.toSheaf O).mapArrow.obj (T.obj L)
      let sq := (SheafOfModules.toSheaf O).mapArrow.map (T.map f)
      ∃ (g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J eArrow)
          (quotientPicardRestriction J d) (quotientPicardRestriction J eArrow))
        (mod : Pseudofunctor.StrongTrans.Modification
          (((chain f).reindex k).comp (η L)).toStrongTrans
          ((η K).comp g).toStrongTrans),
        IsAdditiveQuotientPushforward J (d := d) (e := eArrow) sq g ∧
        ∃ (hIso : ∀ U, IsIso (mod.app U)),
          (∀ U,
            letI := ((H K).reindex k).monoidal U
            letI := (PicardStackDiagram.ofArrow J eArrow).monoidal U
            letI := ((H K).reindex k).symmetric U
            letI := (PicardStackDiagram.ofArrow J eArrow).symmetric U
            letI := (((chain f).reindex k).comp (η L)).braided U
            letI := ((η K).comp g).braided U
            NatTrans.IsMonoidal (mod.app U).toNatTrans) ∧
          ∀ (U : C) (s : O.obj.obj (op U)),
            let R := J.overPullback AddCommGrpCat.{w} U
            let P := QuotientObject.pushforward (J := J.over U)
              (R.map sq.left) (R.map sq.right)
              (R.map_commSq (CommSq.mk sq.w.symm)).w
            ∃ (hg : (g.toStrongTrans.app ⟨op U⟩).toFunctor = P),
              let F := ((chain f).toStrongTrans.app ⟨k.obj (op U)⟩).toFunctor
              let θ := ((chain f).toStrongTrans.naturality (a U s).toLoc).hom.toNatTrans
              let eIso : F ⋙ φ L U ≅ φ K U ⋙ P :=
                Cat.Hom.toNatIso (@asIso _ _ _ _ (mod.app ⟨op U⟩) (hIso ⟨op U⟩)) ≪≫
                  Functor.isoWhiskerLeft (φ K U) (eqToIso hg)
              let pushGen (x : (H K).diagram.obj ⟨k.obj (op U)⟩)
                  (W : Over U) (p : ((φ K U).obj x).torsor.sheaf.obj.obj (op W)) :=
                (eIso.inv.app x).toIso.hom.hom.hom.app (op W)
                  ((((φ K U).obj x).torsor.toMap
                    ((abelianSheafToGrpSheaf (J.over U)).map (R.map sq.left))).hom.app (op W) p)
              ∀ (x : (H K).diagram.obj ⟨k.obj (op U)⟩) (W : Over U)
                (p : ((φ K U).obj x).torsor.sheaf.obj.obj (op W)),
                ((φ L U).map (θ.app x)).toIso.hom.hom.hom.app (op W)
                  (pushGen (((H K).diagram.map (a U s).toLoc).toFunctor.obj x) W
                    (gen K U s x W p)) =
                gen L U s (F.obj x) W (pushGen x W p)

end HodgeAtoms.Stack
