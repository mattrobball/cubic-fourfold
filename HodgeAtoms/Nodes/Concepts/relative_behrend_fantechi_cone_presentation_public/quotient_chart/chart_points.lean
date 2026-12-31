module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivial_torsor_chart_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.pullback_2
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.trivialized_hom

/-! # Maps from the trivial-torsor chart to an object of `[B/A]` -/

public section

universe w v u

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option hygiene false in
local notation "SectionsOf(" B ")" =>
  ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).comp
    (catObjectULift.{max u v})).comp (catULift.{max u v})

/-- Maps, in the total category of `[B/A]`, from the trivial torsor of a section of `B` to an object
`P` over a map `g` are the points of the torsor of `P` over `g` with the given image in `B`.
The correspondence is compatible with restriction of the section. -/
theorem exists_chart_evaluation {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    (χ : SectionsOf(B) ⟶ abelianQuotientStack J A B d) (T : TrivialTorsorChartData J A B d χ)
    (x₀ : C) (P : sliceQuotientObjects J A B d x₀) :
    ∃ ev : ∀ (z : Pseudofunctor.CoGrothendieck SectionsOf(B))
        (Φ : (Pseudofunctor.CoGrothendieck.map χ).obj z ⟶
          (⟨x₀, P⟩ : Pseudofunctor.CoGrothendieck (abelianQuotientStack J A B d))),
        P.torsor.sheaf.obj.obj (op ((Over.map Φ.base).obj (Over.mk (𝟙 z.base)))),
      (∀ z Φ, P.toB _ (ev z Φ) = pt (B.obj ⋙ forget AddCommGrpCat) (T := z.base) (show ULift.{max u v}
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
          ⟨op z.base⟩) from z.fiber).down) ∧
      (∀ (z : Pseudofunctor.CoGrothendieck SectionsOf(B)) (g : z.base ⟶ x₀)
        (p : P.torsor.sheaf.obj.obj (op ((Over.map g).obj (Over.mk (𝟙 z.base))))),
        P.toB _ p = pt (B.obj ⋙ forget AddCommGrpCat) (T := z.base) (show ULift.{max u v}
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
          ⟨op z.base⟩) from z.fiber).down → ∃! f, ev z ⟨g, f⟩ = p) ∧
      (∀ (z z' : Pseudofunctor.CoGrothendieck SectionsOf(B)) (n : z ⟶ z')
        (Φ : (Pseudofunctor.CoGrothendieck.map χ).obj z' ⟶
          (⟨x₀, P⟩ : Pseudofunctor.CoGrothendieck (abelianQuotientStack J A B d))),
        ev z ((Pseudofunctor.CoGrothendieck.map χ).map n ≫ Φ) =
          P.torsor.sheaf.obj.map (Over.homMk n.base ((congrArg (n.base ≫ ·)
            (Category.id_comp Φ.base)).trans (Category.id_comp (n.base ≫ Φ.base)).symm) : (Over.map (n.base ≫ Φ.base)).obj (Over.mk (𝟙 z.base)) ⟶
              (Over.map Φ.base).obj (Over.mk (𝟙 z'.base))).op (ev z' Φ)) := by
  classical
  let evaluate {U : C} {y z : sliceQuotientObjects J A B d U} (f : y ⟶ z)
      (W : (Over U)ᵒᵖ) (p : y.torsor.sheaf.obj.obj W) : z.torsor.sheaf.obj.obj W :=
    f.toIso.hom.hom.hom.app W p
  let origin (U : C) (b : SectionsOf(B).obj ⟨op U⟩) (W : (Over U)ᵒᵖ) :
      (show sliceQuotientObjects J A B d U from
        (χ.app ⟨op U⟩).toFunctor.obj b).torsor.sheaf.obj.obj W :=
    (T.trivialization U b).iso.hom.hom.hom.app W
      (abelianSheafToGrpSheafObjEquiv (A.over U) W 1)
  have origin_toB (U : C) (b : SectionsOf(B).obj ⟨op U⟩) :
      (show sliceQuotientObjects J A B d U from (χ.app ⟨op U⟩).toFunctor.obj b).toB
        (Over.mk (𝟙 U)) (origin U b (op (Over.mk (𝟙 U)))) = pt (B.obj ⋙ forget AddCommGrpCat) (T := U) (show ULift.{max u v}
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} (B.obj ⋙ forget AddCommGrpCat)).obj
          ⟨op U⟩) from b).down := by
    refine ((T.trivialization U b).toB_eq (Over.mk (𝟙 U)) 0).trans ?_
    rw [map_zero, zero_add]
    change B.obj.map (𝟙 U).op _ = _
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  have origin_map (U : C) (b : SectionsOf(B).obj ⟨op U⟩) {W W' : (Over U)ᵒᵖ} (f : W ⟶ W') :
      (show sliceQuotientObjects J A B d U from
        (χ.app ⟨op U⟩).toFunctor.obj b).torsor.sheaf.obj.map f (origin U b W) =
        origin U b W' := by
    have h := (Sheaf.Torsor.trivialHomEquiv _ (T.trivialization U b).iso.hom).property f
    rw [Sheaf.Torsor.trivialHomEquiv_apply_coe, Sheaf.Torsor.trivialHomEquiv_apply_coe] at h
    simpa only [origin, map_one] using h
  have origin_hom (U : C) (b c : SectionsOf(B).obj ⟨op U⟩) (h : b ⟶ c) (W : (Over U)ᵒᵖ) :
      evaluate ((χ.app ⟨op U⟩).toFunctor.map h) W (origin U b W) = origin U c W := by
    let b' := (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1}
      (B.obj ⋙ forget AddCommGrpCat)).obj ⟨op U⟩) from b).down
    let c' := (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1}
      (B.obj ⋙ forget AddCommGrpCat)).obj ⟨op U⟩) from c).down
    have h' := (show ULift.{max u v} (b' ⟶ c') from h).down
    obtain rfl : b = c := ULift.ext (ULift.ext (Discrete.ext (hom_eq _ h')))
    have hsub : Subsingleton (b ⟶ b) := by
      change Subsingleton (ULift.{max u v} (b' ⟶ b'))
      have := instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (B.obj ⋙ forget AddCommGrpCat) b' b'
      infer_instance
    obtain rfl : h = 𝟙 b := hsub.elim _ _
    erw [CategoryTheory.Functor.map_id]
    rfl
  let ev (z : Pseudofunctor.CoGrothendieck SectionsOf(B))
      (Φ : (Pseudofunctor.CoGrothendieck.map χ).obj z ⟶
        (⟨x₀, P⟩ : Pseudofunctor.CoGrothendieck (abelianQuotientStack J A B d))) :
      P.torsor.sheaf.obj.obj (op ((Over.map Φ.base).obj (Over.mk (𝟙 z.base)))) :=
    evaluate (z := QuotientObject.pullback J A B d Φ.base P) Φ.fiber
      (op (Over.mk (𝟙 z.base))) (origin z.base z.fiber (op (Over.mk (𝟙 z.base))))
  refine ⟨ev, fun z Φ => ?_, fun z g p hp => ?_, fun z z' n Φ => ?_⟩
  · exact (QuotientIso.compatible (y := QuotientObject.pullback J A B d Φ.base P) Φ.fiber
      (Over.mk (𝟙 z.base)) (origin z.base z.fiber (op (Over.mk (𝟙 z.base))))).trans
        (origin_toB z.base z.fiber)
  · exact existsUnique_hom_of_trivialization J A B d z.base _
      (QuotientObject.pullback J A B d g P) _ (T.trivialization z.base z.fiber) p hp
  · let W := op (Over.mk (𝟙 z.base))
    let c := (SectionsOf(B).map n.base.op.toLoc).toFunctor.obj z'.fiber
    let q := (χ.naturality n.base.op.toLoc).hom.toNatTrans.app z'.fiber
    have h1 : evaluate ((χ.app ⟨op z.base⟩).toFunctor.map n.fiber) W
        (origin z.base z.fiber W) = origin z.base c W := origin_hom _ _ _ _ _
    have h2 : evaluate (z := QuotientObject.pullback J A B d n.base
          ((χ.app ⟨op z'.base⟩).toFunctor.obj z'.fiber)) q W (origin z.base c W) =
        origin z'.base z'.fiber (op ((Over.map n.base).obj W.unop)) :=
      T.naturality n.base z'.fiber W
    let W' := op (Over.mk (𝟙 z'.base))
    let nn : (Over.map n.base).obj W.unop ⟶ W'.unop := Over.homMk n.base
      (show n.base ≫ 𝟙 _ = 𝟙 _ ≫ n.base by rw [Category.id_comp, Category.comp_id])
    let v (V : (Over z'.base)ᵒᵖ) :=
      evaluate (z := QuotientObject.pullback J A B d Φ.base P) Φ.fiber V
        (origin z'.base z'.fiber V)
    have h3 : v (op ((Over.map n.base).obj W.unop)) =
        P.torsor.sheaf.obj.map ((Over.map Φ.base).map nn).op (v W') := by
      have hn := ConcreteCategory.congr_hom
        ((QuotientIso.toIso (y := QuotientObject.pullback J A B d Φ.base P)
          Φ.fiber).hom.hom.hom.naturality nn.op) (origin z'.base z'.fiber W')
      refine Eq.trans ?_ hn
      exact congrArg (evaluate (z := QuotientObject.pullback J A B d Φ.base P) Φ.fiber _)
        (origin_map z'.base z'.fiber nn.op).symm
    let k := (QuotientObject.pullbackCompIso J A B d n.base Φ.base).app P
    have hk (V : (Over z.base)ᵒᵖ) (t) : evaluate k.hom V t =
        P.torsor.sheaf.obj.map ((Over.mapComp n.base Φ.base).inv.app V.unop).op t := rfl
    have hkinv (V : (Over z.base)ᵒᵖ) (t) : evaluate k.hom V (evaluate k.inv V t) = t := by
      have h := congrArg (fun f => evaluate f V t) k.inv_hom_id
      exact h
    have hkinj (V : (Over z.base)ᵒᵖ) (t t') (h : evaluate k.hom V t = evaluate k.hom V t') :
        t = t' := by
      have h' : ∀ s, evaluate k.inv V (evaluate k.hom V s) = s := fun s =>
        congrArg (fun f => evaluate f V s) k.hom_inv_id
      rw [← h' t, h, h' t']
    have h4 : ev z ((Pseudofunctor.CoGrothendieck.map χ).map n ≫ Φ) =
        evaluate k.inv W (v (op ((Over.map n.base).obj W.unop))) := by
      change evaluate k.inv W (evaluate (z := QuotientObject.pullback J A B d Φ.base P) Φ.fiber
        (op ((Over.map n.base).obj W.unop)) (evaluate (z := QuotientObject.pullback J A B d n.base
          ((χ.app ⟨op z'.base⟩).toFunctor.obj z'.fiber)) q W
            (evaluate ((χ.app ⟨op z.base⟩).toFunctor.map n.fiber) W
              (origin z.base z.fiber W)))) = _
      rw [h1, h2]
      rfl
    refine h4.trans (hkinj W _ _ ?_)
    refine (hkinv W _).trans ((h3.trans ?_).trans (hk W _).symm)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (P.torsor.sheaf.obj.map_comp _ _) (v W'))
    refine congrArg (fun m => P.torsor.sheaf.obj.map m (v W')) (Quiver.Hom.unop_inj ?_)
    refine Over.OverMorphism.ext ?_
    exact (Category.id_comp n.base).symm

end HodgeAtoms.Stack
