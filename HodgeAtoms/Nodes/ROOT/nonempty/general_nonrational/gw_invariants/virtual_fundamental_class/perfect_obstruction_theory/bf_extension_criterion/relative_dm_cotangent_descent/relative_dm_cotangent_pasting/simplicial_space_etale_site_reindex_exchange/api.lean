module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex
public import Mathlib.CategoryTheory.GuitartExact.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp

/-! # Base change commutes with reindexing, exactly -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u v w

variable {C : Type v} [Category.{w} C] {D E : Cᵒᵖ ⥤ AlgSpace.{u}}

/-- Base change along the reindexed diagram map followed by reindexing is
reindexing followed by base change. -/
def reindexPullbackSquareIso (G : C ⥤ C) (b : D ⟶ E) :
    pullbackFunctor (Functor.whiskerLeft G.op b) ⋙ reindexFunctor G D ≅
      reindexFunctor G E ⋙ pullbackFunctor b :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rfl)

/-- The chart of the reindexed target diagram determined by a chart map from a
reindexed chart into a base change: the fibre product over the level of the source. -/
private def exactObj (G : C ⥤ C) (b : D ⟶ E)
    (U : SimplicialSpaceEtaleSite (G.op ⋙ D)) (V : SimplicialSpaceEtaleSite E)
    (g : (reindexFunctor G D).obj U ⟶ (pullbackFunctor b).obj V) :
    SimplicialSpaceEtaleSite (G.op ⋙ E) :=
  let δ : G.op.obj U.1.right ⟶ V.1.right := g.hom.right
  let W : AlgSpace.{u} := ⟨pullback (E.map δ).hom V.1.hom.hom,
    isAlgebraicSpace_pullback _ _ (E.obj (G.op.obj U.1.right)).property V.1.left.property
      (E.obj V.1.right).property⟩
  let pW : W ⟶ E.obj (G.op.obj U.1.right) :=
    ObjectProperty.homMk (pullback.fst (E.map δ).hom V.1.hom.hom)
  ⟨⟨W, U.1.right, pW⟩,
    isEtaleSpaceHom_of_isPullback_fst pW
      (ObjectProperty.homMk (pullback.snd (E.map δ).hom V.1.hom.hom) : W ⟶ V.1.left)
      (E.map δ) V.1.hom (IsPullback.of_hasPullback _ _) (ObjectProperty.FullSubcategory.property V)⟩

/-- The projection of the fibre product chart to the given chart. -/
private def exactProj (G : C ⥤ C) (b : D ⟶ E)
    (U : SimplicialSpaceEtaleSite (G.op ⋙ D)) (V : SimplicialSpaceEtaleSite E)
    (g : (reindexFunctor G D).obj U ⟶ (pullbackFunctor b).obj V) :
    (reindexFunctor G E).obj (exactObj G b U V g) ⟶ V :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk
      (pullback.snd (E.map g.hom.right).hom V.1.hom.hom), g.hom.right, by
    apply ObjectProperty.hom_ext
    exact pullback.condition.symm⟩

private theorem exact_condition (G : C ⥤ C) (b : D ⟶ E)
    (U : SimplicialSpaceEtaleSite (G.op ⋙ D)) (V : SimplicialSpaceEtaleSite E)
    (g : (reindexFunctor G D).obj U ⟶ (pullbackFunctor b).obj V) :
    (U.1.hom.hom ≫ (b.app (G.op.obj U.1.right)).hom) ≫ (E.map g.hom.right).hom =
      (g.hom.left.hom ≫ pullback.snd (b.app V.1.right).hom V.1.hom.hom) ≫
        V.1.hom.hom := by
  have hw : g.hom.left.hom ≫ pullback.fst (b.app V.1.right).hom V.1.hom.hom =
      U.1.hom.hom ≫ (D.map g.hom.right).hom :=
    congrArg (fun m => m.hom) g.hom.w
  have hn : (D.map g.hom.right).hom ≫ (b.app V.1.right).hom =
      (b.app (G.op.obj U.1.right)).hom ≫ (E.map g.hom.right).hom :=
    congrArg (fun m => m.hom) (b.naturality g.hom.right)
  refine (Category.assoc _ _ _).trans ((congrArg (U.1.hom.hom ≫ ·) hn.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (b.app V.1.right).hom) hw.symm).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (g.hom.left.hom ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm

/-- The lift of the source chart to the base change of the fibre product chart. -/
private def exactLift (G : C ⥤ C) (b : D ⟶ E)
    (U : SimplicialSpaceEtaleSite (G.op ⋙ D)) (V : SimplicialSpaceEtaleSite E)
    (g : (reindexFunctor G D).obj U ⟶ (pullbackFunctor b).obj V) :
    U ⟶ (pullbackFunctor (Functor.whiskerLeft G.op b)).obj (exactObj G b U V g) :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk (pullback.lift U.1.hom.hom
      (pullback.lift (U.1.hom.hom ≫ (b.app (G.op.obj U.1.right)).hom)
        (g.hom.left.hom ≫ pullback.snd (b.app V.1.right).hom V.1.hom.hom)
        (exact_condition G b U V g))
      (pullback.lift_fst _ _ _).symm), 𝟙 U.1.right, by
    apply ObjectProperty.hom_ext
    refine (pullback.lift_fst _ _ _).trans ?_
    exact ((congrArg (fun m => U.1.hom.hom ≫ m.hom) ((G.op ⋙ D).map_id U.1.right)).trans
      (Category.comp_id _)).symm⟩

private theorem exactLift_proj (G : C ⥤ C) (b : D ⟶ E)
    (U : SimplicialSpaceEtaleSite (G.op ⋙ D)) (V : SimplicialSpaceEtaleSite E)
    (g : (reindexFunctor G D).obj U ⟶ (pullbackFunctor b).obj V) :
    (reindexFunctor G D).map (exactLift G b U V g) ≫
      (reindexPullbackSquareIso G b).hom.app (exactObj G b U V g) ≫
        (pullbackFunctor b).map (exactProj G b U V g) = g := by
  change (reindexFunctor G D).map (exactLift G b U V g) ≫ 𝟙 _ ≫
    (pullbackFunctor b).map (exactProj G b U V g) = g
  refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
  apply ObjectProperty.hom_ext
  refine CommaMorphism.ext ?_ ?_
  · apply ObjectProperty.hom_ext
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (pullback.lift_fst _ _ _))).trans ?_
      exact (congrArg (fun m => m.hom) g.hom.w).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (pullback.lift_snd _ _ _))).trans ?_
      exact pullback.lift_snd _ _ _
  · change G.op.map (𝟙 U.1.right) ≫ g.hom.right = g.hom.right
    rw [G.op.map_id]
    exact Category.id_comp _

/-- Base change commutes with reindexing as an exact square. -/
theorem reindexPullbackSquare_guitartExact (G : C ⥤ C) (b : D ⟶ E) :
    TwoSquare.GuitartExact (T := pullbackFunctor (Functor.whiskerLeft G.op b))
      (L := reindexFunctor G E) (R := reindexFunctor G D) (B := pullbackFunctor b)
      (reindexPullbackSquareIso G b).hom := by
  rw [TwoSquare.guitartExact_iff_isConnected_rightwards]
  intro U V g
  let w : TwoSquare (pullbackFunctor (Functor.whiskerLeft G.op b)) (reindexFunctor G E)
      (reindexFunctor G D) (pullbackFunctor b) := (reindexPullbackSquareIso G b).hom
  change IsConnected (w.StructuredArrowRightwards g)
  let Z0 := TwoSquare.StructuredArrowRightwards.mk w g (exactObj G b U V g)
    (exactLift G b U V g) (exactProj G b U V g) (exactLift_proj G b U V g)
  have key : ∀ X : w.StructuredArrowRightwards g, Zigzag X Z0 := by
    intro X
    obtain ⟨W, a, c, comm, rfl⟩ := TwoSquare.StructuredArrowRightwards.mk_surjective X
    let g1 : (reindexFunctor G D).obj U ⟶
        (pullbackFunctor b).obj ((reindexFunctor G E).obj W) :=
      (reindexFunctor G D).map a ≫ w.app W
    have h1 : (reindexFunctor G D).map (exactLift G b U _ g1) ≫ w.app (exactObj G b U _ g1) ≫
        (pullbackFunctor b).map (exactProj G b U _ g1 ≫ c) = g := by
      rw [Functor.map_comp]
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ (pullbackFunctor b).map c)
        ((Category.assoc _ _ _).trans (exactLift_proj G b U _ g1))).trans ?_
      exact (Category.assoc _ _ _).trans comm
    let Z1 := TwoSquare.StructuredArrowRightwards.mk w g (exactObj G b U _ g1)
      (exactLift G b U _ g1) (exactProj G b U _ g1 ≫ c) h1
    have hδ : g1.hom.right = G.op.map a.hom.right := Category.comp_id _
    let k : exactObj G b U _ g1 ⟶ W :=
      ObjectProperty.homMk ⟨ObjectProperty.homMk
          (pullback.snd (E.map g1.hom.right).hom ((reindexFunctor G E).obj W).1.hom.hom),
        a.hom.right, by
        apply ObjectProperty.hom_ext
        change pullback.snd (E.map g1.hom.right).hom ((reindexFunctor G E).obj W).1.hom.hom ≫
            W.1.hom.hom =
          pullback.fst (E.map g1.hom.right).hom ((reindexFunctor G E).obj W).1.hom.hom ≫
            (E.map (G.op.map a.hom.right)).hom
        rw [← hδ]
        exact pullback.condition.symm⟩
    have hk1 : exactLift G b U _ g1 ≫ (pullbackFunctor (Functor.whiskerLeft G.op b)).map k = a := by
      apply ObjectProperty.hom_ext
      refine CommaMorphism.ext ?_ ?_
      · apply ObjectProperty.hom_ext
        apply pullback.hom_ext
        · refine (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
          refine ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (pullback.lift_fst _ _ _))).trans ?_
          exact (congrArg (fun m => m.hom) a.hom.w).symm
        · refine (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
          refine ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (pullback.lift_snd _ _ _))).trans ?_
          refine (pullback.lift_snd _ _ _).trans ?_
          exact congrArg (· ≫ _) (Category.comp_id a.hom.left.hom)
      · exact Category.id_comp _
    have hk2 : (reindexFunctor G E).map k ≫ c = exactProj G b U _ g1 ≫ c := by
      refine congrArg (· ≫ c) ?_
      apply ObjectProperty.hom_ext
      refine CommaMorphism.ext ?_ ?_
      · apply ObjectProperty.hom_ext
        rfl
      · exact hδ.symm
    have hright : g.hom.right = g1.hom.right ≫ c.hom.right := by
      refine (congrArg (fun q => q.hom.right) comm.symm).trans ?_
      change G.op.map a.hom.right ≫ 𝟙 _ ≫ c.hom.right = g1.hom.right ≫ c.hom.right
      refine (congrArg (_ ≫ ·) (Category.id_comp c.hom.right)).trans ?_
      exact congrArg (· ≫ c.hom.right) hδ.symm
    have hcond : pullback.fst (E.map g1.hom.right).hom ((reindexFunctor G E).obj W).1.hom.hom ≫
          (E.map g.hom.right).hom =
        (pullback.snd (E.map g1.hom.right).hom ((reindexFunctor G E).obj W).1.hom.hom ≫
          c.hom.left.hom) ≫ V.1.hom.hom := by
      have hE : (E.map g.hom.right).hom =
          (E.map g1.hom.right).hom ≫ (E.map c.hom.right).hom := by
        exact (congrArg (fun q => (E.map q).hom) hright).trans
          (congrArg InducedCategory.Hom.hom (E.map_comp g1.hom.right c.hom.right))
      have hc : c.hom.left.hom ≫ V.1.hom.hom =
          ((reindexFunctor G E).obj W).1.hom.hom ≫ (E.map c.hom.right).hom :=
        congrArg (fun m => m.hom) c.hom.w
      rw [hE]
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ (E.map c.hom.right).hom) pullback.condition).trans ?_
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hc.symm).trans (Category.assoc _ _ _).symm)
    let m : exactObj G b U _ g1 ⟶ exactObj G b U V g :=
      ObjectProperty.homMk ⟨ObjectProperty.homMk
          (pullback.lift (pullback.fst (E.map g1.hom.right).hom
              ((reindexFunctor G E).obj W).1.hom.hom)
            (pullback.snd (E.map g1.hom.right).hom ((reindexFunctor G E).obj W).1.hom.hom ≫
              c.hom.left.hom) hcond), 𝟙 U.1.right, by
        apply ObjectProperty.hom_ext
        refine (pullback.lift_fst _ _ _).trans ?_
        exact ((congrArg (fun m => _ ≫ m.hom) ((G.op ⋙ E).map_id U.1.right)).trans
          (Category.comp_id _)).symm⟩
    have hm1 : exactLift G b U _ g1 ≫ (pullbackFunctor (Functor.whiskerLeft G.op b)).map m =
        exactLift G b U V g := by
      apply ObjectProperty.hom_ext
      refine CommaMorphism.ext ?_ ?_
      · apply ObjectProperty.hom_ext
        apply pullback.hom_ext
        · refine (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
          refine ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (pullback.lift_fst _ _ _))).trans ?_
          refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
          exact (congrArg (fun m => U.1.hom.hom ≫ m.hom) ((G.op ⋙ D).map_id U.1.right)).trans
            (Category.comp_id _)
        · refine (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
          refine ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (pullback.lift_snd _ _ _))).trans ?_
          refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
          apply pullback.hom_ext
          · refine (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
            exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
          · refine (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
            refine (Category.assoc _ _ _).symm.trans ?_
            refine (congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_
            refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
            refine (congrArg (· ≫ c.hom.left.hom)
              (congrArg (· ≫ _) (Category.comp_id a.hom.left.hom))).trans ?_
            refine Eq.trans ?_ (congrArg (fun q => q.hom.left.hom ≫
              pullback.snd (b.app V.1.right).hom V.1.hom.hom) comm)
            refine (Category.assoc _ _ _).trans (Eq.symm ?_)
            refine (congrArg (· ≫ pullback.snd (b.app V.1.right).hom V.1.hom.hom)
              (congrArg (· ≫ ((pullbackFunctor b).map c).hom.left.hom)
                (Category.comp_id a.hom.left.hom))).trans ?_
            exact (Category.assoc _ _ _).trans
              (congrArg (a.hom.left.hom ≫ ·) (pullback.lift_snd _ _ _))
      · exact Category.id_comp _
    have hm2 : (reindexFunctor G E).map m ≫ exactProj G b U V g = exactProj G b U _ g1 ≫ c := by
      apply ObjectProperty.hom_ext
      refine CommaMorphism.ext ?_ ?_
      · apply ObjectProperty.hom_ext
        exact pullback.lift_snd _ _ _
      · change G.op.map (𝟙 U.1.right) ≫ g.hom.right = g1.hom.right ≫ c.hom.right
        rw [G.op.map_id]
        exact (Category.id_comp _).trans hright
    let f1 : Z1 ⟶ TwoSquare.StructuredArrowRightwards.mk w g W a c comm :=
      StructuredArrow.homMk (CostructuredArrow.homMk k hk2) (CostructuredArrow.hom_ext _ _ hk1)
    let f2 : Z1 ⟶ Z0 :=
      StructuredArrow.homMk (CostructuredArrow.homMk m hm2) (CostructuredArrow.hom_ext _ _ hm1)
    exact (Zigzag.of_inv f1).trans (Zigzag.of_hom f2)
  have : Nonempty (w.StructuredArrowRightwards g) := ⟨Z0⟩
  exact zigzag_isConnected fun X Y => (key X).trans (key Y).symm

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
