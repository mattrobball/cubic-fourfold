module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The lift of a 2-Cartesian square to the canonical 2-fibre product is a
fibrewise equivalence: at every test scheme its comparison with the
categorical pullback is the comparison functor of the given square, which is
an equivalence by 2-Cartesianness. -/
@[blueprint "is_two_cartesian_equiv_two_fibre_product_lift_is_equivalence"]
theorem twoCartesianSquareAt_lift_app_isEquivalence
    {F G H Y : SchPseudofunctor.{u}} {f : F ⟶ G} {g : H ⟶ G}
    (Q : TwoCartesianSquare f g) (k : Y ⟶ F) (p : Y ⟶ H)
    (hapex : Q.apex = Y) (hfst : HEq Q.fst k) (hsnd : HEq Q.snd p)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((twoFibreProductLift.{u, u + 1, u, u + 1} f g k p
      (TwoCartesianSquareAt.mk Q hapex hfst hsnd).comm).app b).toFunctor.IsEquivalence := by
  subst hapex
  cases eq_of_heq hfst
  cases eq_of_heq hsnd
  rw [TwoCartesianSquareAt.comm_mk_self]
  set L := ((twoFibreProductLift.{u, u + 1, u, u + 1} f g Q.fst Q.snd Q.comm).app b).toFunctor with hL
  set Φ := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app b).toFunctor (g.app b).toFunctor (Q.apex.obj b)).obj
        { fst := (Q.fst.app b).toFunctor
          snd := (Q.snd.app b).toFunctor
          iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Q.comm b) } with hΦ
  have hobj : ∀ x, (L.obj x : CategoricalPullback (f.app b).toFunctor (g.app b).toFunctor) =
      Φ.obj x := by
    intro x
    have hiso : CategoricalPullback.iso (L.obj x) = CategoricalPullback.iso (Φ.obj x) := by
      apply Iso.ext
      show (CategoricalPullback.iso
          (((twoFibreProductLift.{u, u + 1, u, u + 1} f g Q.fst Q.snd Q.comm).app b).toFunctor.obj x)).hom =
        (CategoricalPullback.iso (Φ.obj x)).hom
      rw [twoFibreProductLift_app_obj_iso_hom]
      have e1 : congrArg (f.app b).toFunctor.obj
            (twoFibreProductLift_app_obj_fst.{u, u + 1, u, u + 1} f g Q.fst Q.snd Q.comm b x) = rfl := rfl
      have e2 : (congrArg (g.app b).toFunctor.obj
            (twoFibreProductLift_app_obj_snd.{u, u + 1, u, u + 1} f g Q.fst Q.snd Q.comm b x)).symm = rfl := rfl
      rw [e1, e2]
      show eqToHom rfl ≫ (Q.comm.hom.as.app b).toNatTrans.app x ≫ eqToHom rfl =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Q.comm b)).hom.app x
      simp only [CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp,
        CategoryTheory.Category.comp_id, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_hom]
    have h1 : CategoricalPullback.fst (L.obj x) = CategoricalPullback.fst (Φ.obj x) := by
      simp only [hL, hΦ]
      simp [twoFibreProductLift_app_obj_fst,
        CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback]
    have h2 : CategoricalPullback.snd (L.obj x) = CategoricalPullback.snd (Φ.obj x) := by
      simp only [hL, hΦ]
      simp [twoFibreProductLift_app_obj_snd,
        CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback]
    show (⟨CategoricalPullback.fst (L.obj x), CategoricalPullback.snd (L.obj x),
        CategoricalPullback.iso (L.obj x)⟩ :
        CategoricalPullback (f.app b).toFunctor (g.app b).toFunctor) =
      ⟨CategoricalPullback.fst (Φ.obj x), CategoricalPullback.snd (Φ.obj x),
        CategoricalPullback.iso (Φ.obj x)⟩
    congr
  have efst : ∀ {X Y : CategoricalPullback (f.app b).toFunctor (g.app b).toFunctor} (h : X = Y),
      (eqToHom h).fst = eqToHom (congrArg CategoricalPullback.fst h) :=
    fun h => by cases h; rfl
  have esnd : ∀ {X Y : CategoricalPullback (f.app b).toFunctor (g.app b).toFunctor} (h : X = Y),
      (eqToHom h).snd = eqToHom (congrArg CategoricalPullback.snd h) :=
    fun h => by cases h; rfl
  have hfun : L = Φ := by
    refine CategoryTheory.Functor.ext hobj ?_
    intro X Y φ
    apply CategoricalPullback.hom_ext
    · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst, efst, efst]
      rw [show eqToHom (congrArg CategoricalPullback.fst (hobj X)) =
          𝟙 (CategoricalPullback.fst (L.obj X)) from rfl,
        show eqToHom (congrArg CategoricalPullback.fst (hobj Y)).symm =
          𝟙 (CategoricalPullback.fst (L.obj Y)) from rfl]
      erw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
      exact rfl
    · erw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd, esnd, esnd]
      rw [show eqToHom (congrArg CategoricalPullback.snd (hobj X)) =
          𝟙 (CategoricalPullback.snd (L.obj X)) from rfl,
        show eqToHom (congrArg CategoricalPullback.snd (hobj Y)).symm =
          𝟙 (CategoricalPullback.snd (L.obj Y)) from rfl]
      erw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
      exact rfl
  rw [hfun]
  exact Q.isEquivalence b.as

/-- A 2-Cartesian square of stacks over a field is equivalent to the canonical
2-fibre product square: there is a morphism `e` from the given apex `P'` to
the canonical 2-fibre product `P ×_Y Y'`, a fibrewise equivalence, whose
composites with the two canonical projections are 2-isomorphic to `gp` and to
`p'` respectively. -/
@[blueprint "is_two_cartesian_equiv_two_fibre_product"]
theorem isTwoCartesian_equiv_twoFibreProduct
    {K : Type u} [Field K] {Y Y' P P' : StackOver (Spec (CommRingCat.of K))}
    (g : StackOver.Hom Y' Y) (p : StackOver.Hom P Y) (p' : StackOver.Hom P' Y')
    (gp : StackOver.Hom P' P)
    (hsq : IsTwoCartesian gp.left p'.left p.left g.left) :
    ∃ e : StackOver.Hom P' (StackOver.twoFibreProduct p g),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso (P'.X.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (e.left ≫ (StackOver.twoFibreProductSnd p g).left) p'.left) ∧
      Nonempty (@Iso (P'.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (e.left ≫ (StackOver.twoFibreProductFst p g).left) gp.left) := by
  obtain ⟨Q, hapex, hfst, hsnd⟩ := hsq
  let θ : @Iso (P'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (gp.left.vcomp p.left) (p'.left.vcomp g.left) :=
    (TwoCartesianSquareAt.mk Q hapex hfst hsnd).comm
  let eL : StackInGroupoids.Hom P'.X (StackOver.twoFibreProduct p g).X :=
    twoFibreProductLift.{u, u + 1, u, u + 1} p.left g.left gp.left p'.left θ
  have hfstIso : eL ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left ≅
      gp.left :=
    twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} p.left g.left gp.left p'.left θ
  have hsndIso : eL ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left ≅
      p'.left :=
    twoFibreProductLift_sndIso.{u, u + 1, u, u + 1} p.left g.left gp.left p'.left θ
  have hequiv : eL.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    exact twoCartesianSquareAt_lift_app_isEquivalence Q gp.left p'.left hapex hfst hsnd
      (.mk (op T))
  let e : StackOver.Hom P' (StackOver.twoFibreProduct p g) :=
    StackOver.Hom.mk' eL (by
      intro T x
      have h1 := twoFibreProductLift_app_obj_fst.{u, u + 1, u, u + 1} p.left g.left gp.left p'.left θ
        (.mk (op T)) x
      change P.str (((twoFibreProductLift.{u, u + 1, u, u + 1} p.left g.left gp.left p'.left
        θ).app (.mk (op T))).toFunctor.obj x).fst = P'.str x
      refine (congrArg (fun z : P.X.toSchPseudofunctor.obj (.mk (op T)) => P.str z) h1).trans ?_
      exact gp.str_app T x)
  refine ⟨e, hequiv, ⟨hsndIso⟩, ⟨hfstIso⟩⟩

end HodgeAtoms.Stack
