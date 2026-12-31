module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.cartesian_transport_equiv
import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Pasting a fibre-product commutation cell with a projection, over free morphisms. -/
private def torsorOpenBundle_transport_cell {Ws Xs Ys Zs Ts : SchPseudofunctor.{u}}
    {fst : Ws ⟶ Xs} {snd : Ws ⟶ Ys} {ψ : Xs ⟶ Zs} {jp : Ys ⟶ Zs} {ft : Zs ⟶ Ts}
    (comm : fst ≫ ψ ≅ snd ≫ jp) :
    fst ≫ (ψ ≫ ft) ≅ snd ≫ (jp ≫ ft) :=
  (α_ fst ψ ft).symm ≪≫ Bicategory.whiskerRightIso comm ft ≪≫ α_ snd jp ft

/-- The unit-counit pasting cell for a fibrewise equivalence, over free morphisms. -/
def torsorOpenBundle_kappa_cell {Ws Xs Ys : SchPseudofunctor.{u}}
    {qB : Ws ⟶ Ys} {inv : Ys ⟶ Xs} {ft : Xs ⟶ Ys}
    (c1 : inv ≫ ft ≅ 𝟙 Ys) :
    (𝟙 Ws) ≫ qB ≅ (qB ≫ inv) ≫ ft :=
  (λ_ qB) ≪≫ (ρ_ qB).symm ≪≫ Bicategory.whiskerLeftIso qB c1.symm ≪≫ (α_ qB inv ft).symm

/-- Component computation for the transported commutation cell: whiskering a commutation
cell by a strong transformation postcomposes each component with the functor. -/
private lemma transport_cell_comp {Ws Xs Ys Zs Ts : SchPseudofunctor.{u}}
    {fst : Ws ⟶ Xs} {snd : Ws ⟶ Ys} {ψ : Xs ⟶ Zs} {jp : Ys ⟶ Zs} {ft : Zs ⟶ Ts}
    (comm : fst ≫ ψ ≅ snd ≫ jp) (t : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (Ws.obj t)) :
    ((torsorOpenBundle_transport_cell comm).hom.as.app t).toNatTrans.app x =
      (ft.app t).toFunctor.map ((comm.hom.as.app t).toNatTrans.app x) := by
  simp only [torsorOpenBundle_transport_cell, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom]
  rw [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app]
  let β0 : Cat.Hom₂ (fst.app t ≫ ψ.app t) (snd.app t ≫ jp.app t) := comm.hom.as.app t
  change (((α_ (fst.app t) (ψ.app t) (ft.app t)).inv ≫ (β0 ▷ (ft.app t)) ≫
      (α_ (snd.app t) (jp.app t) (ft.app t)).hom).toNatTrans.app x) =
    ((ft.app t).toFunctor.map (β0.toNatTrans.app x))
  rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerRight_app,
    Cat.associator_inv_toNatTrans, Cat.associator_hom_toNatTrans]
  simp only [Functor.associator_inv_app, Functor.associator_hom_app,
    Cat.Hom.comp_toFunctor, Functor.comp_obj,
    Category.id_comp, Category.comp_id]

/-- Transport of the 2-Cartesian square of a 2-fibre product along a fibrewise equivalence
of bases: if `ft : Q → BT` is an equivalence on every scheme fibre, the square of
`B ×_Q U` over `BT` via `ψ ≫ ft` and `jp ≫ ft` is 2-Cartesian. -/
theorem torsorOpenBundle_cartesian_transport {SS : Scheme.{u}} {Qs BTs Bs U0s : StackOver SS}
    (ft : StackOver.Hom Qs BTs) (hft : ft.left.IsFiberwiseEquiv)
    (ψ : StackOver.Hom Bs Qs) (jp : StackOver.Hom U0s Qs) :
    IsTwoCartesian (StackOver.twoFibreProductFst ψ jp).left
      (StackOver.twoFibreProductSnd ψ jp).left
      (ψ.left.vcomp ft.left) (jp.left.vcomp ft.left) := by
  classical
  obtain ⟨⟨_, _, _, P, k, l, β, hβ⟩, hP, hk, hl⟩ :=
    stackTwoFibreProductCartesianCell_isTwoCartesian ψ.left jp.left
  change P = (StackOver.twoFibreProduct ψ jp).X.toSchPseudofunctor at hP
  subst P
  change HEq k (StackOver.twoFibreProductFst ψ jp).left at hk
  change HEq l (StackOver.twoFibreProductSnd ψ jp).left at hl
  cases eq_of_heq hk; cases eq_of_heq hl
  let cellIso : @Iso ((StackOver.twoFibreProduct ψ jp).X.toSchPseudofunctor ⟶
      BTs.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((StackOver.twoFibreProductFst ψ jp).left.vcomp (ψ.left.vcomp ft.left))
      ((StackOver.twoFibreProductSnd ψ jp).left.vcomp (jp.left.vcomp ft.left)) :=
    torsorOpenBundle_transport_cell β
  refine ⟨{
    isGroupoidValued_source := fun b => Bs.X.isGroupoid b
    isGroupoidValued_target := fun b => BTs.X.isGroupoid b
    isGroupoidValued_base := fun b => U0s.X.isGroupoid b
    apex := (StackOver.twoFibreProduct ψ jp).X.toSchPseudofunctor
    fst := (StackOver.twoFibreProductFst ψ jp).left
    snd := (StackOver.twoFibreProductSnd ψ jp).left
    comm := cellIso
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  let t := LocallyDiscrete.mk b
  let ftT := (ft.left.app t).toFunctor
  have hftT : ftT.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff ft.left).mp hft t.as.unop
  let E := ftT.asEquivalence
  let ψT := (ψ.left.app t).toFunctor
  let jpT := (jp.left.app t).toFunctor
  let fstT := ((StackOver.twoFibreProductFst ψ jp).left.app t).toFunctor
  let sndT := ((StackOver.twoFibreProductSnd ψ jp).left.app t).toFunctor
  let cellTFt : fstT ⋙ ψT ≅ sndT ⋙ jpT :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β t)
  let F : (StackOver.twoFibreProduct ψ jp).X.toSchPseudofunctor.obj t ⥤
      CategoricalPullback ψT jpT :=
    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison fstT sndT ψT jpT cellTFt
  have hF : F.IsEquivalence := hβ b
  haveI : ftT.IsEquivalence := hftT
  have hGequiv : (Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase ψT jpT ftT).IsEquivalence :=
    categoricalPullback_mapBase_isEquivalence ψT jpT ftT
  let cell' : fstT ⋙ (ψT ⋙ ftT) ≅ sndT ⋙ (jpT ⋙ ftT) :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellIso t)
  let F' : (StackOver.twoFibreProduct ψ jp).X.toSchPseudofunctor.obj t ⥤
      CategoricalPullback (ψT ⋙ ftT) (jpT ⋙ ftT) :=
    Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison fstT sndT
      (ψT ⋙ ftT) (jpT ⋙ ftT) cell'
  have hcell' : ∀ x, cell'.hom.app x = ftT.map (cellTFt.hom.app x) := by
    intro x
    have hFx : (F'.obj x).iso.hom = ftT.map (cellTFt.hom.app x) := by
      have hstep : (F'.obj x).iso.hom =
          ((torsorOpenBundle_transport_cell β).hom.as.app t).toNatTrans.app x := by
        show ((Pseudofunctor.StrongTrans.isoApp (torsorOpenBundle_transport_cell β) t).hom.toNatTrans).app x = _
        simp only [Pseudofunctor.StrongTrans.isoApp_hom]
        exact rfl
      rw [hstep]
      have htc := transport_cell_comp (fst := Over.Hom.left (StackOver.twoFibreProductFst ψ jp))
        (snd := Over.Hom.left (StackOver.twoFibreProductSnd ψ jp))
        (ψ := Over.Hom.left ψ) (jp := Over.Hom.left jp) (ft := Over.Hom.left ft) β t x
      have h1 : cellTFt.hom.app x = (β.hom.as.app t).toNatTrans.app x := by
        show ((Pseudofunctor.StrongTrans.isoApp β t).hom.toNatTrans).app x = _
        simp only [Pseudofunctor.StrongTrans.isoApp_hom]
      exact htc.trans (by rw [h1]; rfl)
    have hcellx : cell'.hom.app x = (F'.obj x).iso.hom := by
      have h := congrArg Iso.hom
        (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison_obj_iso
          fstT sndT (ψT ⋙ ftT) (jpT ⋙ ftT) cell' x)
      rw [Iso.app_hom] at h
      exact h.symm
    rw [hcellx]
    exact hFx
  haveI : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      fstT sndT ψT jpT cellTFt).IsEquivalence := hF
  haveI := hGequiv
  have hcomp : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
        fstT sndT ψT jpT cellTFt ⋙
      Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase ψT jpT ftT).IsEquivalence :=
    (CategoryTheory.Equivalence.trans
      (CategoryTheory.Functor.asEquivalence
        (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
          fstT sndT ψT jpT cellTFt))
      (CategoryTheory.Functor.asEquivalence
        (Stacks.CategoryTheory.Limits.CategoricalPullback.mapBase ψT jpT ftT))).isEquivalence_functor
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (categoricalPullback_squareComparison_mapBase_iso fstT sndT ψT jpT ftT cellTFt cell' hcell')
    hcomp


end HodgeAtoms.Stack
