module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- Pasting a 2-cartesian square with a chart square gives an outer square
whose cell is the horizontal pasting of the two cells. -/
@[blueprint "HodgeAtoms.nodalPastedOuterSquare"]
theorem nodalPastedOuterSquare {X S Y T : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {a : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {p : StackInGroupoids.Hom Y T}
    (sq : Square[Y.toSchPseudofunctor; k, p; f, a]) (V : NodalSchemeChart p) :
    ∃ outer : Square[(schemeStack V.curve).toSchPseudofunctor;
        V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a],
      cartesianSquareCell outer = (@asIso _ _ _ _ (Bicategory.rightAdjointSquare.hcomp
          (B := SchPseudofunctor.{u})
          (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom)
        (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
          (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom)) := by
  obtain ⟨⟨hB, hD, hCb, P, kQ, lQ, β, hβ⟩, hP, hk, hl⟩ := sq
  change P = Y.toSchPseudofunctor at hP
  subst P
  change HEq kQ k at hk
  change HEq lQ p at hl
  cases eq_of_heq hk
  cases eq_of_heq hl
  obtain ⟨⟨hB2, hD2, hC', Q, i, j, α, hα⟩, hQ, hi, hj⟩ := V.cartesian
  change Q = (schemeStack V.curve).toSchPseudofunctor at hQ
  subst Q
  change HEq i V.toCurve at hi
  change HEq j (schemeStackMap V.family) at hj
  cases eq_of_heq hi
  cases eq_of_heq hj
  let cell : (V.toCurve.vcomp k) ≫ f ≅ (schemeStackMap V.family) ≫ (V.toBase.vcomp a) :=
    Pseudofunctor.StrongTrans.associator V.toCurve k f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) V.toCurve β ≪≫
      (Pseudofunctor.StrongTrans.associator V.toCurve p a).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α a ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap V.family) V.toBase a
  refine ⟨TwoCartesianSquareAt.mk
    { isGroupoidValued_source := hB
      isGroupoidValued_target := hD
      isGroupoidValued_base := hC'
      apex := (schemeStack V.curve).toSchPseudofunctor
      fst := V.toCurve.vcomp k
      snd := schemeStackMap V.family
      comm := cell
      isEquivalence := fun b => ?_ } rfl HEq.rfl HEq.rfl, ?_⟩
  · let t := LocallyDiscrete.mk b
    let A1 := (V.toCurve.app t).toFunctor
    let U1 := (schemeStackMap V.family).app t |>.toFunctor
    let P1 := (p.app t).toFunctor
    let B1 := (V.toBase.app t).toFunctor
    let A2 := (k.app t).toFunctor
    let P2 := (f.app t).toFunctor
    let B2 := (a.app t).toFunctor
    let αt : A1 ⋙ P1 ≅ U1 ⋙ B1 := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α t)
    let βt : A2 ⋙ P2 ≅ P1 ⋙ B2 := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β t)
    let cellt : (A1 ⋙ A2) ⋙ P2 ≅ U1 ⋙ (B1 ⋙ B2) :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t)
    change (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      (A1 ⋙ A2) U1 P2 (B1 ⋙ B2) cellt).IsEquivalence
    have heq : cellt = Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller
        A1 U1 P1 B1 αt A2 P2 B2 βt := by
      ext x
      simp only [cellt, αt, βt,
        Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller_hom_app,
        NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
      erw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      change ((Pseudofunctor.StrongTrans.associator V.toCurve k f).hom.as.app t ≫
          V.toCurve.app t ◁ β.hom.as.app t ≫
          (Pseudofunctor.StrongTrans.associator V.toCurve p a).inv.as.app t ≫
          α.hom.as.app t ▷ a.app t ≫
          (Pseudofunctor.StrongTrans.associator (schemeStackMap V.family)
            V.toBase a).hom.as.app t).toNatTrans.app x = _
      repeat' erw [Cat.Hom₂.comp_app]
      have h1' : ((Pseudofunctor.StrongTrans.associator V.toCurve k f).hom.as.app
            t).toNatTrans.app x =
          𝟙 ((f.app t).toFunctor.obj ((k.app t).toFunctor.obj (A1.obj x))) := by
        change (Bicategory.associator (V.toCurve.app t) (k.app t) (f.app t)).hom.toNatTrans.app
          x = _
        exact Cat.associator_hom_app _ _ _ x
      have h2' : ((Pseudofunctor.StrongTrans.associator V.toCurve p a).inv.as.app
            t).toNatTrans.app x =
          𝟙 ((a.app t).toFunctor.obj (P1.obj (A1.obj x))) := by
        change (Bicategory.associator (V.toCurve.app t) (p.app t) (a.app t)).inv.toNatTrans.app
          x = _
        exact Cat.associator_inv_app _ _ _ x
      have h3' : ((Pseudofunctor.StrongTrans.associator (schemeStackMap V.family)
              V.toBase a).hom.as.app t).toNatTrans.app x =
            𝟙 ((a.app t).toFunctor.obj (B1.obj (U1.obj x))) := by
        change (Bicategory.associator ((schemeStackMap V.family).app t) (V.toBase.app t)
          (a.app t)).hom.toNatTrans.app x = _
        exact Cat.associator_hom_app _ _ _ x
      erw [h1', Cat.whiskerLeft_app, h2', Cat.whiskerRight_app, h3']
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
      simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    rw [heq]
    haveI : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
        A2 P1 P2 B2 βt).IsEquivalence := hβ b
    exact (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_paste_iff
      A1 U1 P1 B1 αt A2 P2 B2 βt).mpr (hα b)
  · simp only [cartesianSquareCell_eq_comm, TwoCartesianSquareAt.comm_mk_self]
    apply Iso.ext
    simp only [cell, Bicategory.rightAdjointSquare.hcomp, Iso.trans_hom, asIso_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
    rfl

end HodgeAtoms
