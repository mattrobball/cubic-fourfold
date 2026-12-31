module

public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_triv_forget
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_labelled_charts
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.section_evaluation_cartesian

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u
variable {S : Scheme.{u}} (G : Grp (Over S))

set_option backward.isDefEq.respectTransparency false

/-- Pull a torsor section back along an arrow, retaining the comparison. -/
theorem contact_aligned_section
    {x y : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck} (φ : x ⟶ y)
    (s : y.base ⟶ ((torsorTotalSpace G).obj y).X) (hs : s ≫ y.fiber.π = 𝟙 _) :
    ∃ t : x.base ⟶ ((torsorTotalSpace G).obj x).X, t ≫ x.fiber.π = 𝟙 _ ∧
      t ≫ ((torsorTotalSpace G).map φ).hom = φ.base ≫ s := by
  let m : QuotientStackHom x.fiber (QuotientStack.pullbackObj φ.base y.fiber) := φ.fiber
  have := m.isIso
  have h : (φ.base ≫ s) ≫ y.fiber.π = 𝟙 x.base ≫ φ.base := by
    rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  let t := pullback.lift (φ.base ≫ s) (𝟙 _) h
  refine ⟨t ≫ inv m.u, ?_, ?_⟩
  · have e : inv m.u ≫ x.fiber.π = pullback.snd y.fiber.π φ.base :=
      (IsIso.inv_comp_eq m.u).2 m.overT.symm
    rw [Category.assoc, e]
    exact pullback.lift_snd _ _ _
  change (t ≫ inv m.u) ≫ m.u ≫ pullback.fst y.fiber.π φ.base = _
  rw [Category.assoc, IsIso.inv_hom_id_assoc]
  exact pullback.lift_fst _ _ _

/-- The square with the trivial torsor gives a section of the torsor in the
actual quotient presentation on every chart object. -/
theorem contact_unit_section [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
      (stackActionQuotient G X A).X)
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (sq : IsTwoCartesian k (StackOver.ofSlice X.val X.property.1 X.property.2).toBase
      (stackActionQuotientForget G X A).left t)
    (ht : ∀ (U : Scheme.{u}) (x : U ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
          ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
    (U : Scheme.{u})
    (x : (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.obj ⟨op U⟩) :
    let P := stackActionQuotientSlicePresentation G X A
    let B := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let y := B.obj ⟨U, (k.app ⟨op U⟩).toFunctor.obj x⟩
    ∃ s : y.base.base ⟶ ((torsorTotalSpace G).obj y.base).X,
      s ≫ y.base.fiber.π = 𝟙 _ := by
  intro P B y
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let c := sliceExtensionTotalComparison P.1
  let z : (stackActionQuotient G X A).X.toSchPseudofunctor.CoGrothendieck :=
    ⟨U, (k.app ⟨op U⟩).toFunctor.obj x⟩
  let v := (((StackOver.ofSlice X.val X.property.1 X.property.2).toBase.app
    ⟨op U⟩).toFunctor.obj x).down.as
  obtain ⟨cell⟩ := sq.twoCell
  obtain ⟨e, _⟩ := ht U v
  let f := (cell.hom.as.app ⟨op U⟩).toNatTrans.app x
  let b := (Pseudofunctor.CoGrothendieck.ι
    (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor U).map f
  let φ : y.base ⟶ (trivialTorsorFunctor G).obj (Over.mk v) :=
    (stackActionQuotientSliceForgetTotalIso G X A).inv.app (c.obj z) ≫
    (stackActionQuotientForgetTotalIso G X A).inv.app z ≫
    (sliceExtensionTotalComparison H).map b ≫ e.hom
  let tr := trivialTorsorPointedFamily G
  exact torsor_exists_section G φ (tr.sec (Over.mk v)) (tr.sec_π (Over.mk v))

end HodgeAtoms.Stack
