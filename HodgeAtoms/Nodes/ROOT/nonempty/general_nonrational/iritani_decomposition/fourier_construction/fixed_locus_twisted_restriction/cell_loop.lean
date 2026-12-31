module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_inclusion.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.cell_line
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.witness_label

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
variable {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
variable (F : FppfSliceStack S)
local notation "X" => StackOver.ofSlice F.val F.property.1 F.property.2
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor
local notation "D" => (Over.forget S).op.toPseudofunctor
local notation "A" => trivialCoherentAction (yonedaGrp.obj G) F.val
local notation "P" => stackActionQuotientSlicePresentation G F A
attribute [local irreducible] stackActionQuotientSlicePresentation

/-- The atlas cell and the inverse label in the fibre agree up to
vertical conjugation. -/
theorem bigJFixed_cell_fibre
    (w : StackActionQuotientLabelledCellWitness G F G (Iso.refl G)
      (groupSchemeActionProjectionPseudofunctor (G).X X)
      (trivialDmStackGroupAction G F).smul rfl rfl)
    (U : Over S) (x : F.val.obj ⟨op U⟩)
    (a : (schemeOverStack (G).X).X.toSchPseudofunctor.obj ⟨op U.left⟩) (i : ((schemeOverStack (G).X).toBase.app ⟨op U.left⟩).toFunctor.obj a ≅
      ((X).toBase.app ⟨op U.left⟩).toFunctor.obj ((inclFibre (F := F.val) U.left U.hom).obj x)) :
    let b := (inclFibre (F := F.val) U.left U.hom).obj x
    let t := (stackActionQuotientAtlasMap G F A).left
    let g := ((yonedaGrp.map (Iso.refl G).hom).app (op U)).hom
      (sliceExtensionActionGroupPoint (T := G) (F := F.val) F.property.1 F.property.2 U.left ⟨a,b,i⟩)
    let v := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
    let y := (w.quotient.app ⟨v⟩).toFunctor.obj x
    let J := inclFibre (F := (P).1) U.left U.hom
    ∃ e : (t.app ⟨op U.left⟩).toFunctor.obj b ≅ J.obj y,
      (Pseudofunctor.StrongTrans.isoApp w.cell ⟨op U.left⟩).hom.toNatTrans.app ⟨a,b,i⟩ ≫ e.hom =
      e.hom ≫ J.map (trivialActionLabelIso (yonedaGrp.obj G) F.val (P).1 w.quotient U g⁻¹ x).hom := by
  intro b t g v y J
  obtain ⟨c,⟨h,he⟩,hc⟩ := witness_cell_conjugate_label G F G (Iso.refl G) w U.left ⟨a,b,i⟩
  let Z := (P).1
  let r := (t.app ⟨op U.left⟩).toFunctor.obj b
  let s := J.obj y
  let q := totalProj Z
  have hf : q.IsHomLift (𝟙 U.left) c.hom := by
    refine IsHomLift.of_fac q _ _ r.2 s.2 ?_
    change 𝟙 U.left = _ ≫ c.hom.base.left ≫ _
    rw [he,Over.eqToHom_left,eqToHom_trans,eqToHom_trans,eqToHom_refl]
  let : q.IsHomLift (Iso.refl U.left).hom c.hom := hf
  let e : r ≅ s :=
    ⟨⟨c.hom,hf⟩,⟨c.inv,IsHomLift.inv_lift_inv q (Iso.refl U.left) c⟩,
      Subtype.ext c.hom_inv_id,Subtype.ext c.inv_hom_id⟩
  let f := (Pseudofunctor.StrongTrans.isoApp w.cell ⟨op U.left⟩).hom.toNatTrans.app ⟨a,b,i⟩
  let l := (trivialActionLabelIso (yonedaGrp.obj G) F.val Z w.quotient U g⁻¹ x).hom
  have hfe : f ≫ e.hom = e.hom ≫ J.map l := by
    apply Subtype.ext
    exact (Iso.eq_inv_comp c).mp hc.symm |>.symm
  exact ⟨e,hfe⟩

/-- Compose a fibre conjugacy with an absolute vertical comparison. -/
theorem bigJFixed_vertical_square {Y : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {V : Scheme.{0}} {r s z : Y.obj ⟨op V⟩} (f : r ⟶ r) (l : s ⟶ s)
    (he : ∃ e : r ≅ s, f ≫ e.hom = e.hom ≫ l) :
    let I := Pseudofunctor.CoGrothendieck.ι Y V
    ∀ (d : I.obj s ≅ I.obj z), d.hom.base = 𝟙 V →
    ∀ (u : I.obj z ⟶ I.obj z), I.map l ≫ d.hom = d.hom ≫ u →
    ∃ m : I.obj r ≅ I.obj z, m.hom.base = 𝟙 V ∧ I.map f ≫ m.hom = m.hom ≫ u := by
  intro I d hd u hu
  obtain ⟨e,hfe⟩ := he
  refine ⟨I.mapIso e ≪≫ d,?_,?_⟩
  · change 𝟙 V ≫ d.hom.base = _
    rw [hd,Category.id_comp]
  · have h₁ : CommSq f e.hom e.hom l := ⟨hfe⟩
    have h₂ : CommSq (I.map l) d.hom d.hom u := ⟨hu⟩
    exact ((I.map_commSq h₁).vert_comp h₂).w

end HodgeAtoms
