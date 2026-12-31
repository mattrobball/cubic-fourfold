module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_loop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.contact_power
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

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
/-- The period on an absolute loop is a period on the included fibre label. -/
theorem bigJFixed_cell_loop
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (r : (A).action ⟶ (π).comp Z)
    {j : Z ⟶ (D).comp (sliceExtension Z)}
    (hj : IsSliceInclusion.{1,0,0,1} Z j)
    {hG : IsGroupoidValued (sliceExtension Z)}
    {hS : (sliceExtension Z).IsStack Scheme.fppfTopology}
    (L : StackFiniteLocallyFreeModule (⟨sliceExtension Z,hG,hS⟩ : StackInGroupoids))
    (U : Over S) (x : F.val.obj ⟨op U⟩) (m : ℕ) :
    let J := inclFibre (F := Z) U.left U.hom
    let I := Pseudofunctor.CoGrothendieck.ι (sliceExtension Z) U.left
    let p := r ≫ (π).whiskerLeft j
    (∀ (g : U ⟶ G.X) s, (fun t => L.carrier.val.map
      (bigJFixed_label_loop (Y := sliceExtension Z) (H := G) («X» := F) U x g p).op t)^[m] s = s) →
    ∀ (g : U ⟶ G.X) s, (fun t => L.carrier.val.map
      (I.map (J.map (trivialActionLabelIso (yonedaGrp.obj G) F.val Z r U g x).hom)).op t)^[m] s = s := by
  intro J I p h g
  obtain ⟨d,_,hd⟩ := bigJFixed_label_inclusion (H := G) («X» := F) r hj U x
  exact bigJFixed_loop_power L d _ _ (hd g) m (h g)

/-- A fibre intertwiner transports the period of the induced absolute loop. -/
theorem bigJFixed_fibre_power {Z : StackInGroupoids.{0}}
    (L : StackFiniteLocallyFreeModule Z) {V : Scheme.{0}}
    {x y : Z.toSchPseudofunctor.obj ⟨op V⟩} (f : x ⟶ x) (l : y ⟶ y)
    (he : ∃ e : x ≅ y, f ≫ e.hom = e.hom ≫ l) (m : ℕ) :
    let I := Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor V
    (∀ s, (fun z => L.carrier.val.map (I.map l).op z)^[m] s = s) →
    ∀ s, (fun z => L.carrier.val.map (I.map f).op z)^[m] s = s := by
  intro I h
  obtain ⟨e,he⟩ := he
  have hh : CommSq f e.hom e.hom l := ⟨he⟩
  exact bigJFixed_loop_power L (I.mapIso e) (I.map f) (I.map l) (I.map_commSq hh).w m h

/-- Periods on the included cocone give periods on the quotient atlas cell. -/
theorem bigJFixed_cell_power
    (w : StackActionQuotientLabelledCellWitness G F G (Iso.refl G)
      (groupSchemeActionProjectionPseudofunctor (G).X X)
      (trivialDmStackGroupAction G F).smul rfl rfl)
    {j : (P).1 ⟶ (D).comp (sliceExtension (P).1)}
    (hj : IsSliceInclusion.{1,0,0,1} (P).1 j)
    (L : StackFiniteLocallyFreeModule (stackActionQuotient G F A).X)
    (U : Over S) (x : F.val.obj ⟨op U⟩) (m : ℕ)
    (h : ∀ (g : U ⟶ G.X) s, (fun t => L.carrier.val.map
      (bigJFixed_label_loop (Y := sliceExtension (P).1) (H := G) («X» := F)
        U x g (w.quotient ≫ (π).whiskerLeft j)).op t)^[m] s = s)
    (a : (schemeOverStack (G).X).X.toSchPseudofunctor.obj ⟨op U.left⟩) (i : ((schemeOverStack (G).X).toBase.app ⟨op U.left⟩).toFunctor.obj a ≅
      ((X).toBase.app ⟨op U.left⟩).toFunctor.obj ((inclFibre (F := F.val) U.left U.hom).obj x)) :
    let b := (inclFibre (F := F.val) U.left U.hom).obj x
    let t := (stackActionQuotientAtlasMap G F A).left
    let I := Pseudofunctor.CoGrothendieck.ι (sliceExtension (P).1) U.left
    let f : (t.app ⟨op U.left⟩).toFunctor.obj b ⟶ (t.app ⟨op U.left⟩).toFunctor.obj b :=
      (Pseudofunctor.StrongTrans.isoApp w.cell ⟨op U.left⟩).hom.toNatTrans.app ⟨a,b,i⟩
    ∀ s, (fun z => L.carrier.val.map (I.map f).op z)^[m] s = s := by
  intro b t I f
  have he := bigJFixed_cell_fibre G F w U x a i
  let g : (yonedaGrp.obj G).obj (op U) := ((yonedaGrp.map (Iso.refl G).hom).app (op U)).hom
    (sliceExtensionActionGroupPoint (T := G) (F := F.val) F.property.1 F.property.2 U.left ⟨a,b,i⟩)
  let J := inclFibre (F := (P).1) U.left U.hom
  let l := (trivialActionLabelIso (yonedaGrp.obj G) F.val (P).1 w.quotient U g⁻¹ x).hom
  have hp := bigJFixed_cell_loop G F w.quotient hj L U x m h
  exact bigJFixed_fibre_power L (V := U.left) f (J.map l) he m (hp g⁻¹)
end HodgeAtoms
