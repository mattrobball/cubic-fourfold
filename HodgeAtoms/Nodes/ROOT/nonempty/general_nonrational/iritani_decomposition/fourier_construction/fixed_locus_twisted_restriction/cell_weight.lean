module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_loop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_smul
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.witness_label

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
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

/-- The scalar of the atlas cell computes the action at the
inverse label of the quotient cocone over the same test scheme. -/
theorem bigJFixed_cell_weight
    (w : StackActionQuotientLabelledCellWitness G F G (Iso.refl G)
      (groupSchemeActionProjectionPseudofunctor (G).X X)
      (trivialDmStackGroupAction G F).smul rfl rfl)
    {j : (P).1 ⟶ (D).comp (sliceExtension (P).1)}
    (hj : IsSliceInclusion.{1,0,0,1} (P).1 j)
    (L : StackFiniteLocallyFreeModule (stackActionQuotient G F A).X)
    (U : Over S) (x : F.val.obj ⟨op U⟩)
    (a : (schemeOverStack (G).X).X.toSchPseudofunctor.obj ⟨op U.left⟩) (i : ((schemeOverStack (G).X).toBase.app ⟨op U.left⟩).toFunctor.obj a ≅
      ((X).toBase.app ⟨op U.left⟩).toFunctor.obj ((inclFibre (F := F.val) U.left U.hom).obj x)) :
    let b := (inclFibre (F := F.val) U.left U.hom).obj x
    let t := (stackActionQuotientAtlasMap G F A).left
    let I := Pseudofunctor.CoGrothendieck.ι (sliceExtension (P).1) U.left
    let g := ((yonedaGrp.map (Iso.refl G).hom).app (op U)).hom
      (sliceExtensionActionGroupPoint (T := G) (F := F.val) F.property.1 F.property.2 U.left ⟨a,b,i⟩)
    let f : (t.app ⟨op U.left⟩).toFunctor.obj b ⟶ (t.app ⟨op U.left⟩).toFunctor.obj b :=
      (Pseudofunctor.StrongTrans.isoApp w.cell ⟨op U.left⟩).hom.toNatTrans.app ⟨a,b,i⟩
    ∀ r : Γ(U.left, ⊤), (∃ hb, bigJFixed_scalar_action L (I.map f) hb r) →
      ∀ s, L.carrier.val.map (bigJFixed_label_loop (Y := sliceExtension (P).1) (H := G)
        («X» := F) U x g⁻¹ (w.quotient ≫ (π).whiskerLeft j)).op s = gammaSmul' L r s := by
  intro b t I g f r h
  obtain ⟨hb,hs⟩ := h
  exact bigJFixed_label_smul G F (Z := (P).1) w.quotient hj L U x g⁻¹ f
    (bigJFixed_cell_fibre G F w U x a i) r (bigJFixed_carrier_scalar L _ hb r hs)
end HodgeAtoms
