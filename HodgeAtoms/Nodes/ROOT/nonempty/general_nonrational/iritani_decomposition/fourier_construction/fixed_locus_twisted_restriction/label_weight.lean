module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_weight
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

/-- A scalar formula for all labelled cells computes every quotient
label by taking the cell with reciprocal group parameter. -/
theorem bigJFixed_label_weight
    (w : StackActionQuotientLabelledCellWitness G F G (Iso.refl G)
      (groupSchemeActionProjectionPseudofunctor (G).X X)
      (trivialDmStackGroupAction G F).smul rfl rfl)
    {j : (P).1 ⟶ (D).comp (sliceExtension (P).1)}
    (hj : IsSliceInclusion.{1,0,0,1} (P).1 j)
    (L : StackFiniteLocallyFreeModule (stackActionQuotient G F A).X)
    (U : Over S) (x : F.val.obj ⟨op U⟩)
    (r : (U ⟶ G.X) → Γ(U.left, ⊤)) :
    let b := (inclFibre (F := F.val) U.left U.hom).obj x
    let t := (stackActionQuotientAtlasMap G F A).left
    let I := Pseudofunctor.CoGrothendieck.ι (sliceExtension (P).1) U.left
    (∀ (a : (schemeOverStack (G).X).X.toSchPseudofunctor.obj ⟨op U.left⟩)
      (i : ((schemeOverStack (G).X).toBase.app ⟨op U.left⟩).toFunctor.obj a ≅
        ((X).toBase.app ⟨op U.left⟩).toFunctor.obj b),
      let g := ((yonedaGrp.map (Iso.refl G).hom).app (op U)).hom
        (sliceExtensionActionGroupPoint (T := G) (F := F.val) F.property.1 F.property.2 U.left ⟨a,b,i⟩)
      let f : (t.app ⟨op U.left⟩).toFunctor.obj b ⟶ (t.app ⟨op U.left⟩).toFunctor.obj b :=
        (Pseudofunctor.StrongTrans.isoApp w.cell ⟨op U.left⟩).hom.toNatTrans.app ⟨a,b,i⟩
      ∃ hb, bigJFixed_scalar_action L (I.map f) hb (r g⁻¹)) →
    ∀ (g : U ⟶ G.X) s, L.carrier.val.map (bigJFixed_label_loop (Y := sliceExtension (P).1)
      (H := G) («X» := F) U x g (w.quotient ≫ (π).whiskerLeft j)).op s =
        gammaSmul' L (r g) s := by
  intro b t I h g
  let a : (schemeOverStack G.X).X.toSchPseudofunctor.obj ⟨op U.left⟩ := ⟨⟨(g⁻¹).left⟩⟩
  let i : ((schemeOverStack G.X).toBase.app ⟨op U.left⟩).toFunctor.obj a ≅
      ((X).toBase.app ⟨op U.left⟩).toFunctor.obj b := eqToIso (by
    apply ULift.ext
    apply Discrete.ext
    exact Over.w g⁻¹)
  let v := ((yonedaGrp.map (Iso.refl G).hom).app (op U)).hom
    (sliceExtensionActionGroupPoint (T := G) (F := F.val) F.property.1 F.property.2 U.left ⟨a,b,i⟩)
  have hv : (v⁻¹ : U ⟶ G.X) = g := by
    suffices h : (v : U ⟶ G.X) = g⁻¹ from (congrArg Inv.inv h).trans (inv_inv g)
    apply Over.OverMorphism.ext
    change (𝟙 U.left ≫ (g⁻¹).left) ≫ 𝟙 _ = _
    rw [Category.id_comp,Category.comp_id]
  have hh := bigJFixed_cell_weight G F w hj L U x a i (r v⁻¹) (h a i)
  rw [← hv]
  exact hh
end HodgeAtoms
