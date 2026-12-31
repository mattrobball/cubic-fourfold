module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.cell_twist_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_weight
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation

set_option quotPrecheck false
set_option cleanup.letToHave false


variable {k : Type} [Field k]
attribute [local instance high] instIsNoetherianRingOfIsArtinianRing FiniteDimensional.finiteDimensional_self
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "S" => Spec (CommRingCat.of k)
local notation "G" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))
local notation "D" => (Over.forget S).op.toPseudofunctor
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor
local notation "A₁" F:max => trivialCoherentAction (yonedaGrp.obj G) (F).val
local notation "R₁" F:max => stackActionQuotientSlicePresentation G F (A₁ F)

/-- The inverse in the cell formula is exactly the inverse in the label
comparison, so the action on the quotient cocone has the indicated character. -/
theorem bigJFixed_atlas_weight (F : FppfSliceStack S)
    (w : StackActionQuotientLabelledCellWitness G F G (Iso.refl G)
      (groupSchemeActionProjectionPseudofunctor (G).X (OnBase F))
      (trivialDmStackGroupAction G F).smul rfl rfl)
    {j : (R₁ F).1 ⟶ (D).comp (sliceExtension (R₁ F).1)}
    (hj : IsSliceInclusion.{1,0,0,1} (R₁ F).1 j)
    (L : StackFiniteLocallyFreeModule (stackActionQuotient G F (A₁ F)).X)
    (v : ∀ U : Over S, (U ⟶ (G).X) → Γ(U.left, ⊤))
    (h : ∀ (V : Scheme.{0}) (b : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩)
      (a) (i : ((schemeOverStack (G).X).toBase.app ⟨op V⟩).toFunctor.obj a ≅
        ((OnBase F).toBase.app ⟨op V⟩).toFunctor.obj b)
      (x : V ⟶ S) (hx : Over.mk x = b.1.base),
      let g : b.1.base ⟶ (G).X := (((yonedaGrp.map (Iso.refl G).hom).app (op b.1.base)).hom
        (sliceExtensionActionGroupPoint (T := G) (F := F.val) F.property.1 F.property.2 V ⟨a, b, i⟩))⁻¹
      ∃ hb, bigJFixed_scalar_action L
        ((Pseudofunctor.CoGrothendieck.ι _ V).map (labelledCellArrow (k := k) F G (Iso.refl G) w V b a i)) hb
        (v (Over.mk x) (eqToHom hx ≫ g))) :
    BigJFixedLabelWeight G F (stackActionQuotient G F (A₁ F)).X
      (w.quotient ≫ (π).whiskerLeft j) L (fun U g => v U (𝟙 U ≫ g)) := by
  refine fun U x => bigJFixed_label_weight G F w hj L U x (fun g => v U (𝟙 U ≫ g)) ?_
  intro a i g f
  let b := (inclFibre (F := F.val) U.left U.hom).obj x
  exact h U.left b a i U.hom rfl
end HodgeAtoms
