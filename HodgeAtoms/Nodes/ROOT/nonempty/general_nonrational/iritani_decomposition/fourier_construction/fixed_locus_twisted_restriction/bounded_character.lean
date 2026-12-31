module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.infinite_label
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.detect_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.line_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_descent
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
variable (F : FppfSliceStack S)
local notation "X" => StackOver.ofSlice F.val F.property.1 F.property.2
attribute [local irreducible] stackActionQuotientSlicePresentation

/-- A common exponent on all labels at one point forces the character of
a line on the connected trivial quotient to vanish. -/
theorem bigJFixed_bounded_character (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    [instConn : ConnectedSpace (StackPoints (StackOver.ofSlice F.val F.property.1 F.property.2).X)] {desc : _}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F (trivialCoherentAction (yonedaGrp.obj G) F.val) (𝟙 _) desc)
    (L : StackFiniteLocallyFreeModule (stackActionQuotient G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).X)
    (hL : ∀ z, ∀ t : z.base, (L.pullback z).rank t = 1)
    (w : StackActionQuotientLabelledCellWitness G F G (Iso.refl G)
      (groupSchemeActionProjectionPseudofunctor (G).X X)
      (trivialDmStackGroupAction G F).smul rfl rfl)
    (x : F.val.obj ⟨op (Over.mk (𝟙 S))⟩) (m : ℕ) (hm : m ≠ 0) :
    let b := (inclFibre (F := F.val) S (𝟙 S)).obj x
    (∀ a i s, (fun t => L.carrier.val.map ((Pseudofunctor.CoGrothendieck.ι _ S).map
      (labelledCellArrow F G (Iso.refl G) w S b a i)).op t)^[m] s = s) →
    ∃ B : StackFiniteLocallyFreeModule (X).X, (∀ z, ∀ t : z.base, (B.pullback z).rank t = 1) ∧
      Nonempty (L.carrier ≅ (stackFiniteLocallyFree_pullback
        (trivialActionQuotientProjection G F desc hd).left B).carrier) := by
  intro b power
  refine bigJFixed_infinite_label.elim fun g hg => ?_
  refine (bigJFixed_realize_label G F x g).elim fun a ai => ai.elim fun i eq => ?_
  let split := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
  let g₀ : Over.mk (𝟙 S) ⟶ (G).X := 𝟙 _ ≫ (((yonedaGrp.map (Iso.refl G).hom).app (op b.1.base)).hom
    (sliceExtensionActionGroupPoint (T := G) (F := F.val)
      F.property.1 F.property.2 S ⟨a,b,i⟩))⁻¹
  have det : ∀ χ, (charUnit split χ g₀).val ^ m = 1 → χ = 0 := by
    rw [show g₀ = g from eq]
    exact fun χ => hg χ m hm
  exact bigJFixed_cell_descent (k := ℂ) F (@bigJFixed_detect_power) hF hd L hL
    G (Iso.refl G) w b a i rfl m det (power a i)
end HodgeAtoms
