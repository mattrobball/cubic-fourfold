module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.cell_twist_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.atlas_weight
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

/-- On the quotient by the trivial action of the rank one torus, a bundle pulled back from the
base and twisted by the line of a character has label weight the character: every label of the
quotient cocone acts on its sections by the character evaluated at the group point. The
statement is written with no local definitions, so that it is literally the type produced by
`bigJFixed_atlas_weight` from `bigJFixed_cell_scalar`. -/
theorem bigJFixed_twist_weight (F : FppfSliceStack S)
    (w : StackActionQuotientLabelledCellWitness G F G (Iso.refl G)
      (groupSchemeActionProjectionPseudofunctor (G).X (OnBase F))
      (trivialDmStackGroupAction G F).smul rfl rfl)
    {j : (R₁ F).1 ⟶ (D).comp (sliceExtension (R₁ F).1)}
    (hj : IsSliceInclusion.{1,0,0,1} (R₁ F).1 j)
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F
      (trivialCoherentAction (yonedaGrp.obj G) F.val) (𝟙 _) desc)
    (B : StackFiniteLocallyFreeModule (OnBase F).X)
    (split : G ≅ splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1)))
    (χ : ULift.{0} (Fin 1) →₀ ℤ) :
    BigJFixedLabelWeight G F (stackActionQuotient G F (A₁ F)).X (w.quotient ≫ (π).whiskerLeft j)
      (stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback (Z := (stackActionQuotient G F (A₁ F)).X) (Y := (OnBase F).X)
          (trivialActionQuotientProjection G F desc hd).left B)
        (stackFiniteLocallyFree_pullback (Z := (stackActionQuotient G F (A₁ F)).X)
          (Y := (quotientStackOver (G).X (Over.mk (𝟙 S))).X)
          (stackActionQuotientForget G F (A₁ F)).left (torusCharacterLine split χ)))
      (fun U g => (charUnit split χ (𝟙 U ≫ g)).val) :=
  bigJFixed_atlas_weight (k := k) F w hj _ (fun _ g => (charUnit split χ g).val)
    (bigJFixed_cell_scalar (k := k) F G (Iso.refl G) w hd B split χ)

end HodgeAtoms
