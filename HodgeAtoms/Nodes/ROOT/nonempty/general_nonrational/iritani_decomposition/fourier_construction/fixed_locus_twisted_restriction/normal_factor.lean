module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.basis_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.laurent_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.support_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_closed
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_avoid.api
public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_correction
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ



local notation "Λ" => Polynomial ℂ

open MonoidalCategory CartesianMonoidalCategory QRR
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Concrete cap by the normal weights on the quotient of the represented fixed image. -/
def bigJFixedNormalCap (F : SmoothProjectiveComplexVariety)
    {Y : Over S} (i : F.over ⟶ Y)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (StackOver.ofSlice H.val H.property.1 H.property.2))
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (x y : LocalizedEquivariantChow (trivialEquivariantDMStack H hH 1))
    (f : StackInGroupoids.Hom (StackOver.ofSlice H.val H.property.1 H.property.2).X
      (schemeStack Y.left)) : Prop :=
    let Fc := trivialEquivariantDMStack H hH 1
    let G := Fc.toStackOver
    let Z : StackOver S := ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩
    (∃ (w : StackOver.Hom Z G), w.left.IsFiberwiseEquiv ∧
      (∀ (Z : Scheme.{0}) (k : Z ⟶ F.scheme),
        (((w.left.vcomp f).app ⟨op Z⟩).toFunctor.obj ⟨⟨k⟩⟩).down.as = k ≫ i.left) ∧
      ∃ (d : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) H H
        (trivialCoherentAction (yonedaGrp.obj T) H.val) (𝟙 _) d)
        (B : Wt → StackFiniteLocallyFreeModule G.X),
        (∀ j, Nonempty (((stackFiniteLocallyFree_pullback w.left (B j)).pullback
          ⟨F.scheme, ⟨⟨𝟙 F.scheme⟩⟩⟩).obj ≅ (V j).obj)) ∧
        y = localizedEquivariantChowCap Fc
          (((Finset.univ : Finset Wt).sort (· ≤ ·)).map (fun j =>
            characterWeightEulerFactor Fc
              (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T H d hd).left (B j))
              ((V j).rank (genericPoint F.scheme)) ((j : ℤ) • χ))).prod x)

end HodgeAtoms
