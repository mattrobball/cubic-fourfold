module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor
public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Unfolding of the concrete normal cap predicate: it holds exactly when a
representing equivalence and ordinary bundles exist with the stated cap
formula. -/
theorem bigJFixedNormalCap_iff (F : SmoothProjectiveComplexVariety)
    {Y : Over S} (i : F.over ⟶ Y)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (StackOver.ofSlice H.val H.property.1 H.property.2))
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (x y : LocalizedEquivariantChow (trivialEquivariantDMStack H hH 1))
    (f : StackInGroupoids.Hom (StackOver.ofSlice H.val H.property.1 H.property.2).X
      (schemeStack Y.left)) :
    bigJFixedNormalCap F i V H hH χ x y f ↔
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
              ((V j).rank (genericPoint F.scheme)) ((j : ℤ) • χ))).prod x) :=
  Iff.rfl

end HodgeAtoms
