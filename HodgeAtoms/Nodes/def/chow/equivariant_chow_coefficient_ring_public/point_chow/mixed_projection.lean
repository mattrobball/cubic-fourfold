module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- For a DM quotient, the mixed projection has the rank of the
representation as its pure relative dimension. -/
theorem mixed_toQuotient_flat_pure_of_DM
    (U : AffineEquivariantDMStack k r) (hU : Nonempty (GeometricPoint U.toStackOver.X))
    (hQ : IsSeparatedDMFiniteType (stackActionQuotient Tgrp U.stack U.action))
    {i : ℤ} (a : EdidinGrahamStablePair (K := k) r i U.toStackOver.chowDimension)
    (ha : 0 < a.codim) :
    let q := stackActionQuotientForget Tgrp U.stack U.action
    IsFlatMorphismDMStacks (a.toQuotient q).left ∧
      IsPureRelativeDimensionDMStacks (a.toQuotient q).left a.pair.dimension := by
  intro q
  let Q := stackActionQuotient Tgrp U.stack U.action
  let n := max Q.chowDimension U.toStackOver.chowDimension
  let e : StackOver.Hom Q Q := 𝟙 Q.toOver
  have he : ∀ S : Scheme.{u}ᵒᵖ, (e.left.app ⟨S⟩).toFunctor.IsEquivalence := by
    intro S
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
      (StackInGroupoids.Hom.isFiberwiseEquiv_id Q.X) S.unop
  obtain ⟨_, H⟩ := equivariantChowTorsorComparison_exists U Q hQ hU e he n
  let b : EdidinGrahamStablePair (K := k) r (n+r) U.toStackOver.chowDimension :=
    ⟨a.codim, by unfold n; omega, a.pair, a.classifying, a.classifies⟩
  obtain ⟨hf, hd, _⟩ := H b (by change Q.chowDimension - n < (a.codim : ℤ); unfold n; omega)
  have h : @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of k)))) _
      (b.mixed q).toOver Q.toOver Q.toOver (b.toQuotient q) e = b.toQuotient q :=
    Category.comp_id _
  rw [h] at hf hd
  exact ⟨hf, hd⟩

end HodgeAtoms.Stack
