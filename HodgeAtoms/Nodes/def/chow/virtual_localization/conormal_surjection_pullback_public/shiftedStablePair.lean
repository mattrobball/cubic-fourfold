module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.chowDimension
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}


/-- The good pair `a` for degree `v` on `X`, as a good pair for degree `v - s` on `F`. -/
abbrev shiftedStablePair {F X : AffineEquivariantDMStack k r} {v : ℤ} (s : ℕ)
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ)) :
    EdidinGrahamStablePair (K := k) r (v - (s : ℤ)) F.toStackOver.chowDimension :=
  ⟨a.codim, stable, a.pair, a.classifying, a.classifies⟩






end HodgeAtoms.Stack
