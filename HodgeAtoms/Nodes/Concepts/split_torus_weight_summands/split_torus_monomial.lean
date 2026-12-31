module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The Laurent monomial with the given exponent vector on the split torus over a scheme.
It is pulled back from the monomial in the coordinate group algebra of the universal split
torus over the integers. -/
@[blueprint "split_torus_monomial"]
def splitTorusMonomial (S : Scheme.{u}) {r : ℕ} (χ : Fin r → ℤ) :
    Scheme.Γ.obj (op (splitTorusOver S (ULift.{u} (Fin r))).X.left) := by
  let R := ULift.{u} ℤ
  let ι := ULift.{u} (Fin r)
  let Λ := TauCeti.SplitTorus.characterGroup ι
  let e : (TauCeti.SplitTorus.groupScheme R ι).X.left ≅
      Spec (CommRingCat.of (MonoidAlgebra R Λ)) :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left R Λ)
  let m : MonoidAlgebra R Λ :=
    MonoidAlgebra.single (TauCeti.SplitTorus.weightCharacter (fun i : ι => χ i.down)) 1
  let s : Scheme.Γ.obj (op (TauCeti.SplitTorus.groupScheme R ι).X.left) :=
    (Scheme.Γ.map e.hom.op) ((Scheme.ΓSpecIso _).inv m)
  exact (Scheme.Γ.map
    (pullback.fst (TauCeti.SplitTorus.groupScheme R ι).X.hom
      (specULiftZIsTerminal.from S)).op) s

end HodgeAtoms
