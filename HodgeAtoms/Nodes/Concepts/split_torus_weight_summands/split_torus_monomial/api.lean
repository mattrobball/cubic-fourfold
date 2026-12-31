module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The Laurent monomial of the zero exponent vector is the unit section. -/
theorem splitTorusMonomial_zero_eq_one (S : Scheme.{u}) {r : ℕ} :
    splitTorusMonomial S (r := r) (0 : Fin r → ℤ) = 1 := by
  let R := CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ)
    (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
  let G₀ := TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) (ULift.{u} (Fin r))
  let e : G₀.X.left ≅ Spec R :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
      (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
  let fst : pullback G₀.X.hom (specULiftZIsTerminal.from S) ⟶ G₀.X.left :=
    pullback.fst G₀.X.hom (specULiftZIsTerminal.from S)
  unfold splitTorusMonomial
  dsimp only
  change (ConcreteCategory.hom (Scheme.Γ.map fst.op))
    ((ConcreteCategory.hom (Scheme.Γ.map e.hom.op))
      ((ConcreteCategory.hom (Scheme.ΓSpecIso R).inv)
        (MonoidAlgebra.single
          (TauCeti.SplitTorus.weightCharacter
            (fun i : ULift.{u} (Fin r) => (0 : Fin r → ℤ) i.down))
          (1 : ULift.{u} ℤ)))) = 1
  have hm : MonoidAlgebra.single
      (TauCeti.SplitTorus.weightCharacter
        (fun i : ULift.{u} (Fin r) => (0 : Fin r → ℤ) i.down))
      (1 : ULift.{u} ℤ) = 1 := by
    rw [show (fun i : ULift.{u} (Fin r) => (0 : Fin r → ℤ) i.down) = 0 from rfl]
    rw [TauCeti.SplitTorus.weightCharacter_eq_one_iff.mpr rfl]
    exact MonoidAlgebra.one_def.symm
  have hmap1 : ∀ {A B : Scheme.{u}} (f : A ⟶ B),
      (ConcreteCategory.hom (Scheme.Γ.map f.op)) (1 : Scheme.Γ.obj (op B)) = 1 := by
    intro A B f
    exact map_one _
  have hInv1 : (ConcreteCategory.hom (Scheme.ΓSpecIso R).inv) (1 : R) = 1 :=
    map_one _
  rw [hm]
  refine (congrArg (fun x => (ConcreteCategory.hom (Scheme.Γ.map fst.op))
      ((ConcreteCategory.hom (Scheme.Γ.map e.hom.op)) x)) hInv1).trans ?_
  refine (congrArg (ConcreteCategory.hom (Scheme.Γ.map fst.op))
    (hmap1 e.hom)).trans ?_
  exact hmap1 fst

/-- The Laurent monomial on the split torus is the pullback, along the projection
from the base-changed torus to the integral torus, of the corresponding monomial
on the integral torus. -/
theorem splitTorusMonomial_eq_fst_appTop (S : Scheme.{u}) {r : ℕ} (χ : Fin r → ℤ) :
    splitTorusMonomial S χ =
      (pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) (ULift.{u} (Fin r))).X.hom
        (specULiftZIsTerminal.from S)).appTop
        ((eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
          (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra (ULift.{u} ℤ)
            (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))))).inv
            (MonoidAlgebra.single
              (TauCeti.SplitTorus.weightCharacter (fun i : ULift.{u} (Fin r) => χ i.down)) 1))) := by
  unfold splitTorusMonomial
  rfl

end HodgeAtoms
