module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Map
public import StacksFrontier.Cotangent.StandardResolutionFunctoriality

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u

/-- The TauCeti varying-base polynomial resolution map and the StacksFrontier
standard tower map of a commutative square of ring maps agree, in every stage,
under the equalities identifying TauCeti stages with standard tower stages. -/
@[blueprint "polynomial_resolution_map_standardTower"]
theorem polynomialResolution_map_standardTower {A A' : Type u} [CommRing A] [CommRing A']
    {B : CommAlgCat.{u} A} {B' : CommAlgCat.{u} A'}
    (sq : Stacks.CommAlgCat.AlgebraSquare.{u, u, u} A A' B B') (n : ℕ) :
    ∃ (h : TauCeti.PolynomialResolution.stage A B n =
        Stacks.CommAlgCat.standardTower.{u, u} A B n)
      (h' : TauCeti.PolynomialResolution.stage A' B' n =
        Stacks.CommAlgCat.standardTower.{u, u} A' B' n),
      ∀ x : TauCeti.PolynomialResolution.stage A B n,
        eqToHom h' (TauCeti.PolynomialResolution.map (B := B) (C := B') sq.base sq.map n x) =
          Stacks.CommAlgCat.standardTowerMap.{u, u, u} sq n (eqToHom h x) := by
  -- Transport of a variable along an equality of index algebras.
  have keyX : ∀ {R : Type u} [CommRing R] {P Q : CommAlgCat.{u} R} (hPQ : P = Q) (y : P),
      eqToHom (congrArg (fun Z : CommAlgCat.{u} R => CommAlgCat.of R (MvPolynomial Z R)) hPQ)
          (MvPolynomial.X y : CommAlgCat.of R (MvPolynomial P R)) =
        (MvPolynomial.X (eqToHom hPQ y) : CommAlgCat.of R (MvPolynomial Q R)) := by
    intro R _ P Q hPQ y
    subst hPQ
    simp
  -- Transport of a constant polynomial along an equality of index algebras.
  have keyC : ∀ {R : Type u} [CommRing R] {P Q : CommAlgCat.{u} R} (hPQ : P = Q) (a : R),
      eqToHom (congrArg (fun Z : CommAlgCat.{u} R => CommAlgCat.of R (MvPolynomial Z R)) hPQ)
          (MvPolynomial.C a : CommAlgCat.of R (MvPolynomial P R)) =
        (MvPolynomial.C a : CommAlgCat.of R (MvPolynomial Q R)) := by
    intro R _ P Q hPQ a
    subst hPQ
    simp
  induction n with
  | zero =>
    refine ⟨(TauCeti.PolynomialResolution.stage_zero B).trans
        (Stacks.CommAlgCat.standardTower_zero A B).symm,
      (TauCeti.PolynomialResolution.stage_zero B').trans
        (Stacks.CommAlgCat.standardTower_zero A' B').symm, fun x => ?_⟩
    rw [TauCeti.PolynomialResolution.map_stage_zero, Stacks.CommAlgCat.standardTowerMap_zero]
    rfl
  | succ n ih =>
    obtain ⟨h, h', ih⟩ := ih
    have hSucc : TauCeti.PolynomialResolution.stage A B (n + 1) =
        Stacks.CommAlgCat.standardTower.{u, u} A B (n + 1) :=
      (TauCeti.PolynomialResolution.stage_succ B n).trans
        ((congrArg (fun P : CommAlgCat.{u} A => CommAlgCat.of A (MvPolynomial P A)) h).trans
          (Stacks.CommAlgCat.standardTower_succ A B n).symm)
    have hSucc' : TauCeti.PolynomialResolution.stage A' B' (n + 1) =
        Stacks.CommAlgCat.standardTower.{u, u} A' B' (n + 1) :=
      (TauCeti.PolynomialResolution.stage_succ B' n).trans
        ((congrArg (fun P : CommAlgCat.{u} A' => CommAlgCat.of A' (MvPolynomial P A')) h').trans
          (Stacks.CommAlgCat.standardTower_succ A' B' n).symm)
    refine ⟨hSucc, hSucc', fun y => ?_⟩
    have hhom : ((eqToHom hSucc').hom.toRingHom).comp
          (TauCeti.PolynomialResolution.map (B := B) (C := B') sq.base sq.map (n + 1)) =
        (Stacks.CommAlgCat.standardTowerMap.{u, u, u} sq (n + 1)).comp
          (eqToHom hSucc).hom.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply]
        have hTauC : TauCeti.PolynomialResolution.map (B := B) (C := B') sq.base sq.map (n + 1)
            (MvPolynomial.C a) = MvPolynomial.C (sq.base a) := by
          simp [TauCeti.PolynomialResolution.map_stage_succ]
        have hC' : eqToHom hSucc' (MvPolynomial.C (sq.base a) :
            TauCeti.PolynomialResolution.stage A' B' (n + 1)) =
            (MvPolynomial.C (sq.base a) : Stacks.CommAlgCat.standardTower.{u, u} A' B' (n + 1)) :=
          keyC h' (sq.base a)
        have hC : eqToHom hSucc (MvPolynomial.C a :
            TauCeti.PolynomialResolution.stage A B (n + 1)) =
            (MvPolynomial.C a : Stacks.CommAlgCat.standardTower.{u, u} A B (n + 1)) :=
          keyC h a
        have hTowerC : Stacks.CommAlgCat.standardTowerMap.{u, u, u} sq (n + 1)
            (MvPolynomial.C a : Stacks.CommAlgCat.standardTower.{u, u} A B (n + 1)) =
            (MvPolynomial.C (sq.base a) : Stacks.CommAlgCat.standardTower.{u, u} A' B' (n + 1)) := by
          rw [show (MvPolynomial.C a : Stacks.CommAlgCat.standardTower.{u, u} A B (n + 1)) =
              algebraMap A (Stacks.CommAlgCat.standardTower.{u, u} A B (n + 1)) a from
              (Stacks.CommAlgCat.standardTower_algebraMap_succ A B n a).symm,
            Stacks.CommAlgCat.standardTowerMap_algebraMap,
            Stacks.CommAlgCat.standardTower_algebraMap_succ]
          exact rfl
        rw [hTauC]
        change eqToHom hSucc' (MvPolynomial.C (sq.base a)) =
          Stacks.CommAlgCat.standardTowerMap.{u, u, u} sq (n + 1) (eqToHom hSucc (MvPolynomial.C a))
        rw [hC', hC, hTowerC]
      · intro x
        simp only [RingHom.comp_apply]
        have hTauX : TauCeti.PolynomialResolution.map (B := B) (C := B') sq.base sq.map (n + 1)
            (MvPolynomial.X x) =
            MvPolynomial.X (TauCeti.PolynomialResolution.map (B := B) (C := B') sq.base sq.map n x) := by
          simp [TauCeti.PolynomialResolution.map_stage_succ]
        have hX' : ∀ z : TauCeti.PolynomialResolution.stage A' B' n,
            eqToHom hSucc' (MvPolynomial.X z :
              TauCeti.PolynomialResolution.stage A' B' (n + 1)) =
              (MvPolynomial.X (eqToHom h' z) :
                Stacks.CommAlgCat.standardTower.{u, u} A' B' (n + 1)) :=
          fun z => keyX h' z
        have hX : eqToHom hSucc (MvPolynomial.X x :
            TauCeti.PolynomialResolution.stage A B (n + 1)) =
            (MvPolynomial.X (eqToHom h x) : Stacks.CommAlgCat.standardTower.{u, u} A B (n + 1)) :=
          keyX h x
        have hTowerX : Stacks.CommAlgCat.standardTowerMap.{u, u, u} sq (n + 1)
            (MvPolynomial.X (eqToHom h x) : Stacks.CommAlgCat.standardTower.{u, u} A B (n + 1)) =
            (MvPolynomial.X (Stacks.CommAlgCat.standardTowerMap.{u, u, u} sq n (eqToHom h x)) :
              Stacks.CommAlgCat.standardTower.{u, u} A' B' (n + 1)) :=
          Stacks.CommAlgCat.standardTowerMap_standardTowerX sq n (eqToHom h x)
        rw [hTauX]
        change eqToHom hSucc' (MvPolynomial.X
            (TauCeti.PolynomialResolution.map (B := B) (C := B') sq.base sq.map n x)) =
          Stacks.CommAlgCat.standardTowerMap.{u, u, u} sq (n + 1) (eqToHom hSucc (MvPolynomial.X x))
        rw [hX', hX, hTowerX]
        exact congrArg (MvPolynomial.X (R := A')) (ih x)
    exact DFunLike.congr_fun hhom y

end HodgeAtoms.Stack
