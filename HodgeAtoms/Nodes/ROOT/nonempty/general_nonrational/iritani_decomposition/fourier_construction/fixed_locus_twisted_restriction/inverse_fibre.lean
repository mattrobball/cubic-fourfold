module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_end
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.disjoint_moment
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.last_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coord_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.basis
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.point_polynomial
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.independent
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.lifted_torus_action

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_endpoint.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.occupied_leg
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj MonoidalCategory
namespace HodgeAtoms
open QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ



local notation "Λ" => Polynomial ℂ

open MonoidalCategory CartesianMonoidalCategory QRR
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
open scoped TensorProduct

open AlgebraicTopology.Singular


open Stack TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Pseudofunctor.StrongTrans
set_option quotPrecheck false in
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
set_option backward.isDefEq.respectTransparency false


open scoped Classical

/-- On the actual component index of each represented class, a stable leg
is a finite sum over precisely the nonnilpotent components meeting the
chosen fixed target. Enumeration by Fin keeps the tuple index small. -/
theorem bigJFixed_inverse_fibre :
    ∀ (Y : SmoothProjectiveComplexVariety) [_actY : ModObj (T₀).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (_hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        ∀ (heq : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q),
        let B := BorelCohomologyRing (ComplexPoint Y.over) ℂ
        let res := fun x : B => (borelTrivialActionPolynomialEquiv (ComplexPoint F.over)
          (fun _ _ => rfl)).symm (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap i) heq x)
    ∀ {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
      {N : ℕ},
    letI : Module Λ B := Module.compHom B
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) Λ B) (bd : Fin N → B)
      (_hbd : ∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
        (if i = j then 1 else 0))
      (δ : Fin N → ℕ) (_hb : ∀ j k, k ≠ δ j → (b j) k = 0)
      (deg : I → ℕ) (_hφ : ∀ r, φ r ∈ DirectSum.summand ℂ (cohomologyPart F) (deg r)),
    let coord := fun x r => TensorProduct.rid ℂ Laur
      ((φ.coord r).lTensor Laur (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res x)))


    ∀ (D : ∀ m : ℕ, effectiveNumericalCurveClasses Y.over.hom →
        (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → Laur)
      (m : ℕ) (d : effectiveNumericalCurveClasses Y.over.hom)
      (k : Fin m → ℕ) (w : Fin m → Fin N) (_ : d ≠ 0 ∨ 3 ≤ m+1),
    let J := ↥(representedStableMapNumericalFiber Y d)
    ∀ {K : J → Type 1} [∀ j, Fintype (K j)]
      (nil : ∀ j, K j → Prop) (H : ∀ j, K j → ℕ → Fin N → Laur)
      (X : ∀ j, K j → StackOver S) (hX : ∀ j c, IsSeparatedDMFiniteType (X j c))
      (f : ∀ j c, Fin (m+1) → StackOver.Hom (X j c) Rep(Y.over)),
    (∀ t : ℕ, ∀ l, D m d (Fin.snoc (α := fun _ => Fin N) w l) k t =
        ∑ j, ∑ c, if nil j c then 0 else H j c t l) →
    (∀ j c, ¬ nil j c → ∀ t,
      ∃ (M : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom (X j c) (StackOver.ofAlgSpace M))
        (hπ : coarseModuliSpaceDMStack (X j c) (hX j c).1 (hX j c).2.1 (hX j c).2.2 M.left π.left),
      let A := complexAlgebraicSpaceRealization.obj M
      letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
      letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
      let ev := fun a =>
        (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
          (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)).symm.toContinuousMap.comp
          (complexAlgebraicSpaceRealization.map
            (coarseModuliFactorOver (hX j c) π hπ (f j c a)).val).hom
      ∃ (he : ∀ a (q : ℂˣ) (v : A), ev a (q • v) = q • ev a v)
        (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ A v : Type))),
      let pull := fun a l => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
        (borelCohomologyRingPullback (R := ℂ) (ev a) (he a) (b l))
      ∀ l, H j c t l = bigJFixed_componentScalar A z
        ((List.ofFn fun a => pull a (Fin.snoc (α := fun _ => Fin N) w l a)).prod)) →
    let hit := fun j c => ∃ (x : (X j c).X.toSchPseudofunctor.obj ⟨op S⟩) (p : S ⟶ F.scheme),
      p ≫ i.left = (((f j c (Fin.last m)).left.app ⟨op S⟩).toFunctor.obj x).down.as
    let e := fun j => (Fintype.equivFin (K j)).symm
    let U := Σ j, {a : Fin (Fintype.card (K j)) // ¬ nil j (e j a) ∧ hit j (e j a)}
    ∀ t r, bigJFixed_leg δ (fun j => coord (b j)) (fun j => coord (bd j)) D m d k t w r =
      ∑ x : U, (-1 : Laur)^(t+1) *
        ∑ l, (-1 : Laur)^δ l * H x.1 (e x.1 x.2.val) t l * coord (bd l) r := by
  classical
  intro Y actY
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let act : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro F i hi hf Wt hw V hV
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro heq B res I _ _ φ N
  let : Module Λ B := Module.compHom B
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b bd hbd δ hb deg hφ coord D m d k w stable J K _ nil H X hX f hD form hit e U t r
  refine bigJFixed_occupied_leg δ (fun j => coord (b j)) (fun j => coord (bd j))
    D m d k t w stable (fun j a => nil j (e j a)) (fun j a => hit j (e j a))
    (fun j a => H j (e j a) t) ?_ r
    (fun x : U => ∑ l, (-1 : Laur)^δ l * H x.1 (e x.1 x.2.val) t l * coord (bd l) r)
    ?_ (fun _ _ _ => rfl)
  · intro l
    rw [hD]
    exact Finset.sum_congr rfl fun j _ =>
      ((e j).sum_comp (fun c => if nil j c then 0 else H j c t l)).symm
  · intro j a hn hm
    let c := e j a
    obtain ⟨M,π,hπ,he,z,hform⟩ := form j c hn t
    exact (bigJFixed_inverse_component Y F i hf hw V hV heq φ b bd hbd δ hb deg hφ
      (hX j c) π hπ (f j c) he z w (H j c t) hform r).1 hm

end HodgeAtoms
