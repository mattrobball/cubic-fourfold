module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_output
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_orbit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_orbit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_output.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.realized_marked
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cartesian_forget
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_orbit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cartesian_orbit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_initial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_seed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_base

public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
local notation "St" => StackInGroupoids.toSchPseudofunctor
open CategoryTheory.Bicategory MarkedCurveSections

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "pr[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z




variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) {Y : SmoothProjectiveComplexVariety}
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φY : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
    (hW : IsDeligneMumford GP(J,Y))
    (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj (complexDual K) ⟶
      (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj (complexDual K))
    {k : ℕ} (m : Fin 1 → ℕ) (u : Fin 0 ↪ Fin (m 0)) (v : ∀ j : Fin 0, Fin (m j.succ))
    (c : Fin k → Fin 1) (a : ∀ j, Fin (m (c j)))
    {W : Fin 1 → SmoothProjectiveComplexVariety} (f : ∀ i, (W i).over ⟶ Y.over)
    (β : ∀ i, H₂(W i)) (z₀ : ∀ i, StackOver.Hom Q M(W i,m i,β i))
    (B : Fin 1 → D[Q.X]) (d : ∀ i, B i ⟶ B i)
    (b : ∀ i j (s : I(Q,Y)),
      Cell(Q.X,schemeStack Y.scheme;(z₀ i).left.vcomp ev(W i,m i,β i,f i,j),s) →
        (B i ⟶ tg(Y,hQ,complexDual K,s)))
    (H : RelativeDmCotangentPresentation Q.toBase)
    (Ar : ∀ j : Fin 0, BigJFixedBasedPiece (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack)
      (B j.succ))
    (sI : (Fin 1 →₀ ℤ) → ∀ X : D[Q.X], X ⟶ X) (Lc : Fin 0 → (Fin 1 →₀ ℤ) → D[Q.X])
    {Δ : H₂(Y)} (g : StackOver.Hom Q M(Y,k,Δ)) (P : PrestableTheory Y k Δ) (μ : P.CurveModel)

    (ρ : Fin k ≃ Fin (m 0))
    (hρ : ∀ l, (⟨c l,a l⟩ : Σ i, Fin (m i)) = ⟨0,ρ l⟩)
    (hZ : IsBundleComplex (complexDual K))
    (hs : ∀ ι {X Y : D[Q.X]} (f : X ⟶ Y), sI ι X ≫ f = f ≫ sI ι Y)

include hZ hs hρ in
seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- At the first curve the identity loop gives the comparison under the
centre. Both comparisons use the same isomorphism on sections. -/
theorem bigJFixed_series_start
    (cent : bigJFixed_centre_orbit hQ (complexDual K) pt hW act α (f 0) (z₀ 0) (B 0) (d 0) (b 0)) :
    let x₁ := g
    let x₂ := z₀ 0
    let L := CoGrothendieck.map x₁.left
    let R := CoGrothendieck.map x₂.left
    (∃ u : L ⋙ stableMapCurve Y k Δ ≅ R ⋙ stableMapCurve (W 0) (m 0) (β 0),
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R.obj z) = stableMapCurveBase (L.obj z)) ∧
      (∀ z, u.hom.app z ≫ ((stableMapFamily (W 0) (m 0) (β 0)).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ (f 0).left =
        ((stableMapFamily Y k Δ).obj (L.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
      (∀ z l, (stableMapCurveMark l (L.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (ρ l) (R.obj z)).1)) →
    bigJFixed_series_output hQ A₀ φY pt hW act α m u v c a f β z₀ B d b H Ar sI Lc g P μ (Iso.refl _) := by
  intro x₁ x₂ L R h
  obtain ⟨P₂,μ₂,e₂,m₂,law⟩ := (bigJFixed_centre_orbit_iff ..).mp cent
  obtain ⟨iso,hb,ht,hm⟩ := h
  refine (bigJFixed_series_output_iff ..).mpr ?_
  intro Z y T z A x w F ew ho hf t L' R' opZ _
  have orb := (bigJFixed_realized_marked ..).mpr
    ⟨ew,bigJFixed_cartesian_forget hQ Z pt hW act α g P μ (Iso.refl _) A x w ew ho⟩
  obtain ⟨j,hj,he⟩ := bigJFixed_single_orbit (F := W 0) (β := β 0) hQ (f 0) g (z₀ 0) Z hZ pt hW act α
    A w (B 0) (b 0) P P₂ μ μ₂ ρ iso hb ht hm e₂ m₂ x (d 0) orb law
  let r : ∀ i, A ⟶ B i := Fin.cases (motive := fun i => A ⟶ B i) j.hom (fun i => i.elim0)
  have hr : r 0 = j.hom := rfl
  have hw := ((bigJFixed_cartesian_orbit_iff ..).mp ho).1
  have hc := bigJFixed_series_initial hQ A₀ φY (f 0) (z₀ 0) (b 0) H g P μ ρ w ew j F
    hw hf he iso hb ht hm
  refine ⟨r,_,hc,bigJFixed_series_seed _ B Ar F sI Lc r hs,
    bigJFixed_equivariant_base B (fun i => T (t i)) x d opZ r _ _
      (by rw [hr]; infer_instance) (by rw [hr]; exact hj),?_⟩
  intro l s ε
  let U := fun q : Σ i, Fin (m i) =>
    ∀ η : Cell(Q.X,schemeStack Y.scheme; y q.1 q.2,s), w l s ε = r q.1 ≫ b q.1 q.2 s η
  change U ⟨c l,a l⟩
  rw [hρ]
  exact he l s ε

end HodgeAtoms.Stack
