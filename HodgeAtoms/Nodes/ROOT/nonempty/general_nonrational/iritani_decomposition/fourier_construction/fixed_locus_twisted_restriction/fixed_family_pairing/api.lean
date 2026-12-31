module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coherent_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_family_class
import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_unpack.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_adjoint

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
open QRR
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

attribute [local instance] smallEtaleHasDerivedCategory

/-- On a fixed component whose evaluation is a closed immersion onto a smooth variety `F`, with
moving part the sum of the bundles `V j` and total rank `dim F` plus the ranks of the `V j`,
the localized class integrates a multiple of the Euler class of the moving part as `F` does. -/
@[blueprint "HodgeAtoms.fixedFamily_pairing"]
theorem fixedFamily_pairing (F : SmoothProjectiveComplexVariety)
    {Y : Over S} (i : F.over ⟶ Y) [IsClosedImmersion i.left]
    (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (proper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (f : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Y)))
    (hf : HodgeAtoms.Stack.IsClosedImmersion f.left)
    (him : ∀ (Z : Scheme.{0}) (j : Z ⟶ Y.left),
        (∃ v, ((f.left.app ⟨op Z⟩).toFunctor.obj v).down.as = j) ↔
          ∃ k : Z ⟶ F.scheme, k ≫ i.left = j)
    (X : FppfSliceStack S) (hX : IsSeparatedDMFiniteType (Base(X)))
    (hS : IsAlgebraicStack (schemeStack S))
    (E : RelativePerfectObstructionTheory (Base(X)).toBase hX.1 hS) {r₁ r₀ : ℕ}
    (he : E.HasRanks r₁ r₀)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (strict : StrictSliceGroupAction T X.val)
    (act : DmStackGroupAction (G := (T).X) (Base(X)).X (Base(X)).toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (T).X (Base(X))).X)
    (α : (trivialCoherentAction (yonedaGrp.obj T) G.val).action ⟶ B.action)
    (δ : _) (x : LocalizedEquivariantChow (trivialEquivariantDMStack G hG 1))
    (hx : CoherentFixedComponentContribution 1 G hG X rfl hX.1 hS B strict act hTX α
      E.presentation E.morphism δ (trivialEquivariantDMStack G hG 1) x)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf F.scheme) (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (hχ : coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
      (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1)
    (hdim : (r₀ : ℤ) - r₁ = (TopologicalSpace.dim F.over.left : ℤ) +
      ∑ j, ((V j).rank (genericPoint F.scheme) : ℤ))
    (hm : bigJFixedMovingData 1 G hG X hX.1 B strict act hTX α
      (K := DerivedCategory.Q.obj E.resolution) δ
      (bigJFixedMovingPresentation G hG F i V χ f.left)) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    let A := complexAlgebraicSpaceRealization.obj M
    letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
    letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
    let b := (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
    let cmp := IsHomeomorph.homeomorph b (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)
    let ev := cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hG π hc f).val).hom
    ∀ (r : C(A,ComplexPoint F.over)) (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v),
      ev = (Point.continuousMap i).comp r →
    ∀ e : Polynomial (CohomologyRing F),
      e.toLaurent = gradedBundleEquivariantEulerClass F Wt V →
    ∀ (q : Polynomial (CohomologyRing F)) (l : ℤ),
      (bigJFixed_componentScalar A
        (localizedTrivialActionBettiCycleClass 1 G hG proper π hc coeff x)
        ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) r hr
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
              (q * e))))).coeff l =
        cohomologyForm F (q.toLaurent.coeff l) := by
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro A
  let : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
  let : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
  intro b cmp ev r hr hev e hE q l
  let inc := coherentActionUnderlyingMap T G (trivialCoherentAction (yonedaGrp.obj T) G.val) X B α
  obtain ⟨θ,hθ,desc,hdesc,ht⟩ := (CoherentFixedComponentContribution_def 1 G hG X hX.1 hS
    B strict act hTX α E.presentation E.morphism (trivialEquivariantDMStack G hG 1) x).mp hx
  unfold bigJFixedMovingData at hm
  have hp := hm θ hθ desc hdesc
  obtain ⟨hB,E₀,a₁,a₀,H,d,hd,d',hd',hcor,hrk⟩ := fixedFamily_virtualClass F i G hG f.left hX inc hS
    E he V χ desc x ht hp
  let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
  let p : StackOver.Hom (Base(G)) base := StackOver.Hom.mk' (Base(G)).toBase (fun _ _ => rfl)
  have hcap := bigJFixed_presentation_cap G hG F i V χ f.left _ _ x desc hp d' hd' hcor
  refine (bigJFixed_euler_adjoint F (fun _ _ => rfl) i V G hG χ coeff hχ x _ f hcap proper M π hc
    r hr hev e hE q l).trans ?_
  exact bigJFixed_virtual_pairing F (fun _ _ => rfl) i G hG proper π hc coeff f hf him hd
    (fun _ _ => rfl) r hr hev hB p E₀ H (by rw [zero_add, hrk, hdim]; ring) q l

end HodgeAtoms
