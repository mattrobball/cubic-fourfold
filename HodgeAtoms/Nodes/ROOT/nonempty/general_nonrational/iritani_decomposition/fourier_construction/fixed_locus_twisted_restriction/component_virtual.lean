module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.open_class
import HodgeAtoms.Nodes.Concepts.piecewise_bf_pullback_theory
public import HodgeAtoms.Nodes.Concepts.clopen_chern_refinement

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "comp(" X ", " Y ", " Z "; " f ", " g ")" =>
  @CategoryStruct.comp (Over (schemeStack _)) _ (StackOver.toOver X) (StackOver.toOver Y)
    (StackOver.toOver Z) f g

set_option backward.isDefEq.respectTransparency false in
/-- The ordered matching tower's virtual class splits into the pushforwards of
the restricted theories' virtual classes over the ambient components. The same
formula holds after capping with a polynomial in the Chern classes of a bundle. -/
theorem bigJFixed_component_virtual {N : StackOver (Spec (.of ℂ))} (hN : IsSeparatedDMFiniteType N)
    {R : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N.X R)
    [Fintype (ConnectedComponents (StackPoints R))]
    {B : StackOver S} {b : ℤ} {r s : ℕ} (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom N B) (E : RelativePerfectObstructionTheory p.left hN.1 hB.1)
    (V : BehrendFantechiConeWitness hN hB p E r s) :
    let C := ConnectedComponents (StackPoints R)
    ∃ (W : C → ClosedSubstack N.X)
      (hW : ∀ c, IsSeparatedDMFiniteType ((W c).toStackOver N))
      (ho : ∀ c, representableOpenImmersion N.X.toSchPseudofunctor
        ((W c).toStackOver N).X.toSchPseudofunctor ((W c).inclusionOver N).left)
      (hp : ∀ c, IsProperMorphismDMStacks (hW c) hN ((W c).inclusionOver N)),
      (∀ c (T : Scheme.{0}) (x : N.X.toSchPseudofunctor.obj ⟨op T⟩),
        (W c).objects.prop ⟨op T⟩ x ↔
          ∀ t : T, ConnectedComponents.mk (show StackPoints R from stackPointsMap π (StackPoints.ofObj x t)) = c) ∧
      let U := fun c => (W c).toStackOver N
      let j := fun c => (W c).inclusionOver N
      let f := fun c => comp(U c, N, B; j c, p)
      let k := b + (s : ℤ) - r
      ∃ (G : ∀ c, RelativePerfectObstructionTheory (f c).left (hW c).1 hB.1)
        (J : ∀ c, BehrendFantechiConeWitness (hW c) hB (f c) (G c) r s),
        (∀ c, E.IsBaseChangeCompatible (G c) (j c).left (𝟙 B.X)
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) ((j c).left.vcomp p.left)).symm) ∧
        let x := behrendFantechiVirtualClass hN hB p E V
        let y := fun c => behrendFantechiVirtualClass (hW c) hB (f c) (G c) (J c)
        (∀ c, openChowRestriction (hW c) hN (j c) (ho c) k x = y c) ∧
        (∑ c, chowProperPushforward ℂ k (hW c) hN (j c) (hp c) (y c)) = x ∧
        ∀ (F : StackFiniteLocallyFreeModule N.X) (F' : ∀ c, StackFiniteLocallyFreeModule (U c).X)
          (n : ℕ) (hF : ∀ z, ∀ t : z.base, (F.pullback z).rank t = n)
          (hF' : ∀ c z, ∀ t : z.base, ((F' c).pullback z).rank t = n)
          (_ : ∀ c, (stackFiniteLocallyFree_pullback (j c).left F).carrier ≅ (F' c).carrier)
          (P : MvPolynomial (Fin n) ℚ) (i : ℕ),
          (∑ c, chowProperPushforward ℂ (k - i) (hW c) hN (j c) (hp c)
            (chernPolynomialOperation (U c) (hW c) (F' c) n (hF' c) P i k (y c))) =
            chernPolynomialOperation N hN F n hF P i k x := by
  classical
  intro C
  obtain ⟨W, hW, ho, hp, hm, split⟩ := bigJFixed_component_split hN π
  refine ⟨W, hW, ho, hp, hm, ?_⟩
  intro U j f k
  let e := fun c => (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) ((j c).left.vcomp p.left)).symm
  have aux (c : C) :
      ∃ (G : RelativePerfectObstructionTheory (f c).left (hW c).1 hB.1)
        (J : BehrendFantechiConeWitness (hW c) hB (f c) G r s),
        E.IsBaseChangeCompatible G (j c).left (𝟙 B.X) (e c) ∧
        openChowRestriction (hW c) hN (j c) (ho c) k (behrendFantechiVirtualClass hN hB p E V) =
          behrendFantechiVirtualClass (hW c) hB (f c) G J := by
    obtain ⟨G, hG, t⟩ := exists_pullbackTheory_of_openImmersion hN (hW c) hB (j c) (ho c) p (f c) (e c) E V
    have flat := representableOpenImmersion_flat_pure_zero (j c).left (ho c)
    obtain ⟨-, J, -⟩ := behrendFantechi_openRestrictionConeWitness hN (hW c) hB (j c) (ho c)
      flat.1 flat.2 p (f c) (e c) E G hG t V.geometry
    exact ⟨G, J, hG, (bigJFixed_open_class hN (hW c) hB (j c) (ho c) p (f c) (e c) E G V J hG rfl).trans rfl⟩
  choose G J hG hj using aux
  refine ⟨G, J, hG, ?_⟩
  intro x y
  refine ⟨hj, ?_, ?_⟩
  · exact (Finset.sum_congr rfl fun c _ => congrArg (chowProperPushforward ℂ k (hW c) hN (j c) (hp c))
      (hj c).symm).trans (split k x)
  intro F F' n hF hF' iso P i
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (split _ (chernPolynomialOperation N hN F n hF P i k x))
  apply congrArg (chowProperPushforward ℂ (k - i) (hW c) hN (j c) (hp c))
  exact (congrArg (chernPolynomialOperation (U c) (hW c) (F' c) n (hF' c) P i k) (hj c).symm).trans
    (openChowRestriction_chernPolynomialOperation hN (hW c) (j c) (ho c) F (F' c) n hF (hF' c)
      (iso c) P i k x).symm

end HodgeAtoms
