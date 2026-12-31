module
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.identity_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_weight

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option quotPrecheck false
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
attribute [local irreducible] stackActionQuotientSlicePresentation

/-- The restricted quotient line is the pullback of the representing
cotangent line along a map compatible with the original fixing. -/
theorem bigJFixed_marked_weight {S : Scheme.{0}} (T : Grp (Over S))
    [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (Y : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val)
    (n : ℕ) (i : Fin n)
    (c : B.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) (prestableCurveStack n S)).action) :
    let R := B.restrictGroup (yonedaGrp.map (𝟙 T))
    ∀ (F : FppfSliceStack S),
    let A := trivialCoherentAction (yonedaGrp.obj T) F.val
    ∀ (α : A.action ⟶ R.action),
    let P := stackActionQuotient T F A
    let Q := stackActionQuotient T Y R
    let q := (stackActionQuotientMap T F Y A R α).left
    ∀ (L : StackFiniteLocallyFreeModule Q.X),
    (∃ (hG : IsGroupoidValued (markedCurveStack.{0} n))
        (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
        (hB : (∀ U : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack n S).obj ⟨U⟩)) ∧
          (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S))
        (d : (stackActionQuotientSlicePresentation T Y R).1 ⟶ prestableCurveStack n S)
        (j : (stackActionQuotientSlicePresentation T Y R).1 ⟶
          (Over.forget S).op.toPseudofunctor.comp Q.X.toSchPseudofunctor)
        (b : Q.X.toSchPseudofunctor ⟶ markedCurveStack n)
        (N : StackFiniteLocallyFreeModule (⟨markedCurveStack n,hG,hS⟩ : StackInGroupoids)),
        IsTorsorQuotientCoconeEvaluation (𝟙 T) Y ⟨_,hB⟩ B c d ∧
        IsSliceInclusion.{1,0,0,1} (stackActionQuotientSlicePresentation T Y R).1 j ∧
        Nonempty (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft b ≅ d) ∧
        IsPrestableMarkedCotangentRepresentation i hG hS N ∧
        Nonempty (L.carrier ≅ (stackFiniteLocallyFree_pullback (Z := Q.X)
          (Y := ⟨markedCurveStack n,hG,hS⟩) b N).carrier)) →
    let V := stackActionQuotientSlicePresentation T F A
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    ∀ (r : A.action ⟶ π.comp V.1)
      (_hr : IsTorsorQuotientCoconeEvaluationId T F
        ⟨V.1,stackActionQuotient_isStack T F A _ _ V.2.property⟩ A r (𝟙 _))
      {j : V.1 ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension V.1)}
      (_hj : IsSliceInclusion.{1,0,0,1} V.1 j)
      (K : StackFiniteLocallyFreeModule P.X)
      (_eK : (stackFiniteLocallyFree_pullback (Z := P.X) (Y := Q.X) q L).carrier ≅ K.carrier),
    ∃ (a : A.action ⟶ B.action) (hG : IsGroupoidValued (markedCurveStack.{0} n))
      (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
      (N : StackFiniteLocallyFreeModule (⟨markedCurveStack n,hG,hS⟩ : StackInGroupoids)),
      HEq a α ∧ IsPrestableMarkedCotangentRepresentation i hG hS N ∧
      ∃ u : P.X.toSchPseudofunctor ⟶ markedCurveStack n,
        Nonempty (K.carrier ≅ (stackFiniteLocallyFree_pullback (Z := P.X)
          (Y := ⟨markedCurveStack n,hG,hS⟩) u N).carrier) ∧
        Nonempty ((r ≫ π.whiskerLeft j) ≫ π.whiskerLeft
          ((Over.forget S).op.toPseudofunctor.whiskerLeft u) ≅ a ≫ c) := by
  intro R F A α P Q q L hL V π r hr j hj K eK
  obtain ⟨hG,hS,hB,d,k,b,N,hd,hk,⟨e⟩,hN,⟨hb⟩⟩ := hL
  let Z : StackInGroupoids := ⟨markedCurveStack n,hG,hS⟩
  obtain ⟨a,ha,⟨ht⟩⟩ := bigJFixed_identity_weight T F Y B α Z hB c d hd hk b e r hr hj
  refine ⟨a,hG,hS,N,ha,hN,q ≫ b,?_,⟨ht⟩⟩
  let cmp := stackFiniteLocallyFree_pullbackCompIso (W := P.X) (Z := Q.X) (Y := Z) q b N
  let iso := eK.symm ≪≫ stackFiniteLocallyFree_pullbackCarrierIso (W := P.X) (Z := Q.X) q hb ≪≫ cmp
  exact ⟨iso⟩
end HodgeAtoms
