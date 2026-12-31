module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_descent

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false in
/-- Eliminate a presentation of a descended marked line on an arbitrary
action stack to recover the action on the representing cotangent line. -/
theorem bigJFixed_marked_presentation {S : Scheme.{0}} (T : Grp (Over S))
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
    ∀ {desc : _} (hp : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F A (𝟙 _) desc)
      (L : StackFiniteLocallyFreeModule Q.X),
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
          ∀ (z : Q.X.toSchPseudofunctor.CoGrothendieck)
            (a : z ⟶ z) (ha : a.base = 𝟙 z.base), bigJFixed_scalar_action L a ha 1 →
              ∀ s, N.carrier.val.map ((M b).map a).op s = s) →
      ∀ (E : StackFiniteLocallyFreeModule (StackOver.ofSlice F.val F.property.1 F.property.2).X),
      ((stackFiniteLocallyFree_pullback (Z := P.X) (Y := Q.X) q L).carrier ≅
        (stackFiniteLocallyFree_pullback (Z := P.X) (Y := (StackOver.ofSlice F.val F.property.1 F.property.2).X) (trivialActionQuotientProjection T F desc hp).left E).carrier) →
    ∃ (a : A.action ⟶ B.action) (hG : IsGroupoidValued (markedCurveStack.{0} n))
      (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
      (N : StackFiniteLocallyFreeModule (⟨markedCurveStack n,hG,hS⟩ : StackInGroupoids)),
      HEq a α ∧ IsPrestableMarkedCotangentRepresentation i hG hS N ∧
        ∀ (U : Over S) (x : F.val.obj ⟨op U⟩) (g : U ⟶ (T).X) (s : _),
          N.carrier.val.map (bigJFixed_label_loop U x g (Y := markedCurveStack n) (a ≫ c)).op s = s := by
  refine fun F α {desc} hp L hL E h => ?_
  obtain ⟨hG,hS,hB,d,k,b,N,hd,hk,⟨e⟩,hN,hb⟩ := hL
  obtain ⟨a,ha,ht⟩ := bigJFixed_restricted_descent T F Y B α hp
    ⟨markedCurveStack n,hG,hS⟩ hB c d hd hk b e N L hb E h
  exact ⟨a,hG,hS,N,ha,hN,ht⟩

end HodgeAtoms
