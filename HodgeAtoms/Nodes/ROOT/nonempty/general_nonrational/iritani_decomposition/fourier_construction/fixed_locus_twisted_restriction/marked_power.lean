module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.identity_cocone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.contact_loop.api

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false in
/-- Pass periods through a quotient presentation of a marked line. -/
theorem bigJFixed_presentation_power {S : Scheme.{0}} (T : Grp (Over S))
    [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (Y : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val)
    (n : ℕ) (i : Fin n)
    (c : B.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) (prestableCurveStack n S)).action) :
    let R₀ := B.restrictGroup (yonedaGrp.map (𝟙 T))
    ∀ (F : FppfSliceStack S),
    let A := trivialCoherentAction (yonedaGrp.obj T) F.val
    ∀ (α : A.action ⟶ R₀.action),
    let P := stackActionQuotient T F A
    let Q := stackActionQuotient T Y R₀
    let q := (stackActionQuotientMap T F Y A R₀ α).left
    let R := stackActionQuotientSlicePresentation T F A
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    let D := (Over.forget S).op.toPseudofunctor
    ∀ (r : A.action ⟶ π.comp R.1),
    IsTorsorQuotientCoconeEvaluationId T F
      ⟨R.1,stackActionQuotient_isStack T F A _ _ R.2.property⟩ A r (𝟙 _) →
    ∀ {j : R.1 ⟶ D.comp P.X.toSchPseudofunctor},
    IsSliceInclusion.{1,0,0,1} R.1 j →
    ∀ (L : StackFiniteLocallyFreeModule Q.X),
    (∃ (hG : IsGroupoidValued (markedCurveStack.{0} n))
        (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
        (hB : (∀ U : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack n S).obj ⟨U⟩)) ∧
          (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S))
        (d : (stackActionQuotientSlicePresentation T Y R₀).1 ⟶ prestableCurveStack n S)
        (j : (stackActionQuotientSlicePresentation T Y R₀).1 ⟶
          (Over.forget S).op.toPseudofunctor.comp Q.X.toSchPseudofunctor)
        (b : Q.X.toSchPseudofunctor ⟶ markedCurveStack n)
        (N : StackFiniteLocallyFreeModule (⟨markedCurveStack n,hG,hS⟩ : StackInGroupoids)),
        IsTorsorQuotientCoconeEvaluation (𝟙 T) Y ⟨_,hB⟩ B c d ∧
        IsSliceInclusion.{1,0,0,1} (stackActionQuotientSlicePresentation T Y R₀).1 j ∧
        Nonempty (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft b ≅ d) ∧
        IsPrestableMarkedCotangentRepresentation i hG hS N ∧
          Nonempty (L.carrier ≅ (stackFiniteLocallyFree_pullback (Z := Q.X)
            (Y := ⟨markedCurveStack n,hG,hS⟩) b N).carrier)) →
    let K := stackFiniteLocallyFree_pullback (Z := P.X) (Y := Q.X) q L
    ∃ (a : A.action ⟶ B.action) (hG : IsGroupoidValued (markedCurveStack.{0} n))
      (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
      (N : StackFiniteLocallyFreeModule (⟨markedCurveStack n,hG,hS⟩ : StackInGroupoids)),
      HEq a α ∧ IsPrestableMarkedCotangentRepresentation i hG hS N ∧
        ∀ (U : Over S) (x : F.val.obj ⟨op U⟩) (g : U ⟶ (T).X) (m : ℕ),
          (∀ s, (fun t => N.carrier.val.map
            (bigJFixed_label_loop U x g (Y := markedCurveStack n) (a ≫ c)).op t)^[m] s = s) →
          ∀ s, (fun t => K.carrier.val.map
            (bigJFixed_label_loop U x g (Y := P.X.toSchPseudofunctor) (r ≫ π.whiskerLeft j)).op t)^[m] s = s := by
  intro R₀ F A α P Q q R π D r hr j hj L hL K
  obtain ⟨hG,hS,hB,d,k,b,N,hd,hk,⟨e⟩,hN,⟨iso⟩⟩ := hL
  let Z : StackInGroupoids := ⟨markedCurveStack n,hG,hS⟩
  obtain ⟨a,ha,⟨w⟩⟩ := bigJFixed_identity_cocone T F Y B α Z hB c d hd hk b e r hr hj
  refine ⟨a,hG,hS,N,ha,hN,?_⟩
  as_aux_lemma =>
    intro U x g m h
    let f : StackInGroupoids.Hom P.X Z := q ≫ b
    let J := stackFiniteLocallyFree_pullback f N
    have ht := bigJFixed_cocone_power T F J N f (Iso.refl _) (r ≫ π.whiskerLeft j)
      (a ≫ c) w U x g m h
    have hv : ∀ s, (fun t => N.carrier.val.map ((M f).map
        (bigJFixed_label_loop U x g (Y := P.X.toSchPseudofunctor) (r ≫ π.whiskerLeft j))).op t)^[m] s = s := by
      unfold J at ht
      rw [stackFiniteLocallyFree_pullback_carrier_val] at ht
      exact ht
    unfold f at hv
    erw [Pseudofunctor.CoGrothendieck.map_comp_eq q b] at hv
    refine bigJFixed_pull_power (A := P.X) (B := Q.X) q K L (Iso.refl _) _ m ?_
    exact bigJFixed_pull_power (A := Q.X) (B := Z) b L N iso _ m hv

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- Transfer any period on the curve representation to the quotient marked line. -/
theorem bigJFixed_marked_power (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ (F : FppfSliceStack S),
    let A := trivialCoherentAction (yonedaGrp.obj T) F.val
    ∀ (α : A.action ⟶ X.action.action),
    let P := stackActionQuotient T F A
    let Q := stackActionQuotient T X.stack X.action
    let q := (stackActionQuotientMap T F X.stack A X.action α).left
    let R := stackActionQuotientSlicePresentation T F A
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    let D := (Over.forget S).op.toPseudofunctor
    ∀ (r : A.action ⟶ π.comp R.1),
    IsTorsorQuotientCoconeEvaluationId T F
      ⟨R.1,stackActionQuotient_isStack T F A _ _ R.2.property⟩ A r (𝟙 _) →
    ∀ {j : R.1 ⟶ D.comp P.X.toSchPseudofunctor},
    IsSliceInclusion.{1,0,0,1} R.1 j →
    ∀ (L : StackFiniteLocallyFreeModule Q.X), IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i L →
    let K := stackFiniteLocallyFree_pullback (Z := P.X) (Y := Q.X) q L
    letI := degreeStableMapProperty_isClosed Y n β
    let B := degreeStableMapCoherentAction Y T hT n β
    let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
    ∃ (a : A.action ⟶ B.action) (hG : IsGroupoidValued (markedCurveStack.{0} n))
      (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
      (N : StackFiniteLocallyFreeModule (⟨markedCurveStack n,hG,hS⟩ : StackInGroupoids)),
      HEq a α ∧ IsPrestableMarkedCotangentRepresentation i hG hS N ∧
        ∀ (U : Over S) (x : F.val.obj ⟨op U⟩) (g : U ⟶ (T).X) (m : ℕ),
          (∀ s, (fun t => N.carrier.val.map
            (bigJFixed_label_loop U x g (Y := markedCurveStack n) (a ≫ c)).op t)^[m] s = s) →
          ∀ s, (fun t => K.carrier.val.map
            (bigJFixed_label_loop U x g (Y := P.X.toSchPseudofunctor) (r ≫ π.whiskerLeft j)).op t)^[m] s = s := by
  refine fun F α r hr {j} hj L hL => ?_
  exact bigJFixed_presentation_power T (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).stack
    (degreeStableMapCoherentAction Y T hT n β) n i (stableMapLabelledCurveForgetting Y T hT n β).choose
    F α r hr hj L ((isStableMapQuotientMarkedLine_iff Y T hT n β (𝟙 T) i L).mp hL)
end HodgeAtoms
