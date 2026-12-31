module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_action
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine.api
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.along.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.bubble_transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "H" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "D" => (Over.forget S).op.toPseudofunctor

/-- The pullback of a quotient marked line represents the curve family
whose labelled cocone is the original equivariant map followed by forgetting. -/
theorem bigJFixed_cap_cocone (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (ρ : H ⟶ T) (i : Fin n) (X : FppfSliceStack S) :
    let A := trivialCoherentAction (yonedaGrp.obj H) X.val
    let P := stackActionQuotientSlicePresentation H X A
    let E := stableMapEquivariantChowStack Y T hT n β ρ
    let M := stackActionQuotient H E.stack E.action
    let Z := stackActionQuotient H X A
    letI := degreeStableMapProperty_isClosed Y n β
    let B := degreeStableMapCoherentAction Y T hT n β
    let W := prestableCurveStack n S
    let c := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := B)
      (A' := trivialCoherentAction (yonedaGrp.obj T) W)
      (stableMapLabelledCurveForgetting Y T hT n β).choose ≫
      eqToHom (congrArg CoherentGroupPresheafAction.action
        (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) W))
    ∀ (α : A.action ⟶ E.action.action)
      (r : A.action ⟶ (π).comp P.1)
      (_hr : IsTorsorQuotientCoconeEvaluationId H X
        ⟨P.1,stackActionQuotient_isStack H X A _ _ P.2.property⟩ A r (𝟙 _))
      {j : P.1 ⟶ (D).comp Z.X.toSchPseudofunctor} (_hj : IsSliceInclusion.{1,0,0,1} P.1 j)
      (L : StackFiniteLocallyFreeModule M.X),
    IsStableMapQuotientMarkedLine Y T hT n β ρ i L →
    let f := (stackActionQuotientMap H X E.stack A E.action α).left
    ∃ b : Z.X.toSchPseudofunctor ⟶ markedCurveStack n,
      IsMarkedCotangentRepresentationAlong i b (stackFiniteLocallyFree_pullback f L) ∧
      Nonempty ((r ≫ (π).whiskerLeft j) ≫ (π).whiskerLeft ((D).whiskerLeft b) ≅ α ≫ c) := by
  intro A P E M Z B W c α r hr j hj L hL f
  obtain ⟨hG,hS,hB,d,k,b,C,hd,hk,⟨e⟩,rep,⟨l⟩⟩ :=
    (isStableMapQuotientMarkedLine_iff Y T hT n β ρ i L).mp hL
  have hd₀ := (IsTorsorQuotientCoconeEvaluation.iff_restrictGroup ρ E.stack ⟨W,hB⟩ B _ d).mp hd
  let V : StackInGroupoids := ⟨markedCurveStack n,hG,hS⟩
  let g : StackInGroupoids.Hom M.X V := b
  refine ⟨f ≫ b, ?_, bigJFixed_label_cocone H X E.stack E.action α (markedCurveStack n)
    hB c d hd₀ r hr hj hk b e⟩
  obtain ⟨u⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso f g (f.vcomp g) (Iso.refl _) C
  exact isMarkedCotangentRepresentationAlong_of_carrier_iso i _
    (isMarkedCotangentRepresentationAlong_pullback i hG hS (f.vcomp g) rep)
    (u.symm ≪≫ stackFiniteLocallyFree_pullbackCarrierIso f l.symm)
end HodgeAtoms
