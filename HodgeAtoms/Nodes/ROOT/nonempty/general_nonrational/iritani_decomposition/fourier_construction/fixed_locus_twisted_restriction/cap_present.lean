module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_restrict
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.bubble_transport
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

/-- Present a quotient line on the component using the restricted torus action. -/
theorem bigJFixed_cap_present (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (ρ : H ⟶ T) (hH : IsSplitTorusOver H) (i : Fin n) (X : FppfSliceStack S) :
    let A := trivialCoherentAction (yonedaGrp.obj H) X.val
    let P := stackActionQuotientSlicePresentation H X A
    let E := stableMapEquivariantChowStack Y T hT n β ρ
    let M := stackActionQuotient H E.stack E.action
    let Z := stackActionQuotient H X A
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ (α : A.action ⟶ E.action.action)
      (r : A.action ⟶ (π).comp P.1)
      (_hr : IsTorsorQuotientCoconeEvaluationId H X
        ⟨P.1,stackActionQuotient_isStack H X A _ _ P.2.property⟩ A r (𝟙 _))
      {j : P.1 ⟶ (D).comp Z.X.toSchPseudofunctor} (_hj : IsSliceInclusion.{1,0,0,1} P.1 j)
      (L : StackFiniteLocallyFreeModule M.X),
    IsStableMapQuotientMarkedLine Y T hT n β ρ i L →
    let f := (stackActionQuotientMap H X E.stack A E.action α).left
    ∀ (L₀ : StackFiniteLocallyFreeModule Z.X),
    (L₀.carrier ≅ (stackFiniteLocallyFree_pullback f L).carrier) →
    letI : ModObj (H).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    ∀ α' : A.action ⟶ (degreeStableMapCoherentAction Y H hH n β).action, HEq α α' →
    ∃ b : Z.X.toSchPseudofunctor ⟶ markedCurveStack n,
      IsMarkedCotangentRepresentationAlong i b L₀ ∧
      Nonempty ((r ≫ (π).whiskerLeft j) ≫ (π).whiskerLeft ((D).whiskerLeft b) ≅ α' ≫ (stableMapLabelledCurveForgetting Y H hH n β).choose) := by
  intro A P E M Z α r hr j hj L hL f L₀ e
  let : ModObj (H).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  intro α' he
  obtain ⟨b,hb,⟨cb⟩⟩ := bigJFixed_cap_cocone Y T hT n β ρ i X α r hr hj L hL
  obtain ⟨d⟩ := bigJFixed_cap_restrict Y T hT n β ρ hH X α α' he
  exact ⟨b,isMarkedCotangentRepresentationAlong_of_carrier_iso i _ hb e.symm,⟨cb ≪≫ d⟩⟩

end HodgeAtoms
