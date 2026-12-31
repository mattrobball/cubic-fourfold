module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_cap
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false in
/-- On a connected component carrying a nonzero localized cycle a nilpotent
last cap forces every label to act trivially on the marked cotangent line. -/
theorem bigJFixed_nilpotent_action (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ (F : FppfSliceStack S)
      (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
      [ConnectedSpace (StackPoints (StackOver.ofSlice F.val F.property.1 F.property.2).X)],
    let A := trivialCoherentAction (yonedaGrp.obj T) F.val
    let G : AffineEquivariantDMStack ℂ 1 := ⟨F,A,hF⟩
    ∀ (α : A.action ⟶ X.action.action),
    let P := stackActionQuotient T F A
    let Q := stackActionQuotient T X.stack X.action
    let q := (stackActionQuotientMap T F X.stack A X.action α).left
    ∀ (L : StackFiniteLocallyFreeModule Q.X), IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i L →
    ∀ z : LocalizedEquivariantChow G, z ≠ 0 →
    IsNilpotent (localizedEquivariantChernCap G
      (stackFiniteLocallyFree_pullback (Z := P.X) (Y := Q.X) q L) 1) →
    letI := degreeStableMapProperty_isClosed Y n β
    let B := degreeStableMapCoherentAction Y T hT n β
    let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
    ∃ (a : A.action ⟶ B.action) (hG : IsGroupoidValued (markedCurveStack.{0} n))
      (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
      (N : StackFiniteLocallyFreeModule (⟨markedCurveStack n,hG,hS⟩ : StackInGroupoids)),
      HEq a α ∧ IsPrestableMarkedCotangentRepresentation i hG hS N ∧
        ∀ (U : Over S) (x : F.val.obj ⟨op U⟩) (g : U ⟶ (T).X) (s : _),
          N.carrier.val.map (bigJFixed_label_loop U x g (Y := markedCurveStack n) (a ≫ c)).op s = s := by
  intro X F hF inst A G α P Q q L hL z hz hn
  let U := stackFiniteLocallyFree_pullback (Z := P.X) (Y := Q.X) q L
  have hU : ∀ x, ∀ t : x.base, (U.pullback x).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank q L 1
      (isStableMapQuotientMarkedLine_rank_one Y T hT n β (𝟙 T) i L hL)
  obtain ⟨desc,hp⟩ := torsorQuotientCoconeDescent (𝟙 T) F F A (𝟙 _)
  obtain ⟨B,χ,hB,hzero,⟨e⟩⟩ := bigJFixed_line_decomposition ℂ F hF hp U hU
  by_cases h : χ = 0
  · exact bigJFixed_marked_action Y hT n β i F α hp L hL B (hzero h).some
  obtain ⟨hr,hv,he⟩ := bigJFixed_moving_unit F hF hp B hB U hU χ e
  obtain ⟨u,hu,_⟩ := bigJFixed_normalized_cap G _ hr χ h hv
  letI : Nontrivial (LocalizedEquivariantChow G) := ⟨z,0,hz⟩
  exact (hn.not_isUnit (show IsUnit (localizedEquivariantChernCap G U 1) from
    ⟨u,hu.trans he.symm⟩)).elim

end HodgeAtoms
