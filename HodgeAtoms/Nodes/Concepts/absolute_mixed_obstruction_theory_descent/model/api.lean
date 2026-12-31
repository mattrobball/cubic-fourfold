module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
public import HodgeAtoms.Nodes.Concepts.is_presented_cochain_pullback_iso
public import HodgeAtoms.Nodes.Concepts.relative_pot_terms_cartesian
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
public import Mathlib.Analysis.InnerProductSpace.Adjoint

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marking.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.common
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_common_base_smooth

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.model
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.model
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marking.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.arrow
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover_classified

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The principal cover markings suffice to recover a genuine marked stage
theory. The map on the cover determines its full obstruction arrow. -/
theorem absoluteMixedStageTheory {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} (r₁ r₀ : ℕ) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hX := X.isDM.1
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M hX
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ {act : DmStackGroupAction (G := T.X) M.X M.toBase}
      {actS : DmStackGroupAction (G := T.X) base.X base.toBase}
      {m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS},
      ∀ (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hX hS hGX hGS (inferInstance : Flat T.X.hom)),
      ∀ (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
        (f : StackInGroupoids.Hom (a.mixed q).X (a.mixed D.baseAction).X)
        (hB : IsAlgebraicStack (a.mixed D.baseAction).X)
        (N : AbsoluteMixedStageModel f ((X.comparisons v).mixedDM a).1 hB (a.principalProjection q).left),
        IsAbsoluteMixedStageModel (v := v) X r₁ r₀ E a f hB N →
        ∃ R : RelativePerfectObstructionTheory f ((X.comparisons v).mixedDM a).1 hB,
          R.HasRanks r₁ r₀ ∧ IsAbsoluteMixedMarkedStage (v := v) X E a f hB R ∧ N.realizes R := by
  intro S T M base hX hS hGX hGS q D act actS m E a f hB N h
  obtain ⟨hr₁, hr₀, p, e, b, hb, cell, sq, after, aa, C, hsq, hprod, hroute, hlabel,
    iZ, iX, B, hκ, j, hj, hE, hw⟩ := h
  obtain ⟨_, _, _, neutral, _, w, cart⟩ := goodPairPrincipalCoverClassified
    (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) a.pair.quotient
    q a.pair.torsorObject a.classifying a.classifies
  let hZ := ((X.comparisons v).mixedDM a).1
  let hU := (schemeStack_isDeligneMumford a.pair.torsorObject.E.left).isAlgebraicStack
  let cover := a.principalProjection q
  have hle : (DerivedCategory.Q.obj N.R).IsLE 0 := by
    have : N.R.IsStrictlyLE 0 := N.hi
    have : N.R.IsLE 0 := inferInstance
    infer_instance
  obtain ⟨ψ, hψ, h₀, h₁⟩ := equivariantObstructionArrowTorsorDescent_lowDegree r E B
    cover p N.hP hZ (a.markedActionOverlap q M act p e after) hU hB f _ b _ cell e N.A C
    (goodPairPrincipalProjection_smoothSurjective a q N.hP hZ) hle j hE
    (@CategoryStruct.comp (Over (schemeStack S)) _ _ _ _ (a.toQuotient q) q) neutral w cart hκ
  refine ⟨⟨N.A, N.R, N.lo, N.hi, N.neg, N.zero, ψ, h₀, h₁⟩, ⟨hr₁, hr₀⟩,
    ⟨p, e, b, hb, cell, N.hP, sq, after, aa, C, hsq, hprod, hroute, hlabel,
      iZ, iX, j, hj, hE, hψ⟩, ψ, h₀, h₁, ?_, rfl⟩
  exact (cancel_mono _).mp (hψ.trans hw.symm)

end HodgeAtoms
