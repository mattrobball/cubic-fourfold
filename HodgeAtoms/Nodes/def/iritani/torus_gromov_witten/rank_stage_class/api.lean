module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.natural_stage
import all HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.natural_stage
import all HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.rank_two_presentation
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_marked_lines
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.standard_pair_dimension.api
import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry HodgeAtoms.Stack
open AlgebraicTopology.Singular CartesianMonoidalCategory
open scoped MonObj MonoidalCategory Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))

/-- Inverse bundle pullbacks agree after identifying stacks, projections, ranks,
degrees and the classes upstairs. -/
theorem rationalChowHomotopyInverse_heq
    {U V X Y : StackOver S} (hU : IsSeparatedDMFiniteType U) (hV : IsSeparatedDMFiniteType V)
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    {f : StackOver.Hom U X} {g : StackOver.Hom V Y}
    {hf : IsFlatMorphismDMStacks f.left} {hg : IsFlatMorphismDMStacks g.left}
    {r t : ℕ} {df : IsPureRelativeDimensionDMStacks f.left r}
    {dg : IsPureRelativeDimensionDMStacks g.left t} {k l : ℤ}
    (bf : Function.Bijective (rationalChowFlatPullback hU hX f hf r df k))
    (bg : Function.Bijective (rationalChowFlatPullback hV hY g hg t dg l))
    {x : rationalChowGroup U.X (k + r)} {y : rationalChowGroup V.X (l + t)}
    (hu : U = V) (hx : X = Y) (hp : HEq f g) (hr : r = t) (hk : k = l) (he : HEq x y) :
    HEq ((Equiv.ofBijective _ bf).symm x) ((Equiv.ofBijective _ bg).symm y) := by
  subst V Y t l
  cases hp
  cases he
  rfl

/-- The raw rank-two stage class is the Behrend–Fantechi class on the
standard pair, with the natural obstruction arrow for any associated target. -/
theorem rankTwoStageClass
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X Y.over] [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (ρ : G₂ ⟶ T) (n s : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [MulAction (Bool → ℂˣ) (ComplexPoint Y.over)]
    (stage : FiniteBorelDescendantStage PUnit.{1} n (2*s) (2*(2*s))
      (torusBorelApproximation Bool (ComplexPoint Y.over) s)
      (torusBorelApproximation Bool PUnit.{1} s)) (h : IsGeometricRankTwoStage Y T hT ρ n s β stage) :
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    let M := X.toStackOver
    let q := stackActionQuotientForget G₂ X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    let j := M.chowDimension + 1
    let a := mkStandardStablePair (k := ℂ) (r := 2) j M.chowDimension (s+1) (by dsimp [j]; omega)
    let hM := (X.comparisons j).mixedDM a
    ∃ (sm : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) ((2*s : ℕ) : ℤ))
      (f : StackOver.Hom (a.mixed q) (a.mixed D.baseAction))
      (E : RelativePerfectObstructionTheory f.left hM.1 sm.1)
      (r₁ r₀ : ℕ) (H : BehrendFantechiConeWitness hM sm f E r₁ r₀),
      (r₀ : ℤ) - r₁ = stage.v PUnit.unit ∧ (r₀ : ℤ) - r₁ = gwVirtualDimension Y n β ∧
      HEq ((Equiv.ofBijective _ (stage.homotopy PUnit.unit)).symm (stage.cone PUnit.unit))
        (behrendFantechiVirtualClass hM sm f E H) ∧
      ∀ (Z : Over a.pair.quotient.left)
        (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z),
        (letI := a.pair.torsorObject.act
         IsAlgebraicAssociatedBundle (ModObj.smul (M := (G₂).X) (X := a.pair.torsorObject.E))
           ((ρ.hom.hom ▷ Y.over) ≫ ModObj.smul (M := T.X) (X := Y.over))
           a.pair.torsorObject.π Z cover) →
        IsMixedStableMapObstructionArrow Y T hT ρ n β a Z cover hM
          (a.mixed D.baseAction) sm f E := by
  intro X M q D j a hM
  let := a.pair.action
  let := a.pair.torsorObject.act
  unfold IsGeometricRankTwoStage at h
  obtain ⟨_,_,_,_,r₁,r₀,R,_,hn,ht,hdim,hb,sm,W,_,hst⟩ := h
  unfold IsRankTwoStagePresentation at hst
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc⟩ := hst
  obtain ⟨hv,hm,he,hp,hr,_,hcone⟩ := hc PUnit.unit
  refine ⟨sm,R.diagram.stage a,R.stage a,r₁,r₀,W,hv.symm,hdim,?_,?_⟩
  · let k := (r₀ : ℤ) - r₁ + ↑(2*s)
    have hk : k = ((2*s : ℕ) : ℤ) + r₀ - r₁ := by unfold k; omega
    have bij : Function.Bijective
        (rationalChowFlatPullback W.presentation.bundleDM hM W.presentation.projection
          W.presentation.projectionFlat r₁ W.presentation.projectionDim k) :=
      hk.symm ▸ W.presentation.homotopy
    have cmp := rationalChowHomotopyInverse_heq _ _ _ _ (stage.homotopy PUnit.unit) bij
      he hm hp hr (congrArg (· + ((2*s : ℕ) : ℤ)) hv) hcone
    exact cmp.trans ((coneWitness_homotopy_symm_eq_behrendFantechiVirtualClass hM sm
      (R.diagram.stage a) (R.stage a) W k hk).heq.trans (rationalChowReindex_heq _ _))
  intro Z cover hass
  have changeDimension (d e : ℤ) (he : d = e)
      (sd : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) d)
      (se : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) e)
      (f : StackOver.Hom (a.mixed q) (a.mixed D.baseAction))
      (E : RelativePerfectObstructionTheory f.left hM.1 sd.1)
      (ha : IsMixedStableMapObstructionArrow Y T hT ρ n β a Z cover hM
        (a.mixed D.baseAction) sd f E) :
      IsMixedStableMapObstructionArrow Y T hT ρ n β a Z cover hM
        (a.mixed D.baseAction) se f E := by
    subst e
    exact ha
  have dim : a.pair.dimension = 2 * max (s+1) 1 := mkStandardStablePair_dimension _ _ _ _
  exact changeDimension _ _ (show (0 : ℤ) + a.pair.dimension - 2 = ↑(2*s : ℕ) by rw [dim]; omega)
    (R.stageBase a) sm (R.diagram.stage a) (R.stage a) (hn.mixed_arrow ht hb a Z cover hass)

end HodgeAtoms
