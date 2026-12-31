module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Group.Equiv.Finite
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Abelian.Preradical.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.DFinsupp.Encodable
public import Mathlib.Data.DFinsupp.FiniteInfinite
public import Mathlib.Data.DFinsupp.Interval
public import Mathlib.Data.DFinsupp.Multiset
public import Mathlib.Data.Nat.Upto
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.TensorProduct.Graded.External
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Topology.Algebra.Algebra.Rat
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.StarOrdered
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UniformSpace.Closeds
public import Std.Sat.CNF.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Topology.Algebra.Module.ModuleTopology

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped DirectSum TensorProduct Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] CategoryTheory.uliftCategory


set_option backward.isDefEq.respectTransparency false in
/-- The product evaluation morphism `ev = (ev_1, …, ev_n) : M_{0,n}(Y, β) ⟶ h_{Y^n}` over
`Spec ℂ` (using the structure morphism `M ⟶ h_{Spec ℂ}` when `n = 0`). -/
def evaluationProductMorphism (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    StackOver.Hom (stableMapDMRealization Y n β)
      ⟨schemeStack (schemePower Y.over n).left, schemeStackMap (schemePower Y.over n).hom⟩ := by
  let S := Spec (CommRingCat.of ℂ)
  let M := stableMapDMRealization Y n β
  let Yn := schemePower Y.over n
  let YnStack : StackOver S := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
  letI := private_decl% (degreeStableMapProperty_isClosed Y n β)
  let F := (degreeStableMapProperty Y n β).fullsubcategory
  let evCoord : ∀ (A : Pseudofunctor.CoGrothendieck F) (i : Fin n), A.base ⟶ Y.over := fun A i =>
    Over.homMk
      (ULift.down (ULiftHom.objDown.{1, 1}
        (((evaluationMorphisms Y n β i).app ⟨op A.base⟩).toFunctor.obj A.fiber))).as
      (eval_comp_structureMap Y n β A.base A.fiber i)
  have hevCoord_hom : ∀ {A B : Pseudofunctor.CoGrothendieck F} (ψ : A ⟶ B) (i : Fin n),
      evCoord A i = ψ.base ≫ evCoord B i := by
    intro A B ψ i
    apply Over.OverMorphism.ext
    let evi := evaluationMorphisms Y n β i
    exact (Discrete.eq_of_hom (ULiftHom.down.map
      ((evi.app ⟨op A.base⟩).toFunctor.map (ULiftHom.up.map ψ.fiber)))).trans
      (Discrete.eq_of_hom (ULiftHom.down.map
        ((evi.naturality ψ.base.op.toLoc).hom.toNatTrans.app B.fiber)))
  let evPt : ∀ (T : Scheme.{0}) (a : (totalProj F).Fiber T), T ⟶ Yn.left := fun T a =>
    eqToHom a.2.symm ≫ (schemePowerLift Y.over n (evCoord a.1)).left
  have hev_str : ∀ (T : Scheme.{0}) (a : (totalProj F).Fiber T),
      evPt T a ≫ Yn.hom = SliceExtension.g a := by
    intro T a
    dsimp only [evPt]
    rw [Category.assoc, Over.w]
    rcases a with ⟨⟨B, fib⟩, hB⟩
    change B.left = T at hB
    subst hB
    simp [SliceExtension.g]
  have hev_hom : ∀ (T : Scheme.{0}) {a b : (totalProj F).Fiber T} (φ : a ⟶ b),
      evPt T a = evPt T b := by
    intro T a b φ
    have hbase : eqToHom a.2.symm ≫ φ.1.base.left = eqToHom b.2.symm := by
      have hfac : 𝟙 T = eqToHom a.2.symm ≫ φ.1.base.left ≫ eqToHom b.2 :=
        @CategoryTheory.IsHomLift.fac _ _ _ _ (totalProj F) _ _ _ _ (𝟙 T) φ.1 φ.2
      calc
        eqToHom a.2.symm ≫ φ.1.base.left =
            (eqToHom a.2.symm ≫ φ.1.base.left ≫ eqToHom b.2) ≫ eqToHom b.2.symm := by simp
        _ = 𝟙 T ≫ eqToHom b.2.symm := by rw [← hfac]
        _ = eqToHom b.2.symm := Category.id_comp _
    dsimp only [evPt]
    have hfun : evCoord a.1 = fun i => φ.1.base ≫ evCoord b.1 i :=
      funext (hevCoord_hom φ.1)
    rw [hfun, ← schemePowerLift_comp Y.over n φ.1.base (evCoord b.1)]
    change eqToHom a.2.symm ≫ (φ.1.base.left ≫ (schemePowerLift Y.over n (evCoord b.1)).left) = _
    rw [← Category.assoc, hbase]
  have hev_pull : ∀ {T U : Scheme.{0}} (h : U ⟶ T) (a : (totalProj F).Fiber T),
      evPt U ((SliceExtension.pull h).obj a) = h ≫ evPt T a := by
    intro T U h a
    rcases a with ⟨⟨B, fib⟩, hB⟩
    change B.left = T at hB
    subst hB
    rcases B with ⟨L, ⟨⟨⟩⟩, hom⟩
    let f : Over.mk (h ≫ hom) ⟶ Over.mk hom := Over.homMk h rfl
    let ψ : Pseudofunctor.CoGrothendieck.domainCartesianLift fib f ⟶ ⟨Over.mk hom, fib⟩ :=
      Pseudofunctor.CoGrothendieck.cartesianLift fib f
    have hfun : evCoord (Pseudofunctor.CoGrothendieck.domainCartesianLift fib f) =
        fun i => ψ.base ≫ evCoord ⟨Over.mk hom, fib⟩ i :=
      funext (hevCoord_hom ψ)
    dsimp only [evPt]
    change eqToHom _ ≫ (schemePowerLift Y.over n (evCoord (Pseudofunctor.CoGrothendieck.domainCartesianLift fib f))).left =
      h ≫ eqToHom _ ≫ (schemePowerLift Y.over n (evCoord ⟨Over.mk hom, fib⟩)).left
    rw [hfun, ← schemePowerLift_comp Y.over n ψ.base (evCoord ⟨Over.mk hom, fib⟩)]
    simp [ψ, f]
  let st : StackInGroupoids.Hom M.X YnStack.X :=
    { app := fun T => Functor.toCatHom
        { obj := fun a =>
            (show ULift.{1} (Discrete (T.as.unop ⟶ Yn.left)) from ⟨⟨evPt T.as.unop a⟩⟩)
          map := fun {a b} φ => ⟨by
            change evPt T.as.unop a = evPt T.as.unop b
            exact hev_hom T.as.unop φ⟩
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      naturality := fun {T U} f => Cat.Hom.isoMk (NatIso.ofComponents
        (fun a => eqToIso (by
          apply ULift.ext
          apply Discrete.ext
          exact hev_pull f.as.unop a))
        (fun _ => Discrete.hom_eq))
      naturality_naturality := fun _ => by
        ext x
        exact Discrete.hom_eq
      naturality_id := fun _ => by
        ext x
        exact Discrete.hom_eq
      naturality_comp := fun _ _ => by
        ext x
        exact Discrete.hom_eq }
  exact StackOver.Hom.mk' (𝒳 := M) (𝒴 := YnStack) st (fun T a => by
    exact hev_str T a)

/-- The genus-zero primary Gromov–Witten invariant `⟨γ_1, …, γ_n⟩_{0,n,β}` for a smooth connected
projective complex variety `Y`, integer `n ≥ 0`, and curve class `β ∈ H₂(Y(ℂ), ℤ)`, as a
`ℂ`-multilinear functional on `n` copies of the total singular cohomology `H^*(Y(ℂ), ℂ)`
(returning a scalar for `n = 0`, and `0` when the virtual dimension `D = dim Y + c₁(T_Y) · β + n - 3`
is negative). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator"]
def primaryCorrelator
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    _root_.MultilinearMap (RingHom.id ℂ)
      (fun _ : Fin n =>
        ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
      ℂ := by
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
  let D : ℤ := (hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 β + (n : ℤ) - 3
  match hD : D with
  | .negSucc _ => exact 0
  | .ofNat d =>
    let Yn := schemePower Y.over n
    have hYnProps := private_decl% (schemePower_projective_integral Y n)
    letI : AlgebraicGeometry.IsIntegral Yn.left := hYnProps.1
    letI : IsLocallyNoetherian Yn.left := hYnProps.2.1
    letI : IsProjective Yn.hom := hYnProps.2.2.1
    letI : LocallyOfFiniteType Yn.hom := hYnProps.2.2.2.1
    letI : IsSeparated Yn.hom := hYnProps.2.2.2.2.1
    letI : QuasiCompact Yn.hom := hYnProps.2.2.2.2.2
    letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
    letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := hYnProps.2.2.2.1
    let M := stableMapDMRealization Y n β
    obtain ⟨_, _, hMft, hMdm, hMsep, hMprop⟩ := stableMapDMRealization_properties.{0} Y n β
    have hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack M :=
      ⟨hMdm, hMsep, hMft⟩
    let YnStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
    have hYn : IsDeligneMumford YnStack.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack YnStack ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack YnStack :=
      schemeStackOver_dm_ft Yn
    let ev : StackOver.Hom M YnStack := evaluationProductMorphism Y n β
    have hEvProper : IsProperMorphismDMStacks hM hYn ev :=
      properDMStack_hom_isProper hM hYn hMprop ev
    -- Evaluation pushforward of [M]^vir into CH_d(h_{Y^n})_ℚ
    let pushStack : rationalChowGroup YnStack.X (d : ℤ) :=
      chowProperPushforward ℂ (d : ℤ) hM hYn ev hEvProper (virtualFundamentalClass Y n β (d : ℤ))
    -- Transport from CH_d(h_{Y^n})_ℚ to CH_d(Y^n)_ℚ
    let eChow : ChowGroup (schemeStack Yn.left) (d : ℤ) ≃+
        TauCeti.AlgebraicGeometry.Chow.ChowGroup Yn.left (d : ℤ) :=
      (exists_addEquiv_chowGroup_schemeStack ℂ Yn.left (d : ℤ)).choose
    let evalCycle : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup Yn.left (d : ℤ)) :=
      LinearMap.lTensor ℚ eChow.toAddMonoidHom.toIntLinearMap pushStack
    -- Rational homology class B_{Y,n,β} = cl_{Y^n, d}(P_{Y,n,β}) ∈ H_{2d}(Y^n(ℂ), ℚ)
    let B : AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint Yn)) (2 * d) :=
      projectiveCycleClass Yn (d : ℤ) evalCycle
    -- External cup product γ_1 × ⋯ × γ_n ∈ H^*(Y^n(ℂ), ℂ)
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let TYn : TopCat.{0} := TopCat.of (ComplexPoint Yn)
    let projTop : Fin n → (TYn ⟶ TY) := fun i =>
      complexAnalytification.map
        (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i))
    let extProd := externalCupProduct ℂ n projTop
    -- Degree 2d component composed with mixed Kronecker pairing against B
    let comp2d :
        (⨁ r : ℕ, ↥(TYn.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) →ₗ[ℂ]
          ↥(TYn.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d)) :=
      DirectSum.component ℂ ℕ
        (fun r => ↥(TYn.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * d)
    let pairB :
        ↥(TYn.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d)) →ₗ[ℂ] ℂ :=
      { toFun := fun α => mixedKroneckerPairing ℂ TYn (2 * d) α B
        map_add' := fun α₁ α₂ => by simp
        map_smul' := fun c α => by simp }
    exact (pairB.comp comp2d).compMultilinearMap extProd

end HodgeAtoms
