module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import Hironaka.Manifold.DisjointUnion.Defs
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Sigma.Interval
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.Topology.List
public import TauCeti.Topology.Algebra.ConstMulAction

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- For a smooth connected projective complex variety `Y`, bundles the genus-zero Gromov–Witten
data: for every `n : ℕ` and `β ∈ H₂(Y(ℂ), ℤ)`, the Kontsevich moduli stack `M_{0,n}(Y, β)`, its
evaluation morphisms `ev_i`, its Behrend–Fantechi virtual fundamental class `[M_{0,n}(Y, β)]^vir`
of virtual dimension `dim Y + c₁(T_Y) · β + n - 3`, and the `ℂ`-multilinear primary correlator
`⟨γ_1, …, γ_n⟩_{0,n,β}`; together with the effective monoid `M_Y ⊆ N_1(Y)` of numerical curve
classes, the numerical class of each represented homology class given by any stable map's image
cycle, the vanishing properties (empty moduli, `β = 0` with `n < 3`, and degree mismatch), and the
`n = 3, β = 0` witness `M_{0,3}(Y, 0) ≅ Y` with `⟨γ_1, γ_2, γ_3⟩_{0,3,0} = ∫_Y γ_1 ∪ γ_2 ∪ γ_3`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants"]
def gwInvariants (Y : SmoothProjectiveComplexVariety) :
    let S := Spec (CommRingCat.of ℂ)
    let TY := TopCat.of (ComplexPoint Y.over)
    let H := fun r : ℕ => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    let H₂ := AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)
    let K := ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
      (oneCyclePairing Y.structureMap L).ker
    let N₁ := oneCycleGroup Y.scheme ⧸ K
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
    let YStack : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
    let Representative := fun (n : ℕ) (β : H₂) =>
      GenusZeroStableMap Y.over n β (Over.mk (𝟙 S))
    let classOf := fun {n : ℕ} {β : H₂} (F : Representative n β) =>
      QuotientAddGroup.mk' K (markedMapPointImageCycle Y.structureMap F.toStableMap.obj)
    { data :
        (ℕ → H₂ → StackOver S) ×
        (∀ (n : ℕ) (β : H₂),
          letI := degreeStableMapProperty_isClosed Y n β
          Fin n → ((degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})).StrongTrans
            (universalTargetCodomain Y)) ×
        (∀ (n : ℕ) (β : H₂), RationalChowDegreeFamily (stableMapDMRealization Y n β).X) ×
        (∀ (n : ℕ), H₂ → _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => ⨁ r : ℕ, H r) ℂ) ×
        AddSubmonoid N₁ ×
        ({β : H₂ // ∃ n : ℕ, Nonempty (Representative n β)} → N₁) //
      (data.1 = stableMapDMRealization Y ∧
        data.2.1 = evaluationMorphisms Y ∧
        data.2.2.1 = virtualFundamentalClass Y ∧
        data.2.2.2.1 = primaryCorrelator Y ∧
        data.2.2.2.2.1 = effectiveNumericalCurveClasses Y.structureMap ∧
        ∀ (n : ℕ) (β : H₂) (F : Representative n β),
          data.2.2.2.2.2 ⟨β, ⟨n, ⟨F⟩⟩⟩ = classOf F) ∧
      (∀ (n : ℕ) (β : H₂),
        StableMapVirtualClassWithDegree.{0, 0} Y hd.choose n β (data.2.2.1 n β)) ∧
      (∀ (n : ℕ) (β : H₂),
        (IsEmpty ((degreeStableMapProperty Y n β).prop ⟨op (Over.mk (𝟙 S))⟩).FullSubcategory ∨
          (β = 0 ∧ n < 3)) →
        IsEmpty (StackPoints (data.1 n β).X) ∧
          (∀ k : ℤ, data.2.2.1 n β k = 0) ∧
          data.2.2.2.1 n β = 0) ∧
      (∀ (n : ℕ) (β : H₂) (r : Fin n → ℕ) (γ : ∀ i : Fin n, H (r i)),
        ((∑ i : Fin n, r i : ℕ) : ℤ) ≠
          2 * ((hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 β + (n : ℤ) - 3) →
        data.2.2.2.1 n β (fun i => DirectSum.lof ℂ ℕ H (r i) (γ i)) = 0) ∧
      (∃ constant : StackOver.Hom YStack (data.1 3 0),
        constant.left.IsFiberwiseEquiv) ∧
      (∀ (d : ℕ) [SmoothOfRelativeDimension d Y.structureMap]
          (γ : Fin 3 → ⨁ r : ℕ, H r),
        let fundamentalZ := Classical.choose (ExistsUnique.exists
          (analytic_manifold_orientation_fundamental_class d Y.over).2.2.2)
        let fundamentalQ :=
          (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 TY (2 * d) fundamentalZ
        let cup := externalCupProduct ℂ 3 (fun _ => 𝟙 TY) γ
        let topDegree := DirectSum.component ℂ ℕ H (2 * d)
        data.2.2.2.1 3 0 γ =
          mixedKroneckerPairing ℂ TY (2 * d) (topDegree cup) fundamentalQ) } := by
  let S := Spec (CommRingCat.of ℂ)
  let TY := TopCat.of (ComplexPoint Y.over)
  let H := fun r : ℕ => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
  let H₂ := AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)
  letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  let Representative := fun (n : ℕ) (β : H₂) =>
    GenusZeroStableMap Y.over n β (Over.mk (𝟙 S))
  let K := ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
    (oneCyclePairing Y.structureMap L).ker
  let representative (β : {β : H₂ // ∃ n : ℕ, Nonempty (Representative n β)}) :
      Representative β.property.choose β.val :=
    Classical.choice β.property.choose_spec
  let numericalClass (β : {β : H₂ // ∃ n : ℕ, Nonempty (Representative n β)}) :=
    QuotientAddGroup.mk' K
      (markedMapPointImageCycle Y.structureMap (representative β).toStableMap.obj)
  refine ⟨⟨stableMapDMRealization Y, evaluationMorphisms Y, virtualFundamentalClass Y,
    primaryCorrelator Y, effectiveNumericalCurveClasses Y.structureMap,
    numericalClass⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro n β F
    have hPairs (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) :
        oneCyclePairing Y.structureMap L
          (markedMapPointImageCycle Y.structureMap
            (representative ⟨β, ⟨n, ⟨F⟩⟩⟩).toStableMap.obj) =
        oneCyclePairing Y.structureMap L (markedMapPointImageCycle Y.structureMap F.toStableMap.obj) := by
      let : IsProjective Y.over.hom := inferInstanceAs (IsProjective Y.structureMap)
      let : SmoothOfRelativeDimension hd.choose Y.over.hom := hd.choose_spec
      let : SecondCountableTopology (ComplexPoint Y.over) :=
        generalAnalyticLineBundle_finite_type_second_countable Y.over
      exact (stableMapPointImageCycle_pairing Y.over hd.choose L
        (representative ⟨β, ⟨n, ⟨F⟩⟩⟩)).trans
        (stableMapPointImageCycle_pairing Y.over hd.choose L F).symm
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    apply AddSubgroup.mem_iInf.mpr
    intro L
    rw [AddMonoidHom.mem_ker, map_sub, hPairs, sub_self]
  · intro n β
    exact (expectedDimensionAndChowDegree.{0, 0} Y hd.choose n β).choose_spec
  · intro n β hEmpty
    obtain ⟨hPts, hZero, hCorr⟩ := (empty_and_degree_zero Y n β).1 hEmpty
    exact ⟨hPts, fun k => (hZero k).1, hCorr⟩
  · intro n β r γ hdeg
    dsimp only [primaryCorrelator]
    split
    · rfl
    · rename_i d hD
      have hne : ∑ i : Fin n, r i ≠ 2 * d := by
        intro hEq
        apply hdeg
        rw [hEq, hD]
        simp
      dsimp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
      let TYn : TopCat.{0} := TopCat.of (ComplexPoint (schemePower Y.over n))
      let Hn : ℕ → Type := fun k =>
        ↥(TYn.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
      let _ : DirectSum.GSemiring Hn := singularCohomologyGSemiring TYn ℂ
      let _ : DirectSum.GAlgebra ℂ Hn := singularCohomologyGAlgebra TYn ℂ
      have hprod : ∀ (l : List (Σ k : ℕ, Hn k)),
          ∃ x : Hn (l.map Sigma.fst).sum,
            (l.map fun p => DirectSum.of Hn p.1 p.2).prod =
              DirectSum.of Hn (l.map Sigma.fst).sum x := by
        intro l
        induction l with
        | nil =>
          exact ⟨GradedMonoid.GOne.one, rfl⟩
        | cons p tl ih =>
          rcases ih with ⟨x, hx⟩
          refine ⟨GradedMonoid.GMul.mul p.2 x, ?_⟩
          simp only [List.map_cons, List.prod_cons, hx, DirectSum.of_mul_of]
          rfl
      let l : List (Σ k : ℕ, Hn k) :=
        List.ofFn fun i : Fin n =>
          ⟨r i, (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (complexAnalytification.map
              (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
                (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i))) (r i)).hom (γ i)⟩
      have hl_sum : (l.map Sigma.fst).sum = ∑ i : Fin n, r i := by
        simp [l, Function.comp_def, Fin.sum_univ_def, List.ofFn_eq_map]
      have hpull : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
          (f : C(A, B)) (k : ℕ)
          (x : ↥((TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)),
          ordinaryCohomologyPullback ℂ f
            (DirectSum.lof ℂ ℕ
              (fun j => ↥((TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j))
              k x) =
            DirectSum.of
              (fun j => ↥((TopCat.of A).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j))
              k ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom f) k).hom x) := by
        intro A B _ _ f k x
        exact DirectSum.toAddMonoid_of
          (β := fun j => ↥((TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j))
          (fun j => ((DirectSum.lof ℂ ℕ
            (fun r => ↥((TopCat.of A).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) j).comp
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom f) j).hom).toAddMonoidHom)
          k x
      have hl_prod :
          externalCupProduct ℂ n
            (fun i => complexAnalytification.map
              (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
                (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i)))
            (fun i => DirectSum.lof ℂ ℕ H (r i) (γ i)) =
          (l.map fun p => DirectSum.of Hn p.1 p.2).prod := by
        change (List.ofFn fun i : Fin n =>
          (ordinaryCohomologyPullback ℂ
            (complexAnalytification.map
              (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
                (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i))).hom)
            (DirectSum.lof ℂ ℕ H (r i) (γ i))).prod =
          (l.map fun p => DirectSum.of Hn p.1 p.2).prod
        rw [List.map_ofFn]
        congr 1
        refine congrArg List.ofFn (funext fun i => ?_)
        exact hpull _ (r i) (γ i)
      have hcomp :
          DirectSum.component ℂ ℕ Hn (2 * d)
            (externalCupProduct ℂ n
              (fun i => complexAnalytification.map
                (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
                  (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i)))
              (fun i => DirectSum.lof ℂ ℕ H (r i) (γ i))) = 0 := by
        rcases hprod l with ⟨x, hx⟩
        rw [hl_prod, hx]
        have hne' : (l.map Sigma.fst).sum ≠ 2 * d := hl_sum ▸ hne
        change DirectSum.component ℂ ℕ Hn (2 * d) (DirectSum.lof ℂ ℕ Hn (l.map Sigma.fst).sum x) = 0
        simp [DirectSum.component.of, hne']
      exact (congrArg _ hcomp).trans (map_zero _)
  · obtain ⟨constant, hEquiv, _, _⟩ := (empty_and_degree_zero Y 3 0).2.1
    exact ⟨constant, hEquiv⟩
  · intro d _ γ
    exact (empty_and_degree_zero Y 3 0).2.2.2.1 d γ

end HodgeAtoms
