module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_support
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property.of_slice_equivalence
import HodgeAtoms.Nodes.Concepts.«5acaf1165906981cb1c4d238»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
public noncomputable section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _


local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open CategoryTheory.Limits
open scoped Bicategory
set_option cleanup.letToHave false
/-- A nonzero Chow class on the ordered matching forces the glued degree
to be represented, before choosing a chamber for the ambient action. -/
theorem bigJFixed_matching_degree
    (F Y : SmoothProjectiveComplexVariety) (hT : IsSplitTorusOver T) [ModObj (T).X Y.over]
    (f : F.over ⟶ Y.over) [IsClosedImmersion f.left]
    (fixed : f ∈ (fixedPointFunctor (T).X Y.over).obj (op F.over))
    {n m h₀ : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h₀ → Fin m)
    (dF : effectiveNumericalCurveClasses F.structureMap)
    (dY : Fin m → effectiveNumericalCurveClasses Y.structureMap)
    (d₀ : effectiveNumericalCurveClasses Y.structureMap)
    (dFree : ∀ i, i ∉ Set.range u → dY i = 0)
    (hdeg : numericalInclusionPushforward f.left (Over.w f) dF + ∑ i, dY i = d₀)
    (b₀ : ↥(representedStableMapNumericalFiber F dF))
    (a₀ : ∀ j, ↥(representedStableMapNumericalFiber Y (dY (u j))))
    (ρ : Fin n → (T ⟶ T)) (hρ : ∀ j, TauCeti.GroupScheme.IsIsogeny (ρ j)) :
    let d := b₀.val.2
    let β := fun j => (a₀ j).val.2
    let marks := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (marks (u j)).card
    (∀ i, i ∉ Set.range u → (marks i).card = 1) →
    let Z := fun j =>
      letI := CategoryTheory.Mod.scalarRestriction (ρ j).hom.hom Y.over
      stableMapEquivariantChowStack Y T hT (k j+1) (β j) (𝟙 T)
    let ev := fun j =>
      letI := CategoryTheory.Mod.scalarRestriction (ρ j).hom.hom Y.over
      stableMapMarkedEvaluationOver Y T hT (k j+1) (β j) (𝟙 T) (Fin.last (k j))
    let i := StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map f)
    ∀ {L : Fin n → StackOver S} {r : ∀ j, StackOver.Hom (L j) (Z j).toStackOver}
      {c : ∀ j, ConnectedComponents (StackPoints (L j).X)}
      (I : ∀ j, FixedComponentLocalizationInclusion (Z j) (r j) (c j)),
    let B := fun j => OnBase (I j).stack
    ∀ b : ∀ j, StackOver.Hom (B j) (Rep(F.over)),
    (∀ j (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (B j).X.toSchPseudofunctor.obj V),
      pt(i,V).obj (pt(b j,V).obj z) =
        pt(ev j,V).obj (pt(r j,V).obj (pt((I j).component,V).obj z))) →
    let _hF := degreeStableMapProperty_isClosed F (m+1) d
    let C : FppfSliceStack S := ⟨(degreeStableMapProperty F (m+1) d).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (m+1) d,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F (m+1) d⟩
    let a := fun j => (sliceStackMapToScheme (X := C) (V := F.over)
      (stableMapSliceMarkedEvaluation F (m+1) d (u j).castSucc)).val
    let D := bigJFixedOrderedMatching (C := OnBase C) (F := Rep(F.over)) B a b
    ∀ (X : FppfSliceStack S) (e : StackOver.Hom (OnBase X) D.1),
    StackInGroupoids.Hom.IsFiberwiseEquiv (X := (OnBase X).X) (Y := D.1.X) e.left →
    IsSeparatedDMFiniteType (OnBase X) →
    ∀ (k : ℤ) (x : rationalChowGroup (OnBase X).X k), x ≠ 0 →
    let glue := (show IntegralSingularHomology 2 (ComplexPoint Y.over) from
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) d) + ∑ j, β j
    glue ∈ representedStableMapHomologyClasses Y.over d₀ := by
  intro d β marks k free Z ev i L r c I B b hb hF C a D X e equiv hQ l x hx glue
  have gl := bigJFixed_ordered_gluing F Y hT f fixed u σ d β ρ hρ (𝟙 T)
    (TauCeti.GroupScheme.isIsogeny_id T) free I b hb X e equiv
  let W : Fin (n+1) → SmoothProjectiveComplexVariety := Fin.cons (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
  let inc : ∀ l, (W l).over ⟶ Y.over := Fin.cons (α := fun l => (W l).over ⟶ Y.over)
      f (fun _ => 𝟙 Y.over)
  let N : Fin (n+1) → ℕ := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => k j + 1)
  let δ : ∀ l, IntegralSingularHomology 2 (ComplexPoint (W l).over) :=
      Fin.cons (α := fun l => IntegralSingularHomology 2 (ComplexPoint (W l).over))
        d β
  let ds := fun i => IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (inc i)) (δ i)
  have total : ∑ i : Fin (n+1), ds i = glue := by
    unfold glue
    rw [Fin.sum_univ_succ]
    apply congrArg₂ (· + ·) rfl
    refine Finset.sum_congr rfl fun j _ => ?_
    change IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (𝟙 Y.over))
      (β j) = β j
    rw [complexAnalytification.map_id, IntegralKronecker.integralHomologyMap_id]
    rfl
  let rho0 : T ⟶ T := 𝟙 T
  let ambient :=
    letI := CategoryTheory.Mod.scalarRestriction rho0.hom.hom Y.over
    stableMapEquivariantChowStack Y T hT (h₀+1) (∑ i : Fin (n+1), ds i) (𝟙 T)
  obtain ⟨R⟩ := reparametrizedHomotopyFixedData_nonempty hT ambient.stack ambient.action
  obtain ⟨α,_⟩ := gl R
  refine bigJFixed_tower_support F Y f dF dY u d₀ dFree hdeg b₀ a₀ (h₀+1)
    (OnBase X) hQ ?_ l x hx
  let Q := OnBase X
  let V : FppfSliceStack S := ⟨Q.sliceProperty.fullsubcategory,
    fun U => Q.sliceProperty_isGroupoid U, Q.sliceProperty_isStack⟩
  let p := (StackOver.ofSlice_sliceProperty_equiv Q).choose
  let point := Over.mk (𝟙 S)
  let q := sliceMapOfStackOverHom (F := V) (H := X) p
  change _ → ((degreeStableMapProperty Y (h₀+1) glue).prop ⟨op point⟩).FullSubcategory
  rw [← total]
  exact fun z => (α.app ⟨op point⟩).toFunctor.obj ((q.app ⟨op point⟩).toFunctor.obj z)
end HodgeAtoms
