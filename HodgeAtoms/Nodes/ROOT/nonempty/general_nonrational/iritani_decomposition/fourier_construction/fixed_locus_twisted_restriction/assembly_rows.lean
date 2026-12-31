module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordering_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.local_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cycle_pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.card_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_fixed.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_cap
public noncomputable section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits Opposite HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Classical Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.BigJAssembly
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "K₁" => Localization (equivariantChowDenominators.{0} 1)
attribute [local instance] smallEtaleHasDerivedCategory


variable {r : Request}
local notation "Index" => ↥(representedStableMapNumericalFiber r.Y r.d)

/-- One ambient degree with all of its ordered matching projections. -/
structure InDegree (a : r.T → Tower r) (i : Index) where
  R : StackOver S
  hR : IsSeparatedDMFiniteType R
  num : r.C i ≃ ConnectedComponents (StackPoints R.X)
  geom : r.C i → Prop
  incl : ∀ c, r.selected i c → geom c
  zero : ∀ c, geom c → ¬ r.selected i c → r.fixed i c = 0
  f : ∀ c, geom c → Fixed R (num c)
  hf : ∀ c h, r.fixed i c = (f c h).v (f c h).V
  π : ∀ t, r.glue t = i.val.2 → StackOver.Hom (OnBase (a t).X) R
  sel : ∀ t h c (z : (OnBase (a t).X).X.toSchPseudofunctor.obj ⟨op S⟩),
    (OnBase (a t).X).str z = 𝟙 S →
    (∀ u : S, ConnectedComponents.mk (show StackPoints R.X from
      stackPointsMap (π t h).left (StackPoints.ofObj z u)) = num c) → geom c



/-- Use exactly the same projections for the class comparison and for the charts. -/
structure DegreeComparison {a : r.T → Tower r} {i : ↥(representedStableMapNumericalFiber r.Y r.d)} (d : InDegree a i) : Prop where
  charts : ∀ c (g : d.geom c), ∃ z, r.glue z = i.val.2 ∧
    ∀ t (h : r.glue t = i.val.2) (p : Part (a t) (d.f c g) (d.π t h)),
      bigJFixed_hasOrderingCharts (Function.Embedding.subtype (r.ok z t)) (d.π t h) (d.f c g).ι p.D
  localData : ∀ c (g : d.geom c) t (h : r.glue t = i.val.2)
    (p : Part (a t) (d.f c g) (d.π t h)) (b : Split p),
      b.ClassEq ∧ CapInputs (a t) _ _ p.hB (p.D.inclusionOver (OnBase (a t).X)) b.q _ (d.f c g).v


/-- One matching per tuple, with its unique comparison data in each ambient degree. -/
structure Matching (r : Request) where
  a : r.T → Tower r
  support : ∀ t, (a t).V ≠ 0 → r.glue t ∈ representedStableMapHomologyClasses r.Y.over r.d
  value : ∀ t, (a t).value (a t).V = ∑ᶠ w, r.ev t w
  row : ∀ i, InDegree a i
  compare : ∀ i, DegreeComparison (row i)

/-- Nonempty order covers are tested by comparing their two Chow classes.
For an empty set of orders a nonzero open restriction would give a point. -/
theorem onPart (M : Matching r)
    (i) (c) (g : (M.row i).geom c) (t) (h : r.glue t = i.val.2)
    (p : Part (M.a t) ((M.row i).f c g) ((M.row i).π t h))
    {I : Type} [Fintype I] (ρ : I ↪ Equiv.Perm (Fin r.n)) (charts : bigJFixed_hasOrderingCharts ρ ((M.row i).π t h) ((M.row i).f c g).ι p.D) :
    let a := M.a t
    let j := p.D.inclusionOver (OnBase a.X)
    a.value (chowProperPushforward ℂ a.k p.hB a.hX j p.hp
      (openChowRestriction p.hB a.hX j p.ho a.k a.V)) =
        (Fintype.card I : ℚ) • r.fixed i c := by
  intro a j
  let z := (M.row i).f c g
  let x := openChowRestriction p.hB a.hX j p.ho a.k a.V
  let P := chowProperPushforward ℂ a.k p.hB a.hX j p.hp
  have charts := (bigJFixed_hasOrderingCharts_iff ρ ((M.row i).π t h) z.ι p.D).mp charts
  obtain ⟨hit,Y,f,k,L,inst,hP,X,E,r₀,α,hE,hr,he,w,hw,hn,lift,localCharts⟩ := charts
  cases isEmpty_or_nonempty I with
  | inl empty =>
    have hx : x = 0 := by
      by_contra hne
      obtain ⟨u,hu⟩ := bigJFixed_chow_point p.hB hne
      exact empty.false (hit u hu).some
    change a.value (P x) = _
    rw [hx,map_zero,map_zero,Fintype.card_eq_zero,Nat.cast_zero,zero_smul]
  | inr ne =>
    refine bigJFixed_local_evaluation ρ _ _ (OnBase a.X) ((M.row i).R) z.Z ((M.row i).hR) z.hZ
      ((M.row i).π t h) ((M.row i).num c) z.ι z.hi p.D p.hB p.hD p.ho Y f k L inst hP X E r₀ α hE hr he
      w hw hn lift localCharts ⟨a.k,x,a.value.comp P.toAddMonoidHom,rfl⟩
      z.hA z.r₁ z.r₀ z.H z.w z.v (((M.row i).hf c g).trans (congrArg z.v z.V_eq)) ?_
    intro q iso sq U b et surj rep triv proper flat pure
    let B : Split p := ⟨q,iso,sq,I,inferInstance,ne,U,b,et,surj,rep,triv,proper,flat,pure⟩
    obtain ⟨cl, geo⟩ := (M.compare i).localData c g t h p B
    obtain ⟨hk,hx⟩ := (B.classEq_iff).mp cl
    have val := capOnSlice a (p.D.toStackOver (OnBase a.X)) z.Z p.hB z.hZ
      (p.D.inclusionOver (OnBase a.X)) B.q _ z.v p.hp B.proper geo hk x
    unfold x at val
    rw [hx] at val
    rw [Fixed.V_eq] at val
    exact val

/-- The same map is used for both sides of the component partition. -/
theorem orderedPieces (M : Matching r) [Fintype r.T] [∀ i, Fintype (r.C i)] :
    ∃ piece : ∀ i, r.C i → r.T → Laur,
      (∑ i, ∑ c, ∑ t, piece i c t) = (∑ t, ∑ᶠ w, r.ev t w) ∧
      (∀ i c t, piece i c t ≠ 0 → (M.row i).geom c ∧ r.glue t = i.val.2) ∧
      ∀ i c, (M.row i).geom c → ∃ z, r.glue z = i.val.2 ∧
        ∀ t, r.glue t = i.val.2 →
          piece i c t = (Fintype.card {π // r.ok z t π} : ℚ) • r.fixed i c := by
  let : ∀ i, Fintype (ConnectedComponents (StackPoints ((M.row i).R).X)) :=
    fun i => Fintype.ofEquiv (r.C i) ((M.row i).num)
  obtain ⟨piece,total,support,parts⟩ := bigJFixed_cycle_pieces r.Y r.d r.glue
    (fun t => OnBase (M.a t).X) (fun t => (M.a t).hX) (fun t => (M.a t).k)
    (fun t => (M.a t).V) (fun t => (M.a t).value) M.support
    (fun i => ((M.row i).R).X) (fun i t h => ((M.row i).π t h).left) r.C (fun i => (M.row i).num) (fun i => (M.row i).geom) (fun i => (M.row i).sel)
  refine ⟨piece,total.trans (Finset.sum_congr rfl fun t _ => M.value t),support,?_⟩
  intro i c g
  obtain ⟨z,hz,charts⟩ := (M.compare i).charts c g
  refine ⟨z,hz,?_⟩
  intro t h
  obtain ⟨D,hD,hB,ho,hp,eq⟩ := parts i t h c
  let p : Part (M.a t) ((M.row i).f c g) ((M.row i).π t h) := ⟨D,hD,hB,ho,hp⟩
  exact eq.trans (onPart M i c g t h p
    (Function.Embedding.subtype (r.ok z t)) (charts t h p))

end HodgeAtoms.BigJAssembly
