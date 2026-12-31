module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.CategoryTheory.Endomorphism
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_iff
import StacksCore.FieldTheory.IsAlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.WeightingBaseChangeFibre
import StacksFrontier.AlgebraicGeometry.Curves.Models.StableModel.QuasiFinitePoint
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.ChartPoint
import StacksFrontier.AlgebraicGeometry.Variety.JacobsonClosedPoints
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_component_h1
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
import StacksFrontier.AlgebraicGeometry.Curves.GenusZero.AutomorphismSchemeSmoothCurve
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineCharacterization
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyComparison
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.GlobalSheafCohomologyComparison
import StacksFrontier.AlgebraicGeometry.Curves.NormalRegular
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RegularCompactification
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.ResidueField
import StacksFrontier.AlgebraicGeometry.LocalCohomology.CoherentPushforwardCriterion.NormalizationStalkDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.conjugate_aut»
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.finite_projective_line_aut»
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.normalization_lift»
import StacksFrontier.AlgebraicGeometry.Curves.GlueingSquishing.BadPointsMeasure
import StacksFrontier.AlgebraicGeometry.RelativeProjSeparated.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»

/-!
# Stability is finiteness of automorphisms on geometric fibres

New-layer restatement (any base scheme `S`, any scheme `Y` over `S`, any universe) of the old node
`…stable_map_groupoid.stability_iff_finite_automorphisms` (stated there for a smooth integral
projective `ℂ`-scheme `Y`, fields over `ℂ` and one normalization of all components at once). Here,
stability is TauCeti's `PrestableMap.IsStableMap` (positive log-canonical degree at the contracted
vertices of the dual graphs of the geometric fibres). In the condition on special points each
irreducible component `E` of the source curve is normalized separately (Mathlib's relative
normalization of `Spec κ(η_E) ⟶ C`), and its special points are the points over a non-smooth point
of the curve or over a marking. The restriction of a marked map along a geometric point is
the restriction functor `markedMapPull` of the pseudofunctor of marked maps on the slice over `S`.
-/

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

noncomputable section

universe u

/-- The special-points condition on contracted components is unchanged by postcomposition
with a preimmersion of targets: the source curve and its markings are the same, and
`PrestableMap.isContractedComponent_postcomp_iff` identifies the contracted components. -/
private theorem specialPoints_postcomp_iff {V W B : Scheme.{u}} {q : V ⟶ B} {r : W ⟶ B}
    {n : ℕ} (F : PrestableMap q n) (h : V ⟶ W) [IsPreimmersion h] (hh : h ≫ r = q) :
    (∀ (E : Set (F.postcomp h hh).curve.total)
      (hE : (F.postcomp h hh).IsContractedComponent E),
      let C := (F.postcomp h hh).curve
      let f := C.total.fromSpecResidueField hE.mem_irreducibleComponents.1.genericPoint
      let ν := f.fromNormalization
      3 ≤ {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}.ncard) ↔
    (∀ (E : Set F.curve.total) (hE : F.IsContractedComponent E),
      let C := F.curve
      let f := C.total.fromSpecResidueField hE.mem_irreducibleComponents.1.genericPoint
      let ν := f.fromNormalization
      3 ≤ {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}.ncard) := by
  constructor <;> intro hcon E hE
  · exact hcon E ((F.isContractedComponent_postcomp_iff h hh).mpr hE)
  · exact hcon E ((F.isContractedComponent_postcomp_iff h hh).mp hE)

/-- The special-points condition on the restriction of a marked map to a geometric point
`s : Spec K ⟶ T` is the special-points condition on the base change of its underlying
prestable map along `s`: `markedMapPull` is that base change followed by postcomposition
with the pullback reassociation isomorphism `(Y ×_S T) ×_T Spec K ≅ Y ×_S Spec K`, a
preimmersion. -/
private theorem specialPoints_markedMapPull_iff {S Y T : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    (sT : T ⟶ S) (ξ : MarkedMapObject sY sT n) {K : Type u} [Field K] (s : Spec (.of K) ⟶ T) :
    (∀ (E : Set ((markedMapPull sY n
        (Over.homMk s rfl : Over.mk (s ≫ sT) ⟶ Over.mk sT)).obj ξ).of.obj.curve.total)
      (hE : ((markedMapPull sY n
        (Over.homMk s rfl : Over.mk (s ≫ sT) ⟶ Over.mk sT)).obj ξ).of.obj.IsContractedComponent E),
      let C := ((markedMapPull sY n
        (Over.homMk s rfl : Over.mk (s ≫ sT) ⟶ Over.mk sT)).obj ξ).of.obj.curve
      let f := C.total.fromSpecResidueField hE.mem_irreducibleComponents.1.genericPoint
      let ν := f.fromNormalization
      3 ≤ {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}.ncard) ↔
    (∀ (E : Set (ξ.of.obj.pullback s).curve.total)
      (hE : (ξ.of.obj.pullback s).IsContractedComponent E),
      let C := (ξ.of.obj.pullback s).curve
      let f := C.total.fromSpecResidueField hE.mem_irreducibleComponents.1.genericPoint
      let ν := f.fromNormalization
      3 ≤ {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}.ncard) := by
  have hobj : ((markedMapPull sY n
        (Over.homMk s rfl : Over.mk (s ≫ sT) ⟶ Over.mk sT)).obj ξ).of.obj =
      (ξ.of.obj.pullback s).postcomp
        (pullback.map (pullback.snd sY sT) s sY (s ≫ sT)
          (pullback.fst sY sT) (𝟙 (Spec (.of K))) sT
          (by simp [pullback.condition]) (by simp))
        (by simp) := by
    rfl
  have hφ : IsIso (pullback.map (pullback.snd sY sT) s sY (s ≫ sT)
        (pullback.fst sY sT) (𝟙 (Spec (.of K))) sT
        (by simp [pullback.condition]) (by simp)) := by
    have heq : (pullback.map (pullback.snd sY sT) s sY (s ≫ sT)
          (pullback.fst sY sT) (𝟙 (Spec (.of K))) sT
          (by simp [pullback.condition]) (by simp)) =
        (pullbackLeftPullbackSndIso sY sT s).hom := by
      ext <;> simp
    rw [heq]
    infer_instance
  have hpre : IsPreimmersion (pullback.map (pullback.snd sY sT) s sY (s ≫ sT)
        (pullback.fst sY sT) (𝟙 (Spec (.of K))) sT
        (by simp [pullback.condition]) (by simp)) := inferInstance
  rw [hobj]
  exact @specialPoints_postcomp_iff _ _ _ _ _ _ _ _ hpre _

/-- A morphism `g : Spec κ(x) ⟶ X` sending the (unique) point of `Spec κ(x)` to `x` factors
through the canonical morphism `X.fromSpecResidueField x` via `Spec.map` of a single
residue-field endomorphism `σ`: under `Scheme.SpecToEquivOfField`, `g` is the pair
`(x, σ)`. This isolates the one transport along the equality of points. -/
private theorem exists_specMap_comp_fromSpecResidueField_eq_of_apply_closedPoint_eq
    {X : Scheme.{u}} {x : X} (g : Spec (X.residueField x) ⟶ X)
    (hg : g (IsLocalRing.closedPoint ↥(X.residueField x)) = x) :
    ∃ σ : X.residueField x ⟶ X.residueField x,
      g = Spec.map σ ≫ X.fromSpecResidueField x := by
  let e := Scheme.SpecToEquivOfField ↥(X.residueField x) X g
  have he : e.1 = x := by
    rw [Scheme.SpecToEquivOfField_apply_fst]
    exact hg
  refine ⟨(X.residueFieldCongr he).inv ≫ e.2, ?_⟩
  have hg_eq : Spec.map e.2 ≫ X.fromSpecResidueField e.1 = g := by
    have h := Equiv.symm_apply_apply
      (Scheme.SpecToEquivOfField ↥(X.residueField x) X) g
    rw [Scheme.SpecToEquivOfField_symm_apply] at h
    exact h
  rw [← hg_eq, Spec.map_comp]
  simp only [Category.assoc]
  congr 1
  simp

/-- If `Spec.map σ ≫ X.fromSpecResidueField x` is a morphism over `f : X ⟶ Y` (that is, its
composite with `f` equals that of `X.fromSpecResidueField x`), then `σ` is a
`κ(f x)`-algebra endomorphism of `κ(x)`: composing `σ` with the residue-field map of `f`
at `x` does nothing. Cancellation is by the monomorphism `Y.fromSpecResidueField (f x)`. -/
private theorem residueFieldMap_comp_eq_self_of_specMap_comp_fromSpecResidueField_comp_eq
    {X Y : Scheme.{u}} {f : X ⟶ Y} {x : X} {σ : X.residueField x ⟶ X.residueField x}
    (h : (Spec.map σ ≫ X.fromSpecResidueField x) ≫ f =
      X.fromSpecResidueField x ≫ f) :
    f.residueFieldMap x ≫ σ = f.residueFieldMap x := by
  have key : Spec.map (f.residueFieldMap x ≫ σ) ≫ Y.fromSpecResidueField (f x) =
      Spec.map (f.residueFieldMap x) ≫ Y.fromSpecResidueField (f x) := by
    calc Spec.map (f.residueFieldMap x ≫ σ) ≫ Y.fromSpecResidueField (f x)
        = Spec.map σ ≫ (Spec.map (f.residueFieldMap x) ≫
            Y.fromSpecResidueField (f x)) := by
          simp only [Spec.map_comp, Category.assoc]
      _ = Spec.map σ ≫ (X.fromSpecResidueField x ≫ f) := by
          rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
      _ = (Spec.map σ ≫ X.fromSpecResidueField x) ≫ f := by
          rw [Category.assoc]
      _ = X.fromSpecResidueField x ≫ f := h
      _ = Spec.map (f.residueFieldMap x) ≫ Y.fromSpecResidueField (f x) := by
          rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  exact Spec.map_inj.mp ((cancel_mono _).mp key)

/-- **Finiteness at a quasi-finite point, on residue-field points.** Let `f : X ⟶ Y` be
quasi-finite at `x`. There are only finitely many arrows `g : Spec κ(x) ⟶ X` sending the
point of `Spec κ(x)` to `x` and lying over `f` (that is, `g ≫ f` is the composite of
`X.fromSpecResidueField x` with `f`). Indeed such a `g` is `Spec.map σ ≫
X.fromSpecResidueField x` for a `κ(f x)`-algebra endomorphism `σ` of `κ(x)`, and there are
finitely many of those because `κ(x)` is a finite extension of `κ(f x)`. This is the form
needed at a non-contracted generic point: the restriction of a component-preserving
automorphism over the target is such a `g`, by taking `σ` from the automorphism. -/
private theorem finite_arrows_fromSpecResidueField_of_quasiFiniteAt
    {X Y : Scheme.{u}} {f : X ⟶ Y} {x : X} (hx : f.QuasiFiniteAt x) :
    {g : Spec (X.residueField x) ⟶ X |
      g (IsLocalRing.closedPoint ↥(X.residueField x)) = x ∧
        g ≫ f = X.fromSpecResidueField x ≫ f}.Finite := by
  letI : Algebra ↥(Y.residueField (f x)) ↥(X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  haveI : Module.Finite ↥(Y.residueField (f x)) ↥(X.residueField x) :=
    hx.finite_residueField
  apply Set.Finite.subset (s := Set.range fun
    τ : ↥(X.residueField x) →ₐ[↥(Y.residueField (f x))] ↥(X.residueField x) =>
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ X.fromSpecResidueField x)
  · exact Set.finite_range _
  · rintro g ⟨hg_pt, hg_f⟩
    obtain ⟨σ, rfl⟩ :=
      exists_specMap_comp_fromSpecResidueField_eq_of_apply_closedPoint_eq g hg_pt
    have hσ := residueFieldMap_comp_eq_self_of_specMap_comp_fromSpecResidueField_comp_eq hg_f
    have hσ' : σ.hom.comp (f.residueFieldMap x).hom = (f.residueFieldMap x).hom :=
      congrArg CommRingCat.Hom.hom hσ
    let τ : ↥(X.residueField x) →ₐ[↥(Y.residueField (f x))] ↥(X.residueField x) :=
      { toRingHom := σ.hom
        commutes' := by
          intro a
          have ha := RingHom.congr_fun hσ' a
          simpa [RingHom.algebraMap_toAlgebra] using ha }
    exact ⟨τ, by simp [τ]⟩

/-- **Morphisms over `f` are determined at the generic points.** Let `f : X ⟶ Y` be separated
with `X` reduced, and let `g h : X ⟶ X` lie over `f`. If `g` and `h` agree after
precomposition with `X.fromSpecResidueField η` at every generic point `η` of `X`, then
`g = h`: the generic points are dense in the sober space `X` (`genericPoints.closure`), and
Mathlib's `ext_of_fromSpecResidueField_eq` applies with that dense set. -/
private theorem eq_of_fromSpecResidueField_genericPoints_comp_eq
    {X Y : Scheme.{u}} {f : X ⟶ Y} [AlgebraicGeometry.IsReduced X] [IsSeparated f]
    {g h : X ⟶ X} (hg : g ≫ f = f) (hh : h ≫ f = f)
    (hgen : ∀ η ∈ genericPoints ↥X,
      X.fromSpecResidueField η ≫ g = X.fromSpecResidueField η ≫ h) :
    g = h := by
  have hdense : Dense (genericPoints ↥X) := by
    rw [dense_iff_closure_eq]
    exact genericPoints.closure
  exact ext_of_fromSpecResidueField_eq g h f _ hdense hgen (hg.trans hh.symm)

/-- **Finite restrictions at a quasi-finite fixed point.** Let `f : X ⟶ Y` and `η : X` with `f`
quasi-finite at `η`. Among endomorphisms `g : X ⟶ X` over `f` fixing `η`, there are only
finitely many restrictions `X.fromSpecResidueField η ≫ g`: each is an arrow out of
`Spec κ(η)` sending its point to `η` and lying over `f`, and those are finite by
`finite_arrows_fromSpecResidueField_of_quasiFiniteAt`. The two transports (the point of the
composite and its lying over `f`) are isolated here. -/
private theorem finite_restrictions_fromSpecResidueField_of_quasiFiniteAt_of_apply_eq
    {X Y : Scheme.{u}} {f : X ⟶ Y} {η : X} (hη : f.QuasiFiniteAt η) :
    {r : Spec (X.residueField η) ⟶ X | ∃ g : X ⟶ X, g ≫ f = f ∧ g η = η ∧
      r = X.fromSpecResidueField η ≫ g}.Finite := by
  apply Set.Finite.subset (finite_arrows_fromSpecResidueField_of_quasiFiniteAt hη)
  rintro r ⟨g, hg, hfix, rfl⟩
  refine ⟨?_, ?_⟩
  · show g ((X.fromSpecResidueField η) (IsLocalRing.closedPoint ↥(X.residueField η))) = η
    exact (congrArg g (Scheme.fromSpecResidueField_apply η
      (IsLocalRing.closedPoint ↥(X.residueField η)))).trans hfix
  · rw [Category.assoc, hg]

/-- **Finiteness of the generic-point-fixing endomorphisms, given finiteness at the remaining
generic points.** Let `f : X ⟶ Y` be separated, with `X` reduced and Noetherian. Assume:
for every generic point `η` that is not quasi-finite for `f`, there are only finitely
many restrictions `X.fromSpecResidueField η ≫ g` as `g` ranges over endomorphisms over `f`
fixing every generic point. Then there are only finitely many such `g` altogether: a `g` is
determined by its restrictions at the generic points (previous lemma), the generic points are
finite in number (`genericPoints.equiv` and finiteness of irreducible components), and at a
quasi-finite generic point the restrictions are finite by the previous lemma together with
`finite_arrows_fromSpecResidueField_of_quasiFiniteAt`. So `g` injects into a finite product
indexed by generic points. This is the subgroup-fixing-generic-points step of the forward
direction of `stable_iff_finite_aut` (1); no finiteness premise is assumed there. -/
private theorem finite_setOf_comp_eq_apply_genericPoints_of_finite_restrictions
    {X Y : Scheme.{u}} {f : X ⟶ Y} [AlgebraicGeometry.IsReduced X] [IsSeparated f] [AlgebraicGeometry.IsNoetherian X]
    (hother : ∀ η ∈ genericPoints ↥X, ¬f.QuasiFiniteAt η →
      {r : Spec (X.residueField η) ⟶ X | ∃ g : X ⟶ X, g ≫ f = f ∧
        (∀ ζ ∈ genericPoints ↥X, g ζ = ζ) ∧
        r = X.fromSpecResidueField η ≫ g}.Finite) :
    {g : X ⟶ X | g ≫ f = f ∧ ∀ ζ ∈ genericPoints ↥X, g ζ = ζ}.Finite := by
  classical
  haveI : Finite ↥(genericPoints ↥X) := by
    haveI : Finite ↥(irreducibleComponents ↥X) :=
      Set.finite_coe_iff.mpr finite_irreducibleComponents_of_isNoetherian
    exact Finite.of_equiv _ genericPoints.equiv.symm
  have hR : ∀ η : ↥(genericPoints ↥X),
      {r : Spec (X.residueField η.1) ⟶ X | ∃ g : X ⟶ X, g ≫ f = f ∧
        (∀ ζ ∈ genericPoints ↥X, g ζ = ζ) ∧
        r = X.fromSpecResidueField η.1 ≫ g}.Finite := by
    intro η
    by_cases hq : f.QuasiFiniteAt η.1
    · apply Set.Finite.subset
        (s := {r : Spec (X.residueField η.1) ⟶ X | ∃ g : X ⟶ X, g ≫ f = f ∧
          g η.1 = η.1 ∧ r = X.fromSpecResidueField η.1 ≫ g})
      · exact finite_restrictions_fromSpecResidueField_of_quasiFiniteAt_of_apply_eq hq
      · rintro r ⟨g, hg, hfix, rfl⟩
        exact ⟨g, hg, hfix η.1 η.2, rfl⟩
    · exact hother η.1 η.2 hq
  haveI : ∀ η : ↥(genericPoints ↥X), Finite
      ↥{r : Spec (X.residueField η.1) ⟶ X | ∃ g : X ⟶ X, g ≫ f = f ∧
        (∀ ζ ∈ genericPoints ↥X, g ζ = ζ) ∧
        r = X.fromSpecResidueField η.1 ≫ g} :=
    fun η => Set.finite_coe_iff.mpr (hR η)
  rw [← Set.finite_coe_iff]
  exact Finite.of_injective
    (fun g : ↥{g : X ⟶ X | g ≫ f = f ∧ ∀ ζ ∈ genericPoints ↥X, g ζ = ζ} =>
      fun η : ↥(genericPoints ↥X) =>
        (⟨X.fromSpecResidueField η.1 ≫ g.1,
          ⟨g.1, g.2.1, g.2.2, rfl⟩⟩ :
          ↥{r : Spec (X.residueField η.1) ⟶ X | ∃ g' : X ⟶ X, g' ≫ f = f ∧
            (∀ ζ ∈ genericPoints ↥X, g' ζ = ζ) ∧
            r = X.fromSpecResidueField η.1 ≫ g'}))
    (by
      intro a b hab
      apply Subtype.ext
      apply eq_of_fromSpecResidueField_genericPoints_comp_eq a.2.1 b.2.1
      intro η hη
      have h := congrFun hab ⟨η, hη⟩
      exact congrArg Subtype.val h)

/-- A faithful functor induces an injective group homomorphism on automorphism groups: if the
images of two automorphisms have the same underlying morphism, faithfulness gives equality of
the underlying morphisms. -/
private theorem functor_mapAut_injective_of_faithful {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) [F.Faithful] (X : C) : Function.Injective (F.mapAut X) := by
  intro a b h
  apply Aut.ext
  apply Iso.ext
  apply F.map_injective
  have hh := congrArg (fun e : Aut (F.obj X) => e.asIso.hom) h
  simpa [Functor.mapAut_apply_asIso] using hh

/-- **Finiteness of a generic-point-fixing subgroup of automorphisms, for a group action.** Let
`f : X ⟶ Y` be separated with `X` reduced and Noetherian, `G` a group, and `Φ : G →* Aut X`
injective with every `Φ g` lying over `f`. Assume: for every generic point `η` that is not
quasi-finite for `f`, there are only finitely many restrictions `X.fromSpecResidueField η ≫ Φ g`
as `g` ranges over elements of `G` whose automorphism fixes every generic point. Then there are
only finitely many such `g`: `Φ g` is determined by its restrictions at the generic points, the
generic points are finite, and at a quasi-finite generic point the restrictions are finite by
`finite_restrictions_fromSpecResidueField_of_quasiFiniteAt_of_apply_eq`. This is the previous
lemma `finite_setOf_comp_eq_apply_genericPoints_of_finite_restrictions` with endomorphisms
replaced by the image of an actual group of automorphisms. -/
private theorem finite_fixing_genericPoints_of_aut_finite_restrictions
    {X Y : Scheme.{u}} {f : X ⟶ Y} [AlgebraicGeometry.IsReduced X] [IsSeparated f] [AlgebraicGeometry.IsNoetherian X]
    {G : Type u} [Group G] {Φ : G →* Aut X}
    (hΦ : Function.Injective Φ)
    (hΦf : ∀ g : G, (Φ g).asIso.hom ≫ f = f)
    (hother : ∀ η ∈ genericPoints ↥X, ¬f.QuasiFiniteAt η →
      {r : Spec (X.residueField η) ⟶ X | ∃ g : G, (Φ g).asIso.hom ≫ f = f ∧
        (∀ ζ ∈ genericPoints ↥X, (Φ g).asIso.hom ζ = ζ) ∧
        r = X.fromSpecResidueField η ≫ (Φ g).asIso.hom}.Finite) :
    Finite {g : G // ∀ ζ ∈ genericPoints ↥X, (Φ g).asIso.hom ζ = ζ} := by
  classical
  haveI : Finite ↥(genericPoints ↥X) := by
    haveI : Finite ↥(irreducibleComponents ↥X) :=
      Set.finite_coe_iff.mpr finite_irreducibleComponents_of_isNoetherian
    exact Finite.of_equiv _ genericPoints.equiv.symm
  have hR : ∀ η : ↥(genericPoints ↥X),
      {r : Spec (X.residueField η.1) ⟶ X | ∃ g : G, (Φ g).asIso.hom ≫ f = f ∧
        (∀ ζ ∈ genericPoints ↥X, (Φ g).asIso.hom ζ = ζ) ∧
        r = X.fromSpecResidueField η.1 ≫ (Φ g).asIso.hom}.Finite := by
    intro η
    by_cases hq : f.QuasiFiniteAt η.1
    · apply Set.Finite.subset
        (s := {r : Spec (X.residueField η.1) ⟶ X | ∃ g : X ⟶ X, g ≫ f = f ∧
          g η.1 = η.1 ∧ r = X.fromSpecResidueField η.1 ≫ g})
      · exact finite_restrictions_fromSpecResidueField_of_quasiFiniteAt_of_apply_eq hq
      · rintro r ⟨g, hg, hfix, rfl⟩
        exact ⟨(Φ g).asIso.hom, hg, hfix η.1 η.2, rfl⟩
    · exact hother η.1 η.2 hq
  haveI : ∀ η : ↥(genericPoints ↥X), Finite
      ↥{r : Spec (X.residueField η.1) ⟶ X | ∃ g : G, (Φ g).asIso.hom ≫ f = f ∧
        (∀ ζ ∈ genericPoints ↥X, (Φ g).asIso.hom ζ = ζ) ∧
        r = X.fromSpecResidueField η.1 ≫ (Φ g).asIso.hom} :=
    fun η => Set.finite_coe_iff.mpr (hR η)
  exact Finite.of_injective
    (fun g : {g : G // ∀ ζ ∈ genericPoints ↥X, (Φ g).asIso.hom ζ = ζ} =>
      fun η : ↥(genericPoints ↥X) =>
        (⟨X.fromSpecResidueField η.1 ≫ (Φ g.1).asIso.hom,
          ⟨g.1, hΦf g.1, g.2, rfl⟩⟩ :
          ↥{r : Spec (X.residueField η.1) ⟶ X | ∃ g' : G, (Φ g').asIso.hom ≫ f = f ∧
            (∀ ζ ∈ genericPoints ↥X, (Φ g').asIso.hom ζ = ζ) ∧
            r = X.fromSpecResidueField η.1 ≫ (Φ g').asIso.hom}))
    (by
      intro a b hab
      apply Subtype.ext
      apply hΦ
      apply Aut.ext
      apply Iso.ext
      apply eq_of_fromSpecResidueField_genericPoints_comp_eq (hΦf a.1) (hΦf b.1)
      intro η hη
      have h := congrFun hab ⟨η, hη⟩
      exact congrArg Subtype.val h)

/-- **Finiteness of a group of automorphisms over `f`, from finiteness of restrictions at the
non-quasi-finite generic points.** Let `f : X ⟶ Y` be separated with `X` reduced and
Noetherian, `G` a group, and `Φ : G →* Aut X` injective with every `Φ g` lying over `f`.
Assume: for every generic point `η` that is not quasi-finite for `f`, there are only finitely
many restrictions `X.fromSpecResidueField η ≫ Φ g` as `g` ranges over elements of `G` whose
automorphism fixes every generic point. Then `G` is finite.

The fixing-generic-points condition is removed by the action of `G` on the finite set of
generic points: an automorphism of `X` carries generic points to generic points, so the action
lands in a finite type, and each fibre is a translate of the subgroup fixing every generic
point (finite by the previous lemma). For the fibre over the action of `g0`, the identification
with the fixing elements is `g ↦ g0⁻¹ * g` with inverse `h ↦ g0 * h`; here the composition order
in `Aut X` is `(Φ (a * b)).hom ζ = (Φ a).hom ((Φ b).hom ζ)`, from `Aut.mul_asIso`:
`(x * y).asIso = y.asIso ≪≫ x.asIso`. -/
private theorem finite_of_aut_finite_restrictions
    {X Y : Scheme.{u}} {f : X ⟶ Y} [AlgebraicGeometry.IsReduced X] [IsSeparated f] [AlgebraicGeometry.IsNoetherian X]
    {G : Type u} [Group G] {Φ : G →* Aut X}
    (hΦ : Function.Injective Φ)
    (hΦf : ∀ g : G, (Φ g).asIso.hom ≫ f = f)
    (hother : ∀ η ∈ genericPoints ↥X, ¬f.QuasiFiniteAt η →
      {r : Spec (X.residueField η) ⟶ X | ∃ g : G, (Φ g).asIso.hom ≫ f = f ∧
        (∀ ζ ∈ genericPoints ↥X, (Φ g).asIso.hom ζ = ζ) ∧
        r = X.fromSpecResidueField η ≫ (Φ g).asIso.hom}.Finite) :
    Finite G := by
  classical
  haveI : Finite ↥(genericPoints ↥X) := by
    haveI : Finite ↥(irreducibleComponents ↥X) :=
      Set.finite_coe_iff.mpr finite_irreducibleComponents_of_isNoetherian
    exact Finite.of_equiv _ genericPoints.equiv.symm
  have hfix : Finite {g : G // ∀ ζ ∈ genericPoints ↥X, (Φ g).asIso.hom ζ = ζ} :=
    finite_fixing_genericPoints_of_aut_finite_restrictions hΦ hΦf hother
  have hcomp : ∀ (a b : G) (ζ : X),
      (Φ (a * b)).asIso.hom ζ = (Φ a).asIso.hom ((Φ b).asIso.hom ζ) := by
    intro a b ζ
    have h := congrArg (fun e : Aut X => e.asIso.hom ζ) (map_mul Φ a b)
    simpa [Aut.mul_asIso] using h
  have hinv : ∀ (g : G) (ζ : X), (Φ g⁻¹).asIso.hom ((Φ g).asIso.hom ζ) = ζ := by
    intro g ζ
    have hid : (Φ g).asIso.hom ≫ (Φ g⁻¹).asIso.hom = 𝟙 X := by
      have h : Φ g⁻¹ * Φ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      have hh := congrArg (fun e : Aut X => e.asIso.hom) h
      simpa [Aut.mul_asIso] using hh
    have happ := congrArg (fun φ : X ⟶ X => φ ζ) hid
    simpa [Scheme.Hom.comp_apply] using happ
  let act : G → (↥(genericPoints ↥X) → ↥(genericPoints ↥X)) :=
    fun g ζ => ⟨(Φ g).asIso.hom ζ.1,
      Stacks.AlgebraicGeometry.mem_genericPoints_of_iso (Φ g).asIso ζ.2⟩
  have hfib : ∀ y, Finite {g : G // act g = y} := by
    intro y
    by_cases hy : ∃ g0 : G, act g0 = y
    · obtain ⟨g0, hg0⟩ := hy
      have hequiv : {g : G // act g = y} ≃
          {g : G // ∀ ζ ∈ genericPoints ↥X, (Φ g).asIso.hom ζ = ζ} :=
        { toFun := fun g => ⟨g0⁻¹ * g.1, by
            intro ζ hζ
            have hact : (Φ g.1).asIso.hom ζ = (Φ g0).asIso.hom ζ := by
              have hh := congrFun (g.2.trans hg0.symm) ⟨ζ, hζ⟩
              exact congrArg Subtype.val hh
            show (Φ (g0⁻¹ * g.1)).asIso.hom ζ = ζ
            rw [hcomp, hact]
            exact hinv g0 ζ⟩
          invFun := fun h => ⟨g0 * h.1, by
            rw [← hg0]
            funext ζ
            apply Subtype.ext
            show (Φ (g0 * h.1)).asIso.hom ζ.1 = (Φ g0).asIso.hom ζ.1
            rw [hcomp, h.2 ζ.1 ζ.2]⟩
          left_inv := fun g => Subtype.ext (by group)
          right_inv := fun h => Subtype.ext (by group) }
      exact Finite.of_equiv _ hequiv.symm
    · haveI : IsEmpty {g : G // act g = y} := ⟨fun g => hy ⟨g.1, g.2⟩⟩
      infer_instance
  haveI : ∀ y, Finite {g : G // act g = y} := hfib
  haveI : Finite (↥(genericPoints ↥X) → ↥(genericPoints ↥X)) := inferInstance
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv act)

/-- The underlying morphism of the image of an automorphism under `Functor.mapAut` is the image
of its underlying morphism. -/
private theorem functor_mapAut_asIso_hom {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (X : C) (e : Aut X) : (F.mapAut X e).asIso.hom = F.map e.asIso.hom := by
  simp [Functor.mapAut_apply_asIso]

/-- The group homomorphism from the automorphisms of a marked map `ξ` to the automorphisms of
the total space of its source curve, following an automorphism through the core inclusion, the
full subcategory inclusion, `PrestableMap.autToCurve`, `PointedPrestableFamily.autToOver`, and
`Over.forget`. -/
private def markedMapAutToTotal {S Y T : Scheme.{u}} (sY : Y ⟶ S) (sT : T ⟶ S) (n : ℕ)
    (ξ : MarkedMapObject sY sT n) : Aut ξ →* Aut ξ.of.obj.curve.total :=
  ((Over.forget T).mapAut (Over.mk ξ.of.obj.curve.toBase)).comp
    ((PointedPrestableFamily.autToOver ξ.of.obj.curve).comp
      ((PrestableMap.autToCurve ξ.of.obj).comp
        (((CategoryTheory.ObjectProperty.ι
            (fun F : PrestableMap (pullback.snd sY sT) n =>
              GenusZero F.curve.toBase)).mapAut ξ.of).comp
          ((Core.inclusion _).mapAut ξ))))

/-- The underlying scheme morphism of `markedMapAutToTotal` applied to `g` is the total-space
morphism of the pointed source curve automorphism underlying `g`. Each step of the composite is
computed by its `mapAut` simp lemma. -/
private theorem markedMapAutToTotal_apply_asIso_hom {S Y T : Scheme.{u}} (sY : Y ⟶ S)
    (sT : T ⟶ S) (n : ℕ) (ξ : MarkedMapObject sY sT n) (g : Aut ξ) :
    (markedMapAutToTotal sY sT n ξ g).asIso.hom =
      g.asIso.hom.iso.hom.hom.curve.hom := by
  simp only [markedMapAutToTotal, MonoidHom.comp_apply]
  rw [functor_mapAut_asIso_hom]
  simp [functor_mapAut_asIso_hom]
  rw [functor_mapAut_asIso_hom, functor_mapAut_asIso_hom]
  simp

/-- An automorphism of a marked map is determined by its underlying automorphism of the total
space of its source curve: every factor in `markedMapAutToTotal` is injective. -/
private theorem markedMapAutToTotal_injective {S Y T : Scheme.{u}} (sY : Y ⟶ S)
    (sT : T ⟶ S) (n : ℕ) (ξ : MarkedMapObject sY sT n) :
    Function.Injective (markedMapAutToTotal sY sT n ξ) := by
  intro a b h
  simp only [markedMapAutToTotal, MonoidHom.comp_apply] at h
  have h1 := functor_mapAut_injective_of_faithful (Over.forget T)
    (Over.mk ξ.of.obj.curve.toBase) h
  have h2 := PointedPrestableFamily.autToOver_injective ξ.of.obj.curve h1
  have h3 := PrestableMap.autToCurve_injective ξ.of.obj h2
  have h4 := functor_mapAut_injective_of_faithful
    (CategoryTheory.ObjectProperty.ι
      (fun F : PrestableMap (pullback.snd sY sT) n =>
        GenusZero F.curve.toBase)) ξ.of h3
  exact functor_mapAut_injective_of_faithful (Core.inclusion _) ξ h4

/-- The total-space automorphism underlying a marked-map automorphism lies over the base: it is
the total-space morphism of a morphism of pointed prestable families from the source curve to
itself. -/
private theorem markedMapAutToTotal_comp_curve_toBase {S Y T : Scheme.{u}} (sY : Y ⟶ S)
    (sT : T ⟶ S) (n : ℕ) (ξ : MarkedMapObject sY sT n) (g : Aut ξ) :
    (markedMapAutToTotal sY sT n ξ g).asIso.hom ≫ ξ.of.obj.curve.toBase =
      ξ.of.obj.curve.toBase := by
  rw [markedMapAutToTotal_apply_asIso_hom]
  exact g.asIso.hom.iso.hom.hom.curve.hom_comp_toBase

/-- **Finiteness of the automorphism group of an actual marked map, from finiteness of
restrictions at the non-quasi-finite generic points.** Let `ξ` be a genus-zero `n`-marked map
over `Spec K` to `Y`, with source curve `C` and structure morphism `f : C ⟶ Spec K`. Assume:
for every generic point `η` of `C` at which `f` is not quasi-finite, there are only finitely
many restrictions `C.fromSpecResidueField η ≫ g` as `g` ranges over the total-space morphisms
of automorphisms of `ξ` fixing every generic point. Then `Aut ξ` is finite. This is
`finite_of_aut_finite_restrictions` specialized along `markedMapAutToTotal`; the curve `C` is
reduced and Noetherian and `f` is separated, as `C` is a prestable family over a field. -/
private theorem finite_aut_markedMap_of_finite_restrictions {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {K : Type u} [Field K] (k : Spec (.of K) ⟶ S) (n : ℕ) (ξ : MarkedMapObject sY k n)
    (hother : ∀ η ∈ genericPoints ↥ξ.of.obj.curve.total,
      ¬ξ.of.obj.curve.toBase.QuasiFiniteAt η →
      {r : Spec (ξ.of.obj.curve.total.residueField η) ⟶ ξ.of.obj.curve.total |
        ∃ g : Aut ξ, (∀ ζ ∈ genericPoints ↥ξ.of.obj.curve.total,
          (markedMapAutToTotal sY k n ξ g).asIso.hom ζ = ζ) ∧
          r = ξ.of.obj.curve.total.fromSpecResidueField η ≫
            (markedMapAutToTotal sY k n ξ g).asIso.hom}.Finite) :
    Finite (Aut ξ) := by
  haveI : AlgebraicGeometry.IsReduced ξ.of.obj.curve.total := by
    have hgeom : AlgebraicGeometry.GeometricallyReduced ξ.of.obj.curve.toBase :=
      TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.geometricallyReduced
        (inferInstance : PrestableFamily ξ.of.obj.curve.toBase).atWorstNodalOfRelativeDimensionOne
    haveI : AlgebraicGeometry.IsReduced (Limits.pullback ξ.of.obj.curve.toBase (𝟙 (Spec (.of K)))) :=
      AlgebraicGeometry.pullback_of_geometrically hgeom.geometrically_isReduced K
        (𝟙 (Spec (.of K)))
    let e : Limits.pullback ξ.of.obj.curve.toBase (𝟙 (Spec (.of K))) ≅
        ξ.of.obj.curve.total :=
      { hom := Limits.pullback.fst _ _
        inv := Limits.pullback.lift (𝟙 _) ξ.of.obj.curve.toBase (by simp)
        hom_inv_id := by
          apply Limits.pullback.hom_ext <;> simp [pullback.condition]
        inv_hom_id := by simp }
    haveI : IsOpenImmersion e.inv := by
      have h : e.inv = inv e.hom := by
        rw [← CategoryTheory.asIso_inv, Iso.inv_eq_inv]
        simp
      rw [h]
      infer_instance
    exact isReduced_of_isOpenImmersion e.inv
  haveI : AlgebraicGeometry.IsNoetherian ξ.of.obj.curve.total := by
    haveI : IsLocallyNoetherian ξ.of.obj.curve.total :=
      AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian ξ.of.obj.curve.toBase
    haveI : CompactSpace ξ.of.obj.curve.total := inferInstance
    exact AlgebraicGeometry.IsNoetherian.mk
  exact finite_of_aut_finite_restrictions (markedMapAutToTotal_injective sY k n ξ)
    (fun g => markedMapAutToTotal_comp_curve_toBase sY k n ξ g)
    (fun η hη hq => (hother η hη hq).subset (by
      rintro r ⟨g, -, hfix, rfl⟩
      exact ⟨g, hfix, rfl⟩))


end

/-- The total-space automorphism underlying a marked-map automorphism preserves the target
map: it is the total-space morphism of a morphism of prestable maps from `ξ.of.obj` to
itself, whose compatibility field is exactly this equation. -/
private theorem markedMapAutToTotal_comp_map {S Y T : Scheme.{u}} (sY : Y ⟶ S)
    (sT : T ⟶ S) (n : ℕ) (ξ : MarkedMapObject sY sT n) (g : Aut ξ) :
    (markedMapAutToTotal sY sT n ξ g).asIso.hom ≫ ξ.of.obj.map = ξ.of.obj.map := by
  rw [markedMapAutToTotal_apply_asIso_hom]
  exact PrestableMap.Hom.hom_comp_map _

/-- **The total-space automorphism underlying a marked-map automorphism lifts to a component
normalization it fixes.** Let `ξ` be an `n`-marked map over `Spec K`, `g` an automorphism of
`ξ`, and `η` a point of the total space of its source curve fixed by the total-space
automorphism `markedMapAutToTotal … g`. For `f = fromSpecResidueField η`, there is an
isomorphism `L` of `f.normalization` with `L.hom ≫ f.fromNormalization =
f.fromNormalization ≫ (markedMapAutToTotal … g).asIso.hom`, and `L` lies over `Spec K`:
`L.hom ≫ (f.fromNormalization ≫ curve.toBase) = f.fromNormalization ≫ curve.toBase`. This is
the generic lift of `exists_normalizationIso_fromSpecResidueField_of_hom_apply_eq` in the
sibling module, specialized along `markedMapAutToTotal`; the base equation follows by
associativity and `markedMapAutToTotal_comp_curve_toBase`. -/
private theorem exists_normalizationIso_markedMapAutToTotal {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {K : Type u} [Field K] (k : Spec (.of K) ⟶ S) (n : ℕ) (ξ : MarkedMapObject sY k n)
    (g : Aut ξ) {η : ξ.of.obj.curve.total}
    (hfix : (markedMapAutToTotal sY k n ξ g).asIso.hom η = η) :
    ∃ L : (ξ.of.obj.curve.total.fromSpecResidueField η).normalization ≅
        (ξ.of.obj.curve.total.fromSpecResidueField η).normalization,
      L.hom ≫ (ξ.of.obj.curve.total.fromSpecResidueField η).fromNormalization =
          (ξ.of.obj.curve.total.fromSpecResidueField η).fromNormalization ≫
            (markedMapAutToTotal sY k n ξ g).asIso.hom ∧
      L.hom ≫ ((ξ.of.obj.curve.total.fromSpecResidueField η).fromNormalization ≫
          ξ.of.obj.curve.toBase) =
        (ξ.of.obj.curve.total.fromSpecResidueField η).fromNormalization ≫
          ξ.of.obj.curve.toBase := by
  obtain ⟨L, hL⟩ := exists_normalizationIso_fromSpecResidueField_of_hom_apply_eq η
    (markedMapAutToTotal sY k n ξ g).asIso hfix
  refine ⟨L, hL, ?_⟩
  rw [← Category.assoc, hL, Category.assoc, markedMapAutToTotal_comp_curve_toBase]

/-- **A point with surjective residue-field map from an algebraically closed field is
closed.** Let `sZ : Z ⟶ Spec K` with `K` a field, and `z : Z` a point whose residue field
receives a surjective algebra map from `K` (for the algebra structure cut out by `sZ`). If
`K` is algebraically closed, then such a point is closed in `Z`, with no finite-type
hypothesis on `Z`: by naturality of evaluation the residue-field map of `sZ` at `z` is
surjective (it is the last factor of the surjective algebra map), hence an isomorphism of
fields, and `AlgebraicGeometry.isClosed_singleton_of_isIso_residueFieldMap` applied to
`sZ` concludes from the closedness of the unique point of `Spec K`. -/
private theorem isClosed_singleton_of_surjective_algebraMap_residueField
    {K : Type u} [Field K] [IsAlgClosed K] {Z : Scheme.{u}} (sZ : Z ⟶ Spec (.of K))
    {z : Z}
    (h : letI : Algebra K (Z.residueField z) := ((Scheme.ΓSpecIso (.of K)).inv ≫ sZ.appTop ≫ Z.Γevaluation z).hom.toAlgebra; Function.Surjective (algebraMap K (Z.residueField z))) :
    IsClosed ({z} : Set Z) := by
  letI : Algebra K (Z.residueField z) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ sZ.appTop ≫ Z.Γevaluation z).hom.toAlgebra
  have hsurj : Function.Surjective (sZ.residueFieldMap z).hom := by
    intro a
    obtain ⟨b, hb⟩ := h a
    refine ⟨(Spec (.of K)).Γevaluation (sZ z)
      ((Scheme.ΓSpecIso (.of K)).inv.hom b), ?_⟩
    rw [Scheme.Γevaluation_naturality_apply, ← hb]
    simp [RingHom.algebraMap_toAlgebra]
  have hiso : IsIso (sZ.residueFieldMap z) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(sZ.residueFieldMap z).hom.injective, hsurj⟩
  apply Stacks.AlgebraicGeometry.isClosed_singleton_of_isIso_residueFieldMap sZ z hiso
  have huniv : ({sZ z} : Set (Spec (.of K))) = Set.univ :=
    Set.eq_univ_of_forall fun y => Subsingleton.elim y _
  rw [huniv]
  exact isClosed_univ

/-- **Surjectivity of the residue-field algebra map at the image of a closed point.** Let
`f : X ⟶ Z` be a morphism over `Spec K`, `K` algebraically closed, with `X ⟶ Spec K`
locally of finite type, and let `x : X` be a closed point. Then the algebra map
`K ⟶ κ(f x)` (for the algebra structure cut out by `Z ⟶ Spec K`) is surjective: the
composite `K ⟶ κ(f x) ⟶ κ(x)` is the algebra map `K ⟶ κ(x)`, which is surjective because
`κ(x)` is algebraic over the algebraically closed field `K`, and `κ(f x) ⟶ κ(x)` is
injective, being a homomorphism of fields. -/
private theorem surjective_algebraMap_residueField_map_of_isClosed
    {K : Type u} [Field K] [IsAlgClosed K] {X Z : Scheme.{u}}
    {sX : X ⟶ Spec (.of K)} {sZ : Z ⟶ Spec (.of K)} [LocallyOfFiniteType sX]
    {f : X ⟶ Z} (hf : f ≫ sZ = sX) {x : X} (hx : IsClosed ({x} : Set X)) :
    letI : Algebra K (Z.residueField (f x)) := ((Scheme.ΓSpecIso (.of K)).inv ≫ sZ.appTop ≫ Z.Γevaluation (f x)).hom.toAlgebra; Function.Surjective (algebraMap K (Z.residueField (f x))) := by
  letI : Algebra K (Z.residueField (f x)) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ sZ.appTop ≫ Z.Γevaluation (f x)).hom.toAlgebra
  letI : Algebra K (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ sX.appTop ≫ X.Γevaluation x).hom.toAlgebra
  have halg : Algebra.IsAlgebraic K (X.residueField x) :=
    Stacks.AlgebraicGeometry.isAlgebraic_residueField_of_isClosed sX hx
  haveI : Algebra.IsAlgebraic K (X.residueField x) := halg
  have hsurjx : Function.Surjective (algebraMap K (X.residueField x)) :=
    (Stacks.isAlgClosed_iff_forall_algebraMap_surjective K).mp inferInstance _
  have hcomp := Stacks.Chow.residueFieldAlgebraMap_comp sZ sX f hf x
  have hcomp' : algebraMap K (X.residueField x) =
      (f.residueFieldMap x).hom.comp (algebraMap K (Z.residueField (f x))) := by
    have hh := congrArg CommRingCat.Hom.hom hcomp
    simpa [CommRingCat.hom_comp] using hh
  intro a
  obtain ⟨b, hb⟩ := hsurjx ((f.residueFieldMap x).hom a)
  refine ⟨b, (f.residueFieldMap x).hom.injective ?_⟩
  rw [← RingHom.comp_apply, ← hcomp']
  exact hb

/-- **Quasi-finiteness of the target map at a non-contracted generic point.** Let `ξ` be a
marked map over an algebraically closed field `K`, `F := ξ.of.obj`, and `η` a generic point
of its source curve whose component `closure {η}` is not contracted by `F`. Then
`F.map` is quasi-finite at `η`: some open neighbourhood of `η` meets the fibre of `F.map`
over `F.map η` only in `η`. The neighbourhood is the complement of all other irreducible
components, a finite union of closed sets not containing `η`. Another point `x` of this
neighbourhood lies on the same component, is closed by dimension one, and would map to the
closed point `F.map x = F.map η` of the base-changed target, contradicting that
`F.map η` is not closed (continuity and genericity of `η` would otherwise force `F.map` to
be constant on the component). -/
private theorem quasiFiniteAt_map_of_genericPoint_not_contracted {S Y : Scheme.{u}}
    (sY : Y ⟶ S) {K : Type u} [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S) (n : ℕ)
    (ξ : MarkedMapObject sY k n) {η : ξ.of.obj.curve.total}
    (hη : η ∈ genericPoints ↥ξ.of.obj.curve.total)
    (hE : ¬ ξ.of.obj.IsContractedComponent (closure {η})) :
    ξ.of.obj.map.QuasiFiniteAt η := by
  classical
  haveI : AlgebraicGeometry.IsNoetherian ξ.of.obj.curve.total := by
    haveI : IsLocallyNoetherian ξ.of.obj.curve.total :=
      AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian ξ.of.obj.curve.toBase
    haveI : CompactSpace ξ.of.obj.curve.total := inferInstance
    exact AlgebraicGeometry.IsNoetherian.mk
  have hEcomp : closure {η} ∈ irreducibleComponents ↥ξ.of.obj.curve.total := hη
  have hEclosed : IsClosed (closure {η}) := isClosed_of_mem_irreducibleComponents _ hEcomp
  have hEirr : IsIrreducible (closure {η}) := hEcomp.1
  have hηgen : IsGenericPoint η (closure {η}) := isGenericPoint_closure
  have hpure : TauCeti.IsPureDimensional 1 ξ.of.obj.curve.total :=
    ((TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field
      ξ.of.obj.curve.toBase).mp
      (TauCeti.AlgebraicGeometry.PureRelativeDimension.of_syntomicOfRelativeDimension _)).2
  have hdimE : topologicalKrullDim ↥(closure {η}) = 1 :=
    TauCeti.isPureDimensional_iff.mp hpure _ hEcomp
  have hnotclosed : ¬ IsClosed {ξ.of.obj.map η} := by
    intro hcl
    apply hE
    refine (PrestableMap.isContractedComponent_iff ξ.of.obj).mpr ⟨hEcomp, ?_⟩
    have hconst : ∀ x ∈ closure {η}, ξ.of.obj.map x = ξ.of.obj.map η := by
      intro x hxE
      have hsp' := (hηgen.specializes hxE).map ξ.of.obj.map.continuous
      have hmem : ξ.of.obj.map x ∈ closure {ξ.of.obj.map η} :=
        specializes_iff_mem_closure.mp hsp'
      exact closure_minimal (fun _ h => h) hcl hmem
    rintro _ ⟨x, hxE, rfl⟩ _ ⟨y, hyE, rfl⟩
    rw [hconst x hxE, hconst y hyE]
  have hclosed_of_mem : ∀ x ∈ closure {η}, x ≠ η →
      IsClosed ({x} : Set ξ.of.obj.curve.total) := by
    intro x hxE hxη
    have hηsub : IsGenericPoint (⟨η, subset_closure rfl⟩ : closure {η}) Set.univ := by
      rw [isGenericPoint_iff_specializes]
      intro ⟨y, hy⟩
      rw [subtype_specializes_iff]
      exact ⟨fun _ => Set.mem_univ _, fun _ => hηgen.specializes_iff_mem.mpr hy⟩
    have hclosed_sub : IsClosed ({⟨x, hxE⟩} : Set (closure {η})) := by
      by_contra hcl
      obtain ⟨w, hw, hwne⟩ : ∃ w ∈ closure ({⟨x, hxE⟩} : Set (closure {η})),
          w ≠ ⟨x, hxE⟩ := by
        by_contra! h
        exact hcl (closure_subset_iff_isClosed.mp fun w hw => h w hw)
      let closurePt (a : closure {η}) : TopologicalSpace.IrreducibleCloseds (closure {η}) :=
        ⟨closure {a}, isIrreducible_singleton.closure, isClosed_closure⟩
      have key : ∀ a b : closure {η}, a ⤳ b → b ≠ a → closurePt b < closurePt a :=
        fun a b hab hne => by
          refine lt_of_le_of_ne (fun y hy => ?_) fun h => hne ?_
          · exact specializes_iff_mem_closure.mp
              (hab.trans (specializes_iff_mem_closure.mpr hy))
          · have h' : closure ({b} : Set (closure {η})) = closure {a} :=
              congrArg SetLike.coe h
            exact (hab.antisymm
              (specializes_iff_mem_closure.mpr (h' ▸ subset_closure rfl))).eq.symm
      have h1 := key ⟨x, hxE⟩ w (specializes_iff_mem_closure.mpr hw) hwne
      have h2 := key ⟨η, subset_closure rfl⟩ ⟨x, hxE⟩
        (hηsub.specializes (Set.mem_univ _)) (fun h => hxη (congrArg Subtype.val h))
      let p : LTSeries (TopologicalSpace.IrreducibleCloseds (closure {η})) :=
        ((RelSeries.singleton _ (closurePt w)).snoc (closurePt ⟨x, hxE⟩) h1).snoc
          (closurePt ⟨η, subset_closure rfl⟩)
          (by show closurePt ⟨x, hxE⟩ < closurePt ⟨η, subset_closure rfl⟩; exact h2)
      have hp : (p.length : WithBot ℕ∞) ≤ 1 :=
        (Order.LTSeries.length_le_krullDim p).trans hdimE.le
      exact absurd (show ((2 : ℕ) : WithBot ℕ∞) ≤ 1 from hp) (by decide)
    have himg := hEclosed.isClosedEmbedding_subtypeVal.isClosedMap _ hclosed_sub
    simpa using himg
  rw [Stacks.AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_iff_exists_isOpen]
  refine ⟨(⋃₀ {E' | E' ∈ irreducibleComponents ↥ξ.of.obj.curve.total ∧
    E' ≠ closure {η}})ᶜ, ?_, ?_, ?_⟩
  · have hfin : (irreducibleComponents ↥ξ.of.obj.curve.total).Finite :=
      finite_irreducibleComponents_of_isNoetherian
    have hfin' : {E' | E' ∈ irreducibleComponents ↥ξ.of.obj.curve.total ∧
        E' ≠ closure {η}}.Finite :=
      hfin.subset fun E' hE' => hE'.1
    have hclosed_union : IsClosed (⋃₀ {E' | E' ∈
        irreducibleComponents ↥ξ.of.obj.curve.total ∧ E' ≠ closure {η}}) :=
      hfin'.isClosed_sUnion
        (fun E' hE' => isClosed_of_mem_irreducibleComponents E' hE'.1)
    exact hclosed_union.isOpen_compl
  · intro hηin
    obtain ⟨E', ⟨hE'comp, hE'ne⟩, hηE'⟩ := Set.mem_sUnion.mp hηin
    have hsub : closure {η} ⊆ E' :=
      closure_minimal (Set.singleton_subset_iff.mpr hηE')
        (isClosed_of_mem_irreducibleComponents E' hE'comp)
    exact hE'ne (le_antisymm (hEcomp.2 hE'comp.1 hsub) hsub)
  · intro x hxU hfx
    by_contra hxne
    have hxE : x ∈ closure {η} := by
      by_contra hxnot
      have hmem : x ∈ ⋃₀ irreducibleComponents ↥ξ.of.obj.curve.total := by
        rw [sUnion_irreducibleComponents]
        exact Set.mem_univ x
      obtain ⟨E', hE'comp, hxE'⟩ := Set.mem_sUnion.mp hmem
      exact hxU (Set.mem_sUnion.mpr ⟨E', ⟨hE'comp, fun h => hxnot (h ▸ hxE')⟩, hxE'⟩)
    have hclosedx : IsClosed ({x} : Set ξ.of.obj.curve.total) :=
      hclosed_of_mem x hxE hxne
    have hsurj := surjective_algebraMap_residueField_map_of_isClosed
      (f := ξ.of.obj.map) (sX := ξ.of.obj.curve.toBase)
      (sZ := Limits.pullback.snd sY k) ξ.of.obj.w hclosedx
    have hclosedfx : IsClosed {ξ.of.obj.map x} :=
      isClosed_singleton_of_surjective_algebraMap_residueField
        (Limits.pullback.snd sY k) hsurj
    rw [hfx] at hclosedfx
    exact hnotclosed hclosedfx

/-- **Finiteness of `Aut ξ` from finiteness of restrictions at contracted generic points.**
Let `ξ` be a marked map over an algebraically closed field `K`. Assume: for every
contracted irreducible component `E` of its source curve, there are only finitely many
restrictions `C.fromSpecResidueField (genericPoint E) ≫ g` as `g` ranges over the
total-space morphisms of automorphisms of `ξ` fixing every generic point. Then `Aut ξ` is
finite. This is `finite_aut_markedMap_of_finite_restrictions` (whose quasi-finite test is
on `curve.toBase`, so every generic point is in its hypothesis) supplied at each generic
point: at a contracted one by the assumption here, and at a non-contracted one by the
previous theorem through `finite_restrictions_fromSpecResidueField_of_quasiFiniteAt_of_apply_eq`
for the actual target map, using `markedMapAutToTotal_comp_map`. -/
private theorem finite_aut_markedMap_of_contracted_finite_restrictions {S Y : Scheme.{u}}
    (sY : Y ⟶ S) {K : Type u} [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S) (n : ℕ)
    (ξ : MarkedMapObject sY k n)
    (hcontr : ∀ (E : Set ξ.of.obj.curve.total) (hE : ξ.of.obj.IsContractedComponent E),
      {r : Spec (ξ.of.obj.curve.total.residueField
          hE.mem_irreducibleComponents.1.genericPoint) ⟶ ξ.of.obj.curve.total |
        ∃ g : Aut ξ, (∀ ζ ∈ genericPoints ↥ξ.of.obj.curve.total,
          (markedMapAutToTotal sY k n ξ g).asIso.hom ζ = ζ) ∧
          r = ξ.of.obj.curve.total.fromSpecResidueField
            hE.mem_irreducibleComponents.1.genericPoint ≫
            (markedMapAutToTotal sY k n ξ g).asIso.hom}.Finite) :
    Finite (Aut ξ) := by
  apply finite_aut_markedMap_of_finite_restrictions sY k n ξ
  intro η hη _
  by_cases hcontrE : ξ.of.obj.IsContractedComponent (closure {η})
  · have h := hcontr (closure {η}) hcontrE
    have hgen : hcontrE.mem_irreducibleComponents.1.genericPoint = η :=
      (hcontrE.mem_irreducibleComponents.1.isGenericPoint_genericPoint
        (isClosed_of_mem_irreducibleComponents _ hcontrE.mem_irreducibleComponents)).eq rfl
    rw [hgen] at h
    exact h
  · have hq := quasiFiniteAt_map_of_genericPoint_not_contracted sY k n ξ hη hcontrE
    apply Set.Finite.subset
      (finite_restrictions_fromSpecResidueField_of_quasiFiniteAt_of_apply_eq hq)
    rintro r ⟨g, hfix, rfl⟩
    exact ⟨(markedMapAutToTotal sY k n ξ g).asIso.hom,
      markedMapAutToTotal_comp_map sY k n ξ g, hfix η hη, rfl⟩

/-- **Component normalization is the projective line, over `Spec K`.** For a genus-zero
marked map `ξ` over an algebraically closed field `K` and an irreducible component `E` of its
source curve, the relative normalization `ν` of `Spec κ(η_E) ⟶ C` is, over `Spec K`, the
projective line: the normalization has genus zero by the genus calculation in
`genusZeroCurve_componentNormalizations_veryAmple` up to its `hgen0`, and a smooth proper
genus-zero curve over an algebraically closed field is `ℙ¹`. -/
private theorem normalization_nonempty_iso_projectiveLineOver {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {K : Type u} [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S) (n : ℕ)
    (ξ : MarkedMapObject sY k n) {E : Set ξ.of.obj.curve.total}
    (hE : E ∈ irreducibleComponents ξ.of.obj.curve.total) :
    let C := ξ.of.obj.curve
    let f := C.total.fromSpecResidueField hE.1.genericPoint
    let ν := f.fromNormalization
    Nonempty (Over.mk (ν ≫ C.toBase) ≅ Stacks.AlgebraicGeometry.projectiveLineOver K) := by
  classical
  dsimp only
  letI : ξ.of.obj.curve.total.Over (Spec (.of K)) := ⟨ξ.of.obj.curve.toBase⟩
  let g := ξ.of.obj.curve.total.fromSpecResidueField hE.1.genericPoint
  let ν := g.fromNormalization
  letI : g.normalization.Over (Spec (.of K)) :=
    ⟨ν ≫ (ξ.of.obj.curve.total ↘ Spec (.of K))⟩
  haveI : AlgebraicGeometry.IsIntegral g.normalization :=
    Stacks.AlgebraicGeometry.isIntegral_normalization_fromSpecResidueField hE.1.genericPoint
  haveI : Stacks.AlgebraicGeometry.IsNormal g.normalization :=
    Stacks.AlgebraicGeometry.isNormal_normalization_fromSpecResidueField hE.1.genericPoint
  haveI : AlgebraicGeometry.IsFinite ν :=
    HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField K
      ξ.of.obj.curve.toBase hE.1.genericPoint
  haveI : AlgebraicGeometry.IsProper (g.normalization ↘ Spec (.of K)) :=
    inferInstanceAs (AlgebraicGeometry.IsProper (ν ≫ ξ.of.obj.curve.toBase))
  have hXunit := HodgeAtoms.genusZeroCurve_structure_sheaf_h1_vanishing ξ.of.property
  have hsub :=
    HodgeAtoms.subsingleton_cohomology_one_normalization_of_irreducibleComponent K
      ξ.of.obj.curve.toBase hXunit hE
  haveI : AlgebraicGeometry.IsNoetherian ξ.of.obj.curve.total := {
    __ := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian ξ.of.obj.curve.toBase
    __ := QuasiCompact.compactSpace_of_compactSpace ξ.of.obj.curve.toBase }
  obtain ⟨νCE, -, hcurveN, -, -, -⟩ :=
    HodgeAtoms.component_generic_normalization_is_modification K
      ξ.of.obj.curve.toBase hE
  haveI : g.normalization.IsCurveOver K := hcurveN
  have hdim1 : topologicalKrullDim g.normalization = 1 :=
    AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one K
  haveI : Stacks.AlgebraicGeometry.IsCurve K (g.normalization ↘ Spec (.of K)) :=
    { toIsVariety :=
        { toIsIntegral := inferInstance
          toIsSeparated := inferInstance
          toLocallyOfFiniteType := inferInstance
          toQuasiCompact := inferInstance }
      topologicalKrullDim_eq_one := hdim1 }
  have hreg : Stacks.AlgebraicGeometry.IsRegular g.normalization :=
    (Stacks.AlgebraicGeometry.isRegular_iff_isNormal_of_isCurve K
      (g.normalization ↘ Spec (.of K))).mpr inferInstance
  haveI : AlgebraicGeometry.Smooth (g.normalization ↘ Spec (.of K)) :=
    Stacks.AlgebraicGeometry.smooth_of_isRegular_of_perfectField K _ hreg
  have hgen0 : Stacks.AlgebraicGeometry.genus (g.normalization ↘ Spec (.of K)) = 0 := by
    apply Stacks.AlgebraicGeometry.genus_eq_zero_of_isZero
    refine (Stacks.AlgebraicGeometry.isZero_cohomologyOverField_iff_isZero_hgroup K _ _ 1).mpr ?_
    have hsH : Subsingleton (CategoryTheory.Sheaf.H
        ((SheafOfModules.toSheaf g.normalization.ringCatSheaf).obj
          (SheafOfModules.unit g.normalization.ringCatSheaf)) 1) := hsub
    exact (Stacks.Cohomology.ModuleComparison.isZero_hgroupTop_iff_subsingleton_sheafH
      g.normalization.ringCatSheaf 1 _).mpr hsH
  exact Stacks.AlgebraicGeometry.GenusZero.nonempty_iso_projectiveLineOver_of_genus_eq_zero
    (g.normalization ↘ Spec (.of K)) hgen0

/-- **The special points on the actual normalization over `Spec K` are finite.** This is the
field case (`s = 𝟙`) of `special_points_finite`, stated for the actual curve of `ξ` over
`Spec K` rather than for a pullback: the normalization map is finite, the complement of the
smooth locus of the prestable curve is finite, and there are finitely many markings, so the
preimage of that finite set under the normalization map is finite and contains the special
points. -/
private theorem markedMap_specialPoints_finite {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {K : Type u} [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S) (n : ℕ)
    (ξ : MarkedMapObject sY k n) {E : Set ξ.of.obj.curve.total}
    (hE : E ∈ irreducibleComponents ξ.of.obj.curve.total) :
    let C := ξ.of.obj.curve
    let f := C.total.fromSpecResidueField hE.1.genericPoint
    let ν := f.fromNormalization
    {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
      ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}.Finite := by
  let C := ξ.of.obj.curve
  let f := C.total.fromSpecResidueField hE.1.genericPoint
  let ν := f.fromNormalization
  show {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
    ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}.Finite
  letI : C.total.Over (Spec (.of K)) := ⟨C.toBase⟩
  haveI : AlgebraicGeometry.IsFinite ν :=
    HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField K C.toBase
      hE.1.genericPoint
  haveI : AlgebraicGeometry.IsProper (C.total ↘ Spec (.of K)) :=
    inferInstanceAs (AlgebraicGeometry.IsProper C.toBase)
  have hnodal : AtWorstNodalOfRelativeDimensionOne
      (C.total ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := C.toBase)
  have hcompl := C.total.finite_compl_smoothLocus hnodal
  have hmark : (⋃ i, Set.range (C.marking i)).Finite :=
    Set.finite_iUnion fun i => Set.finite_range _
  have hfin : (((C.total ↘ Spec (.of K)).smoothLocus : Set C.total)ᶜ ∪
      ⋃ i, Set.range (C.marking i)).Finite := hcompl.union hmark
  have hpre := ν.finite_preimage hfin
  refine hpre.subset fun x hx => ?_
  rcases hx with h | ⟨i, hi⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_iUnion_of_mem i hi)

/-- **Conjugation preserves the image of an invariant set.** If `σ` sends `T` into
itself, then `φ⁻¹ ≫ σ ≫ φ` sends `φ(T)` into itself. -/
private theorem conjugateAut_mem_image
    {X Y : Scheme.{u}} (φ : X ≅ Y) (σ : X ≅ X) {T : Set X}
    (hσ : ∀ x ∈ T, σ.hom x ∈ T)
    {y : Y} (hy : y ∈ (φ.hom : X → Y) '' T) :
    (φ.symm ≪≫ σ ≪≫ φ).hom y ∈ (φ.hom : X → Y) '' T := by
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨σ.hom x, hσ x hx, ?_⟩
  have hhom : (φ.symm ≪≫ σ ≪≫ φ).hom = φ.inv ≫ σ.hom ≫ φ.hom := by
    simp [Iso.trans_hom, Iso.symm_hom]
  rw [hhom, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  have hcancel : φ.inv (φ.hom x) = x := by
    simp [Scheme.homeoOfIso_apply, Scheme.homeoOfIso_symm, Scheme.coe_homeoOfIso_symm]
  rw [hcancel]

/-- **Transport of base-preserving automorphisms along an isomorphism is injective.**
Conjugation by `φ` sends automorphisms of `X` over `B` that preserve `T` into
automorphisms of `Y` over `B` that preserve `φ(T)`, and distinct automorphisms stay
distinct. -/
private theorem conjugateAut_injective
    {X Y B : Scheme.{u}} {p : X ⟶ B} {q : Y ⟶ B}
    (φ : X ≅ Y) (hφ : φ.hom ≫ q = p) (T : Set X) :
    Function.Injective
      (fun σ : {σ : X ≅ X // σ.hom ≫ p = p ∧ ∀ x ∈ T, σ.hom x ∈ T} =>
        (⟨φ.symm ≪≫ σ.1 ≪≫ φ,
            conjugateAut_comp_structure φ hφ σ.1 σ.2.1,
            fun _ hy => conjugateAut_mem_image φ σ.1 σ.2.2 hy⟩ :
          {τ : Y ≅ Y // τ.hom ≫ q = q ∧
            ∀ y ∈ (φ.hom : X → Y) '' T, τ.hom y ∈ (φ.hom : X → Y) '' T})) := by
  intro σ₁ σ₂ h
  apply Subtype.ext
  apply Iso.ext
  have hhom : (φ.symm ≪≫ σ₁.1 ≪≫ φ).hom = (φ.symm ≪≫ σ₂.1 ≪≫ φ).hom :=
    congrArg (fun τ => τ.1.hom) h
  calc σ₁.1.hom
      = φ.hom ≫ (φ.inv ≫ σ₁.1.hom ≫ φ.hom) ≫ φ.inv := by
        simp [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]
    _ = φ.hom ≫ (φ.symm ≪≫ σ₁.1 ≪≫ φ).hom ≫ φ.inv := by
        simp [Iso.trans_hom, Iso.symm_hom]
    _ = φ.hom ≫ (φ.symm ≪≫ σ₂.1 ≪≫ φ).hom ≫ φ.inv := by rw [hhom]
    _ = σ₂.1.hom := by
        simp [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id,
          Iso.hom_inv_id_assoc, Category.comp_id]

/-- **Transport of pointwise-fixing automorphisms along an isomorphism is injective.**
Conjugation by `φ` sends automorphisms of `X` over `B` fixing `T` pointwise into
automorphisms of `Y` over `B` fixing `φ(T)` pointwise, and distinct automorphisms stay
distinct. The base-map law and the pointwise law are the two transport lemmas
`conjugateAut_comp_structure` and `conjugateAut_apply_eq_of_mem_image`; injectivity is the
same cancellation of `φ` and `φ⁻¹` as in `conjugateAut_injective`. -/
private theorem conjugateAut_pointwise_injective
    {X Y B : Scheme.{u}} {p : X ⟶ B} {q : Y ⟶ B}
    (φ : X ≅ Y) (hφ : φ.hom ≫ q = p) (T : Set X) :
    Function.Injective
      (fun σ : {σ : X ≅ X // σ.hom ≫ p = p ∧ ∀ x ∈ T, σ.hom x = x} =>
        (⟨φ.symm ≪≫ σ.1 ≪≫ φ,
            conjugateAut_comp_structure φ hφ σ.1 σ.2.1,
            fun _ hy => conjugateAut_apply_eq_of_mem_image φ σ.1 σ.2.2 hy⟩ :
          {τ : Y ≅ Y // τ.hom ≫ q = q ∧
            ∀ y ∈ (φ.hom : X → Y) '' T, τ.hom y = y})) := by
  intro σ₁ σ₂ h
  apply Subtype.ext
  apply Iso.ext
  have hhom : (φ.symm ≪≫ σ₁.1 ≪≫ φ).hom = (φ.symm ≪≫ σ₂.1 ≪≫ φ).hom :=
    congrArg (fun τ => τ.1.hom) h
  calc σ₁.1.hom
      = φ.hom ≫ (φ.inv ≫ σ₁.1.hom ≫ φ.hom) ≫ φ.inv := by
        simp [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]
    _ = φ.hom ≫ (φ.symm ≪≫ σ₁.1 ≪≫ φ).hom ≫ φ.inv := by
        simp [Iso.trans_hom, Iso.symm_hom]
    _ = φ.hom ≫ (φ.symm ≪≫ σ₂.1 ≪≫ φ).hom ≫ φ.inv := by rw [hhom]
    _ = σ₂.1.hom := by
        simp [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id,
          Iso.hom_inv_id_assoc, Category.comp_id]

/-- **The special points on a component normalization are closed.** They are the preimage,
under the normalization map, of the complement of the smooth locus of the prestable curve
together with the images of the markings. The complement of the smooth locus is closed.
Each marking is a section of the separated structure map, hence a closed immersion, so
its image is closed. A finite union of closed sets is closed, and a preimage of a closed
set under the continuous normalization map is closed. -/
private theorem markedMap_specialPoints_isClosed {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {K : Type u} [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S) (n : ℕ)
    (ξ : MarkedMapObject sY k n) {E : Set ξ.of.obj.curve.total}
    (hE : E ∈ irreducibleComponents ξ.of.obj.curve.total) :
    let C := ξ.of.obj.curve
    let f := C.total.fromSpecResidueField hE.1.genericPoint
    let ν := f.fromNormalization
    IsClosed {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
      ∃ i : Fin n, ν x ∈ Set.range (C.marking i)} := by
  let C := ξ.of.obj.curve
  let f := C.total.fromSpecResidueField hE.1.genericPoint
  let ν := f.fromNormalization
  show IsClosed {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
    ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}
  have hmark (i : Fin n) : IsClosed (Set.range (C.marking i)) := by
    haveI : IsClosedImmersion (C.marking i) :=
      Stacks.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section
        C.toBase (C.marking i) (C.marking_comp_toBase i)
    exact (IsClosedImmersion.isClosedEmbedding (C.marking i)).isClosed_range
  have hcompl : IsClosed ((C.toBase.smoothLocus : Set C.total)ᶜ) :=
    isClosed_compl_iff.mpr C.toBase.smoothLocus.isOpen
  have hunion : IsClosed (⋃ i : Fin n, Set.range (C.marking i)) := by
    have h := isClosed_biUnion_finset (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => Set.range (C.marking i)) (fun i _ => hmark i)
    simpa using h
  have hbad : IsClosed (((C.toBase.smoothLocus : Set C.total)ᶜ) ∪
      ⋃ i : Fin n, Set.range (C.marking i)) :=
    hcompl.union hunion
  have hpre : IsClosed (ν ⁻¹' (((C.toBase.smoothLocus : Set C.total)ᶜ) ∪
      ⋃ i : Fin n, Set.range (C.marking i))) :=
    hbad.preimage (Scheme.Hom.continuous ν)
  have hset : {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
      ∃ i : Fin n, ν x ∈ Set.range (C.marking i)} =
      ν ⁻¹' (((C.toBase.smoothLocus : Set C.total)ᶜ) ∪
        ⋃ i : Fin n, Set.range (C.marking i)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union, Set.mem_compl_iff,
      Set.mem_iUnion, Set.mem_range, SetLike.mem_coe]
  exact hset ▸ hpre

/-- **Finitely many automorphisms of a component normalization preserving at least three
special points.** For a genus-zero marked map over an algebraically closed field `K` and
an irreducible component of its source curve, let `T` be the special points of the
relative normalization of that component (points over a non-smooth point of the curve or
over a marking). If `T` has at least three elements, only finitely many automorphisms of
the normalization over `Spec K` preserve `T`. The normalization is the projective line
over `K`, `T` is a finite closed set, and its image on the projective line is a finite
set of closed points of the same cardinality, so the projective-line count applies and
transports back along the isomorphism. -/
private theorem finite_componentNormalizationAut_preserving_of_three_le_ncard
    {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {K : Type u} [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S) (n : ℕ)
    (ξ : MarkedMapObject sY k n) {E : Set ξ.of.obj.curve.total}
    (hE : E ∈ irreducibleComponents ξ.of.obj.curve.total)
    (hcard : let C := ξ.of.obj.curve
      let f := C.total.fromSpecResidueField hE.1.genericPoint
      let ν := f.fromNormalization
      3 ≤ {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}.ncard) :
    let C := ξ.of.obj.curve
    let f := C.total.fromSpecResidueField hE.1.genericPoint
    let ν := f.fromNormalization
    Finite {σ : f.normalization ≅ f.normalization //
      σ.hom ≫ (ν ≫ C.toBase) = ν ≫ C.toBase ∧
      ∀ x ∈ {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}, σ.hom x ∈
        {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
          ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}} := by
  classical
  let C := ξ.of.obj.curve
  let f := C.total.fromSpecResidueField hE.1.genericPoint
  let ν := f.fromNormalization
  let T : Set f.normalization := {x | ν x ∉ C.toBase.smoothLocus ∨
    ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}
  show Finite {σ : f.normalization ≅ f.normalization //
    σ.hom ≫ (ν ≫ C.toBase) = ν ≫ C.toBase ∧ ∀ x ∈ T, σ.hom x ∈ T}
  obtain ⟨e⟩ := normalization_nonempty_iso_projectiveLineOver sY k n ξ hE
  let φ : f.normalization ≅ Stacks.AlgebraicGeometry.projectiveLine K :=
    (Over.forget (Spec (.of K))).mapIso e
  have hφ : φ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) = ν ≫ C.toBase := by
    simpa [φ, Stacks.AlgebraicGeometry.projectiveLineOver, Functor.mapIso_hom, Over.forget_map,
      Over.mk_hom] using e.hom.w
  have hTfin : T.Finite := markedMap_specialPoints_finite sY k n ξ hE
  have hTclosed : IsClosed T := markedMap_specialPoints_isClosed sY k n ξ hE
  have hcoe : (Scheme.homeoOfIso φ : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) =
      φ.hom :=
    Scheme.coe_homeoOfIso φ
  have hfinImg : ((φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T).Finite :=
    hTfin.image _
  have hclosedImg : IsClosed
      ((φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T) := by
    have h := (Scheme.homeoOfIso φ).isClosedMap T hTclosed
    simpa [hcoe] using h
  have hncard : ((φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T).ncard =
      T.ncard := by
    have h := Set.ncard_image_of_injective T (Scheme.homeoOfIso φ).injective
    simpa [hcoe] using h
  have hcard' : 3 ≤
      ((φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T).ncard := by
    rw [hncard]
    exact hcard
  haveI : JacobsonSpace (Stacks.AlgebraicGeometry.projectiveLine K) :=
    AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace
      (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
  have hpts : ∀ y ∈ (φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T,
      y ∈ closedPoints (Stacks.AlgebraicGeometry.projectiveLine K) := by
    intro y hy
    rw [mem_closedPoints_iff]
    exact Stacks.GlueSquishFactor.isClosed_singleton_of_mem_of_isClosed_of_finite
      hy hclosedImg hfinImg
  have hP1 : Finite {τ : Stacks.AlgebraicGeometry.projectiveLine K ≅
      Stacks.AlgebraicGeometry.projectiveLine K //
      τ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
        Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) ∧
      ∀ y ∈ (φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T,
        τ.hom y ∈ (φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T} :=
    finite_projectiveLineAut_preserving_of_three_le_ncard hfinImg hpts hcard'
  exact Finite.of_injective
    (fun σ : {σ : f.normalization ≅ f.normalization //
        σ.hom ≫ (ν ≫ C.toBase) = ν ≫ C.toBase ∧ ∀ x ∈ T, σ.hom x ∈ T} =>
      (⟨φ.symm ≪≫ σ.1 ≪≫ φ,
          conjugateAut_comp_structure φ hφ σ.1 σ.2.1,
          fun y hy => conjugateAut_mem_image φ σ.1 σ.2.2 hy⟩ :
        {τ : Stacks.AlgebraicGeometry.projectiveLine K ≅ Stacks.AlgebraicGeometry.projectiveLine K //
          τ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
            Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) ∧
          ∀ y ∈ (φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T,
            τ.hom y ∈
              (φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T}))
    (conjugateAut_injective φ hφ T)

/-- **Forward direction of clause (1) over an algebraically closed field.** Let `ξ` be a
genus-zero `n`-marked map over `Spec K`, `K` algebraically closed, over `S` through `k`, to
`Y`. If every contracted irreducible component of its source curve has at least three
special points on its normalization, then `Aut ξ` is finite. By
`finite_aut_markedMap_of_contracted_finite_restrictions` it suffices to bound the generic
restrictions at each contracted component: an automorphism `g` fixing every generic point
lifts to the component normalization (`exists_normalizationIso_markedMapAutToTotal`), the
lift lies over `Spec K` and preserves the special set (the smooth locus by
`Scheme.Hom.preimage_smoothLocus_eq` along the total automorphism, the markings by
`PointedPrestableFamily.Hom.marking_comp_hom`), so it lies in the finite subtype of
`finite_componentNormalizationAut_preserving_of_three_le_ncard`, and the restriction is
`f.toNormalization ≫ L.hom ≫ f.fromNormalization` by projecting `L.hom ≫ ν = ν ≫ σ.hom`
along the normalization identities. This is the forward implication of `hfield` in
`stable_iff_finite_aut`, left there for final assembly with the converse. -/
private theorem finite_aut_of_specialPoints_ge_three {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {K : Type u} [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S) (n : ℕ)
    (ξ : MarkedMapObject sY k n)
    (hbd : ∀ (E : Set ξ.of.obj.curve.total) (hE : ξ.of.obj.IsContractedComponent E),
      let C := ξ.of.obj.curve
      let f := C.total.fromSpecResidueField hE.mem_irreducibleComponents.1.genericPoint
      let ν := f.fromNormalization
      3 ≤ {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}.ncard) :
    Finite (Aut ξ) := by
  apply finite_aut_markedMap_of_contracted_finite_restrictions sY k n ξ
  intro E hE
  let η := hE.mem_irreducibleComponents.1.genericPoint
  let f := ξ.of.obj.curve.total.fromSpecResidueField η
  let ν := f.fromNormalization
  let T : Set f.normalization := {x | ν x ∉ ξ.of.obj.curve.toBase.smoothLocus ∨
    ∃ i : Fin n, ν x ∈ Set.range (ξ.of.obj.curve.marking i)}
  have hEcomp : E ∈ irreducibleComponents ξ.of.obj.curve.total :=
    hE.mem_irreducibleComponents
  have hcard : 3 ≤ T.ncard := hbd E hE
  haveI : Finite {σ : f.normalization ≅ f.normalization //
      σ.hom ≫ (ν ≫ ξ.of.obj.curve.toBase) = ν ≫ ξ.of.obj.curve.toBase ∧
      ∀ x ∈ T, σ.hom x ∈ T} :=
    finite_componentNormalizationAut_preserving_of_three_le_ncard sY k n ξ hEcomp hcard
  have hηmem : η ∈ genericPoints ↥ξ.of.obj.curve.total := by
    have hg : IsGenericPoint η E :=
      hEcomp.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents E hEcomp)
    show closure {η} ∈ irreducibleComponents ↥ξ.of.obj.curve.total
    rw [hg]
    exact hEcomp
  refine Set.Finite.subset (Set.finite_range
    (fun σ : {σ : f.normalization ≅ f.normalization //
        σ.hom ≫ (ν ≫ ξ.of.obj.curve.toBase) = ν ≫ ξ.of.obj.curve.toBase ∧
        ∀ x ∈ T, σ.hom x ∈ T} => f.toNormalization ≫ σ.1.hom ≫ ν)) ?_
  rintro r ⟨g, hfix, rfl⟩
  obtain ⟨L, hLproj, hLbase⟩ := exists_normalizationIso_markedMapAutToTotal sY k n ξ g
    (hfix η hηmem)
  have hLpres : ∀ x ∈ T, L.hom x ∈ T := by
    intro x hx
    have hx' : ν x ∉ ξ.of.obj.curve.toBase.smoothLocus ∨
        ∃ i : Fin n, ν x ∈ Set.range (ξ.of.obj.curve.marking i) := hx
    have hνx : ν (L.hom x) =
        (markedMapAutToTotal sY k n ξ g).asIso.hom (ν x) := by
      have h := congrArg (fun φ : f.normalization ⟶ ξ.of.obj.curve.total => φ x) hLproj
      simpa [Scheme.Hom.comp_apply] using h
    show ν (L.hom x) ∉ ξ.of.obj.curve.toBase.smoothLocus ∨
      ∃ i : Fin n, ν (L.hom x) ∈ Set.range (ξ.of.obj.curve.marking i)
    rcases hx' with hsm | ⟨i, ⟨t, ht⟩⟩
    · left
      rw [hνx]
      have hpre : (markedMapAutToTotal sY k n ξ g).asIso.hom ⁻¹ᵁ
            ξ.of.obj.curve.toBase.smoothLocus =
          ξ.of.obj.curve.toBase.smoothLocus := by
        simp only [Scheme.Hom.preimage_smoothLocus_eq,
          markedMapAutToTotal_comp_curve_toBase sY k n ξ g]
      intro hmem
      apply hsm
      have hmem' : ν x ∈ (markedMapAutToTotal sY k n ξ g).asIso.hom ⁻¹ᵁ
          ξ.of.obj.curve.toBase.smoothLocus := hmem
      rw [hpre] at hmem'
      exact hmem'
    · right
      have hmk := congrArg (fun φ => φ t)
        (TauCeti.AlgebraicGeometry.PointedPrestableFamily.Hom.marking_comp_hom
          g.asIso.hom.iso.hom.hom.curve i)
      simp only [Scheme.Hom.comp_apply] at hmk
      rw [← markedMapAutToTotal_apply_asIso_hom sY k n ξ g] at hmk
      exact ⟨i, t, by rw [hνx, ← ht, hmk]⟩
  refine ⟨⟨L, hLbase, hLpres⟩, ?_⟩
  show f.toNormalization ≫ L.hom ≫ ν =
    ξ.of.obj.curve.total.fromSpecResidueField η ≫
      (markedMapAutToTotal sY k n ξ g).asIso.hom
  calc f.toNormalization ≫ L.hom ≫ ν
      = f.toNormalization ≫ (ν ≫ (markedMapAutToTotal sY k n ξ g).asIso.hom) := by
        rw [hLproj]
    _ = (f.toNormalization ≫ ν) ≫ (markedMapAutToTotal sY k n ξ g).asIso.hom :=
        (Category.assoc _ _ _).symm
    _ = ξ.of.obj.curve.total.fromSpecResidueField η ≫
          (markedMapAutToTotal sY k n ξ g).asIso.hom := by
        rw [Scheme.Hom.toNormalization_fromNormalization]

/-- **Infinitely many automorphisms of a component normalization fix at most two special
points pointwise.** For a genus-zero marked map over an algebraically closed field `K` and
an irreducible component of its source curve, let `T` be the special points of the
relative normalization of that component (points over a non-smooth point of the curve or
over a marking). If `T` does not have at least three elements, then it is not the case that
only finitely many automorphisms of the normalization over `Spec K` fix `T` pointwise: `T`
is finite, so it has at most two elements; its image on the projective line is a finite
set of at most two closed points of the same cardinality, whose pointwise stabilizer is
infinite (`not_finite_projectiveLineAut_pointwiseFixing_of_ncard_le_two`), and conjugation
along the normalization isomorphism injects that stabilizer into the pointwise stabilizer
of `T`. This is the converse transport for clause (1) of `stable_iff_finite_aut`; gluing
these normalization automorphisms across the nodes to automorphisms of `ξ` is a later step.
-/
private theorem not_finite_componentNormalizationAut_pointwise_of_not_three_le_ncard
    {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {K : Type u} [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S) (n : ℕ)
    (ξ : MarkedMapObject sY k n) {E : Set ξ.of.obj.curve.total}
    (hE : E ∈ irreducibleComponents ξ.of.obj.curve.total)
    (hcard : let C := ξ.of.obj.curve
      let f := C.total.fromSpecResidueField hE.1.genericPoint
      let ν := f.fromNormalization
      ¬ 3 ≤ {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}.ncard) :
    let C := ξ.of.obj.curve
    let f := C.total.fromSpecResidueField hE.1.genericPoint
    let ν := f.fromNormalization
    ¬ Finite {σ : f.normalization ≅ f.normalization //
      σ.hom ≫ (ν ≫ C.toBase) = ν ≫ C.toBase ∧
      ∀ x ∈ {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}, σ.hom x = x} := by
  classical
  let C := ξ.of.obj.curve
  let f := C.total.fromSpecResidueField hE.1.genericPoint
  let ν := f.fromNormalization
  let T : Set f.normalization := {x | ν x ∉ C.toBase.smoothLocus ∨
    ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}
  show ¬ Finite {σ : f.normalization ≅ f.normalization //
    σ.hom ≫ (ν ≫ C.toBase) = ν ≫ C.toBase ∧ ∀ x ∈ T, σ.hom x = x}
  intro hfin
  obtain ⟨e⟩ := normalization_nonempty_iso_projectiveLineOver sY k n ξ hE
  let φ : f.normalization ≅ Stacks.AlgebraicGeometry.projectiveLine K :=
    (Over.forget (Spec (.of K))).mapIso e
  have hφ : φ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) = ν ≫ C.toBase := by
    simpa [φ, Stacks.AlgebraicGeometry.projectiveLineOver, Functor.mapIso_hom, Over.forget_map,
      Over.mk_hom] using e.hom.w
  have hTfin : T.Finite := markedMap_specialPoints_finite sY k n ξ hE
  have hTclosed : IsClosed T := markedMap_specialPoints_isClosed sY k n ξ hE
  have hcoe : (Scheme.homeoOfIso φ : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) =
      φ.hom :=
    Scheme.coe_homeoOfIso φ
  have hfinImg : ((φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T).Finite :=
    hTfin.image _
  have hclosedImg : IsClosed
      ((φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T) := by
    have h := (Scheme.homeoOfIso φ).isClosedMap T hTclosed
    simpa [hcoe] using h
  have hncard : ((φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T).ncard =
      T.ncard := by
    have h := Set.ncard_image_of_injective T (Scheme.homeoOfIso φ).injective
    simpa [hcoe] using h
  have hcardle : ((φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T).ncard ≤
      2 := by
    rw [hncard]
    have hlt : T.ncard < 3 := Nat.lt_of_not_ge hcard
    omega
  haveI : JacobsonSpace (Stacks.AlgebraicGeometry.projectiveLine K) :=
    AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace
      (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
  have hpts : ∀ y ∈ (φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T,
      y ∈ closedPoints (Stacks.AlgebraicGeometry.projectiveLine K) := by
    intro y hy
    rw [mem_closedPoints_iff]
    exact Stacks.GlueSquishFactor.isClosed_singleton_of_mem_of_isClosed_of_finite
      hy hclosedImg hfinImg
  have hP1 : ¬ Finite {τ : Stacks.AlgebraicGeometry.projectiveLine K ≅
      Stacks.AlgebraicGeometry.projectiveLine K //
      τ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
        Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) ∧
      ∀ y ∈ (φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T,
        τ.hom y = y} :=
    not_finite_projectiveLineAut_pointwiseFixing_of_ncard_le_two hfinImg hpts hcardle
  apply hP1
  haveI := hfin
  have hφinv : φ.symm.hom ≫ (ν ≫ C.toBase) =
      (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) :=
    φ.inv_comp_eq.2 hφ.symm
  refine Finite.of_injective (fun τ : {τ : Stacks.AlgebraicGeometry.projectiveLine K ≅
        Stacks.AlgebraicGeometry.projectiveLine K //
        τ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
          Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) ∧
        ∀ y ∈ (φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T,
          τ.hom y = y} =>
      (⟨φ ≪≫ τ.1 ≪≫ φ.symm,
          conjugateAut_comp_structure φ.symm hφinv τ.1 τ.2.1, by
          intro x hx
          apply conjugateAut_apply_eq_of_mem_image φ.symm τ.1 τ.2.2
          refine ⟨φ.hom x, ⟨x, hx, rfl⟩, ?_⟩
          change φ.inv (φ.hom x) = x
          simp [Scheme.homeoOfIso_apply, Scheme.homeoOfIso_symm,
            Scheme.coe_homeoOfIso_symm]⟩ :
        {σ : f.normalization ≅ f.normalization //
          σ.hom ≫ (ν ≫ C.toBase) = ν ≫ C.toBase ∧ ∀ x ∈ T, σ.hom x = x})) ?_
  intro τ₁ τ₂ hτ
  have hB := conjugateAut_pointwise_injective φ.symm hφinv
    ((φ.hom : f.normalization → Stacks.AlgebraicGeometry.projectiveLine K) '' T)
  apply hB
  apply Subtype.ext
  have hval := congrArg Subtype.val hτ
  exact hval

/-- **Finitely many automorphisms force three special points on each contracted component.**
For a genus-zero marked map `ξ` over an algebraically closed field with finitely many
automorphisms, every contracted component `E` has at least three special points on its
normalization. Otherwise the automorphisms of the normalization over `Spec K` fixing the
special points pointwise are infinitely many
(`not_finite_componentNormalizationAut_pointwise_of_not_three_le_ncard`); each lifts to an
automorphism of `ξ` lying over it along the normalization map
(`exists_markedMapAut_of_normalizationAut_pointwiseFixing`), and the normalization map is a
monomorphism (`mono_markedMap_fromNormalization`), so the lift is injective. -/
private theorem three_le_ncard_of_finite_aut {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {K : Type u} [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S) (n : ℕ)
    (ξ : MarkedMapObject sY k n) (hfin : Finite (Aut ξ))
    {E : Set ξ.of.obj.curve.total} (hE : ξ.of.obj.IsContractedComponent E) :
    let C := ξ.of.obj.curve
    let f := C.total.fromSpecResidueField hE.mem_irreducibleComponents.1.genericPoint
    let ν := f.fromNormalization
    3 ≤ {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
      ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}.ncard := by
  intro C f ν
  by_contra hcard
  have hinf : ¬ Finite {σ : f.normalization ≅ f.normalization //
      σ.hom ≫ (ν ≫ C.toBase) = ν ≫ C.toBase ∧
      ∀ x ∈ {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}, σ.hom x = x} :=
    not_finite_componentNormalizationAut_pointwise_of_not_three_le_ncard sY k n ξ
      hE.mem_irreducibleComponents hcard
  apply hinf
  have hmono : Mono ν := mono_markedMap_fromNormalization sY k n ξ hE.mem_irreducibleComponents
  choose G hG using fun σ : {σ : f.normalization ≅ f.normalization //
      σ.hom ≫ (ν ≫ C.toBase) = ν ≫ C.toBase ∧
      ∀ x ∈ {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}, σ.hom x = x} =>
    exists_markedMapAut_of_normalizationAut_pointwiseFixing sY k n ξ hE σ.1 σ.2.1 σ.2.2
  refine Finite.of_injective G ?_
  intro σ₁ σ₂ h
  apply Subtype.ext
  apply Iso.ext
  have h1 := hG σ₁
  have h2 := hG σ₂
  rw [h] at h1
  exact (cancel_mono ν).1 (h1.symm.trans h2)

/-- (1) A genus-zero `n`-marked map `ξ` over an algebraically closed field `K` (over `S` through
`k : Spec K ⟶ S`) to `Y` has finitely many automorphisms exactly when every irreducible component
of its curve that it contracts has at least three special points on its normalization (points over
a non-smooth point of the curve or over a marking). (2) Consequently a genus-zero marked map `ξ`
over any `T` (over `S`) is stable exactly when, for every geometric point `s : Spec K ⟶ T`, its
restriction to `s` has finitely many automorphisms. -/
@[blueprint "def.stack_layer.users.stable_maps.stability_iff_finite_automorphisms"]
theorem stable_iff_finite_aut {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ) :
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S)
      (ξ : MarkedMapObject sY k n),
      (∀ (E : Set ξ.of.obj.curve.total) (hE : ξ.of.obj.IsContractedComponent E),
        let C := ξ.of.obj.curve
        let f := C.total.fromSpecResidueField hE.mem_irreducibleComponents.1.genericPoint
        let ν := f.fromNormalization
        3 ≤ {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
          ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}.ncard) ↔ Finite (Aut ξ)) ∧
    (∀ (T : Scheme.{u}) (sT : T ⟶ S) (ξ : MarkedMapObject sY sT n),
      PrestableMap.IsStableMap ξ.of.obj ↔
        ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T),
          Finite (Aut ((markedMapPull sY n
            (Over.homMk s rfl : Over.mk (s ≫ sT) ⟶ Over.mk sT)).obj ξ))) := by
  -- Clause (1), kept open here: a genus-zero marked map over an algebraically closed field
  -- has finitely many automorphisms iff every contracted component has at least three
  -- special points. Clause (2) below is proved from it.
  have hfield : ∀ (K : Type u) [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S)
      (ξ : MarkedMapObject sY k n),
      (∀ (E : Set ξ.of.obj.curve.total) (hE : ξ.of.obj.IsContractedComponent E),
        let C := ξ.of.obj.curve
        let f := C.total.fromSpecResidueField hE.mem_irreducibleComponents.1.genericPoint
        let ν := f.fromNormalization
        3 ≤ {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
          ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}.ncard) ↔ Finite (Aut ξ) := by
    intro K _ _ k ξ
    exact ⟨fun hbd => finite_aut_of_specialPoints_ge_three sY k n ξ hbd,
      fun hfin E hE => three_le_ncard_of_finite_aut sY k n ξ hfin hE⟩
  refine ⟨fun K _ _ k ξ => hfield K k ξ, ?_⟩
  intro T sT ξ
  rw [HodgeAtoms.isStableMap_iff_of_genusZero ξ.of.obj ξ.of.property]
  refine forall_congr' fun K => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun s => ?_
  exact (specialPoints_markedMapPull_iff sY n sT ξ s).symm.trans
    (hfield K (s ≫ sT) _)

end HodgeAtoms.Stack
