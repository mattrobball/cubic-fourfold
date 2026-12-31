module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_restriction_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_fixed_point_classification
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
import Hironaka.Scheme.BlowUpSequence.RestrictDivisors
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import Mathlib.CategoryTheory.Monoidal.Ring
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Spaces.CoproductInclusion
import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineInvolutionNotSeparated
import TauCeti.Topology.ContinuousMap.Sigma
import TauCeti.CategoryTheory.EquivalenceRelation

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Product of the localized Borel pullbacks to the three fixed components. -/
def masterBorelRestrictionHom
    (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    LocalizedBorelLoopCohomology (ComplexPoint W[X,I]) ℂ →ₐ[HomogeneousParameterLocalization ℂ]
      LocalizedBorelLoopCohomology (ComplexPoint X) ℂ ×
        LocalizedBorelLoopCohomology (ComplexPoint Z[X,I]) ℂ ×
        LocalizedBorelLoopCohomology (ComplexPoint Bl[X,I]) ℂ := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  let rX := localizedBorelPullback (R := ℂ) (Point.continuousMap g.infinityComponent)
    (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp))
  let rZ := localizedBorelPullback (R := ℂ) (Point.continuousMap g.centerComponent)
    (masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp))
  let rXt := localizedBorelPullback (R := ℂ) (Point.continuousMap g.special)
    (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp))
  exact rX.prod (rZ.prod rXt)

/-- Atiyah-Bott / Borel localization on the master blowup `W`: restriction to the three fixed
components `X`, `Z`, `X̃` is an isomorphism after homogeneous localization. -/
@[blueprint "master_borel_localization_bijective"]
theorem masterBorelRestrictionHom_bijective
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    Function.Bijective (masterBorelRestrictionHom X I g) := by
  let Y := W[X,I]
  let B := X ⊗ Pline
  let hf := Over.isPullback_of_binaryFan_isLimit
    (BinaryFan.mk (CartesianMonoidalCategory.fst X Pline) (CartesianMonoidalCategory.snd X Pline))
    (tensorProductIsBinaryProduct X Pline)
  have hB : B.hom = hf.isoPullback.hom ≫ pullback.fst X.hom (Pline).hom ≫ X.hom := by
    rw [← Category.assoc, hf.isoPullback_hom_fst]
    exact (Over.w (CartesianMonoidalCategory.fst X Pline)).symm
  haveI : SmoothOfRelativeDimension 1 (Pline).hom := projective_space_smooth_relative_dimension 1
  haveI : Smooth (Pline).hom := SmoothOfRelativeDimension.smooth 1 (Pline).hom
  haveI : IsProjective (Pline).hom := ⟨⟨1, 𝟙 _, by simp⟩⟩
  haveI : Smooth B.hom := by
    rw [hB]
    infer_instance
  haveI : IsProper B.hom := by
    rw [hB]
    infer_instance
  haveI : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  haveI hYsmooth : Smooth Y.hom := by
    let s : X ⟶ B := CartesianMonoidalCategory.lift (𝟙 X)
      (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
    have hs : g.centerIso.hom ≫ I.subschemeι ≫ s.left = C[X,I].subschemeι := g.centerIso_over
    haveI : Smooth (C[X,I].subschemeι ≫ B.hom) := by
      rw [← hs, Category.assoc, Category.assoc, Over.w s]
      infer_instance
    have : Smooth (C[X,I].blowUpπ ≫ B.hom) := smooth_blowUpπ_comp_of_smooth' B.hom C[X,I]
    dsimp only [Y]
    rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc]
    infer_instance
  haveI hYproper : IsProper Y.hom := by
    have := Scheme.IdealSheafData.blowUp.isProper_π C[X,I]
    dsimp only [Y]
    rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc]
    infer_instance
  letI : ModObj (Grp.X T) Y := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Y) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Y) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
  let components : Option Bool → Over S
    | none => X
    | some false => Z[X,I]
    | some true => Bl[X,I]
  let F (j : Option Bool) := ComplexPoint (components j)
  letI (j : Option Bool) : TopologicalSpace (F j) := Point.analyticTopology
  letI (j : Option Bool) : MulAction ℂˣ (F j) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (F j))
  letI (j : Option Bool) : ContinuousSMul ℂˣ (F j) := trivialTorusAction_continuousSMul (F j)
  let inclusion : (j : Option Bool) → components j ⟶ Y
    | none => g.infinityComponent
    | some false => g.centerComponent
    | some true => g.special
  let i (j : Option Bool) : C(F j, ComplexPoint Y) := Point.continuousMap (inclusion j)
  haveI (A D : Over S) : IsClosedImmersion ((coprod.inl : A ⟶ A ⨿ D).left) := by
    let e := PreservesColimitPair.iso (Over.forget S) A D
    have h : (coprod.inl : A ⟶ A ⨿ D).left = coprod.inl ≫ e.hom := by
      exact (inl_coprodComparison (Over.forget S) A D).symm
    rw [h]
    letI : IsIso e.hom := e.isIso_hom
    letI : IsClosedImmersion (coprod.inl : A.left ⟶ A.left ⨿ D.left) :=
      Stacks.AlgebraicGeometry.isClosedImmersion_coprod_inl A.left D.left
    exact @IsClosedImmersion.comp A.left (A.left ⨿ D.left) (A ⨿ D).left
      (coprod.inl : A.left ⟶ A.left ⨿ D.left) e.hom
      (Stacks.AlgebraicGeometry.isClosedImmersion_coprod_inl A.left D.left)
      (IsClosedImmersion.instOfIsIsoScheme e.hom)
  haveI (A D : Over S) : IsClosedImmersion ((coprod.inr : D ⟶ A ⨿ D).left) := by
    let e := PreservesColimitPair.iso (Over.forget S) A D
    have h : (coprod.inr : D ⟶ A ⨿ D).left = coprod.inr ≫ e.hom := by
      exact (inr_coprodComparison (Over.forget S) A D).symm
    rw [h]
    letI : IsIso e.hom := e.isIso_hom
    letI : IsClosedImmersion (coprod.inr : D.left ⟶ A.left ⨿ D.left) :=
      Stacks.AlgebraicGeometry.isClosedImmersion_coprod_inr A.left D.left
    exact @IsClosedImmersion.comp D.left (A.left ⨿ D.left) (A ⨿ D).left
      (coprod.inr : D.left ⟶ A.left ⨿ D.left) e.hom
      (Stacks.AlgebraicGeometry.isClosedImmersion_coprod_inr A.left D.left)
      (IsClosedImmersion.instOfIsIsoScheme e.hom)
  let K := (X ⨿ Bl[X,I]) ⨿ Z[X,I]
  let k : K ⟶ Y := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
  haveI : IsClosedImmersion k.left := g.fixed_closed
  have hc (j : Option Bool) : IsClosedImmersion (inclusion j).left := by
    cases j with
    | none =>
      have h : (coprod.inl ≫ coprod.inl ≫ k : X ⟶ Y) = g.infinityComponent := by simp [k]
      change IsClosedImmersion g.infinityComponent.left
      rw [← h, Over.comp_left, Over.comp_left]
      infer_instance
    | some j =>
      cases j with
      | false =>
        have h : (coprod.inr ≫ k : Z[X,I] ⟶ Y) = g.centerComponent := by simp [k]
        change IsClosedImmersion g.centerComponent.left
        rw [← h, Over.comp_left]
        infer_instance
      | true =>
        have h : (coprod.inr ≫ coprod.inl ≫ k : Bl[X,I] ⟶ Y) = g.special := by simp [k]
        change IsClosedImmersion g.special.left
        rw [← h, Over.comp_left, Over.comp_left]
        infer_instance
  have hclosed (j : Option Bool) : Topology.IsClosedEmbedding (i j) := by
    letI := hc j
    exact ComplexPoint.isClosedEmbedding_map_of_closedImmersion (inclusion j)
  have hne (A D : Over S) (x : ComplexPoint A) (y : ComplexPoint D) :
      Point.map (coprod.inl : A ⟶ A ⨿ D) x ≠
        Point.map (coprod.inr : D ⟶ A ⨿ D) y := by
    intro h
    have hh := congrArg Point.underlying h
    simp only [Point.underlying_map] at hh
    let e := PreservesColimitPair.iso (Over.forget S) A D
    have hl : (coprod.inl : A ⟶ A ⨿ D).left x.underlying =
        e.hom ((coprod.inl : A.left ⟶ A.left ⨿ D.left) x.underlying) := by
      have he : (coprod.inl : A ⟶ A ⨿ D).left =
          (coprod.inl : A.left ⟶ A.left ⨿ D.left) ≫ e.hom :=
        (inl_coprodComparison (Over.forget S) A D).symm
      rw [he, Scheme.Hom.comp_apply]
    have hr : (coprod.inr : D ⟶ A ⨿ D).left y.underlying =
        e.hom ((coprod.inr : D.left ⟶ A.left ⨿ D.left) y.underlying) := by
      have he : (coprod.inr : D ⟶ A ⨿ D).left =
          (coprod.inr : D.left ⟶ A.left ⨿ D.left) ≫ e.hom :=
        (inr_coprodComparison (Over.forget S) A D).symm
      rw [he, Scheme.Hom.comp_apply]
    rw [hl, hr] at hh
    have hs := e.hom.homeomorph.injective hh
    have ht : (Sum.inl x.underlying : A.left ⊕ D.left) = Sum.inr y.underlying :=
      (AlgebraicGeometry.coprodMk A.left D.left).injective (by simpa using hs)
    cases ht
  have hk := (ComplexPoint.isClosedEmbedding_map_of_closedImmersion k).injective
  have hk' := (ComplexPoint.isClosedEmbedding_map_of_closedImmersion
    (coprod.inl : X ⨿ Bl[X,I] ⟶ K)).injective
  have hxz (x : ComplexPoint X) (z : ComplexPoint Z[X,I]) :
      i none x ≠ i (some false) z := by
    intro h
    change Point.map g.infinityComponent x = Point.map g.centerComponent z at h
    apply hne (X ⨿ Bl[X,I]) Z[X,I] (Point.map coprod.inl x) z
    apply hk
    simpa only [← Point.map_comp_apply, Category.assoc, k, coprod.inl_desc,
      coprod.inr_desc] using h
  have hsz (x : ComplexPoint Bl[X,I]) (z : ComplexPoint Z[X,I]) :
      i (some true) x ≠ i (some false) z := by
    intro h
    change Point.map g.special x = Point.map g.centerComponent z at h
    apply hne (X ⨿ Bl[X,I]) Z[X,I] (Point.map coprod.inr x) z
    apply hk
    simpa only [← Point.map_comp_apply, Category.assoc, k, coprod.inl_desc,
      coprod.inr_desc] using h
  have hxs (x : ComplexPoint X) (z : ComplexPoint Bl[X,I]) :
      i none x ≠ i (some true) z := by
    intro h
    change Point.map g.infinityComponent x = Point.map g.special z at h
    apply hne X Bl[X,I] x z
    apply hk'
    apply hk
    simpa only [← Point.map_comp_apply, Category.assoc, k, coprod.inl_desc,
      coprod.inr_desc] using h
  have hdisj : Pairwise (fun j k => Disjoint (Set.range (i j)) (Set.range (i k))) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    rintro w ⟨x, hx⟩ ⟨y, hy⟩
    have heq : i a x = i b y := hx.trans hy.symm
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some b => cases b with
        | false => exact hxz x y heq
        | true => exact hxs x y heq
    | some a =>
      cases a with
      | false =>
        cases b with
        | none => exact hxz y x heq.symm
        | some b => cases b with
          | false => exact (hab rfl).elim
          | true => exact hsz y x heq.symm
      | true =>
        cases b with
        | none => exact hxs y x heq.symm
        | some b => cases b with
          | false => exact hsz x y heq
          | true => exact (hab rfl).elim
  have hemb : Topology.IsEmbedding (fun x : Σ j, F j => i x.1 x.2) := by
    exact (ContinuousMap.isClosedEmbedding_sigma hclosed hdisj
      (locallyFinite_of_finite _)).isEmbedding
  have hfixed : Set.range (fun x : Σ j, F j => i x.1 x.2) =
      MulAction.fixedPoints ℂˣ (ComplexPoint Y) := by
    ext w
    constructor
    · rintro ⟨⟨j, x⟩, rfl⟩
      apply MulAction.mem_fixedPoints.mpr
      intro t
      cases j with
      | none =>
        exact (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
          (iF := g.infinityComponent) (by simp) t x).symm
      | some j =>
        cases j with
        | false =>
          exact (masterFixedInclusion_equivariant g coprod.inr
            (iF := g.centerComponent) (by simp) t x).symm
        | true =>
          exact (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
            (iF := g.special) (by simp) t x).symm
    · intro hw
      obtain h | h | h := masterFixedPointClassification X I g w
        (MulAction.mem_fixedPoints.mp hw)
      · obtain ⟨x, hx⟩ := h
        exact ⟨⟨none, x⟩, hx⟩
      · obtain ⟨x, hx⟩ := h
        exact ⟨⟨some true, x⟩, hx⟩
      · obtain ⟨x, hx⟩ := h
        exact ⟨⟨some false, x⟩, hx⟩
  have hi : ∀ j (t : ℂˣ) (x : F j), i j (t • x) = t • i j x := by
    intro j t x
    have hx : i j x ∈ MulAction.fixedPoints ℂˣ (ComplexPoint Y) := by
      rw [← hfixed]
      exact ⟨⟨j, x⟩, rfl⟩
    change i j x = t • i j x
    exact ((MulAction.mem_fixedPoints.mp hx) t).symm
  have hloc := localizedBorelRestrictionFamily_bijective Y g.action ℂ (Option Bool) F i hi hemb hfixed
  let H (j : Option Bool) := LocalizedBorelLoopCohomology (F j) ℂ
  let e : (∀ j, H j) ≃ H none × H (some false) × H (some true) :=
    { toFun := fun f => (f none, f (some false), f (some true))
      invFun := fun p j => match j with
        | none => p.1
        | some false => p.2.1
        | some true => p.2.2
      left_inv := by
        intro f
        funext j
        cases j with
        | none => rfl
        | some j => cases j <;> rfl
      right_inv := by intro p; rfl }
  exact e.bijective.comp hloc

/-- The Borel localization algebra equivalence
`H^*_{T×ℂˣ}(W)_loc ≃ₐ H^*_{T×ℂˣ}(X)_loc × H^*_{T×ℂˣ}(Z)_loc × H^*_{T×ℂˣ}(X̃)_loc`. -/
def masterBorelRestrictionEquiv
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :=
  AlgEquiv.ofBijective (masterBorelRestrictionHom X I g)
    (masterBorelRestrictionHom_bijective X I r hr hcodim g)

end HodgeAtoms
