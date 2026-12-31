module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.disjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.base_kirwan_images.exceptional_basis_disjoint
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact

public section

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
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "pull" => fun {A B : TopCat} (f : A ⟶ B) (q : ℕ) =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) f q).hom
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- The restriction to the component at infinity of the ambient slice class `c_i` is the ordinary
class `φ_{X,i}`, with no terms in the equivariant parameter. -/
@[blueprint "actual_slice_family_ambient_infinity_restriction"]
theorem actualSliceFamily_fst_infinityRestriction
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I]))) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    let c := actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
    ∀ (q : ℕ) (i : ιX q),
      (masterBorelRestriction (R := ℂ) X I g (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type)) q (c.1 q i))).1 =
        ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl)
          (DirectSum.of (fun k => (Hℂ (TopCat.of (ComplexPoint X)) k : Type)) q (bX q i)) := by
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  intro c q i
  have hinf : ∀ (t : ℂˣ) (x : ComplexPoint X),
      Point.continuousMap g.infinityComponent (t • x) =
        t • Point.continuousMap g.infinityComponent x :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  let φhat : W[X,I] ⟶ X ⊗ Pline := masterBlowupBlowdown X I
  let φ : W[X,I] ⟶ X := φhat ≫ fst X Pline
  have hcomp : g.infinityComponent ≫ φ = 𝟙 X := by
    dsimp only [φ, φhat]
    rw [← Category.assoc, g.infinity_over]
    exact lift_fst _ _
  let F := TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
  have hφ : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
      Point.continuousMap φ (t • w) = t • Point.continuousMap φ w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change Point.map φ (t • w) = Point.map φ w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
      φhat ≫ fst X Pline = w ≫ φhat ≫ fst X Pline
    have he : g.action.smul ≫ φhat = ((T).X ◁ φhat) ≫ a.smul :=
      (g.blowdown_equivariant).smul_hom
    have ha : a.smul ≫ fst X Pline = snd (T).X (X ⊗ Pline) ≫ fst X Pline := by
      change projectiveLineScalingProductMorphism X lineAction ≫ fst X Pline = _
      rw [projectiveLineScalingProductMorphism_def]
      exact lift_fst _ _
    calc
      _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (g.action.smul ≫ φhat) ≫ fst X Pline := by simp only [Category.assoc]
      _ = _ := by
        rw [he]
        simp only [Category.assoc, ha, whiskerLeft_snd_assoc, lift_snd_assoc]
  have hmap :
      borelApproximationMap (Point.continuousMap g.infinityComponent) hinf q ≫
        (borelApproximationMap (Point.continuousMap φ) hφ q ≫
          finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q) =
      finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q := by
    apply TopCat.ext
    intro x
    refine Quotient.inductionOn x fun p => ?_
    change TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
        (borelApproximationMap (Point.continuousMap φ) hφ q
          (borelApproximationMap (Point.continuousMap g.infinityComponent) hinf q
            (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2))) =
      TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
          (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2)
    rw [borelApproximationMap_mk, borelApproximationMap_mk]
    change TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
        (Quotient.mk (MulAction.orbitRel ℂˣ _) _) =
      TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
          (Quotient.mk (MulAction.orbitRel ℂˣ _) _)
    rw [TauCeti.MulAction.orbitRelQuotientLift_mk, TauCeti.MulAction.orbitRelQuotientLift_mk]
    change (p.2 ≫ g.infinityComponent) ≫ φ = p.2
    rw [Category.assoc, hcomp, Category.comp_id]
  have hc : c.1 q i = pull (borelApproximationMap (Point.continuousMap φ) hφ q ≫
      finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q) q (bX q i) :=
    actualSliceFamily_fst_apply X hX I r hr hcodim g h bX bZ hUnitX hUnitZ q i hφ
  have hL : (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent)
      hinf q).hom (c.1 q i) =
      pull (finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q) q (bX q i) := by
    rw [hc]
    have hF : (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent)
        hinf q).hom (pull (borelApproximationMap (Point.continuousMap φ) hφ q ≫
          finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q) q (bX q i)) =
        (F.map (borelApproximationMap (Point.continuousMap g.infinityComponent) hinf q ≫
          (borelApproximationMap (Point.continuousMap φ) hφ q ≫
            finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q)).op).hom (bX q i) := by
      rw [op_comp, F.map_comp]
      rfl
    rw [hF, hmap]
    rfl
  refine (congrArg Prod.fst (masterBorelRestriction_apply (R := ℂ) X I g _)).trans ?_
  have hpb := borelCohomologyRingPullback_apply_of (R := ℂ) (Point.continuousMap
    g.infinityComponent) hinf q (c.1 q i)
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at hpb
  refine hpb.trans ?_
  rw [hL]
  exact (ordinaryToBorelCohomology_apply_of (ComplexPoint X) (fun _ _ => rfl) q (bX q i)).symm

/-- The restriction to the component at infinity of every exceptional slice class is zero. -/
@[blueprint "actual_slice_family_exceptional_infinity_restriction"]
theorem actualSliceFamily_snd_infinityRestriction
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I]))) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    let c := actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
    ∀ (q : ℕ) (l : Fin (r - 1)) (m : ιZ q),
      (masterBorelRestriction (R := ℂ) X I g (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k : Type))
        (2 * l.val + q + 2) (c.2.1 q l m))).1 = 0 := by
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  intro c q l m
  have hinf : ∀ (t : ℂˣ) (x : ComplexPoint X),
      Point.continuousMap g.infinityComponent (t • x) =
        t • Point.continuousMap g.infinityComponent x :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have : IsProjective X.hom := hX.2
  have : CompactSpace (ComplexPoint X) := IsProjective.complexPoint_compactSpace (X := X)
  have hclosed : ∀ s, IsClosed
      (Set.range (borelApproximationMap (Point.continuousMap g.infinityComponent) hinf s)) := by
    intro s
    have := ((degenerationBorelStageGeometryData X hX I r hr hcodim g h).2.2.2 s).2.2.1
    have := compactSpace_borelApproximation (ComplexPoint X) s
    rw [← Set.image_univ]
    exact (isCompact_univ.image
      (borelApproximationMap (Point.continuousMap g.infinityComponent) hinf s).hom.continuous).isClosed
  have h0 := actualSliceFamily_snd_pullback_eq_zero_of_disjoint X hX I r hr hcodim g h bX bZ
    hUnitX hUnitZ (Point.continuousMap g.infinityComponent) (exceptionalBasisDisjoint X I g)
    hinf hclosed q l m
  refine (congrArg Prod.fst (masterBorelRestriction_apply (R := ℂ) X I g _)).trans ?_
  have hpb := borelCohomologyRingPullback_apply_of (R := ℂ) (Point.continuousMap
    g.infinityComponent) hinf (2 * l.val + q + 2) (c.2.1 q l m)
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at hpb
  refine hpb.trans ?_
  rw [borelRestriction_eq_singularCohomologyMap]
  exact (congrArg (DirectSum.of _ (2 * l.val + q + 2)) h0).trans (map_zero _)

end HodgeAtoms
