module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_family
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_embedding
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_pairing_data_public.cubicFiberGeometry
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_integral
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.hyperplane_degree_const
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_self_intersection_const
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_diagonal_self_intersection
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_weil_comparison
import StacksFrontier.AlgebraicGeometry.Chow.DiagonalVirtualNormalBundle

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

private theorem projectiveCohomologicalClass_congr_inst
    (X : Over (Spec (CommRingCat.of ℂ)))
    [iInt : AlgebraicGeometry.IsIntegral X.left]
    [iP : IsProjective X.hom]
    [iSR : SmoothOfRelativeDimension 4 X.hom]
    (iL1 iL2 : IsLocallyNoetherian X.left)
    (iF1 iF2 : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)))
    {W : Scheme.{0}} (jW : W ⟶ X.left) [ij : IsClosedImmersion jW] :
    @projectiveCohomologicalClass X iInt iL1 iP iF1 4 iSR 2
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (@HodgeAtoms.Chow.closedSubschemeCycle X.left W iL1 jW ij 2)) =
      @projectiveCohomologicalClass X iInt iL2 iP iF2 4 iSR 2
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (@HodgeAtoms.Chow.closedSubschemeCycle X.left W iL2 jW ij 2)) := by
  cases Subsingleton.elim iL1 iL2
  cases Subsingleton.elim iF1 iF2
  rfl

private theorem fourfoldIntersection_congr_inst
    (X : Over (Spec (CommRingCat.of ℂ)))
    [iSR : SmoothOfRelativeDimension 4 X.hom]
    [iP : IsProjective X.hom]
    (iS1 iS2 : Smooth X.hom)
    (iC1 iC2 : ConnectedSpace X.left)
    {z1 z2 : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4}
    (hz : z1 = z2) :
    @fourfoldIntersection X iS1 iSR iP iC1 z1 z1 =
      @fourfoldIntersection X iS2 iSR iP iC2 z2 z2 := by
  subst hz
  cases Subsingleton.elim iS1 iS2
  cases Subsingleton.elim iC1 iC2
  rfl

private theorem fiber_selfIntersection_eq_chow
    (F : CubicSurfaceFamily)
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (t : Spec (CommRingCat.of ℂ) ⟶ F.T) (ht : t ≫ F.toB = b.left)
    (j : pullback (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ⟶
      pullback «def.parameter_space_of_cubics».2.2.2 b.left)
    [hj : IsClosedImmersion j] :
    let X := cubicFiberX b
    letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
    let geometry := cubicFiberGeometry b
    letI : AlgebraicGeometry.IsIntegral X.left := geometry.2.2.1
    letI : IsLocallyNoetherian X.left := geometry.2.2.2.1
    letI : IsProjective X.hom := geometry.2.2.2.2.1
    letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) := geometry.2.2.2.2.2.1
    letI : Smooth X.hom := geometry.2.2.2.2.2.2.1
    letI : SmoothOfRelativeDimension 4 X.hom := geometry.2.2.2.2.2.2.2
    let jX : pullback (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ⟶
      X.left := j
    let z := projectiveCohomologicalClass X 4 2
      ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle jX 2))
    fourfoldIntersection X z z =
      (Stacks.WeilCohomology.codimensionDegree
        (⟨cubicFiberX b, ⟨(cubicFiberGeometry b).2.2.2.2.2.2.1,
          stacksIsProjective_of_isProjective (cubicFiberX b).hom⟩⟩ :
            (Stacks.WeilCohomology.SmoothProjectiveScheme ℂ).FullSubcategory) 4
        (Stacks.WeilCohomology.codimensionChowGroupCongr (cubicFiberX b).hom
          (by norm_num : (2 : ℤ) + 2 = 4)
          (Stacks.Chow.codimensionIntersectionProduct ℂ (cubicFiberX b).hom 2 2
            (Stacks.WeilCohomology.closedSubschemeClass (cubicFiberX b).hom j 2)
            (Stacks.WeilCohomology.closedSubschemeClass (cubicFiberX b).hom j 2))) : ℚ) := by
  let π := «def.parameter_space_of_cubics».2.2.2
  let a := F.i ≫ pullback.fst F.toB π
  have htC : t ≫ F.toB ≫ «def.parameter_space_of_cubics».2.1.ι ≫
      «def.parameter_space_of_cubics».1.hom = 𝟙 _ := by
    rw [← Category.assoc, ht]; exact Over.w b
  have : AlgebraicGeometry.IsIntegral (pullback a t) := (F.fiber_integral t htC).1
  have hDim : topologicalKrullDim ↥(pullback (C := Scheme.{0}) a t) = 2 :=
    (F.fiber_integral t htC).2
  let X := cubicFiberX b
  let : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
  let geometry := cubicFiberGeometry b
  have : AlgebraicGeometry.IsIntegral X.left := geometry.2.2.1
  have : IsLocallyNoetherian X.left := geometry.2.2.2.1
  have : IsProjective X.hom := geometry.2.2.2.2.1
  have : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) := geometry.2.2.2.2.2.1
  have : Smooth X.hom := geometry.2.2.2.2.2.2.1
  have : SmoothOfRelativeDimension 4 X.hom := geometry.2.2.2.2.2.2.2
  let Xb : (Stacks.WeilCohomology.SmoothProjectiveScheme ℂ).FullSubcategory :=
    ⟨X, ⟨geometry.2.2.2.2.2.2.1, stacksIsProjective_of_isProjective X.hom⟩⟩
  have hXb : Stacks.WeilCohomology.IsNonemptyEquidimensional Xb 4 :=
    ⟨inferInstance,
      Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension 4 Xb.obj.hom⟩
  have heq := BettiWeil.fourfoldIntersection_self_eq_codimensionDegree Xb hXb
    (pullback a t) j hDim
  dsimp only at heq
  have hz := projectiveCohomologicalClass_congr_inst X
    geometry.2.2.2.1 (LocallyOfFiniteType.isLocallyNoetherian Xb.obj.hom)
    geometry.2.2.2.2.2.1 (inferInstanceAs (LocallyOfFiniteType Xb.obj.hom)) j
  have hL := fourfoldIntersection_congr_inst X
    geometry.2.2.2.2.2.2.1 Xb.property.1
    inferInstance inferInstance hz
  dsimp only
  refine Eq.trans ?_ (Eq.trans hL (Eq.trans ?_ heq))
  · apply congrArg₂ (fourfoldIntersection _) <;>
      apply congrArg (projectiveCohomologicalClass _ 4 2) <;>
      rfl
  · apply congrArg₂ (fourfoldIntersection _) <;>
      apply congrArg (projectiveCohomologicalClass _ 4 2) <;>
      rfl

open scoped Classical in
/-- The mixed and self-intersection degrees of the actual surface fibers are constant on the
parameter scheme of the family. Here `z` is the image of the rational Chow class of the
closed-subscheme two-cycle under `projectiveCohomologicalClass` (the rational Betti
cohomological cycle-class map), `h` is `hyperplaneClass` (the rational first Chern class of
the pullback of the Serre twist `O(1)` along the cubic-fiber embedding), and `hsq` is its cup
square given by `singularCohomologyCupPower` at exponent `2`. -/
@[blueprint "cubic_family_fiber_degrees_constant"]
theorem cubicFamilyFiberDegreesConstant (F : CubicSurfaceFamily) :
    ∃ d e : ℚ,
      ∀ (b : ComplexPoint (Over.mk
          («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
        (t : Spec (CommRingCat.of ℂ) ⟶ F.T) (_ : t ≫ F.toB = b.left),
        let π := «def.parameter_space_of_cubics».2.2.2
        let a := F.i ≫ pullback.fst F.toB π
        ∀ (j : pullback a t ⟶ pullback π b.left) [IsClosedImmersion j],
          j ≫ pullback.fst π b.left = pullback.fst a t ≫ F.i ≫ pullback.snd F.toB π →
          j ≫ pullback.snd π b.left = pullback.snd a t →
          let X := cubicFiberX b
          letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
          let geometry := cubicFiberGeometry b
          letI : IsClosedImmersion (cubicFiberEmbedding b).left :=
            (cubicFiberEmbedding_left b).symm ▸ geometry.2.1
          letI : AlgebraicGeometry.IsIntegral X.left := geometry.2.2.1
          letI : IsLocallyNoetherian X.left := geometry.2.2.2.1
          letI : IsProjective X.hom := geometry.2.2.2.2.1
          letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) := geometry.2.2.2.2.2.1
          letI : Smooth X.hom := geometry.2.2.2.2.2.2.1
          letI : SmoothOfRelativeDimension 4 X.hom := geometry.2.2.2.2.2.2.2
          let T := TopCat.of (ComplexPoint X)
          let h := hyperplaneClass X (cubicFiberEmbedding b)
          let hsq := (singularCohomologyCupPower T h).1 2
          let jX : pullback a t ⟶ X.left := j
          let z := projectiveCohomologicalClass X 4 2
            ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
              (HodgeAtoms.Chow.closedSubschemeCycle jX 2))
          let I := fourfoldIntersection X
          I z hsq = d ∧ I z z = e := by
  classical
  let val :
      ∀ (b : ComplexPoint (Over.mk
          («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
        (t : Spec (CommRingCat.of ℂ) ⟶ F.T) (_ : t ≫ F.toB = b.left),
        let π := «def.parameter_space_of_cubics».2.2.2
        let a := F.i ≫ pullback.fst F.toB π
        ∀ (j : pullback a t ⟶ pullback π b.left) [IsClosedImmersion j],
          j ≫ pullback.fst π b.left = pullback.fst a t ≫ F.i ≫ pullback.snd F.toB π →
          j ≫ pullback.snd π b.left = pullback.snd a t →
          ℚ × ℚ :=
    fun b t ht =>
      let π := «def.parameter_space_of_cubics».2.2.2
      let a := F.i ≫ pullback.fst F.toB π
      fun j _ hj1 hj2 =>
        let X := cubicFiberX b
        letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
        let geometry := cubicFiberGeometry b
        letI : IsClosedImmersion (cubicFiberEmbedding b).left :=
          (cubicFiberEmbedding_left b).symm ▸ geometry.2.1
        letI : AlgebraicGeometry.IsIntegral X.left := geometry.2.2.1
        letI : IsLocallyNoetherian X.left := geometry.2.2.2.1
        letI : IsProjective X.hom := geometry.2.2.2.2.1
        letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) := geometry.2.2.2.2.2.1
        letI : Smooth X.hom := geometry.2.2.2.2.2.2.1
        letI : SmoothOfRelativeDimension 4 X.hom := geometry.2.2.2.2.2.2.2
        let T := TopCat.of (ComplexPoint X)
        let h := hyperplaneClass X (cubicFiberEmbedding b)
        let hsq := (singularCohomologyCupPower T h).1 2
        let jX : pullback a t ⟶ X.left := j
        let z := projectiveCohomologicalClass X 4 2
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle jX 2))
        let I := fourfoldIntersection X
        (I z hsq, I z z)
  have hpair : ∀ (b b' : ComplexPoint (Over.mk
        («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
      (t t' : Spec (CommRingCat.of ℂ) ⟶ F.T) (ht : t ≫ F.toB = b.left) (ht' : t' ≫ F.toB = b'.left)
      (j : pullback (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ⟶
        pullback «def.parameter_space_of_cubics».2.2.2 b.left) [IsClosedImmersion j]
      (hj1 : j ≫ pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left =
        pullback.fst (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ≫
          F.i ≫ pullback.snd F.toB «def.parameter_space_of_cubics».2.2.2)
      (hj2 : j ≫ pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left =
        pullback.snd (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t)
      (j' : pullback (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t' ⟶
        pullback «def.parameter_space_of_cubics».2.2.2 b'.left) [IsClosedImmersion j']
      (hj1' : j' ≫ pullback.fst «def.parameter_space_of_cubics».2.2.2 b'.left =
        pullback.fst (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t' ≫
          F.i ≫ pullback.snd F.toB «def.parameter_space_of_cubics».2.2.2)
      (hj2' : j' ≫ pullback.snd «def.parameter_space_of_cubics».2.2.2 b'.left =
        pullback.snd (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t'),
      val b t ht j hj1 hj2 = val b' t' ht' j' hj1' hj2' := by
    intro b b' t t' ht ht' j hj hj1 hj2 j' hj' hj1' hj2'
    apply Prod.ext
    · exact cubicFamily_hyperplane_degree_eq F b b' t t' ht ht' j hj1 hj2 j' hj1' hj2'
    · have h1 := fiber_selfIntersection_eq_chow F b t ht j
      have h2 := fiber_selfIntersection_eq_chow F b' t' ht' j'
      have hchow := cubicFamily_chowSelfIntersection_eq F b b' t ht j hj2 hj1 t' ht' j' hj2' hj1'
      exact h1.trans ((congrArg (Int.cast (R := ℚ)) hchow).trans h2.symm)
  by_cases h : ∃ (b : ComplexPoint (Over.mk
        («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
        (t : Spec (CommRingCat.of ℂ) ⟶ F.T) (ht : t ≫ F.toB = b.left)
        (j : pullback (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ⟶
          pullback «def.parameter_space_of_cubics».2.2.2 b.left),
      ∃ (_ : IsClosedImmersion j),
        j ≫ pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left =
          pullback.fst (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ≫
            F.i ≫ pullback.snd F.toB «def.parameter_space_of_cubics».2.2.2 ∧
        j ≫ pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left =
          pullback.snd (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t
  · obtain ⟨b₀, t₀, ht₀, j₀, hj₀, hj₁₀, hj₂₀⟩ := h
    have : IsClosedImmersion j₀ := hj₀
    refine ⟨(val b₀ t₀ ht₀ j₀ hj₁₀ hj₂₀).1, (val b₀ t₀ ht₀ j₀ hj₁₀ hj₂₀).2, ?_⟩
    intro b t ht π a j hj hj1 hj2
    change (val b t ht j hj1 hj2).1 = (val b₀ t₀ ht₀ j₀ hj₁₀ hj₂₀).1 ∧
      (val b t ht j hj1 hj2).2 = (val b₀ t₀ ht₀ j₀ hj₁₀ hj₂₀).2
    rw [hpair b b₀ t t₀ ht ht₀ j hj1 hj2 j₀ hj₁₀ hj₂₀]
    exact ⟨rfl, rfl⟩
  · refine ⟨0, 0, ?_⟩
    intro b t ht π a j hj hj1 hj2
    exact absurd ⟨b, t, ht, j, hj, hj1, hj2⟩ h

end HodgeAtoms
