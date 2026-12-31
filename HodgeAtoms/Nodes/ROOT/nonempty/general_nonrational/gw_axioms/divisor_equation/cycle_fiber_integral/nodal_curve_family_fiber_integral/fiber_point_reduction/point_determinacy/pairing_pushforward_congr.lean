module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
public import HodgeAtoms.Nodes.«def».chow.cycle_eq_sum_single
public import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.genericPoint_cycleComponent_mem_pointsOfDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
public import TauCeti.AlgebraicGeometry.Chow.PointCycle
public import TauCeti.AlgebraicGeometry.ResidueField
public import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct DirectSum

namespace HodgeAtoms

/-- The singular cohomology pullback along the analytification of a morphism of complex schemes
agrees with the pullback along the underlying continuous map of complex points. -/
lemma singularCohomologyMap_complexAnalytification
    {X Y : Over (Spec (.of ℂ))} (f : X ⟶ Y) (n : ℕ)
    (α : (TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n) :
    TopCat.singularCohomologyMap (complexAnalytification.map f) n α =
      TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap f)) n α := rfl

set_option linter.style.haveILetI false in
/-- For a proper morphism `a : G ⟶ W` of complex projective varieties with `W` integral, the mixed
Kronecker pairing of a cohomology class of `W` against the projective cycle class of a pushed
Chow class depends on the cohomology class only through its pullback along `a`, in every degree.
This is the flat-pullback compatibility of Fulton, used to reduce a family pairing to the
pairing on a single fibre. -/
theorem projectiveCycleClass_pairing_pushforward_congr
    (W G : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left]
    [IsProjective W.hom]
    [IsLocallyNoetherian G.left] [IsProjective G.hom]
    (a : G ⟶ W) [IsProper a.left]
    (k : ℕ)
    (γ₁ γ₂ : (TopCat.of (ComplexPoint W)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * k))
    (hγ : TopCat.singularCohomologyMap (complexAnalytification.map a) (2 * k) γ₁ =
      TopCat.singularCohomologyMap (complexAnalytification.map a) (2 * k) γ₂)
    (y : ChowGroup G.left (k : ℤ)) :
    letI : W.left.Over (Spec (.of ℂ)) := ⟨W.hom⟩
    letI : G.left.Over (Spec (.of ℂ)) := ⟨G.hom⟩
    letI : LocallyOfFiniteType (W.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType W.hom)
    letI : LocallyOfFiniteType (G.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType G.hom)
    letI : a.left.IsOver (Spec (.of ℂ)) := ⟨Over.w a⟩
    mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint W)) (2 * k) γ₁
        (projectiveCycleClass W (k : ℤ) ((1 : ℚ) ⊗ₜ[ℤ]
          HodgeAtoms.Chow.ChowGroup.map ℂ a.left y)) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint W)) (2 * k) γ₂
        (projectiveCycleClass W (k : ℤ) ((1 : ℚ) ⊗ₜ[ℤ]
          HodgeAtoms.Chow.ChowGroup.map ℂ a.left y)) := by
  classical
  letI : W.left.Over (Spec (.of ℂ)) := ⟨W.hom⟩
  letI : G.left.Over (Spec (.of ℂ)) := ⟨G.hom⟩
  letI : LocallyOfFiniteType (W.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType W.hom)
  letI : LocallyOfFiniteType (G.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType G.hom)
  letI : a.left.IsOver (Spec (.of ℂ)) := ⟨Over.w a⟩
  -- Reduce the Chow class to a cycle.
  obtain ⟨c, rfl⟩ := cycleClass_surjective y
  rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass]
  -- The scheme `G` is compact, as a Noetherian scheme.
  haveI : AlgebraicGeometry.IsNoetherian G.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective G
  haveI : CompactSpace G.left := inferInstance
  obtain ⟨s, hs, hc⟩ := HodgeAtoms.Chow.cyclesOfDimension_eq_sum_single c
  -- Package the pairing as an additive map in the cycle.
  let Φ : (γ : (TopCat.of (ComplexPoint W)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * k)) →
      cyclesOfDimension G.left (k : ℤ) →+ ℂ := fun γ =>
    (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint W)) (2 * k) γ).toAddMonoidHom.comp <|
      (projectiveCycleClass W (k : ℤ)).toAddMonoidHom.comp <|
        (TensorProduct.mk ℤ ℚ (ChowGroup W.left (k : ℤ)) (1 : ℚ)).toAddMonoidHom.comp <|
          (TauCeti.AlgebraicGeometry.Chow.cycleClass).comp
            (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ a.left)
  change Φ γ₁ c = Φ γ₂ c
  -- The single-point step: pair with `cl_W (a_* i_* [η])` and move everything to `V`.
  have hsingle : ∀ (x : G.left) (hx : x ∈ pointsOfDimension G.left (k : ℤ)),
      Φ γ₁ ⟨Function.locallyFinsuppWithin.single x 1,
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩ =
      Φ γ₂ ⟨Function.locallyFinsuppWithin.single x 1,
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩ := by
    intro x hx
    let V : Over (Spec (.of ℂ)) :=
      Over.mk (AlgebraicGeometry.cycleComponentι G.left x ≫ G.hom)
    let i : V ⟶ G := Over.homMk (AlgebraicGeometry.cycleComponentι G.left x) rfl
    letI : V.left.Over (Spec (.of ℂ)) := ⟨V.hom⟩
    haveI : AlgebraicGeometry.IsIntegral V.left :=
      inferInstanceAs (AlgebraicGeometry.IsIntegral (AlgebraicGeometry.cycleComponent G.left x))
    haveI : IsProjective V.hom :=
      HodgeAtoms.closedSubscheme_isProjective ℂ G.hom (AlgebraicGeometry.cycleComponentι G.left x)
    haveI : AlgebraicGeometry.IsNoetherian V.left :=
      AlgebraicGeometry.isNoetherian_of_isProjective V
    haveI : IsLocallyNoetherian V.left := inferInstance
    haveI : LocallyOfFiniteType (V.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType V.hom)
    haveI : IsClosedImmersion i.left := by
      change IsClosedImmersion (AlgebraicGeometry.cycleComponentι G.left x)
      infer_instance
    haveI : IsProper i.left := inferInstance
    haveI : i.left.IsOver (Spec (.of ℂ)) := ⟨Over.w i⟩
    let η := genericPoint V.left
    have hη : η ∈ pointsOfDimension V.left (k : ℤ) :=
      HodgeAtoms.Chow.genericPoint_cycleComponent_mem_pointsOfDimension hx
    let unit : cyclesOfDimension V.left (k : ℤ) :=
      ⟨Function.locallyFinsuppWithin.single η 1,
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hη⟩
    let r : AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint V)) (2 * k) :=
      Classical.choose rationalEquivalenceAndProperPushforward V k
        ((1 : ℚ) ⊗ₜ[ℤ] cycleClass unit)
    -- `i_*` of the unit class of `V` is the point `[x]`.
    have hmap_single : (cyclesMap ℂ i.left unit : AlgebraicCycle G.left ℤ) =
        Function.locallyFinsuppWithin.single x 1 := by
      have hiη : i.left η = x := HodgeAtoms.Chow.cycleComponentι_genericPoint x
      rw [cyclesMap_single ℂ i.left unit.property, one_mul,
        AlgebraicGeometry.Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks i.left η, hiη]
      simp
    have hsingle_eq : (⟨Function.locallyFinsuppWithin.single x 1,
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩ :
        cyclesOfDimension G.left (k : ℤ)) = cyclesMap ℂ i.left unit :=
      Subtype.ext hmap_single.symm
    have h2 : cyclesMap ℂ a.left ⟨Function.locallyFinsuppWithin.single x 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩ =
        cyclesMap ℂ (i.left ≫ a.left) unit := by
      rw [hsingle_eq]
      change ((cyclesMap ℂ a.left).comp (cyclesMap ℂ i.left)) unit =
        cyclesMap ℂ (i.left ≫ a.left) unit
      rw [← TauCeti.AlgebraicGeometry.Chow.cyclesMap_comp]
    -- The cycle class of `a_* [x]` is the homology pushforward from `V`.
    have hcl : projectiveCycleClass W (k : ℤ) ((1 : ℚ) ⊗ₜ[ℤ]
          cycleClass (cyclesMap ℂ a.left
            ⟨Function.locallyFinsuppWithin.single x 1,
              HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩)) =
        AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
          (complexAnalytification.map (i ≫ a)) r := by
      haveI : IsProper (i.left ≫ a.left) := IsProper.comp_iff.mpr inferInstance
      have hmc : (HodgeAtoms.Chow.ChowGroup.map ℂ (Over.Hom.left (i ≫ a))).toIntLinearMap
            (cycleClass unit) =
          cycleClass (cyclesMap ℂ (Over.Hom.left (i ≫ a)) unit) := by
        change HodgeAtoms.Chow.ChowGroup.map ℂ (Over.Hom.left (i ≫ a)) (cycleClass unit) = _
        rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass]
      have hprop := HodgeAtoms.projectiveCycleClass_proper_pushforward V W (i ≫ a) k
        ((1 : ℚ) ⊗ₜ[ℤ] cycleClass unit)
      rw [TensorProduct.map_tmul, hmc, projectiveCycleClass_ofNat W k,
        projectiveCycleClass_ofNat V k] at hprop
      rw [h2, projectiveCycleClass_ofNat W k]
      simpa using hprop
    -- Naturality moves the pullback along `i ≫ a` onto the cohomology classes.
    have hnat : ∀ γ, mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint W)) (2 * k) γ
          (AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
            (complexAnalytification.map (i ≫ a)) r) =
        mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint V)) (2 * k)
          (TopCat.singularCohomologyMap (complexAnalytification.map (i ≫ a)) (2 * k) γ) r :=
      fun γ => (HodgeAtoms.mixedKroneckerPairing_naturality ℂ
        (complexAnalytification.map (i ≫ a)) (2 * k) γ r).symm
    set_option backward.isDefEq.respectTransparency false in
    have hcomp : TopCat.singularCohomologyMap (complexAnalytification.map (i ≫ a)) (2 * k) γ₁ =
        TopCat.singularCohomologyMap (complexAnalytification.map (i ≫ a)) (2 * k) γ₂ := by
      simp only [Functor.map_comp, TopCat.singularCohomologyMap_comp_apply, hγ]
    show Φ γ₁ ⟨_, _⟩ = Φ γ₂ ⟨_, _⟩
    change mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint W)) (2 * k) γ₁
        (projectiveCycleClass W (k : ℤ) ((1 : ℚ) ⊗ₜ[ℤ]
          cycleClass (cyclesMap ℂ a.left
            ⟨Function.locallyFinsuppWithin.single x 1,
              HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩))) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint W)) (2 * k) γ₂
        (projectiveCycleClass W (k : ℤ) ((1 : ℚ) ⊗ₜ[ℤ]
          cycleClass (cyclesMap ℂ a.left
            ⟨Function.locallyFinsuppWithin.single x 1,
              HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩)))
    rw [hcl, hnat γ₁, hnat γ₂, hcomp]
  -- Linearity in the cycle, from the sum decomposition.
  have hsum : ∀ γ, Φ γ c =
      ∑ x ∈ s.attach, c.val x.1 •
        Φ γ ⟨Function.locallyFinsuppWithin.single x.1 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension (hs x.1 x.2)⟩ := by
    intro γ
    nth_rewrite 1 [hc]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [map_zsmul]
  calc Φ γ₁ c = ∑ x ∈ s.attach, c.val x.1 •
        Φ γ₁ ⟨Function.locallyFinsuppWithin.single x.1 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension (hs x.1 x.2)⟩ := hsum γ₁
    _ = ∑ x ∈ s.attach, c.val x.1 •
        Φ γ₂ ⟨Function.locallyFinsuppWithin.single x.1 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension (hs x.1 x.2)⟩ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hsingle x.1 (hs x.1 x.2)]
    _ = Φ γ₂ c := (hsum γ₂).symm

end HodgeAtoms
