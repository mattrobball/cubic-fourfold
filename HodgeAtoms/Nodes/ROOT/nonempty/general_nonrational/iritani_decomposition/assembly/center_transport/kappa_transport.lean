module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_degree_two
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.pullback
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring.api
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
public import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.def.iritani.master_borel_restriction
public import HodgeAtoms.Nodes.def.iritani.master_borel_support_restrictions.point_continuous_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.initial_clause.coordinates

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- Pulling the centre Kirwan map back along an isomorphism `e : Y₁ ≅ Y₂` of complex-point spaces
commutes with pullback: if `i₁ = e ≫ i₂` is a fixed inclusion with fixedness `hfixᵢ`, and `ρ₁` is the
pullback of `ρ₂`, then for every Borel class `ξ` the complex singular cohomology pullback of
`κ_{Z, i₂, ρ₂} ξ` along `e` is `κ_{Z, i₁, ρ₁} ξ`. -/
theorem kappaZ_iso_transport
    (Y₁ Y₂ : Over (Spec (CommRingCat.of ℂ)))
    [PathConnectedSpace (ComplexPoint Y₁)] [PathConnectedSpace (ComplexPoint Y₂)]
    (e : Y₁ ≅ Y₂)
    (W : Over (Spec (CommRingCat.of ℂ)))
    [MulAction ℂˣ (ComplexPoint W)] [ContinuousSMul ℂˣ (ComplexPoint W)]
    (i₂ : Y₂ ⟶ W)
    (hfix₂ : ∀ (t : ℂˣ) (z : ComplexPoint Y₂), t • Point.map i₂ z = Point.map i₂ z)
    (ρ₂ : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
      (Opposite.op (TopCat.of (ComplexPoint Y₂))))
    (r : ℕ) (hr : r ≥ 2)
    (i₁ : Y₁ ⟶ W) (hi : i₁ = e.hom ≫ i₂)
    (hfix₁ : ∀ (t : ℂˣ) (z : ComplexPoint Y₁), t • Point.map i₁ z = Point.map i₁ z)
    (ρ₁ : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
      (Opposite.op (TopCat.of (ComplexPoint Y₁))))
    (hρ : ρ₁ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap e.hom)) 2).hom ρ₂)
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (Point.continuousMap e.hom)) 2).hom
        (ConcreteCategory.hom (kappaZ Y₂ W i₂ hfix₂ ρ₂ r hr) ξ) =
    (ConcreteCategory.hom (kappaZ Y₁ W i₁ hfix₁ ρ₁ r hr) ξ) := by
  subst hi
  letI : MulAction ℂˣ (ComplexPoint Y₁) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Y₁))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Y₁)
  letI : MulAction ℂˣ (ComplexPoint Y₂) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Y₂))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Y₂)
  have htrivY₂ : ∀ (t : ℂˣ) (z : ComplexPoint Y₂), t • z = z := fun _ _ => rfl
  have htrivY₁ : ∀ (t : ℂˣ) (z : ComplexPoint Y₁), t • z = z := fun _ _ => rfl
  have hf₂ : ∀ (t : ℂˣ) (z : ComplexPoint Y₂),
      Point.continuousMap i₂ (t • z) = t • Point.continuousMap i₂ z :=
    fun t z => (hfix₂ t z).symm
  have hf₁ : ∀ (t : ℂˣ) (z : ComplexPoint Y₁),
      Point.continuousMap (e.hom ≫ i₂) (t • z) = t • Point.continuousMap (e.hom ≫ i₂) z :=
    fun t z => by rw [show t • z = z from rfl]; exact (hfix₂ t (Point.map e.hom z)).symm
  have hg : ∀ (t : ℂˣ) (z : ComplexPoint Y₁),
      Point.continuousMap e.hom (t • z) = t • Point.continuousMap e.hom z :=
    fun _ _ => rfl
  have hf₁c : ∀ (t : ℂˣ) (z : ComplexPoint Y₁),
      ((Point.continuousMap i₂).comp (Point.continuousMap e.hom)) (t • z) =
        t • ((Point.continuousMap i₂).comp (Point.continuousMap e.hom)) z :=
    fun t z => by rw [show t • z = z from rfl]; exact (hfix₂ t (Point.map e.hom z)).symm
  -- The degree-two Borel restriction to the standard centre is an ordinary class plus a
  -- multiple of `λ`.
  obtain ⟨x, c, hx⟩ := borelTrivialAction_degree_two (ComplexPoint Y₂) htrivY₂
    ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap i₂) hf₂ 2).hom ξ)
  -- Hence the value of the centre Kirwan map on `ξ`.
  have hκ₂ := kappaZ_of_restriction Y₂ W i₂ hfix₂ ρ₂ r hr hf₂ ξ x c hx
  -- The restriction of `ξ` to `Y₁` is the Borel pullback along `e` of its restriction to `Y₂`.
  have hrestr : (borelRestriction (ModuleCat.of ℂ ℂ)
        ((Point.continuousMap i₂).comp (Point.continuousMap e.hom))
        (fun t y => by simp [hg, hf₂]) 2).hom ξ =
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap e.hom) hg 2).hom
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap i₂) hf₂ 2).hom ξ) := by
    rw [borelRestriction_comp (ModuleCat.of ℂ ℂ) (Point.continuousMap i₂) hf₂
      (Point.continuousMap e.hom) hg 2]
    rfl
  have hman : (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap (e.hom ≫ i₂)) hf₁ 2).hom ξ =
      (borelRestriction (ModuleCat.of ℂ ℂ)
        ((Point.continuousMap i₂).comp (Point.continuousMap e.hom))
        (fun t y => by simp [hg, hf₂]) 2).hom ξ := rfl
  -- Pull the whole decomposition back along `e`.
  have hpull : ordinaryCohomologyPullback ℂ (Point.continuousMap e.hom)
      (DirectSum.of (fun k : ℕ =>
        ((TopCat.of (ComplexPoint Y₂)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) k : Type)) 2 x) =
      DirectSum.of (fun k : ℕ =>
        ((TopCat.of (ComplexPoint Y₁)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) k : Type)) 2
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap e.hom)) 2).hom x) := by
    have h3 : (ordinaryCohomologyPullback ℂ (Point.continuousMap e.hom)).toLinearMap =
        DirectSum.lmap (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
          (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap e.hom)) n).hom) :=
      ordinaryCohomologyPullback_toLinearMap (K := ℂ)
        (f := TopCat.ofHom (Point.continuousMap e.hom))
    calc ordinaryCohomologyPullback ℂ (Point.continuousMap e.hom)
          (DirectSum.of _ 2 x)
        = (ordinaryCohomologyPullback ℂ (Point.continuousMap e.hom)).toLinearMap
          (DirectSum.of _ 2 x) := rfl
      _ = DirectSum.lmap (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
            (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap e.hom)) n).hom)
            (DirectSum.of _ 2 x) := by rw [h3]
      _ = DirectSum.of _ 2 ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
            (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap e.hom)) 2).hom
            x) := by rw [DirectSum.lmap_of]
  have h1 : (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap e.hom) hg)
      (DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y₂)
        k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap i₂) hf₂ 2).hom ξ)) =
      ordinaryToBorelCohomology (ComplexPoint Y₁) htrivY₁
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint Y₁)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) k : Type)) 2
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (Point.continuousMap e.hom)) 2).hom x)) +
        c • borelLambda (ComplexPoint Y₁) ℂ := by
    rw [hx, map_add, map_smul,
      borelCohomologyRingPullback_ordinaryToBorel htrivY₁ htrivY₂ (Point.continuousMap e.hom) hg,
      borelCohomologyRingPullback_lambda, hpull]
  have hlhs := borelCohomologyRingPullback_apply_of (Point.continuousMap e.hom) hg 2
    ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap i₂) hf₂ 2).hom ξ)
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at hlhs
  -- The restricted decomposition on `Y₁` has the same scalar `c`.
  have h₁ : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y₁)
        k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap (e.hom ≫ i₂))
          hf₁ 2).hom ξ) =
      ordinaryToBorelCohomology (ComplexPoint Y₁) htrivY₁
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint Y₁)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) k : Type)) 2
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (Point.continuousMap e.hom)) 2).hom x)) +
        c • borelLambda (ComplexPoint Y₁) ℂ := by
    rw [hman, hrestr, ← hlhs]
    exact h1
  -- Conclude with the specialization formula on both centres.
  have hκ₁ := kappaZ_of_restriction Y₁ W (e.hom ≫ i₂) hfix₁
    ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (Point.continuousMap e.hom)) 2).hom ρ₂) r hr hf₁ ξ
    ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (Point.continuousMap e.hom)) 2).hom x) c h₁
  rw [hκ₂, hρ, hκ₁]
  set L := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap e.hom)) 2).hom with hL
  exact (map_add L x (c • ((r : ℂ) - 1)⁻¹ • ρ₂)).trans
    (congrArg (fun t => L x + t) ((map_smul L c (((r : ℂ) - 1)⁻¹ • ρ₂)).trans
      (congrArg (fun t => c • t) (map_smul L (((r : ℂ) - 1)⁻¹) ρ₂))))

/-- The `ε.symm`-transport of the centre Kirwan class in degree two: with the complex-point
isomorphism carrying the first centre to the second, the `ε.symm` image of the degree-two
summand of the pulled-back class is the degree-two summand of the corresponding class for the
pulled-back normal bundle. -/
theorem kappaZ_center_iso_transport
    (Y₁ Y₂ : Over (Spec (CommRingCat.of ℂ)))
    [PathConnectedSpace (ComplexPoint Y₁)] [PathConnectedSpace (ComplexPoint Y₂)]
    (e : Y₁ ≅ Y₂)
    (W : Over (Spec (CommRingCat.of ℂ)))
    [MulAction ℂˣ (ComplexPoint W)] [ContinuousSMul ℂˣ (ComplexPoint W)]
    (i₂ : Y₂ ⟶ W)
    (hfix₂ : ∀ (t : ℂˣ) (z : ComplexPoint Y₂), t • Point.map i₂ z = Point.map i₂ z)
    (ρ₂ : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
      (Opposite.op (TopCat.of (ComplexPoint Y₂))))
    (r : ℕ) (hr : r ≥ 2)
    (i₁ : Y₁ ⟶ W) (hi : i₁ = e.hom ≫ i₂)
    (hfix₁ : ∀ (t : ℂˣ) (z : ComplexPoint Y₁), t • Point.map i₁ z = Point.map i₁ z)
    (ρ₁ : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
      (Opposite.op (TopCat.of (ComplexPoint Y₁))))
    (hρ : ρ₁ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap e.hom)) 2).hom ρ₂)
    (ε : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₁)) n) ≃ₗ[ℂ]
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₂)) n))
    (hε : ∀ y, ε.symm y = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
      (TopCat.ofHom (Point.continuousMap e.hom))) y)
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2) :
    ε.symm (DirectSum.of (fun n : ℕ =>
        Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₂)) n) 2
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y₂)) 2).inv.hom
          (ConcreteCategory.hom (kappaZ Y₂ W i₂ hfix₂ ρ₂ r hr) ξ))) =
    DirectSum.of (fun n : ℕ => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₁)) n) 2
      ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y₁)) 2).inv.hom
        (ConcreteCategory.hom (kappaZ Y₁ W i₁ hfix₁ ρ₁ r hr) ξ)) := by
  have h1 := hε (DirectSum.of (fun n : ℕ =>
      Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₂)) n) 2
      ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y₂)) 2).inv.hom
        (ConcreteCategory.hom (kappaZ Y₂ W i₂ hfix₂ ρ₂ r hr) ξ)))
  rw [DirectSum.lmap_of] at h1
  rw [h1]
  -- Naturality of the cochain-model comparison in the `inv` direction.
  have hnat := complexCochainModelComparison_naturality 2
    (TopCat.ofHom (Point.continuousMap e.hom))
    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y₂)) 2).inv.hom
      (ConcreteCategory.hom (kappaZ Y₂ W i₂ hfix₂ ρ₂ r hr) ξ))
  rw [show (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y₂)) 2).hom
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y₂)) 2).inv.hom
          (ConcreteCategory.hom (kappaZ Y₂ W i₂ hfix₂ ρ₂ r hr) ξ)) =
      ConcreteCategory.hom (kappaZ Y₂ W i₂ hfix₂ ρ₂ r hr) ξ
      from Iso.inv_hom_id_apply _ _] at hnat
  have h2 : Singular.cohomologyMap ℂ 2 (TopCat.ofHom (Point.continuousMap e.hom))
      ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y₂)) 2).inv.hom
        (ConcreteCategory.hom (kappaZ Y₂ W i₂ hfix₂ ρ₂ r hr) ξ)) =
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y₁)) 2).inv.hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap e.hom)) 2).hom
          (ConcreteCategory.hom (kappaZ Y₂ W i₂ hfix₂ ρ₂ r hr) ξ)) := by
    have h3 := congrArg ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y₁)) 2).inv.hom) hnat
    rwa [show (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y₁)) 2).inv.hom
          ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y₁)) 2).hom
            (Singular.cohomologyMap ℂ 2 (TopCat.ofHom (Point.continuousMap e.hom))
              ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y₂)) 2).inv.hom
                (ConcreteCategory.hom (kappaZ Y₂ W i₂ hfix₂ ρ₂ r hr) ξ)))) =
        Singular.cohomologyMap ℂ 2 (TopCat.ofHom (Point.continuousMap e.hom))
          ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y₂)) 2).inv.hom
            (ConcreteCategory.hom (kappaZ Y₂ W i₂ hfix₂ ρ₂ r hr) ξ))
        from Iso.hom_inv_id_apply _ _] at h3
  rw [h2]
  congr 1
  congr 1
  exact kappaZ_iso_transport Y₁ Y₂ e W i₂ hfix₂ ρ₂ r hr i₁ hi hfix₁ ρ₁ hρ ξ

end HodgeAtoms
