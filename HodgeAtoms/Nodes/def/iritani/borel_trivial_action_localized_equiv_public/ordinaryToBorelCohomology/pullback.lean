module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api

public section

open CategoryTheory

namespace HodgeAtoms

/-- Borel pullback commutes with the ordinary-to-Borel map for maps between
spaces with trivial `ℂˣ`-actions. -/
theorem borelCohomologyRingPullback_ordinaryToBorel {Y Z : Type}
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (htrivY : ∀ (t : ℂˣ) (y : Y), t • y = y)
    (htrivZ : ∀ (t : ℂˣ) (z : Z), t • z = z)
    (f : C(Y, Z)) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (a : OrdinaryCohomologyRing Z ℂ) :
    borelCohomologyRingPullback (R := ℂ) f hf (ordinaryToBorelCohomology Z htrivZ a) =
      ordinaryToBorelCohomology Y htrivY (ordinaryCohomologyPullback ℂ f a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of k x =>
      have hsq : borelApproximationMap f hf k ≫ finiteModelProjection Z htrivZ k =
          finiteModelProjection Y htrivY k ≫ TopCat.ofHom f := by
        ext z
        refine Quotient.inductionOn z fun ⟨e, y⟩ => ?_
        show finiteModelProjection Z htrivZ k
            (borelApproximationMap f hf k (TauCeti.BalancedProduct.mk ℂˣ e y)) =
          f (finiteModelProjection Y htrivY k (TauCeti.BalancedProduct.mk ℂˣ e y))
        rw [borelApproximationMap_mk, finiteModelProjection_mk, finiteModelProjection_mk]
      have hcomp : ∀ {A B C : TopCat} (g : A ⟶ B) (h : B ⟶ C)
          (x : ↥(C.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)),
          (TopCat.singularCohomologyMap (g ≫ h) k).hom x =
            (TopCat.singularCohomologyMap g k).hom
              ((TopCat.singularCohomologyMap h k).hom x) := by
        intro A B C g h x
        rw [TopCat.singularCohomologyMap_comp]
        rfl
      have h1 : ordinaryToBorelCohomology Z htrivZ (DirectSum.lof ℂ ℕ _ k x) =
          DirectSum.lof ℂ ℕ _ k
            ((TopCat.singularCohomologyMap (finiteModelProjection Z htrivZ k) k).hom x) := by
        simp only [DirectSum.lof_eq_of]
        exact ordinaryToBorelCohomology_apply_of Z htrivZ k x
      have h2 : ordinaryCohomologyPullback ℂ f (DirectSum.lof ℂ ℕ _ k x) =
          DirectSum.lof ℂ ℕ _ k ((TopCat.singularCohomologyMap (TopCat.ofHom f) k).hom x) := by
        apply DFinsupp.ext
        intro r
        by_cases hr : r = k
        · subst hr
          simpa [DirectSum.lof_eq_of] using
            Stack.ordinaryCohomologyPullback_apply ℂ (TopCat.ofHom f)
              (DirectSum.lof ℂ ℕ _ r x) r
        · simpa [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hr] using
            Stack.ordinaryCohomologyPullback_apply ℂ (TopCat.ofHom f)
              (DirectSum.lof ℂ ℕ _ k x) r
      have h1Y : ordinaryToBorelCohomology Y htrivY
            (DirectSum.lof ℂ ℕ _ k ((TopCat.singularCohomologyMap (TopCat.ofHom f) k).hom x)) =
          DirectSum.lof ℂ ℕ _ k
            ((TopCat.singularCohomologyMap (finiteModelProjection Y htrivY k) k).hom
              ((TopCat.singularCohomologyMap (TopCat.ofHom f) k).hom x)) := by
        simp only [DirectSum.lof_eq_of]
        exact ordinaryToBorelCohomology_apply_of Y htrivY k _
      rw [← DirectSum.lof_eq_of ℂ, h1,
        borelCohomologyRingPullback_apply_of (R := ℂ) f hf k
          ((TopCat.singularCohomologyMap (finiteModelProjection Z htrivZ k) k).hom x),
        h2, h1Y]
      congr 1
      rw [borelRestriction_eq_singularCohomologyMap]
      calc (TopCat.singularCohomologyMap (borelApproximationMap f hf k) k).hom
              ((TopCat.singularCohomologyMap (finiteModelProjection Z htrivZ k) k).hom x)
          = (TopCat.singularCohomologyMap
              (borelApproximationMap f hf k ≫ finiteModelProjection Z htrivZ k) k).hom x :=
            (hcomp _ _ _).symm
        _ = (TopCat.singularCohomologyMap
              (finiteModelProjection Y htrivY k ≫ TopCat.ofHom f) k).hom x := by rw [hsq]
        _ = (TopCat.singularCohomologyMap (finiteModelProjection Y htrivY k) k).hom
              ((TopCat.singularCohomologyMap (TopCat.ofHom f) k).hom x) :=
            hcomp _ _ _
  | add x y hx hy => simp [map_add, hx, hy]

end HodgeAtoms
