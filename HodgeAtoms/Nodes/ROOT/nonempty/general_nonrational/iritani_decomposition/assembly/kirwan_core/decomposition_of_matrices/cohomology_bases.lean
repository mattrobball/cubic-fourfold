module

public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.gysin_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.scalar_extension_matrix_of_invariant
import TauCeti.LinearAlgebra.Finsupp.VectorSpace

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

set_option quotPrecheck false

local notation "HT(" B ")" => fun q : ℕ =>
  ((TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) B q : ModuleCat ℂ) : Type)

/-- The comparison of the two models of complex cohomology is the one induced by the cochain
isomorphism. -/
theorem congr_bettiHcCochainIso_eq_symm (T : TopCat.{0}) (x : ⨁ q, HT(T) q) :
    DirectSum.congrLinearEquiv (fun n =>
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
          (bettiHcCochainIso ℂ T)).toLinearEquiv) x = (complexBettiToTauCeti T).symm x := by
  rw [complexBettiToTauCeti_eq_symm_congr, LinearEquiv.symm_symm]
  refine DFunLike.congr_fun (congrArg _ (funext fun n => LinearEquiv.ext fun y => ?_)) x
  have h := bettiHcCochainIso_cochainModelComparison ℂ T n ((cochainModelComparison ℂ T n).inv y)
  rw [show (cochainModelComparison ℂ T n).hom ((cochainModelComparison ℂ T n).inv y) = y from
    (cochainModelComparison ℂ T n).toLinearEquiv.apply_symm_apply y] at h
  exact h

/-- The comparison of the two models of complex cohomology keeps the degree. -/
theorem complexBettiToTauCeti_symm_of_eq (T : TopCat.{0}) (q : ℕ) (x : HT(T) q) :
    (complexBettiToTauCeti T).symm (DirectSum.of HT(T) q x) =
      DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ T n) q
        ((cochainModelComparison ℂ T q).inv x) := by
  rw [complexBettiToTauCeti_eq_symm_congr, LinearEquiv.symm_symm]
  exact DirectSum.lmap_lof _ _ _

/-- Homogeneous bases of the cohomology of `T` in the first model give one in the second. -/
theorem exists_basis_complexBettiToTauCeti (T : TopCat.{0}) {ι : ℕ → Type}
    (b : ∀ q, Module.Basis (ι q) ℂ (HT(T) q)) :
    ∃ B : Module.Basis (Σ q, ι q) ℂ (⨁ n : ℕ, Singular.Cohomology ℂ T n),
      ∀ s, B s = (complexBettiToTauCeti T).symm (DirectSum.of HT(T) s.1 (b s.1 s.2)) := by
  refine ⟨(DFinsupp.basis b).map (complexBettiToTauCeti T).symm, fun s => ?_⟩
  rw [Module.Basis.map_apply, DFinsupp.basis_apply]
  rfl

/-- The same after pulling back along a homeomorphism. -/
theorem exists_basis_pullback {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (g : C(B, A)) (hgf : g.comp f = ContinuousMap.id A)
    (hfg : f.comp g = ContinuousMap.id B) {ι : ℕ → Type}
    (b : ∀ q, Module.Basis (ι q) ℂ (HT(TopCat.of B) q)) :
    ∃ C : Module.Basis (Σ q, ι q) ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of A) n),
      ∀ s, C s = (complexBettiToTauCeti (TopCat.of A)).symm
        (ordinaryCohomologyPullback ℂ f (DirectSum.of HT(TopCat.of B) s.1 (b s.1 s.2))) := by
  let e : (⨁ q, HT(TopCat.of B) q) ≃ₗ[ℂ] (⨁ q, HT(TopCat.of A) q) :=
    LinearEquiv.ofLinearMap (ordinaryCohomologyPullback ℂ f).toLinearMap
      (ordinaryCohomologyPullback ℂ g).toLinearMap
      (LinearMap.ext fun x => by
        change ordinaryCohomologyPullback ℂ f (ordinaryCohomologyPullback ℂ g x) = x
        rw [← ordinaryCohomologyPullback_comp, hgf, ordinaryCohomologyPullback_id])
      (LinearMap.ext fun x => by
        change ordinaryCohomologyPullback ℂ g (ordinaryCohomologyPullback ℂ f x) = x
        rw [← ordinaryCohomologyPullback_comp, hfg, ordinaryCohomologyPullback_id])
  refine ⟨((DFinsupp.basis b).map e).map (complexBettiToTauCeti _).symm, fun s => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.map_apply, DFinsupp.basis_apply]
  rfl

/-- The cohomology of a variety isomorphic to `Z` over the complex numbers has the pulled-back
basis. -/
theorem exists_basis_pullback_iso {Y Z : Over (Spec (CommRingCat.of ℂ))} (e : Y ≅ Z)
    {ι : ℕ → Type} (b : ∀ q, Module.Basis (ι q) ℂ (HT(TopCat.of (ComplexPoint Z)) q)) :
    ∃ C : Module.Basis (Σ q, ι q) ℂ
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y)) n),
      ∀ s, C s = (complexBettiToTauCeti (TopCat.of (ComplexPoint Y))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap e.hom)
          (DirectSum.of HT(TopCat.of (ComplexPoint Z)) s.1 (b s.1 s.2))) := by
  have key {U V : Over (Spec (CommRingCat.of ℂ))} (u : U ⟶ V) (v : V ⟶ U) (h : u ≫ v = 𝟙 U) :
      (Point.continuousMap v).comp (Point.continuousMap u) =
        ContinuousMap.id (ComplexPoint U) := by
    refine ContinuousMap.ext fun p => ?_
    change (p ≫ u) ≫ v = p
    rw [Category.assoc, h, Category.comp_id]
  exact exists_basis_pullback _ (Point.continuousMap e.inv) (key _ _ e.hom_inv_id)
    (key _ _ e.inv_hom_id) b

end HodgeAtoms
