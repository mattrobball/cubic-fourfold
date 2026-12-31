module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.def.iritani.master_borel_support_restrictions.ordinary_cohomology_pullback_of
import HodgeAtoms.Nodes.def.iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_base_change.compact_support_lift_complex
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
import TauCeti.Algebra.Category.ModuleCat.Injective.Semisimple
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Topology.ContinuousMap.CodRestrict
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory TopologicalSpace

namespace HodgeAtoms

/-- If a class annihilates all tests vanishing on a closed subset, its pullback
along every map missing that subset is zero. -/
theorem ordinaryCohomologyPullback_zero_of_annihilates
    {F : Type} [TopologicalSpace F] [T2Space F]
    (b : ℕ) [ChartedSpace (Fin b → ℝ) F] [CompactSpace F]
    (o : TauCeti.HomologicalOrientation F (Fin b → ℝ) b)
    (L : Set F) (hL : IsClosed L) (x : OrdinaryCohomologyRing F ℂ)
    (hx : ∀ y : OrdinaryCohomologyRing F ℂ,
      (∀ (Z : TopCat) (g : Z ⟶ TopCat.of F), (∀ z, g z ∈ L) →
        ordinaryCohomologyPullback ℂ g.hom y = 0) → x * y = 0)
    {X : TopCat} (f : X ⟶ TopCat.of F) (hf : ∀ z, f z ∉ L) :
    ordinaryCohomologyPullback ℂ f.hom x = 0 := by
  classical
  let V : Opens F := ⟨Lᶜ, hL.isOpen_compl⟩
  let j : C(V, F) := ⟨fun z => z.val, continuous_subtypeVal⟩
  let g : X ⟶ TopCat.of V := TopCat.ofHom (f.hom.codRestrict (V : Set F) hf)
  have he : g ≫ TopCat.ofHom j = f := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    exact ContinuousMap.coe_codRestrict_apply f.hom (V : Set F) hf z
  ext q
  rw [Stack.ordinaryCohomologyPullback_apply]
  rw [DirectSum.zero_apply]
  by_cases hq : q ≤ b
  case neg =>
    rw [cohomology_eq_zero_of_gt (K := ℂ) b (by omega) (x q), map_zero]
  apply (TopCat.singularKronecker_bijective X ℂ q).injective
  rw [TopCat.singularKronecker_naturality, map_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  let p := b - q
  have hp : p + q = b := Nat.sub_add_cancel hq
  have hp' : q + p = b := by omega
  obtain ⟨K, ξ, hξ, hv⟩ := exists_compactSupport_lift_duality_complex o
    (Module.finrank_fin_fun ℝ) j V.isOpen.isOpenEmbedding_subtypeVal q hq (homologyMap ℂ q g w)
  let H (r : ℕ) := ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
    (ModuleCat.of ℂ ℂ) r : Type)
  let y : OrdinaryCohomologyRing F ℂ := DirectSum.of H p ξ
  have hxy : x * y = 0 := by
    apply hx
    intro Z u hu
    let J := K.map (TopCat.ofHom j) (TopCat.ofHom j).hom.continuous
    let U : Opens (TopCat.of F) := ⟨(J : Set (TopCat.of F))ᶜ, J.isCompact.isClosed.isOpen_compl⟩
    have hm : ∀ z, u z ∈ (U : Set F) := by
      rintro z ⟨v, _, hvz⟩
      apply v.property
      change (TopCat.ofHom j) v ∈ L
      rw [hvz]
      exact hu z
    let r : Z ⟶ (Opens.toTopCat (TopCat.of F)).obj U := TopCat.ofHom (u.hom.codRestrict (U : Set F) hm)
    have hur : r ≫ Opens.inclusion' U = u := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro z
      exact ContinuousMap.coe_codRestrict_apply u.hom (U : Set F) hm z
    have hz := hv U (disjoint_compl_left)
    have h0 : TopCat.singularCohomologyMap u p ξ = 0 := by
      have hz' : TopCat.singularCohomologyMap U.inclusion' p ξ = 0 := hz
      rw [← hur, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply, hz', map_zero]
    unfold y
    rw [masterBorelSupportGysin_ordinaryCohomologyPullback_of]
    change DirectSum.of (fun k => (Z.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) k : Type)) p (TopCat.singularCohomologyMap u p ξ) = _
    rw [h0, map_zero]
  let μ := o.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℂ
  have hcap : (TopCat.of F).singularCapLinearMap ℂ hp μ ξ = homologyMap ℂ q f w := by
    rw [TopCat.singularCapLinearMap_apply, unitors_equal]
    refine hξ.trans ?_
    rw [← LinearMap.comp_apply, ← homologyMap_comp, he]
  have hmul (z : OrdinaryCohomologyRing F ℂ) :
      (z * y) b = (TopCat.of F).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (λ_ (ModuleCat.of ℂ ℂ)).hom q p b hp' (z q) ξ := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add z z' h h' => simp only [add_mul, DirectSum.add_apply, h, h', map_add] <;> rfl
    | of k a =>
      unfold y
      by_cases hk : k = q
      · subst k
        rw [ordinaryCohomologyRing_of_mul_of F hp', DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [ordinaryCohomologyRing_of_mul_of F rfl, DirectSum.of_eq_of_ne (k+p) b _ (by omega),
          DirectSum.of_eq_of_ne k q _ (Ne.symm hk), map_zero]
        rfl
  have hcup := hmul x
  rw [hxy] at hcup
  have hzero : (TopCat.of F).singularCupPairing ℂ hp' μ (x q) ξ = 0 := by
    rw [TopCat.singularCupPairing_apply]
    change ((TopCat.of F).singularKronecker ℂ b
      ((TopCat.of F).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
        q p b hp' (x q) ξ)).hom μ = 0
    rw [← hcup, DirectSum.zero_apply, map_zero]
    rfl
  have hrev := (TopCat.of F).singularCupPairing_gradedComm ℂ hp' hp μ (x q) ξ
  rw [hzero, mul_zero, TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap,
    hcap] at hrev
  exact hrev

end HodgeAtoms
