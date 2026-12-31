module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.simple_pole_equation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.simple_pole_ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.branch_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.branch_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart.exists_at_node
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Etale

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped KaehlerDifferential

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- At a point `y` of `N` over a node of `D`, a basis section of `ω` near the node, read as a
differential `r db` with `db` a basis differential at `y`, has a simple pole: `ord_y r = -1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.order_at_branch"]
theorem ord_eq_neg_one_at_branch {K : Type u} [Field K] [IsAlgClosed K] {D N : Scheme.{u}}
    (ρ : D ⟶ Spec (CommRingCat.of K)) [PrestableFamily ρ] {ω : D.Modules}
    (Φ : DualizingDifferentialSystem ρ ω) (ν : N ⟶ D)
    [IsOpenImmersion ((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν)] [IsIntegral N] [IsLocallyNoetherian N]
    [N.Over (Spec (CommRingCat.of K))] (hN : ν ≫ ρ = N ↘ Spec (CommRingCat.of K))
    [Smooth (ν ≫ ρ)] (y : N) [IsDiscreteValuationRing (N.presheaf.stalk y)]
    (hy : ν y ∉ ρ.smoothLocus) (U₀ : D.Opens)
    (t₀ : SheafOfModules.free (R := D.ringCatSheaf.over U₀) PUnit ≅ ω.over U₀)
    (hyU : ν y ∈ U₀) (V : N.Opens) (hyV : y ∈ V) (b : Γ(N, V))
    (hb : ∀ x : Ω[N.presheaf.stalk y⁄K], ∃ a : N.presheaf.stalk y,
      x = a • KaehlerDifferential.D K (N.presheaf.stalk y) (N.presheaf.germ V y hyV b))
    (W : N.Opens) [Nonempty W] (i : W ⟶ V) (hWs : W ≤ ν ⁻¹ᵁ ρ.smoothLocus)
    (hWU : W ≤ ν ⁻¹ᵁ U₀) (r : Γ(N, W))
    (he : ∀ x : (ν ⁻¹ᵁ ρ.smoothLocus).toScheme,
      ((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν) x ∈ ρ.smoothLocus)
    (hr : (Φ.iso ((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν) he).hom.app ((ν ⁻¹ᵁ ρ.smoothLocus).ι ⁻¹ᵁ W)
        (((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν).pullbackSectionsLE ω U₀
          ((ν ⁻¹ᵁ ρ.smoothLocus).ι ⁻¹ᵁ W) (fun _ hx => hWU hx)
          (trivializationGenerator ω t₀)) =
      (ν ⁻¹ᵁ ρ.smoothLocus).ι.app W r •
        (schemeDifferentialPair (((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν) ≫ ρ)).2.d
          ((ν ⁻¹ᵁ ρ.smoothLocus).ι.app W (N.presheaf.map i.op b))) :
    N.ord (N.germToFunctionField W r) y = -1 := by
  obtain ⟨A, w, hw, hcoord⟩ := exists_splitNodeChart ρ hy
  obtain ⟨Z, _, p, _, q, z, hpq, rfl, rfl, hgen, hopen⟩ :=
    exists_integral_etale_branch_chart ρ ν ρ.smoothLocus A.toCurve y w hw.symm
  letI : Z.Over (Spec (CommRingCat.of K)) := ⟨p ≫ ν ≫ ρ⟩
  have hZ : p ≫ ν ≫ ρ = Z ↘ Spec (CommRingCat.of K) := rfl
  let O := N.presheaf.stalk (p z)
  let S := Z.presheaf.stalk z
  let F := N.functionField
  let L := Z.functionField
  have hξW : genericPoint N ∈ W := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W
  have hζW : genericPoint Z ∈ p ⁻¹ᵁ W := by
    change p (genericPoint Z) ∈ W
    rw [hgen]
    exact hξW
  -- the local ring at `z` is an unramified extension of the one at `y`
  letI : Algebra O S := (p.stalkMap z).hom.toAlgebra
  have halg : ∀ a : O, algebraMap O S a = p.stalkMap z a := fun _ => rfl
  have hloc : IsLocalHom (algebraMap O S) := p.isLocalHom_stalkMap_toAlgebra z
  have hess : Algebra.EssFiniteType O S := p.essFiniteType_stalkMap_toAlgebra z
  have hunr : Algebra.FormallyUnramified O S := p.formallyUnramified_stalkMap_toAlgebra z
  have hflat : Module.Flat O S := Flat.stalkMap p z
  have hnoeth : IsNoetherianRing S :=
    (p.isNoetherianRing_stalk_iff_of_flat_of_locallyOfFiniteType z).mp inferInstance
  have hdvr : IsDiscreteValuationRing S :=
    TauCeti.IsDiscreteValuationRing.of_flat_of_map_maximalIdeal_eq (R := O)
      (p.map_maximalIdeal_stalkMap_of_formallyUnramified z)
  have hne : q (genericPoint Z) ≠ q z := by
    intro h
    apply hy
    have h' : ν (p z) = ν (p (genericPoint Z)) := by
      change (p ≫ ν) z = (p ≫ ν) (genericPoint Z)
      rw [hpq]
      change A.toCurve (q z) = A.toCurve (q (genericPoint Z))
      rw [h]
    rw [h', hgen]
    exact hWs hξW
  have hGne : Nonempty (p ⁻¹ᵁ (ν ⁻¹ᵁ ρ.smoothLocus) : Z.Opens) := ⟨⟨_, hWs hζW⟩⟩
  have hqK : q ≫ A.toCurve ≫ ρ = Z ↘ Spec (CommRingCat.of K) := by
    rw [← hZ, ← Category.assoc, ← hpq, Category.assoc]
  obtain ⟨j, u, hu, hirr, hdu⟩ := exists_branch_coordinate ρ A q hqK z hcoord hne
    (p ⁻¹ᵁ (ν ⁻¹ᵁ ρ.smoothLocus))
  let x : Γ(Z, ⊤) := q.appTop ((Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).inv
    (A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X j))))
  have hinj : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have hZg : ∀ (U : Z.Opens) (hzU : z ∈ U) (hζU : genericPoint Z ∈ U) (a : Γ(Z, U)),
      algebraMap S L (Z.presheaf.germ U z hzU a) = Z.presheaf.germ U (genericPoint Z) hζU a := by
    intro U hzU hζU a
    have : Nonempty U := ⟨⟨z, hzU⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField Z hzU a
  have hux : algebraMap S L u = Z.presheaf.germ ⊤ (genericPoint Z) trivial x := by
    rw [hu]
    exact hZg ⊤ trivial trivial _
  have hx0 : Z.presheaf.germ ⊤ (genericPoint Z) trivial x ≠ 0 := by
    rw [← hux]
    exact (map_ne_zero_iff _ hinj).mpr hirr.ne_zero
  obtain ⟨c, hc, heq⟩ := exists_unit_simple_pole_equation ρ Φ ν A p q hpq hZ z U₀ t₀ hyU W hWs hWU
    hζW (N.presheaf.map i.op b) r he hr j x rfl hx0
  -- the inclusion of function fields
  let ι : F →+* L :=
    (N.presheaf.stalkSpecializes (specializes_of_eq hgen) ≫ p.stalkMap (genericPoint Z)).hom
  have hιg : ∀ (U : N.Opens) (hU : genericPoint Z ∈ p ⁻¹ᵁ U) (hU' : genericPoint N ∈ U)
      (a : Γ(N, U)), ι (N.presheaf.germ U (genericPoint N) hU' a) =
        Z.presheaf.germ (p ⁻¹ᵁ U) (genericPoint Z) hU (p.app U a) := by
    intro U hU hU' a
    change p.stalkMap (genericPoint Z) (N.presheaf.stalkSpecializes (specializes_of_eq hgen)
      (N.presheaf.germ U (genericPoint N) hU' a)) = _
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply, Scheme.Hom.germ_stalkMap_apply]
  have hι : ∀ a : O, ι (algebraMap O F a) = algebraMap S L (algebraMap O S a) := by
    intro a
    obtain ⟨U, hU, a, rfl⟩ := N.presheaf.exists_germ_eq a
    have : Nonempty U := ⟨⟨_, hU⟩⟩
    have hξU : genericPoint N ∈ U := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U
    have hζU : genericPoint Z ∈ p ⁻¹ᵁ U := by
      change p (genericPoint Z) ∈ U
      rw [hgen]
      exact hξU
    rw [Scheme.algebraMap_germ_eq_germToFunctionField N hU a, halg, Scheme.Hom.germ_stalkMap_apply,
      hZg (p ⁻¹ᵁ U) hU hζU]
    exact hιg U hζU hξU a
  have htower : IsScalarTower K O S := IsScalarTower.of_algebraMap_eq fun k => by
    rw [halg, Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.algebraMap_stalk_eq_baseRingToStalk,
      Scheme.baseRingToStalk_apply, Scheme.baseRingToStalk_apply,
      Scheme.Modules.baseRingToGlobalSections_apply, Scheme.Modules.baseRingToGlobalSections_apply,
      Scheme.Hom.germ_stalkMap_apply, ← hZ, ← hN]
    rfl
  have hessL : Algebra.EssFiniteType K L := by
    have : LocallyOfFiniteType (Z ↘ Spec (CommRingCat.of K)) := by
      rw [← hZ]
      infer_instance
    infer_instance
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hVW : genericPoint Z ∈ p ⁻¹ᵁ V := i.le hζW
  have hbL : algebraMap S L (algebraMap O S (N.presheaf.germ V (p z) hyV b)) =
      Z.presheaf.germ (p ⁻¹ᵁ W) (genericPoint Z) hζW (p.app W (N.presheaf.map i.op b)) := by
    rw [← hι, ← hιg W hζW hξW, TopCat.Presheaf.germ_res_apply]
    have : Nonempty V := ⟨⟨_, hyV⟩⟩
    exact congrArg ι (Scheme.algebraMap_germ_eq_germToFunctionField N hyV b)
  obtain ⟨v, hv⟩ := exists_unit_eq_mul_uniformizer_of_simple_pole (K := K) (O := O) (S := S)
    (F := F) (L := L) ι hι
    (KaehlerDifferential.D K O (N.presheaf.germ V (p z) hyV b)) hb u hirr hdu
    (N.germToFunctionField W r) c hc (by
      rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, hbL, hux]
      have h : ι (N.germToFunctionField W r) =
          Z.presheaf.germ (p ⁻¹ᵁ W) (genericPoint Z) hζW (p.app W r) := hιg W hζW hξW r
      rw [h]
      exact heq) hϖ
  have hϖF : algebraMap O F ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hϖ.ne_zero
  have hvF : algebraMap O F v ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr v.ne_zero
  have hr0 : N.germToFunctionField W r ≠ 0 := by
    intro h
    rw [h, zero_mul] at hv
    exact hvF hv.symm
  have hord : N.ord (algebraMap O F v) (p z) = 0 := by
    have h1 : 0 ≤ N.ord (algebraMap O F v) (p z) := Scheme.ord_algebraMap_nonneg v.ne_zero
    have h2 : ¬ 1 ≤ N.ord (algebraMap O F v) (p z) := by
      rw [← Scheme.mem_maximalIdeal_iff_one_le_ord v.ne_zero, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, not_not]
      exact v.isUnit
    omega
  have h := congrArg (fun f => N.ord f (p z)) hv
  dsimp only at h
  rw [Scheme.ord_mul hr0 hϖF, Scheme.ord_algebraMap_irreducible hϖ, hord] at h
  omega

end HodgeAtoms
