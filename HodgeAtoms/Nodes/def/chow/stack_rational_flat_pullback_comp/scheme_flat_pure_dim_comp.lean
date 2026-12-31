module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import HodgeAtoms.Nodes.«def».chow.flat_pullback_fibre_dimension
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.Topology.KrullDimension.Basic

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Topology

namespace HodgeAtoms.Stack

universe u

/-- Scheme-level flatness and pure relative dimension under composition and étale surjective
descent: if `c₁ : C ⟶ U` and `c₂ : C ⟶ W` are étale surjective with `c₁ ≫ u = c₂ ≫ w ≫ v`,
then flatness of `w` and `v` implies flatness of `u`, and for locally finite-type morphisms,
pure relative dimensions `r` and `s` of `w` and `v` yield pure relative dimension `s + r` of `u`. -/
@[blueprint "stack_rational_flat_pullback_comp.scheme_flat_pure_dim_comp"]
theorem scheme_flat_and_pure_rel_dim_of_etale_cover
    {C U W V T : Scheme.{u}}
    (c₁ : C ⟶ U) (c₂ : C ⟶ W) (u : U ⟶ T) (w : W ⟶ V) (v : V ⟶ T)
    [Etale c₁] [Surjective c₁] [Etale c₂] [Surjective c₂]
    (hcomm : c₁ ≫ u = c₂ ≫ w ≫ v)
    (hwFlat : Flat w) (hvFlat : Flat v) :
    Flat u ∧
      (∀ (r s : ℕ), LocallyOfFiniteType u → LocallyOfFiniteType w → LocallyOfFiniteType v →
        PureRelativeDimension r w → PureRelativeDimension s v →
        PureRelativeDimension (s + r) u) := by
  have hcompFlat : Flat (c₁ ≫ u) := by
    rw [hcomm]
    exact inferInstance
  have huFlat : Flat u := by
    apply Flat.of_stalkMap
    intro x
    obtain ⟨y, rfl⟩ := (‹Surjective c₁›).surj x
    exact Scheme.Hom.flat_stalkMap_of_comp c₁ u y
      (Flat.stalkMap c₁ y) (Flat.stalkMap (c₁ ≫ u) y)
  refine ⟨huFlat, fun r s huLFT hwLFT hvLFT hwr hvs => ?_⟩
  have generic_minimal : ∀ {X : Scheme.{u}} {Z : Set X}
      (hZ : Z ∈ irreducibleComponents X) (x : X),
      IsGenericPoint x Z → ∀ x' : X, x' ⤳ x → x' = x := by
    intro X Z hZ x hx x' hx'
    have hsub : Z ⊆ closure ({x'} : Set X) := by
      rw [← hx]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx'.mem_closure) isClosed_closure
    have heq : closure ({x'} : Set X) = Z :=
      (hZ.eq_of_le isIrreducible_singleton.closure hsub).symm
    have hx'_gen : IsGenericPoint x' Z := heq
    exact hx'_gen.eq hx
  have pure_comp : ∀ {A B S : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ S) (a b : ℕ),
      Flat f → LocallyOfFiniteType f → LocallyOfFiniteType g →
      PureRelativeDimension a f → PureRelativeDimension b g →
      PureRelativeDimension (b + a) (f ≫ g) := by
    intro A B S f g a b _ _ _ _ _
    have hle : RelativeDimensionLE (b + a) (f ≫ g) := by
      rw [add_comm]
      exact RelativeDimensionLE.comp f g
    refine (pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber
      (f ≫ g)).mpr ⟨hle, fun t => ?_⟩
    let K := S.residueField t
    let B_t : Scheme.{u} := g.fiber t
    let P : Scheme.{u} := Limits.pullback f (g.fiberι t)
    let f_t : P ⟶ B_t := Limits.pullback.snd f (g.fiberι t)
    have hIso : P ≅ (f ≫ g).fiber t :=
      pullbackRightPullbackFstIso g (S.fromSpecResidueField t) f
    suffices hP : IsPureDimensional (b + a) P by
      exact hP.homeomorph hIso.hom.homeomorph
    let : B_t.Over (Spec K) := g.fiberOverSpecResidueField t
    have : LocallyOfFiniteType (B_t ↘ Spec K) :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd g (S.fromSpecResidueField t)))
    let : P.Over (Spec K) := ⟨f_t ≫ (B_t ↘ Spec K)⟩
    have : f_t.IsOver (Spec K) := ⟨rfl⟩
    have : LocallyOfFiniteType f_t := inferInstance
    have : LocallyOfFiniteType (P ↘ Spec K) :=
      inferInstanceAs (LocallyOfFiniteType (f_t ≫ (B_t ↘ Spec K)))
    have : Flat f_t := inferInstance
    have : PureRelativeDimension a f_t := PureRelativeDimension.pullback_snd f (g.fiberι t)
    have hBt_pure : IsPureDimensional b B_t := PureRelativeDimension.isPureDimensional_fiber g t
    rw [isPureDimensional_iff]
    intro Z hZ
    have hZ_closed : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
    let x : P := hZ.1.genericPoint
    have hx_gen : IsGenericPoint x Z := hZ.1.isGenericPoint_genericPoint hZ_closed
    have hx_min : ∀ x' : P, x' ⤳ x → x' = x := generic_minimal hZ x hx_gen
    have hheight : Order.height x = Order.height (f_t x) + a :=
      HodgeAtoms.Chow.height_eq_height_add_of_maximal_in_fiber K f_t a x
        (fun x' _ hx' => hx_min x' hx')
    have hfx_comp : closure ({f_t x} : Set B_t) ∈ irreducibleComponents B_t := by
      obtain ⟨W', hW', hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
        (closure ({f_t x} : Set B_t)) isIrreducible_singleton.closure
      have hW'_closed : IsClosed W' := isClosed_of_mem_irreducibleComponents W' hW'
      let y : B_t := hW'.1.genericPoint
      have hy_gen : IsGenericPoint y W' := hW'.1.isGenericPoint_genericPoint hW'_closed
      have hy_spec : y ⤳ f_t x :=
        hy_gen.specializes (hsub (subset_closure (Set.mem_singleton _)))
      obtain ⟨x', hx'x, hfx'⟩ := (Flat.generalizingMap f_t) hy_spec
      have hx'_eq : x' = x := hx_min x' hx'x
      have hy_eq : y = f_t x := hfx'.symm.trans (congrArg f_t hx'_eq)
      have hW'_eq : closure ({f_t x} : Set B_t) = W' := by
        rw [← hy_eq]
        exact hy_gen
      rw [hW'_eq]
      exact hW'
    have hfx_dim : topologicalKrullDim (closure ({f_t x} : Set B_t)) = (b : WithBot ℕ∞) :=
      isPureDimensional_iff.mp hBt_pure _ hfx_comp
    have hfx_height : (Order.height (f_t x) : WithBot ℕ∞) = (b : WithBot ℕ∞) :=
      (TauCeti.height_eq_topologicalKrullDim_closure_singleton (f_t x)).trans hfx_dim
    have hfx_height' : Order.height (f_t x) = (b : ℕ∞) := by
      exact_mod_cast hfx_height
    have hx_dim : topologicalKrullDim Z = (Order.height x : WithBot ℕ∞) := by
      rw [← hx_gen]
      exact (TauCeti.height_eq_topologicalKrullDim_closure_singleton x).symm
    rw [hx_dim, hheight, hfx_height']
    norm_cast
  have pure_etale_descent : ∀ {A B S : Scheme.{u}} (c : A ⟶ B) (f : B ⟶ S) (d : ℕ),
      Etale c → Surjective c → LocallyOfFiniteType f →
      PureRelativeDimension d (c ≫ f) → PureRelativeDimension d f := by
    intro A B S c f d _ _ _ _
    have hle : RelativeDimensionLE d f := by
      refine ⟨fun t => ?_⟩
      let P : Scheme.{u} := Limits.pullback c (f.fiberι t)
      let c_t : P ⟶ f.fiber t := Limits.pullback.snd c (f.fiberι t)
      have hIso : P ≅ (c ≫ f).fiber t :=
        pullbackRightPullbackFstIso f (S.fromSpecResidueField t) c
      have : Flat c_t := inferInstance
      have : Surjective c_t := inferInstance
      have : LocallyQuasiFinite c_t := inferInstance
      have hdim_eq : topologicalKrullDim P = topologicalKrullDim (f.fiber t) :=
        c_t.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite
      have hdim_iso : topologicalKrullDim P = topologicalKrullDim ((c ≫ f).fiber t) :=
        hIso.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
      rw [← hdim_eq, hdim_iso]
      exact RelativeDimensionLE.topologicalKrullDim_fiber_le (f := c ≫ f) t
    refine (pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber f).mpr
      ⟨hle, fun t => ?_⟩
    let K := S.residueField t
    let B_t : Scheme.{u} := f.fiber t
    let P : Scheme.{u} := Limits.pullback c (f.fiberι t)
    let c_t : P ⟶ B_t := Limits.pullback.snd c (f.fiberι t)
    have hIso : P ≅ (c ≫ f).fiber t :=
      pullbackRightPullbackFstIso f (S.fromSpecResidueField t) c
    have hP_pure : IsPureDimensional d P :=
      (PureRelativeDimension.isPureDimensional_fiber (c ≫ f) t).homeomorph hIso.symm.hom.homeomorph
    let : B_t.Over (Spec K) := f.fiberOverSpecResidueField t
    have : LocallyOfFiniteType (B_t ↘ Spec K) :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (S.fromSpecResidueField t)))
    let : P.Over (Spec K) := ⟨c_t ≫ (B_t ↘ Spec K)⟩
    have : c_t.IsOver (Spec K) := ⟨rfl⟩
    have : Etale c_t := inferInstance
    have : Surjective c_t := inferInstance
    have : LocallyQuasiFinite c_t := inferInstance
    have : LocallyOfFiniteType (P ↘ Spec K) :=
      inferInstanceAs (LocallyOfFiniteType (c_t ≫ (B_t ↘ Spec K)))
    have : PureRelativeDimension 0 c_t := PureRelativeDimension.of_locallyQuasiFinite c_t
    rw [isPureDimensional_iff]
    intro Z hZ
    have hZ_closed : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
    let y : B_t := hZ.1.genericPoint
    have hy_gen : IsGenericPoint y Z := hZ.1.isGenericPoint_genericPoint hZ_closed
    have hy_min : ∀ y' : B_t, y' ⤳ y → y' = y := generic_minimal hZ y hy_gen
    obtain ⟨x, hx⟩ := (‹Surjective c_t›).surj y
    have hx_min : ∀ x' : P, x' ⤳ x → x' = x := by
      intro x' hx'
      have hcy : c_t x' = c_t x := by
        rw [hx]
        exact hy_min (c_t x') (hx ▸ hx'.map c_t.continuous)
      have hdisc : DiscreteTopology (c_t ⁻¹' {c_t x}) :=
        isDiscrete_iff_discreteTopology.mp (c_t.isDiscrete_preimage_singleton (c_t x))
      have hspec_sub : (⟨x', hcy⟩ : c_t ⁻¹' {c_t x}) ⤳ ⟨x, rfl⟩ :=
        Topology.IsInducing.subtypeVal.specializes_iff.mp hx'
      have hsub_eq : (⟨x', hcy⟩ : c_t ⁻¹' {c_t x}) = ⟨x, rfl⟩ :=
        specializes_iff_eq.mp hspec_sub
      exact congrArg Subtype.val hsub_eq
    have hx_comp : closure ({x} : Set P) ∈ irreducibleComponents P := by
      obtain ⟨W', hW', hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
        (closure ({x} : Set P)) isIrreducible_singleton.closure
      have hW'_closed : IsClosed W' := isClosed_of_mem_irreducibleComponents W' hW'
      let x₀ : P := hW'.1.genericPoint
      have hx₀_gen : IsGenericPoint x₀ W' := hW'.1.isGenericPoint_genericPoint hW'_closed
      have hx₀_spec : x₀ ⤳ x :=
        hx₀_gen.specializes (hsub (subset_closure (Set.mem_singleton _)))
      have hx₀_eq : x₀ = x := hx_min x₀ hx₀_spec
      have hW'_eq : closure ({x} : Set P) = W' := by
        rw [← hx₀_eq]
        exact hx₀_gen
      rw [hW'_eq]
      exact hW'
    have hheight : Order.height x = Order.height (c_t x) + 0 :=
      HodgeAtoms.Chow.height_eq_height_add_of_maximal_in_fiber K c_t 0 x
        (fun x' _ hx' => hx_min x' hx')
    rw [add_zero, hx] at hheight
    have hx_dim : topologicalKrullDim (closure ({x} : Set P)) = (d : WithBot ℕ∞) :=
      isPureDimensional_iff.mp hP_pure _ hx_comp
    have hy_dim : topologicalKrullDim Z = (Order.height y : WithBot ℕ∞) := by
      rw [← hy_gen]
      exact (TauCeti.height_eq_topologicalKrullDim_closure_singleton y).symm
    rw [hy_dim, ← hheight, TauCeti.height_eq_topologicalKrullDim_closure_singleton x, hx_dim]
  have hwv : PureRelativeDimension (s + r) (w ≫ v) :=
    pure_comp w v r s hwFlat hwLFT hvLFT hwr hvs
  have hc₂wv : PureRelativeDimension ((s + r) + 0) (c₂ ≫ (w ≫ v)) :=
    pure_comp c₂ (w ≫ v) 0 (s + r) inferInstance inferInstance inferInstance
      (PureRelativeDimension.of_locallyQuasiFinite c₂) hwv
  have hc₁u : PureRelativeDimension (s + r) (c₁ ≫ u) := by
    rw [hcomm]
    simpa [add_zero] using hc₂wv
  exact pure_etale_descent c₁ u (s + r) inferInstance inferInstance huLFT hc₁u

end HodgeAtoms.Stack
