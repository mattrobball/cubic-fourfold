module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulOverRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulOverLocal

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedAdjunction derivedPullbackComp
  derivedStructureSheaf pullback pullbackComp pullbackCongr pullbackId pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

local notation "D[" X ", " j "]" => DerivedCategory.singleFunctor (Scheme.Modules X) j

/-- Two affine opens through a point have a common affine open through that point. -/
private theorem exists_affine_common_restriction {P : Scheme.{u}} {A A₁ : CommRingCat.{u}}
    (a : Spec A ⟶ P) (a₁ : Spec A₁ ⟶ P) [IsOpenImmersion a] [IsOpenImmersion a₁] (p : P)
    (h : p ∈ Set.range a) (h₁ : p ∈ Set.range a₁) :
    ∃ (A' : CommRingCat.{u}) (w : Spec A' ⟶ P) (_ : IsOpenImmersion w) (z : Spec A'),
      w z = p ∧ ∃ (j : Spec A' ⟶ Spec A) (j₁ : Spec A' ⟶ Spec A₁), j ≫ a = w ∧ j₁ ≫ a₁ = w := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hpU, hUV⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open
    (show p ∈ ((a.opensRange ⊓ a₁.opensRange : P.Opens) : Set P) from ⟨h, h₁⟩)
    (a.opensRange ⊓ a₁.opensRange).2
  replace hU : IsAffineOpen U := hU
  have hr : Set.range hU.fromSpec = U := hU.range_fromSpec
  obtain ⟨z, hz⟩ : p ∈ Set.range hU.fromSpec := hr ▸ hpU
  have l : Set.range hU.fromSpec ⊆ Set.range a := hr ▸ fun x hx => (hUV hx).1
  have l₁ : Set.range hU.fromSpec ⊆ Set.range a₁ := hr ▸ fun x hx => (hUV hx).2
  exact ⟨_, hU.fromSpec, inferInstance, z, hz, IsOpenImmersion.lift a hU.fromSpec l,
    IsOpenImmersion.lift a₁ hU.fromSpec l₁, IsOpenImmersion.lift_fac _ _ _,
    IsOpenImmersion.lift_fac _ _ _⟩

/-- Change of charts: if the Koszul condition holds on regular charts that cover the curve, it holds
on every regular chart. -/
theorem IsNodalKoszulChart.of_cover
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (κ : R[i].obj ((D[C, -1]).obj (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f))) ⟶
      (D[Proj (homogeneousSubmodule R M), -((c + 1 : ℕ) : ℤ)]).obj
        (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ))))
    (h : ∀ x : C, ∃
        (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ Proj (homogeneousSubmodule R M))
        (_ : IsOpenImmersion a)
        (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
        (_ : Flat k) (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
        (eI : (pullback a).obj i.ker.sheaf
          ≅ tilde (ModuleCat.of A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
        (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
        (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
          (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A)),
        RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r) ∧
        IsOrderedConormalDeterminant i r a k sq eI eE ∧
        IsNodalKoszulChart c b f i hi hr hs rank κ A r a k sq eE t ∧
        ∃ y, k y = x)
    (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ Proj (homogeneousSubmodule R M))
    [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    [Flat k] (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (eI : (pullback a).obj i.ker.sheaf
      ≅ tilde (ModuleCat.of A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A))
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (hord : IsOrderedConormalDeterminant i r a k sq eI eE) :
    IsNodalKoszulChart c b f i hi hr hs rank κ A r a k sq eE t := by
  refine IsNodalKoszulChart.of_local c b f i hi hr hs rank κ a r k sq eI eE t hreg hord ?_
  intro y
  obtain ⟨A₁, r₁, a₁, ha₁, k₁, hk₁, sq₁, eI₁, eE₁, t₁, hreg₁, hord₁, hκ₁, y₁, hy₁⟩ := h (k y)
  have hq : i (k y) = a (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) y) := by
    rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
  have hq₁ : i (k y) = a₁ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) y₁) := by
    rw [← hy₁, ← Scheme.Hom.comp_apply, sq₁.w, Scheme.Hom.comp_apply]
  obtain ⟨A', w, hw, z, hz, j, j₁, hj, hj₁⟩ := exists_affine_common_restriction a a₁
    (i (k y)) ⟨_, hq.symm⟩ ⟨_, hq₁.symm⟩
  have hoj : IsOpenImmersion j := by
    have : IsOpenImmersion (j ≫ a) := hj ▸ hw
    exact IsOpenImmersion.of_comp j a
  have hoj₁ : IsOpenImmersion j₁ := by
    have : IsOpenImmersion (j₁ ≫ a₁) := hj₁ ▸ hw
    exact IsOpenImmersion.of_comp j₁ a₁
  refine ⟨A', j, hoj, z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hj, hz]
  · have h₁ := IsNodalKoszulOver.restrict c b f i hi hr hs rank κ a₁
      (IsNodalKoszulOver.of_chart c b f i hi hr hs rank κ a₁ r₁ k₁ sq₁ eI₁ eE₁ t₁ hreg₁ hord₁ hκ₁) j₁
    have e : j₁ ≫ a₁ = j ≫ a := hj₁.trans hj.symm
    simpa only [e] using h₁

end HodgeAtoms
