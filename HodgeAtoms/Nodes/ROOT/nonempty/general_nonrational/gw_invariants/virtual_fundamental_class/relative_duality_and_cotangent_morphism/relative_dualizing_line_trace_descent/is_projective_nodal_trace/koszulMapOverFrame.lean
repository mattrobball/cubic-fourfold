module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulMapOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulMapOver.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.frameChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.frameAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.matrix.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.frameChange.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedPushforwardBaseChange pullback pushforward)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "α[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "β[" f "]" => Scheme.Modules.rightDerivedPushforwardUnit f

local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n

/-- The Koszul condition for a map on an affine open does not depend on the regular sequence and the
ordered frame. -/
theorem IsNodalKoszulMapOver.frame
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R M)).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R M).base).homEquiv
          (Spec (CommRingCat.of R)).sheaf (Proj (homogeneousSubmodule R M)).sheaf).symm
            ⟨(projToSpec R M).c⟩).hom)) : (Proj (homogeneousSubmodule R M)).Modules))).IsQuasicoherent)
    {A : CommRingCat.{u}} (a : Spec A ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
    (τ : L[a].obj (R[i].obj ((D[C, -1]).obj (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)))) ⟶
      L[a].obj ((D[Proj (homogeneousSubmodule R M), -1 - c]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ)))))
    (h : IsNodalKoszulMapOver c b f i hi hr hs rank hD a τ)
    (r : Fin c → A)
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
    IsSchemeAffineKoszulMap i (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f))
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ))) r a k sq
      (nodalKoszulFrame c b f i hi hr hs rank A r a k sq eE t hD) t τ := by
  obtain ⟨_, r₀, k₀, hfl, sq₀, eI₀, eE₀, t₀, -, hord₀, H⟩ :=
    (isNodalKoszulMapOver_iff ..).1 h
  have hJ := ideal_eq_of_isPullback _ _ sq₀ sq
  have hk := pullbackMap_heq _ _ hJ sq₀ sq
  obtain ⟨eE₁, hE⟩ := exists_frame_heq _ _ hJ hk _ eE₀
  obtain ⟨g, G, hg, hG, hdet⟩ := exists_matrix_of_mem r₀ r hJ.ge
  obtain ⟨y, ψ, hψ, hy, rfl⟩ := exists_scalar_frame t₀ t
  obtain ⟨hι, m₀, hm₀, h₀⟩ := hord₀.exists_maps i r₀ a _ hJ k₀ k hk sq₀ sq eI₀ eE₀ eE₁ hE
  obtain ⟨-, m, hm, h₁⟩ := hord.exists_maps i r a _ rfl k k HEq.rfl sq sq eI eE eE HEq.rfl
  have hE' := orderedFrame_matrix i r₀ r g hg a _ k sq eE₁ eE hι m₀ m hm₀ hm h₀ h₁
  have hb := isUnit_of_isIso_unitScalar _ _ (isIso_of_eq_comp_iso eE.symm eE₁.symm _ hE')
  obtain ⟨θ, hθ⟩ := exists_iso_smul (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
    (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    ((hy.map (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).mul hb)
  rw [← map_mul] at hθ
  refine (congrArg (fun z => IsSchemeAffineKoszulMap i _ _ r a k sq z _ τ)
    (nodalKoszulFrame_scale c b f i hi hr hs rank A r a k sq eE₁ eE t₀ hD y g.det ψ hψ hE' θ hθ)).mpr ?_
  rw [← hdet] at hθ
  exact H.frameChange i _ _ r₀ r hJ G hG hreg a k₀ k hk sq₀ sq _ _
    (nodalKoszulFrame_heq c b f i hi hr hs rank A r₀ r hJ a k₀ k hk sq₀ sq eE₀ eE₁ hE t₀ hD) t₀ y ψ hψ θ hθ τ

end HodgeAtoms
