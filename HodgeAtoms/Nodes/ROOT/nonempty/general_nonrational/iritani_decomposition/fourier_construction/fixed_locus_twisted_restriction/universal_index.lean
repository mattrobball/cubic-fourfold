module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_comparison
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nodal_dual_pullback
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.trace_pair_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_obstruction_amplitude_of_universal_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}

/-- **Direct image of a pullback, across a fibrewise equivalence.** For a fibrewise
equivalence `θ : U₁ ⟶ U₂` of Deligne–Mumford stacks that matches projections `π₁`, `π₂` to
`M` and maps `F₁`, `F₂` to `X` up to invertible 2-cells, the derived direct images along
`π₁` and `π₂` of the pullbacks of a complex on `X` along `F₁` and `F₂` are isomorphic. -/
theorem bigJFixed_index_fiberwise {U₁ U₂ M X : StackInGroupoids.{0}}
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂) (hM : IsDeligneMumford M)
    (hX : IsDeligneMumford X)
    (π₁ : StackInGroupoids.Hom U₁ M) (π₂ : StackInGroupoids.Hom U₂ M)
    (F₁ : StackInGroupoids.Hom U₁ X) (F₂ : StackInGroupoids.Hom U₂ X)
    (θ : StackInGroupoids.Hom U₁ U₂) (hθ : θ.IsFiberwiseEquiv)
    (cπ : Cell(U₁, M; θ.vcomp π₂, π₁)) (cF : Cell(U₁, X; θ.vcomp F₂, F₁)) (K : D[X]) :
    Nonempty ((R*(π₁,hM,hU₁)).obj ((dmStackDerivedPullback F₁ hX hU₁).obj K) ≅
      (R*(π₂,hM,hU₂)).obj ((dmStackDerivedPullback F₂ hX hU₂).obj K)) := by
  let e1 := dmEtaleDerivedTwoMorphism hX hU₁ cF.symm
  let e2 := dmDerivedPullbackCompIso F₂ θ hX hU₂ hU₁
  let e3 := directImage_derivedPullback_of_fiberwiseEquiv_hom hU₁ hU₂ hM π₁ π₂ θ
    (fun T => (StackInGroupoids.Hom.isFiberwiseEquiv_iff θ).mp hθ T.as.unop) ⟨cπ⟩
  exact ⟨(R*(π₁,hM,hU₁)).mapIso (e1.app K ≪≫ e2.app K) ≪≫
    e3.app ((dmStackDerivedPullback F₂ hX hU₂).obj K)⟩

/-- **The index complex does not depend on the universal curve.** The derived direct image
of the pullback of a complex on `Y` along the universal map is the same, up to isomorphism,
for the curve of a prestable theory and for any universal curve of the stable maps. -/
theorem bigJFixed_universal_index (P : PrestableTheory Y n β) (U : StableMapUniversalCurve Y n β)
    (hM : IsDeligneMumford M(Y,n,β).X) (K : D[schemeStack Y.scheme]) :
    Nonempty ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj K) ≅
      (R*(U.proj,hM,U.isDeligneMumford)).obj
        ((dmStackDerivedPullback U.f (SDM Y.scheme) U.isDeligneMumford).obj K)) := by
  obtain ⟨Φ, hΦ, ⟨cπ⟩, ⟨cF⟩⟩ := universalLiftFiberwiseEquivBoth Y n β P.p P.q P.theory.h
    P.theory.F P.theory.valid.1 U.p U.q U.h U.f U.isLift
  exact bigJFixed_index_fiberwise P.theory.hU U.isDeligneMumford hM (SDM Y.scheme)
    fst(P.p,P.q) U.proj P.theory.F U.f Φ hΦ cπ cF K

/-- **The dual of the pulled back index complex, for either universal curve.** For a vector
bundle `K` on `Y` and two isomorphic maps `x`, `γ` to the stable maps, the dual of the
pullback along `x` of the index complex of a prestable theory is the pullback along `γ` of
the dual of the index complex of any universal curve. -/
theorem bigJFixed_universal_weight (P : PrestableTheory Y n β)
    (U : StableMapUniversalCurve Y n β) (hM : IsDeligneMumford M(Y,n,β).X)
    {K : D[schemeStack Y.scheme]} (hK : IsBundleComplex K)
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (x γ : StackInGroupoids.Hom Q M(Y,n,β).X) (c : Cell(Q, M(Y,n,β).X; x, γ)) :
    Nonempty (complexDual ((dmStackDerivedPullback x P.theory.hM hQ).obj
        ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
          ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj K))) ≅
      (dmStackDerivedPullback γ hM hQ).obj (complexDual
        ((R*(U.proj,hM,U.isDeligneMumford)).obj
          ((dmStackDerivedPullback U.f (SDM Y.scheme) U.isDeligneMumford).obj K)))) := by
  obtain ⟨j⟩ := bigJFixed_universal_index P U hM K
  have i1 := bigJFixed_nodal_dualPullback P.theory.hM P.theory.hU hQ (bigJFixed_universal_nodal P)
    P.theory.F x hK
  let e1 := asIso (dualPullback P.theory.hM hQ x
    ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
      ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj K)))
  let e2 := dmEtaleDerivedTwoMorphism hM hQ c
  let e3 : complexDual ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj K)) ≅
      complexDual ((R*(U.proj,hM,U.isDeligneMumford)).obj
        ((dmStackDerivedPullback U.f (SDM Y.scheme) U.isDeligneMumford).obj K)) :=
    ⟨complexDualMap j.inv, complexDualMap j.hom,
      by rw [← complexDualMap_comp, j.hom_inv_id, complexDualMap_id],
      by rw [← complexDualMap_comp, j.inv_hom_id, complexDualMap_id]⟩
  exact ⟨e1.symm ≪≫ e2.app _ ≪≫ (dmStackDerivedPullback γ hM hQ).mapIso e3⟩

end HodgeAtoms.Stack
