module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.universal_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.index_spectral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_zero
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans ZeroObject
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
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "single[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

/-- **A centre weight that is present.** For a vector bundle `V` on the fixed locus `F` that is
a spectral summand of an operator `b` on `K` at the weight `χ`, the index complex of `V` over
the test stack `Q` is a spectral summand of the image operator at `χ`, and its dual is the
pullback along `γ` of the dual index complex of `V` for the universal curve `U`. -/
theorem bigJFixed_centre_present {F : SmoothProjectiveComplexVariety} {m : ℕ} {β : H₂(F)}
    (P : PrestableTheory F m β) (U : StableMapUniversalCurve F m β)
    (hM : IsDeligneMumford M(F,m,β).X)
    {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (x : StackOver.Hom Q M(F,m,β)) (γ : StackInGroupoids.Hom Q.X M(F,m,β).X)
    (c : Cell(Q.X, M(F,m,β).X; x.left, γ))
    (z : Over.mk (𝟙 base) ⟶ (splitTorusOver base (ULift.{0} (Fin 1))).X)
    (χ : Fin 1 →₀ ℤ) {K V : D[schemeStack F.scheme]} (hV : IsBundleComplex V) (b : K ⟶ K)
    (R : Retract V K)
    (hR : bigJFixed_spectral_retract (b - derivedUnitAction (Z := schemeStack F.scheme)
        (dmMonomialEndo ((schemeStackMap F.structureMap).vcomp (schemeStackMap z.left)) χ) K) R) :
    let L : D[schemeStack F.scheme] ⥤ D[Q.X] :=
      dmStackDerivedPullback P.theory.F (SDM F.scheme) P.theory.hU ⋙
      (R*(fst(P.p,P.q),P.theory.hM,P.theory.hU) :
        D[twoFibreProductStack P.p P.q] ⥤ D[M(F,m,β).X]) ⋙
      dmStackDerivedPullback x.left P.theory.hM hQ.1
    ∃ (D : D[Q.X]) (P' : Retract D (L.obj K)),
      bigJFixed_spectral_retract (L.map b - derivedUnitAction (Z := Q.X)
        (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) χ) (L.obj K)) P' ∧
      Nonempty (complexDual D ≅ (dmStackDerivedPullback γ hM hQ.1).obj
        (complexDual ((R*(U.proj,hM,U.isDeligneMumford)).obj
          ((dmStackDerivedPullback U.f (SDM F.scheme) U.isDeligneMumford).obj V)))) := by
  have h := bigJFixed_index_spectral P hQ x z χ b R hR
  have w := bigJFixed_universal_weight P U hM hV hQ.1 x.left γ c
  exact ⟨_, _, h, w⟩

/-- **A centre weight that is absent.** If the zero complex is a spectral summand of an
operator `b` on `K` at the weight `χ`, then over the test stack `Q` the image operator on the
index complex has at `χ` a spectral summand whose dual is the pullback along `γ` of zero. -/
theorem bigJFixed_centre_absent {F : SmoothProjectiveComplexVariety} {m : ℕ} {β : H₂(F)}
    (P : PrestableTheory F m β) (hM : IsDeligneMumford M(F,m,β).X)
    {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (x : StackOver.Hom Q M(F,m,β)) (γ : StackInGroupoids.Hom Q.X M(F,m,β).X)
    (z : Over.mk (𝟙 base) ⟶ (splitTorusOver base (ULift.{0} (Fin 1))).X)
    (χ : Fin 1 →₀ ℤ) {K : D[schemeStack F.scheme]} (b : K ⟶ K)
    (R : Retract (0 : D[schemeStack F.scheme]) K)
    (hR : bigJFixed_spectral_retract (b - derivedUnitAction (Z := schemeStack F.scheme)
        (dmMonomialEndo ((schemeStackMap F.structureMap).vcomp (schemeStackMap z.left)) χ) K) R) :
    let L : D[schemeStack F.scheme] ⥤ D[Q.X] :=
      dmStackDerivedPullback P.theory.F (SDM F.scheme) P.theory.hU ⋙
      (R*(fst(P.p,P.q),P.theory.hM,P.theory.hU) :
        D[twoFibreProductStack P.p P.q] ⥤ D[M(F,m,β).X]) ⋙
      dmStackDerivedPullback x.left P.theory.hM hQ.1
    ∃ (D : D[Q.X]) (P' : Retract D (L.obj K)),
      bigJFixed_spectral_retract (L.map b - derivedUnitAction (Z := Q.X)
        (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) χ) (L.obj K)) P' ∧
      Nonempty (complexDual D ≅ (dmStackDerivedPullback γ hM hQ.1).obj
        (0 : D[M(F,m,β).X])) := by
  have h := bigJFixed_index_spectral P hQ x z χ b R hR
  have hz1 := bigJFixed_complexDual_isZero (bigJFixed_pull_isZero x.left P.theory.hM hQ.1
    (bigJFixed_direct_image_isZero fst(P.p,P.q) P.theory.hM P.theory.hU
      (bigJFixed_pull_isZero P.theory.F (SDM F.scheme) P.theory.hU
        (isZero_zero D[schemeStack F.scheme]))))
  have hz2 := bigJFixed_pull_isZero γ hM hQ.1 (isZero_zero D[M(F,m,β).X])
  exact ⟨_, _, h, ⟨hz1.iso hz2⟩⟩

/-- **Centre weights of the index complex, with their duals.** Let `P` be a prestable theory
of the fixed locus `F`, `U` a universal curve of its stable maps, `Q` a test stack with two
isomorphic maps `x`, `γ` to the stable maps, and `z` a point of the rank one split torus. Let
`V j` be vector bundles on `F` with distinct weights `κ j`, and `b` an operator on a complex
`K` on `F` with spectral summand `V j` at the weight `κ j` and zero summand at every other
nonzero weight. Then on the index complex `L K` over `Q`, at every nonzero weight `v` the
operator `L b` has a spectral summand whose dual is the pullback along `γ` of the padded dual
index complex of `U` at `v`. -/
theorem bigJFixed_centre_spectral {F : SmoothProjectiveComplexVariety} {m : ℕ} {β : H₂(F)}
    (P : PrestableTheory F m β) (U : StableMapUniversalCurve F m β)
    (hM : IsDeligneMumford M(F,m,β).X)
    {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (x : StackOver.Hom Q M(F,m,β)) (γ : StackInGroupoids.Hom Q.X M(F,m,β).X)
    (c : Cell(Q.X, M(F,m,β).X; x.left, γ))
    (z : Over.mk (𝟙 base) ⟶ (splitTorusOver base (ULift.{0} (Fin 1))).X)
    {W : Type*} (κ : W → (Fin 1 →₀ ℤ)) (hκ : Function.Injective κ)
    (V : W → DifferentialStackModules (schemeStack F.scheme))
    (hV : ∀ j, IsBundleComplex ((single[schemeStack F.scheme]).obj (V j)))
    {K : D[schemeStack F.scheme]} (b : K ⟶ K)
    (h1 : ∀ j, ∃ R : Retract ((single[schemeStack F.scheme]).obj (V j)) K,
      bigJFixed_spectral_retract (b - derivedUnitAction (Z := schemeStack F.scheme)
        (dmMonomialEndo ((schemeStackMap F.structureMap).vcomp (schemeStackMap z.left)) (κ j)) K) R)
    (h0 : ∀ v : Fin 1 →₀ ℤ, v ≠ 0 → v ∉ Set.range κ →
      ∃ R : Retract (0 : D[schemeStack F.scheme]) K,
      bigJFixed_spectral_retract (b - derivedUnitAction (Z := schemeStack F.scheme)
        (dmMonomialEndo ((schemeStackMap F.structureMap).vcomp (schemeStackMap z.left)) v) K) R) :
    let L : D[schemeStack F.scheme] ⥤ D[Q.X] :=
      dmStackDerivedPullback P.theory.F (SDM F.scheme) P.theory.hU ⋙
      (R*(fst(P.p,P.q),P.theory.hM,P.theory.hU) :
        D[twoFibreProductStack P.p P.q] ⥤ D[M(F,m,β).X]) ⋙
      dmStackDerivedPullback x.left P.theory.hM hQ.1
    let A : W → D[M(F,m,β).X] := fun a => complexDual ((R*(U.proj,hM,U.isDeligneMumford)).obj
      ((dmStackDerivedPullback U.f (SDM F.scheme) U.isDeligneMumford).obj
        ((single[schemeStack F.scheme]).obj (V a))))
    let Z : (Fin 1 →₀ ℤ) → D[M(F,m,β).X] := Function.extend κ A (fun _ => 0)
    ∀ v : Fin 1 →₀ ℤ, v ≠ 0 → ∃ (D : D[Q.X]) (P' : Retract D (L.obj K)),
      bigJFixed_spectral_retract (L.map b - derivedUnitAction (Z := Q.X)
        (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) v) (L.obj K)) P' ∧
      Nonempty (complexDual D ≅ (dmStackDerivedPullback γ hM hQ.1).obj (Z v)) := by
  intro L A Z v hv0
  by_cases hv : v ∈ Set.range κ
  · obtain ⟨j, rfl⟩ := hv
    obtain ⟨R, hR⟩ := h1 j
    have hZ : Z (κ j) = A j := hκ.extend_apply A _ j
    rw [hZ]
    exact bigJFixed_centre_present P U hM hQ x γ c z (κ j) (hV j) b R hR
  · obtain ⟨R, hR⟩ := h0 v hv0 hv
    have hZ : Z v = 0 := Function.extend_apply' A _ v hv
    rw [hZ]
    exact bigJFixed_centre_absent P hM hQ x γ z v b R hR

end HodgeAtoms.Stack
