module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

/-!
# The index permutation for the generic orbit

Step 4 of assessment #719 for `generic_orbit`: composites of chosen overlap
points over a common field have diagonal source, so exhaustion of the split
fibre lists each composite target by an index; distinctness of the target
embeddings makes the resulting self-map of the finite index type injective,
hence a permutation, and it sends the source index to the given index.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Translation of indices along a field homomorphism permutes the finite
index type: the composite points over the common field have source the
diagonal embedding, so by exhaustion of the split fibre each composite
target is a listed target; the resulting self-map of the finite index type
is injective because the target embeddings are distinct. -/
@[blueprint "HodgeAtoms.Stack.genericOrbit_permutation"]
theorem genericOrbit_permutation {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X)
    (_hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      hX.W.objects.prop T x)
    {U : Scheme.{u}} [IsAffine U] [IsIntegral U] [Nonempty U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let Uobj : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj U, t, ht⟩
    let hW : IsAlgebraicSpace (chartFibrePresheaf Uobj Uobj) :=
      chartFibrePresheaf_isAlgebraicSpace X.X hX.isDeligneMumford Uobj Uobj
    let hv : IsRepresentableWith (HoldsViaSome @Etale)
        (show (ofAlgSpace ⟨chartFibrePresheaf Uobj Uobj, hW⟩).toSchPseudofunctor ⟶
            X.X.toSchPseudofunctor from
          HodgeAtoms.Stack.ofPresheafHom (chartFibreFst Uobj Uobj) ≫ Uobj.v) :=
      compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale Uobj Uobj hW)) ht
    let Robj : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
      chartFibreObject hW hv
    let π1 : Robj ⟶ Uobj := chartFibreProj₁ hW hv
    let π2 : Robj ⟶ Uobj := chartFibreProj₂ hW hv
    ∀ (K Ω I : Type u) [Field K] [Field Ω] [Finite I] [Algebra U.functionField K]
      (τ : K →+* Ω) (i0 : I)
        (e : I → (U.functionField →+* K)) (_ : Function.Injective e)
        (_ : e i0 = algebraMap U.functionField K),
      ∀ (i : I) (σ : K →+* Ω),
        (∀ a : U.functionField, σ (e i0 a) = τ (e i a)) →
        (∀ (i : I) (σ : K →+* Ω),
          (∀ a : U.functionField, σ (e i0 a) = τ (e i a)) →
          ∀ j : I, ∃ γ : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of Ω)) ⟶ Robj.V),
            yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π1).hom) =
              Spec.map (CommRingCat.ofHom (τ.comp (e i0))) ≫
                TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U ∧
            yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π2).hom) =
              Spec.map (CommRingCat.ofHom (σ.comp (e j))) ≫
                TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) →
        (∀ {Ω' : Type u} [Field Ω'] (ψ : K →+* Ω')
          (γ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of Ω')) ⟶ Robj.V),
          yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π1).hom) =
            Spec.map (CommRingCat.ofHom (ψ.comp (e i0))) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U →
          ∃ i, yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π2).hom) =
            Spec.map (CommRingCat.ofHom (ψ.comp (e i))) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) →
        ∃ p : Equiv.Perm I, p i0 = i ∧
          ∀ j a, σ (e j a) = τ (e (p j) a) := by
  intro Uobj hW hv Robj π1 π2 K Ω I _ _ _ _ τ i0 e heinj _he0 i σ hσ hcomp hexh
  -- A ring homomorphism from the function field is recovered from its
  -- canonical generic morphism: on global sections the generic morphism
  -- pulls a section back to its germ in the function field, and global
  -- sections generate the function field as a fraction ring (`U` is affine
  -- and integral).
  have hinj : ∀ {φ ψ : U.functionField →+* Ω},
      Spec.map (CommRingCat.ofHom φ) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U =
        Spec.map (CommRingCat.ofHom ψ) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U →
      φ = ψ := by
    intro φ ψ h
    haveI : IsFractionRing Γ(U, (⊤ : U.Opens)) U.functionField :=
      AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen U ⊤
        (isAffineOpen_top U)
    have hfrom : (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U).appTop =
        U.germToFunctionField ⊤ ≫
          (AlgebraicGeometry.Scheme.ΓSpecIso U.functionField).inv := by
      show (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U).app ⊤ = _
      rw [TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_app,
        show (homOfLE le_top).op = 𝟙 _ from Subsingleton.elim _ _]
      simp
    have hformula : ∀ χ : U.functionField →+* Ω,
        (Spec.map (CommRingCat.ofHom χ) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U).appTop =
          U.germToFunctionField ⊤ ≫ CommRingCat.ofHom χ ≫
            (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of Ω)).inv := by
      intro χ
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, hfrom,
        AlgebraicGeometry.Spec.map_appTop]
      calc U.germToFunctionField ⊤ ≫
            (AlgebraicGeometry.Scheme.ΓSpecIso U.functionField).inv ≫
              (AlgebraicGeometry.Scheme.ΓSpecIso U.functionField).hom ≫
                CommRingCat.ofHom χ ≫
                  (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of Ω)).inv
          = U.germToFunctionField ⊤ ≫
              ((AlgebraicGeometry.Scheme.ΓSpecIso U.functionField).inv ≫
                (AlgebraicGeometry.Scheme.ΓSpecIso U.functionField).hom) ≫
                CommRingCat.ofHom χ ≫
                  (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of Ω)).inv := by
            simp only [Category.assoc]
        _ = U.germToFunctionField ⊤ ≫ CommRingCat.ofHom χ ≫
              (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of Ω)).inv := by
            rw [Iso.inv_hom_id]
            simp only [Category.assoc, Category.id_comp]
    have htop : (Spec.map (CommRingCat.ofHom φ) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U).appTop =
        (Spec.map (CommRingCat.ofHom ψ) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U).appTop :=
      congrArg AlgebraicGeometry.Scheme.Hom.appTop h
    rw [hformula φ, hformula ψ] at htop
    have htop' : (U.germToFunctionField ⊤ ≫ CommRingCat.ofHom φ) ≫
          (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of Ω)).inv =
        (U.germToFunctionField ⊤ ≫ CommRingCat.ofHom ψ) ≫
          (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of Ω)).inv := by
      exact (Category.assoc _ _ _).trans (htop.trans (Category.assoc _ _ _).symm)
    have htop2 : U.germToFunctionField ⊤ ≫ CommRingCat.ofHom φ =
        U.germToFunctionField ⊤ ≫ CommRingCat.ofHom ψ :=
      (cancel_mono _).mp htop'
    have happ : ∀ s : Γ(U, (⊤ : U.Opens)),
        φ (algebraMap Γ(U, (⊤ : U.Opens)) U.functionField s) =
          ψ (algebraMap Γ(U, (⊤ : U.Opens)) U.functionField s) := by
      intro s
      have e : (U.germToFunctionField ⊤ ≫ CommRingCat.ofHom φ) s =
          (U.germToFunctionField ⊤ ≫ CommRingCat.ofHom ψ) s := by
        rw [htop2]
      exact e
    have hinjφ : Function.Injective
        (φ.comp (algebraMap Γ(U, (⊤ : U.Opens)) U.functionField)) :=
      φ.injective.comp (IsFractionRing.injective Γ(U, (⊤ : U.Opens)) U.functionField)
    have h1 := IsFractionRing.lift_unique hinjφ (f := ψ) (fun x => (happ x).symm)
    have h2 := IsFractionRing.lift_unique hinjφ (f := φ) (fun x => rfl)
    exact h2.symm.trans h1
  -- For each `j`, the composite point has an exhausted index `p j` with
  -- `σ.comp (e j) = τ.comp (e (p j))` as ring homomorphisms.
  have hindex : ∀ j : I, ∃ k : I, ∀ a : U.functionField, σ (e j a) = τ (e k a) := by
    intro j
    obtain ⟨γ, hγ1, hγ2⟩ := hcomp i σ hσ j
    obtain ⟨k, hk⟩ := hexh τ γ hγ1
    refine ⟨k, fun a => ?_⟩
    have hEq := hinj (hγ2.symm.trans hk)
    exact congrFun (congrArg DFunLike.coe hEq) a
  choose p hp using hindex
  have hp_inj : Function.Injective p := by
    intro j j' hjj'
    apply heinj
    apply RingHom.ext
    intro a
    apply σ.injective
    rw [hp j a, hp j' a, hjj']
  have hp_i0 : p i0 = i := by
    apply heinj
    apply RingHom.ext
    intro a
    apply τ.injective
    rw [← hp i0 a, hσ a]
  refine ⟨Equiv.ofBijective p ⟨hp_inj, Finite.injective_iff_surjective.mp hp_inj⟩, ?_, ?_⟩
  · exact hp_i0
  · intro j a
    exact hp j a

end HodgeAtoms.Stack
