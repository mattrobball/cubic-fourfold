module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.generic_fibre_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.generic_orbit_from_fibre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.generic_orbit_composite_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.generic_orbit_point_exhaustion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.generic_orbit_permutation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.generic_orbit_test_exhaustion

/-!
# The generic orbit of an integral affine chart

Geometry step of `generic_nonzero_rational_section`: for a nonempty integral affine chart
`U` of an integral Deligne–Mumford stack `X`, the generic fibre of the first projection of
the overlap `U ×_X U` is split by a finite Galois extension `K` of the function field of
`U`, its distinct target embeddings are indexed by a finite type `I`, every index is
realised by a `K`-valued point of the overlap over the generic point, translations of
indices by field homomorphisms into a common overfield permute `I`, composites of the
chosen points exist, and every integral affine test pair is, after embedding its function
field over the source embedding into a common overfield, represented by one of the indices.
No transition cocycle and no stabilizer order occur here.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The generic orbit of a nonempty integral affine chart: a finite Galois splitting field
`K` of the function field of `U`, a finite index type of distinct target embeddings, chosen
overlap points over the generic point realising them, permutations of the indices under
translations into a common overfield, composites of chosen points, and exhaustiveness for
integral affine tests. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.generic_orbit"]
theorem exists_genericOrbit {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X)
    (_hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      hX.W.objects.prop T x)
    {U : Scheme.{u}} [IsAffine U] [AlgebraicGeometry.IsIntegral U] [Nonempty U]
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
    ∃ (K : Type u) (Ω : Type u) (I : Type u)
        (instK : Field K) (instΩ : Field Ω)
        (instAlg : Algebra U.functionField K)
        (instFin : FiniteDimensional U.functionField K)
        (instGal : IsGalois U.functionField K) (instI : Finite I),
      letI := instK
      letI := instΩ
      letI := instAlg
      letI := instFin
      letI := instGal
      letI := instI
      ∃ (τ : K →+* Ω) (i0 : I)
        (e : I → (U.functionField →+* K)) (_ : Function.Injective e)
        (_ : e i0 = algebraMap U.functionField K),
        (∀ i : I, ∃ σ : K →+* Ω,
          ∀ a : U.functionField, σ (e i0 a) = τ (e i a)) ∧
        (∀ (i : I) (σ : K →+* Ω),
          (∀ a : U.functionField, σ (e i0 a) = τ (e i a)) →
          ∃ p : Equiv.Perm I, p i0 = i ∧
            ∀ j a, σ (e j a) = τ (e (p j) a)) ∧
        (∀ i : I, ∃ α : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶ Robj.V),
          yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π1).hom) =
            Spec.map (CommRingCat.ofHom (e i0)) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U ∧
          yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π2).hom) =
            Spec.map (CommRingCat.ofHom (e i)) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) ∧
        (∀ (i : I) (σ : K →+* Ω),
          (∀ a : U.functionField, σ (e i0 a) = τ (e i a)) →
          ∀ j : I, ∃ γ : (AlgSpace.ofScheme.obj (Spec (CommRingCat.of Ω)) ⟶ Robj.V),
            yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π1).hom) =
              Spec.map (CommRingCat.ofHom (τ.comp (e i0))) ≫
                TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U ∧
            yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π2).hom) =
              Spec.map (CommRingCat.ofHom (σ.comp (e j))) ≫
                TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) ∧
        ∀ {D : Scheme.{u}} [AlgebraicGeometry.IsIntegral D] [IsAffine D] [Nonempty D]
          (tD : StackInGroupoids.Hom (schemeStack D) X.X)
          (htD : IsRepresentableWith (HoldsViaSome @Etale) tD)
          (p q : (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
            AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶ Uobj)
          (f g : D ⟶ U) [IsDominant f] [IsDominant g],
          EtaleSiteHom.φ p = AlgSpace.ofScheme.map f →
          EtaleSiteHom.φ q = AlgSpace.ofScheme.map g →
          ∃ (Ω' : Type u) (instΩ' : Field Ω'),
            letI := instΩ'
            ∃ (φD : D.functionField →+* Ω') (ψ : K →+* Ω'),
            (∀ a : U.functionField,
              φD ((AlgebraicGeometry.Scheme.Hom.functionFieldMap f) a) =
                ψ (e i0 a)) ∧
            ∃ i : I,
              ∀ a : U.functionField,
                φD ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g) a) =
                  ψ (e i a) := by
  intro Uobj hW hv Robj π1 π2
  obtain ⟨A, instA, instAlg, instEt, instFin, toR, δ, e2, hδe2, hsrc, htgt, huniv⟩ :=
    genericFibreFiniteAlgebra X hX _hall t ht
  obtain ⟨K, instK, instAlgK, instFinK, instGal, I, instI, i0, e, hinj, he0, lift,
    hlift, _, hexh⟩ := finiteEtaleAlgebra_splitting e2 δ hδe2
  let τ := algebraMap K (AlgebraicClosure K)
  have hpoints : ∀ i : I, ∃ α : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶ Robj.V,
      yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π1).hom) =
        Spec.map (CommRingCat.ofHom (e i0)) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U ∧
      yoneda.preimage (α.hom ≫ (EtaleSiteHom.φ π2).hom) =
        Spec.map (CommRingCat.ofHom (e i)) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
    intro i
    refine ⟨AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom (lift i).toRingHom)) ≫ toR,
      ?_, ?_⟩
    · rw [yoneda_preimage_ofScheme_map_comp, hsrc, specMap_comp_fromSpecFunctionField, he0]
      exact specMap_fromSpecFunctionField_congr (fun a => (lift i).commutes a)
    · rw [yoneda_preimage_ofScheme_map_comp, htgt, specMap_comp_fromSpecFunctionField]
      exact specMap_fromSpecFunctionField_congr (hlift i)
  have hcomp := genericOrbit_composite_point X hX _hall t ht K (AlgebraicClosure K) I
    τ i0 e hpoints
  have hcover := @genericOrbit_point_exhaustion U _ Robj.V
    (EtaleSiteHom.φ π1) (EtaleSiteHom.φ π2) A instA instAlg toR e2 htgt huniv
    K I instK instAlgK i0 e he0 hexh
  refine ⟨K, AlgebraicClosure K, I, instK, inferInstance, instAlgK, instFinK, instGal, instI,
    τ, i0, e, hinj, he0, ?_, ?_, hpoints, hcomp, ?_⟩
  · intro i
    obtain ⟨σ, hσ⟩ := exists_ringHom_comp_algebraMap_eq τ (e i)
    exact ⟨σ, fun a => by rw [he0]; exact hσ a⟩
  · intro i σ hσ
    exact genericOrbit_permutation X hX _hall t ht K (AlgebraicClosure K) I τ i0 e hinj he0
      i σ hσ hcomp hcover
  · exact genericOrbit_test_exhaustion X hX _hall t ht K I i0 e hcover

end HodgeAtoms.Stack
