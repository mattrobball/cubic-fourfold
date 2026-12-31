module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.generic_fibre_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.chart_overlap_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.generic_orbit_point_exhaustion

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A finite étale algebra realising the two generic projections of a chart overlap,
with a retraction from the diagonal and lifts of field points over a generic source. -/
@[blueprint "generic_fibre_finite_algebra"]
theorem genericFibreFiniteAlgebra {B : Scheme.{u}} (X : StackOver B)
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
    ∃ (A : Type u) (instA : CommRing A)
        (instAlg : Algebra U.functionField A)
        (instEt : Algebra.Etale U.functionField A)
        (instFin : Module.Finite U.functionField A),
      letI := instA
      letI := instAlg
      letI := instEt
      letI := instFin
      ∃ (toR : AlgSpace.ofScheme.obj (Spec (CommRingCat.of A)) ⟶ Robj.V)
        (δ : A →ₐ[U.functionField] U.functionField)
        (e2 : U.functionField →+* A),
        (∀ a : U.functionField, δ (e2 a) = a) ∧
        yoneda.preimage (toR.hom ≫ (EtaleSiteHom.φ π1).hom) =
          Spec.map (CommRingCat.ofHom (algebraMap U.functionField A)) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U ∧
        yoneda.preimage (toR.hom ≫ (EtaleSiteHom.φ π2).hom) =
          Spec.map (CommRingCat.ofHom e2) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U ∧
        ∀ {Ω : Type u} [Field Ω]
          (γ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of Ω)) ⟶ Robj.V)
          (φ : U.functionField →+* Ω),
          yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π1).hom) =
            Spec.map (CommRingCat.ofHom φ) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U →
          ∃ (Ω' : Type u) (instΩ' : Field Ω') (ι : Ω →+* Ω') (ψ : A →+* Ω'),
            letI := instΩ'
            (∀ a : U.functionField,
              ψ (algebraMap U.functionField A a) = ι (φ a)) ∧
            AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom ι)) ≫ γ =
              AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom ψ)) ≫ toR := by
  intro Uobj hW hv Robj π1 π2
  obtain ⟨uB, G, s, t', d, h, a, hs, ht', hfin, hds, hdt, hproj, hnat, hsurj⟩ :=
    chartOverlapSchemePresentation X hX.isDeligneMumford hX.isSeparated t ht
  obtain ⟨A, instA, instAlg, instEt, instFin, e, e2, he, he2⟩ :=
    exists_finiteEtaleAlgebra_genericFibre uB s t' h hfin
  let η := TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U
  let rA := e.hom ≫ pullback.fst s η
  have hsrc : rA ≫ s = Spec.map (CommRingCat.ofHom (algebraMap U.functionField A)) ≫ η := by
    dsimp only [rA]
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  have htgt : rA ≫ t' = Spec.map (CommRingCat.ofHom e2) ≫ η :=
    (Category.assoc ..).trans he2
  -- The same pullback lift supplies both the diagonal and arbitrary field points.
  have lift : ∀ {L : Type u} [Field L] (g : Spec (CommRingCat.of L) ⟶ G)
      (φ : U.functionField →+* L), g ≫ s = Spec.map (CommRingCat.ofHom φ) ≫ η →
      ∃ χ : A →+* L, χ.comp (algebraMap U.functionField A) = φ ∧
        Spec.map (CommRingCat.ofHom χ) ≫ rA = g := by
    intro L _ g φ hg
    let w := pullback.lift g (Spec.map (CommRingCat.ofHom φ)) hg
    let χ := (Spec.preimage (w ≫ e.inv)).hom
    have hw : Spec.map (CommRingCat.ofHom χ) ≫ e.hom = w := by
      rw [show Spec.map (CommRingCat.ofHom χ) = w ≫ e.inv from Spec.map_preimage _,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine ⟨χ, ?_, ?_⟩
    · have heq : Spec.map (CommRingCat.ofHom (algebraMap U.functionField A) ≫
          CommRingCat.ofHom χ) = Spec.map (CommRingCat.ofHom φ) := by
        rw [Spec.map_comp, ← he, ← Category.assoc, hw]
        exact pullback.lift_snd ..
      exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp heq)
    · dsimp only [rA]
      rw [← Category.assoc, hw]
      exact pullback.lift_fst ..
  obtain ⟨δ, hδ, hdiag⟩ := lift (η ≫ d) (RingHom.id U.functionField) (by
    rw [Category.assoc, hds, Category.comp_id]
    simp)
  let δalg : A →ₐ[U.functionField] U.functionField :=
    { toRingHom := δ, commutes' := fun x => DFunLike.congr_fun hδ x }
  refine ⟨A, instA, instAlg, instEt, instFin, a rA, δalg, e2, ?_,
    (hproj rA).1.trans hsrc, (hproj rA).2.trans htgt, ?_⟩
  · have hspec : Spec.map (CommRingCat.ofHom (δ.comp e2)) ≫ η = η := by
      rw [← specMap_comp_fromSpecFunctionField, ← htgt, ← Category.assoc, hdiag,
        Category.assoc, hdt, Category.comp_id]
    have hη : η.appTop = U.germToFunctionField ⊤ ≫ (Scheme.ΓSpecIso U.functionField).inv := by
      show (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U).app ⊤ = _
      rw [TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_app,
        show (homOfLE le_top).op = 𝟙 _ from Subsingleton.elim _ _]
      simp
    have htop := congrArg Scheme.Hom.appTop hspec
    rw [Scheme.Hom.comp_appTop, hη, Spec.map_appTop, Category.assoc] at htop
    let E := Scheme.ΓSpecIso U.functionField
    let χ : U.functionField ⟶ U.functionField := CommRingCat.ofHom (δ.comp e2)
    change U.germToFunctionField ⊤ ≫ E.inv ≫ E.hom ≫ χ ≫ E.inv =
      U.germToFunctionField ⊤ ≫ E.inv at htop
    rw [E.inv_hom_id_assoc, ← Category.assoc] at htop
    have : IsFractionRing Γ(U, ⊤) U.functionField :=
      functionField_isFractionRing_of_isAffineOpen U ⊤ (isAffineOpen_top U)
    have hring : δ.comp e2 = RingHom.id U.functionField := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors Γ(U, ⊤))
      have hres : U.germToFunctionField ⊤ ≫ χ = U.germToFunctionField ⊤ :=
        (cancel_mono E.inv).mp htop
      exact congrArg CommRingCat.Hom.hom hres
    exact fun x => DFunLike.congr_fun hring x
  · intro Ω _ γ φ hγ
    obtain ⟨g, rfl⟩ := hsurj γ
    obtain ⟨ψ, hψ, hψg⟩ := lift g φ ((hproj g).1.symm.trans hγ)
    refine ⟨Ω, inferInstance, RingHom.id Ω, ψ, fun x => DFunLike.congr_fun hψ x, ?_⟩
    rw [← hnat (Spec.map (CommRingCat.ofHom ψ)) rA, hψg]
    simp

end HodgeAtoms.Stack
