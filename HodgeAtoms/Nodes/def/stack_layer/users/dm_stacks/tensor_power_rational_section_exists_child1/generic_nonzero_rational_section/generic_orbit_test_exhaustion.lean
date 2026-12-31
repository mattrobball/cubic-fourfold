module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.generic_orbit_point_exhaustion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_common_extension
import StacksFrontier.AlgebraicGeometry.Morphisms.DescentLocus.Chart

/-!
# Exhaustiveness for integral affine tests

Step 5 of assessment #719 for `generic_orbit`: the chart-fibre lift of a
test pair is a point of the overlap over the test scheme; restricting it
along the generic morphism of the test scheme and then along homomorphisms
into a common overfield of the test function field (over the source
function-field map) and of the splitting field `K` (over the source
embedding) gives a field point over the diagonal source embedding, whose
index under point exhaustion converts, by cancelling the generic morphism
of the chart, to the required agreement over the second test morphism.
No algebraicity hypothesis on `K` is needed: the common overfield is
produced directly by the common-extension lemma for spectra of fields.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Exhaustiveness for integral affine tests: a test pair gives a point of
the overlap over the test scheme by the chart-fibre lift; restricting to
the generic point of the test scheme and embedding both function fields
into a common overfield over the source embedding, point exhaustion of
the split fibre reads off an index over the second projection, and
cancelling the generic morphism of the chart gives the stated agreement
of homomorphisms. -/
@[blueprint "HodgeAtoms.Stack.genericOrbit_test_exhaustion"]
theorem genericOrbit_test_exhaustion {B : Scheme.{u}} (X : StackOver B)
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
    ∀ (K I : Type u) [Field K] [Finite I] (i0 : I)
        (e : I → (U.functionField →+* K)),
      (∀ {Ω' : Type u} [Field Ω'] (ψ : K →+* Ω')
        (γ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of Ω')) ⟶ Robj.V),
        yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π1).hom) =
          Spec.map (CommRingCat.ofHom (ψ.comp (e i0))) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U →
        ∃ i, yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π2).hom) =
          Spec.map (CommRingCat.ofHom (ψ.comp (e i))) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) →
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
  intro Uobj hW hv Robj π1 π2 K I _ _ i0 e hexh D _ _ _ tD htD p q f g _ _ hp hq
  -- The overlap point over the test scheme coming from the pair `p, q`.
  let lift := chartFibreLift hW hv p q
  -- A common overfield of `k(D)` (over `f*`) and `K` (over `e i0`), from
  -- spectra of fields: no algebraicity hypothesis on `K` is used.
  obtain ⟨Ω', instΩ', _instAlg, a, b, hab⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_commonExtension
      U.functionField D.functionField K
      (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap f))
      (Spec.map (CommRingCat.ofHom (e i0)))
  letI := instΩ'
  obtain ⟨φD, hφD⟩ := Stacks.AlgebraicGeometry.DescentLocus.exists_specMap_eq a
  obtain ⟨ψ, hψ⟩ := Stacks.AlgebraicGeometry.DescentLocus.exists_specMap_eq b
  -- Convert the agreement of spectrum morphisms to ring homomorphisms
  -- by full faithfulness of `Spec`.
  have hagree : φD.comp
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom =
      ψ.comp (e i0) := by
    have h := hab
    rw [← hφD, ← hψ, ← AlgebraicGeometry.Spec.map_comp,
      ← AlgebraicGeometry.Spec.map_comp] at h
    have h2 := AlgebraicGeometry.Spec.map_inj.mp h
    have h3 := congrArg CommRingCat.Hom.hom h2
    simpa using h3
  have hagree_pt : ∀ a : U.functionField,
      φD ((AlgebraicGeometry.Scheme.Hom.functionFieldMap f) a) =
        ψ (e i0 a) := by
    intro a
    have h := congrFun (congrArg DFunLike.coe hagree) a
    simpa using h
  -- The restricted overlap point over the common field.
  let γ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of Ω')) ⟶ Robj.V :=
    AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom φD) ≫
      TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D) ≫
      EtaleSiteHom.φ lift
  have hγdef : γ = AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom φD) ≫
      TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D) ≫
      EtaleSiteHom.φ lift := rfl
  -- Its projections, through the chart-fibre lift.
  have hγφ : ∀ {π : Robj ⟶ Uobj}
      {s : (⟨AlgSpace.ofScheme.obj D, tD, htD⟩ :
        AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶ Uobj} {m : D ⟶ U},
      lift ≫ π = s → EtaleSiteHom.φ s = AlgSpace.ofScheme.map m →
      γ ≫ EtaleSiteHom.φ π = AlgSpace.ofScheme.map
        (Spec.map (CommRingCat.ofHom φD) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D ≫ m) := by
    intro π s m h1 h2
    rw [hγdef, Category.assoc, ← EtaleSiteHom.comp_φ, h1, h2,
      ← CategoryTheory.Functor.map_comp, Category.assoc]
  have hpre : ∀ {π : Robj ⟶ Uobj} {m : Spec (CommRingCat.of Ω') ⟶ U},
      γ ≫ EtaleSiteHom.φ π = AlgSpace.ofScheme.map m →
      yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π).hom) = m := by
    intro π m hm
    have hhom : γ.hom ≫ (EtaleSiteHom.φ π).hom = yoneda.map m := by
      rw [← AlgSpace.ofScheme_map_hom, ← hm]
      rfl
    exact (congrArg yoneda.preimage hhom).trans (by simp)
  -- The canonical generic morphism sends every point to the generic point.
  have hgen : ∀ (Y : Scheme.{u}) [IrreducibleSpace Y]
      (p : ↥(Spec Y.functionField)),
      TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField Y p =
        genericPoint Y := by
    intro Y _ p
    have hmem : ∀ V : Y.Opens, Nonempty V →
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField Y p ∈ V := by
      intro V hV
      haveI := hV
      have h1 : p ∈ TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField Y ⁻¹ᵁ V := by
        simp [TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_preimage]
      exact h1
    have hdense : IsGenericPoint
        (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField Y p) Set.univ := by
      show closure ({TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField Y p} :
        Set Y) = Set.univ
      rw [Set.eq_univ_iff_forall]
      intro z
      rw [mem_closure_iff]
      intro o ho hz
      exact ⟨_, hmem ⟨o, ho⟩ ⟨z, hz⟩, rfl⟩
    exact ((genericPoint_spec Y).eq hdense).symm
  -- The canonical generic morphism is the morphism from the spectrum
  -- of the stalk at the generic point (the function field is that stalk).
  have hbridge : ∀ (Y : Scheme.{u}) [IrreducibleSpace Y],
      TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField Y =
        Y.fromSpecStalk (genericPoint Y) := by
    intro Y _
    refine AlgebraicGeometry.Scheme.Hom.ext ?_ ?_
    · ext pt
      show TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField Y pt =
        Y.fromSpecStalk (genericPoint Y) pt
      rw [hgen Y pt]
      have hpt : pt = IsLocalRing.closedPoint (Y.presheaf.stalk (genericPoint Y)) :=
        Subsingleton.elim _ _
      rw [hpt, AlgebraicGeometry.Scheme.fromSpecStalk_closedPoint]
    · intro U
      by_cases hU : Nonempty U
      · haveI := hU
        rw [TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_app,
          AlgebraicGeometry.Scheme.fromSpecStalk_app
            (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U),
          CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
          ← CategoryTheory.Functor.map_comp]
        congr 2
      · have hUbot : U = ⊥ := by
          by_contra hne
          apply hU
          obtain ⟨pt, hpt⟩ : ∃ pt : Y, pt ∈ U := by
            by_contra hcon
            push Not at hcon
            apply hne
            ext pt
            simp [hcon pt]
          exact ⟨pt, hpt⟩
        subst hUbot
        ext x
        have hx : x = 0 := Subsingleton.elim _ _
        rw [hx, map_zero, map_zero]
  -- Naturality of the canonical generic morphism for a dominant map.
  have hnat : ∀ (m : D ⟶ U) [IsDominant m],
      TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField D ≫ m =
        Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap m) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
    intro m _
    rw [hbridge D, hbridge U]
    exact (AlgebraicGeometry.Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk m).symm
  have hγ1 : yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π1).hom) =
      Spec.map (CommRingCat.ofHom (ψ.comp (e i0))) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
    rw [hpre (hγφ (chartFibreLift_fst hW hv p q) hp), hnat f, ← Category.assoc]
    have hcomp : Spec.map (CommRingCat.ofHom φD) ≫
        Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) =
        Spec.map (CommRingCat.ofHom (ψ.comp (e i0))) := by
      calc Spec.map (CommRingCat.ofHom φD) ≫
            Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap f)
          = a ≫ Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) := by
            rw [hφD]
        _ = b ≫ Spec.map (CommRingCat.ofHom (e i0)) := hab
        _ = Spec.map (CommRingCat.ofHom ψ) ≫
            Spec.map (CommRingCat.ofHom (e i0)) := by rw [hψ]
        _ = Spec.map (CommRingCat.ofHom (ψ.comp (e i0))) := by
            rw [← AlgebraicGeometry.Spec.map_comp]
            simp
    rw [hcomp]
  have hγ2 : yoneda.preimage (γ.hom ≫ (EtaleSiteHom.φ π2).hom) =
      Spec.map (CommRingCat.ofHom
        (φD.comp (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom)) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
    rw [hpre (hγφ (chartFibreLift_snd hW hv p q) hq), hnat g, ← Category.assoc]
    congr 2
    rw [← AlgebraicGeometry.Spec.map_comp]
    simp
  obtain ⟨i, hi⟩ := hexh ψ γ hγ1
  -- A ring homomorphism from the function field of the affine integral
  -- chart is recovered from its canonical generic morphism (as in
  -- `genericOrbit_permutation`).
  have hinj : ∀ {φ ψ₀ : U.functionField →+* Ω'},
      Spec.map (CommRingCat.ofHom φ) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U =
        Spec.map (CommRingCat.ofHom ψ₀) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U →
      φ = ψ₀ := by
    intro φ ψ₀ h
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
    have hformula : ∀ χ : U.functionField →+* Ω',
        (Spec.map (CommRingCat.ofHom χ) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U).appTop =
          U.germToFunctionField ⊤ ≫ CommRingCat.ofHom χ ≫
            (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of Ω')).inv := by
      intro χ
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, hfrom,
        AlgebraicGeometry.Spec.map_appTop]
      calc U.germToFunctionField ⊤ ≫
            (AlgebraicGeometry.Scheme.ΓSpecIso U.functionField).inv ≫
              (AlgebraicGeometry.Scheme.ΓSpecIso U.functionField).hom ≫
                CommRingCat.ofHom χ ≫
                  (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of Ω')).inv
          = U.germToFunctionField ⊤ ≫
              ((AlgebraicGeometry.Scheme.ΓSpecIso U.functionField).inv ≫
                (AlgebraicGeometry.Scheme.ΓSpecIso U.functionField).hom) ≫
                CommRingCat.ofHom χ ≫
                  (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of Ω')).inv := by
            simp only [Category.assoc]
        _ = U.germToFunctionField ⊤ ≫ CommRingCat.ofHom χ ≫
              (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of Ω')).inv := by
            rw [Iso.inv_hom_id]
            simp only [Category.assoc, Category.id_comp]
    have htop : (Spec.map (CommRingCat.ofHom φ) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U).appTop =
        (Spec.map (CommRingCat.ofHom ψ₀) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U).appTop :=
      congrArg AlgebraicGeometry.Scheme.Hom.appTop h
    rw [hformula φ, hformula ψ₀] at htop
    have htop' : (U.germToFunctionField ⊤ ≫ CommRingCat.ofHom φ) ≫
          (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of Ω')).inv =
        (U.germToFunctionField ⊤ ≫ CommRingCat.ofHom ψ₀) ≫
          (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of Ω')).inv := by
      exact (Category.assoc _ _ _).trans (htop.trans (Category.assoc _ _ _).symm)
    have htop2 : U.germToFunctionField ⊤ ≫ CommRingCat.ofHom φ =
        U.germToFunctionField ⊤ ≫ CommRingCat.ofHom ψ₀ :=
      (cancel_mono _).mp htop'
    have happ : ∀ s : Γ(U, (⊤ : U.Opens)),
        φ (algebraMap Γ(U, (⊤ : U.Opens)) U.functionField s) =
          ψ₀ (algebraMap Γ(U, (⊤ : U.Opens)) U.functionField s) := by
      intro s
      have e : (U.germToFunctionField ⊤ ≫ CommRingCat.ofHom φ) s =
          (U.germToFunctionField ⊤ ≫ CommRingCat.ofHom ψ₀) s := by
        rw [htop2]
      exact e
    have hinjφ : Function.Injective
        (φ.comp (algebraMap Γ(U, (⊤ : U.Opens)) U.functionField)) :=
      φ.injective.comp (IsFractionRing.injective Γ(U, (⊤ : U.Opens)) U.functionField)
    have h1 := IsFractionRing.lift_unique hinjφ (f := ψ₀) (fun x => (happ x).symm)
    have h2 := IsFractionRing.lift_unique hinjφ (f := φ) (fun x => rfl)
    exact h2.symm.trans h1
  have heq : φD.comp
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom =
      ψ.comp (e i) :=
    hinj (hγ2.symm.trans hi)
  refine ⟨Ω', instΩ', φD, ψ, hagree_pt, i, fun a => ?_⟩
  have h := congrFun (congrArg DFunLike.coe heq) a
  simpa using h

end HodgeAtoms.Stack
