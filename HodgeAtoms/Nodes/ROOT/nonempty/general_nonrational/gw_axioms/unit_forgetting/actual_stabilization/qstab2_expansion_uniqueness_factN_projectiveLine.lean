module

public meta import HodgeAtoms.Blueprint.Attr

public import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_h1_zero
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.valuative_uniqueness.component_smooth
public import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
public import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.Chart
public import StacksFrontier.AlgebraicGeometry.Divisors.Norm.NonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier
public import StacksFrontier.AlgebraicGeometry.LocalCohomology.CodimensionOneObstruction.PrimeIdealOfTop
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.GeneralLinear
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Translation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.rigidity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.projective_line_model_charts

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace Polynomial
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

noncomputable section

def linearFunctional (K : Type u) [Field K] (i : Fin 2) (a : K) : (Fin 2 → K) →ₗ[K] K where
  toFun m := m i + m i.rev * a
  map_add' m n := by
    simp only [Pi.add_apply]
    ring
  map_smul' c m := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma pointCoordinates_eq_lift (K : Type u) [Field K] (i : Fin 2) (a : K) :
    (projectiveLine.pointCoordinates K (RingHom.id K) i a) =
      (SymmetricAlgebra.lift (R := K) (M := Fin 2 → K) (linearFunctional K i a)).toRingHom := by
  let F : SymmetricAlgebra K (Fin 2 → K) →ₐ[K] K :=
    { toRingHom := projectiveLine.pointCoordinates K (RingHom.id K) i a
      commutes' := fun r => by
        simpa using projectiveLine.pointCoordinates_algebraMap K (RingHom.id K) i a r }
  let G : SymmetricAlgebra K (Fin 2 → K) →ₐ[K] K :=
    SymmetricAlgebra.lift (R := K) (M := Fin 2 → K) (linearFunctional K i a)
  have hFG : F = G := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro m
    change F (SymmetricAlgebra.ι K (Fin 2 → K) m) = G (SymmetricAlgebra.ι K (Fin 2 → K) m)
    have hF : F (SymmetricAlgebra.ι K (Fin 2 → K) m) = m i + m i.rev * a :=
      projectiveLine.pointCoordinates_ι K (RingHom.id K) i a m
    have hG : G (SymmetricAlgebra.ι K (Fin 2 → K) m) = m i + m i.rev * a := by
      change SymmetricAlgebra.lift (R := K) (M := Fin 2 → K) (linearFunctional K i a)
        (SymmetricAlgebra.ι K (Fin 2 → K) m) = _
      exact SymmetricAlgebra.lift_ι_apply _ _
    exact hF.trans hG.symm
  exact congrArg AlgHom.toRingHom hFG


lemma pointCoordinates_comp_gradedMap (K : Type u) [Field K] (i : Fin 2) (a : K)
    (e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) :
    (projectiveLine.pointCoordinates K (RingHom.id K) i a).comp
        (SymmetricAlgebra.gradedMap K e.toLinearMap).toRingHom =
      (SymmetricAlgebra.lift (R := K) (M := Fin 2 → K)
        (linearFunctional K i a |>.comp e.toLinearMap)).toRingHom := by
  apply RingHom.ext
  intro x
  rw [pointCoordinates_eq_lift K i a]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  change (SymmetricAlgebra.lift (R := K) (M := Fin 2 → K) (linearFunctional K i a))
      ((SymmetricAlgebra.gradedMap K e.toLinearMap) x) = _
  rw [SymmetricAlgebra.gradedMap_apply]
  rw [SymmetricAlgebra.lift_map_apply]

lemma linearFunctional_comp_swap_zero (K : Type u) [Field K] :
    (linearFunctional K 0 0).comp
        ({ toFun := fun m : Fin 2 → K => ![m 1, m 0]
           map_add' := fun m n => by ext j; fin_cases j <;> simp
           map_smul' := fun c m => by ext j; fin_cases j <;> simp } :
          (Fin 2 → K) →ₗ[K] (Fin 2 → K)) =
      linearFunctional K 1 0 := by
  apply LinearMap.ext
  intro m
  simp [linearFunctional]

end

end HodgeAtoms

namespace HodgeAtoms

noncomputable section

def swapLinearEquiv (K : Type u) [Field K] : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) where
  toFun m := ![m 1, m 0]
  invFun m := ![m 1, m 0]
  map_add' m n := by ext j; fin_cases j <;> simp
  map_smul' c m := by ext j; fin_cases j <;> simp
  left_inv m := by ext j; fin_cases j <;> rfl
  right_inv m := by ext j; fin_cases j <;> rfl

lemma polynomialPoint_zero_zero_comp_swap (K : Type u) [Field K] :
    projectiveLine.polynomialPoint K (RingHom.id K) 0 0 ≫
        (Proj.symmetricAlgebraMapIso K (swapLinearEquiv K)).hom =
      projectiveLine.polynomialPoint K (RingHom.id K) 1 0 := by
  rw [projectiveLine.polynomialPoint_comp_symmetricAlgebraMapIso_hom,
      projectiveLine.polynomialPoint_eq_fromGlobalSections]
  -- compare ring homs
  have hhom :
      ((Scheme.ΓSpecIso (.of K)).inv.hom.comp
          (projectiveLine.pointCoordinates K (RingHom.id K) 0 0)).comp
          (SymmetricAlgebra.gradedMap K (swapLinearEquiv K).toLinearMap).toRingHom =
        (Scheme.ΓSpecIso (.of K)).inv.hom.comp
          (projectiveLine.pointCoordinates K (RingHom.id K) 1 0) := by
    rw [RingHom.comp_assoc]
    congr 1
    rw [pointCoordinates_comp_gradedMap K 0 0 (swapLinearEquiv K)]
    have hlin : (linearFunctional K 0 0).comp (swapLinearEquiv K).toLinearMap =
        linearFunctional K 1 0 := by
      simpa [swapLinearEquiv] using linearFunctional_comp_swap_zero K
    rw [hlin, ← pointCoordinates_eq_lift K 1 0]
  exact AlgebraicGeometry.Proj.fromOfGlobalSections.congr_simp
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) _ _ hhom _

end

end HodgeAtoms

namespace HodgeAtoms

noncomputable section


lemma exists_automorphism_send_to_infinity (K : Type u) [Field K]
    (y : Spec (.of K) ⟶ projectiveLine K)
    (hy : y ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _) :
    ∃ e : projectiveLine K ≅ projectiveLine K,
      e.hom ≫ (projectiveLine K ↘ Spec (.of K)) = (projectiveLine K ↘ Spec (.of K)) ∧
      y ≫ e.hom = projectiveLine.polynomialPoint K (RingHom.id K) 1 0 := by
  let c : Spec (.of K) := IsLocalRing.closedPoint K
  have hsub : Subsingleton (Spec (.of K)) := inferInstance
  by_cases hmem : y c ∈ Set.range (projectiveLine.polynomialChartι K 0)
  · have hr : Set.range y ⊆ Set.range (projectiveLine.polynomialChartι K 0) := by
      rintro p ⟨q, rfl⟩
      have hq : q = c := Subsingleton.elim _ _
      rw [hq]
      exact hmem
    have hy' : y ≫ (projectiveLine K ↘ Spec (.of K)) =
        Spec.map (CommRingCat.ofHom (RingHom.id K)) := by
      simpa using hy
    obtain ⟨a, rfl⟩ := HodgeAtoms.exists_eq_polynomialPoint (RingHom.id K) 0 y hy' hr
    by_cases ha : a = 0
    · subst ha
      let es := swapLinearEquiv K
      refine ⟨Proj.symmetricAlgebraMapIso K es, ?_, ?_⟩
      · simpa only [TauCeti.SymmetricAlgebra.over_eq_projToSpec] using
          (AlgebraicGeometry.Proj.symmetricAlgebraMapIso_hom_projToSpec (R := K)
            (M := Fin 2 → K) (N := Fin 2 → K) es)
      · exact polynomialPoint_zero_zero_comp_swap K
    · let c0 : K := -a⁻¹
      have hrev : projectiveLine.polynomialPoint K (RingHom.id K) 0 a =
          projectiveLine.polynomialPoint K (RingHom.id K) 1 a⁻¹ := by
        simpa using projectiveLine.polynomialPoint_rev_of_mul_eq_one K (RingHom.id K) 0
          (a := a) (b := a⁻¹) (mul_inv_cancel₀ ha)
      have hgoal : projectiveLine.polynomialPoint K (RingHom.id K) 1 a⁻¹ ≫
          (projectiveLine.translationBy K c0).hom =
          projectiveLine.polynomialPoint K (RingHom.id K) 1 0 := by
        rw [projectiveLine.polynomialPoint_comp_translationBy]
        simp [c0]
      refine ⟨projectiveLine.translationBy K c0, ?_, ?_⟩
      · exact projectiveLine.translationBy_hom_over K c0
      · rw [hrev]
        exact hgoal
  · have hyc : y c = projectiveLine.infinity K := by
      have : y c ∈ (Set.range (projectiveLine.polynomialChartι K 0))ᶜ := hmem
      simpa [projectiveLine.compl_range_polynomialChartι] using this
    have hr : Set.range y ⊆ Set.range (projectiveLine.polynomialChartι K 1) := by
      intro p hp
      obtain ⟨q, rfl⟩ := hp
      have hq : q = c := Subsingleton.elim _ _
      subst hq
      rw [hyc]
      have hinfmem : projectiveLine.infinity K ∈
          Set.range (projectiveLine.polynomialPoint K (RingHom.id K) 1 0) := by
        rw [HodgeAtoms.range_polynomialPoint_zero (R := K) (i := 1) (j := 0) (by decide),
          projectiveLine.compl_range_polynomialChartι]
        exact Set.mem_singleton _
      obtain ⟨q, hq⟩ := hinfmem
      rw [← hq]
      exact projectiveLine.polynomialPoint_mem_range_polynomialChartι K (RingHom.id K) 1 0 q
    have hy' : y ≫ (projectiveLine K ↘ Spec (.of K)) =
        Spec.map (CommRingCat.ofHom (RingHom.id K)) := by
      simpa using hy
    obtain ⟨a, rfl⟩ := HodgeAtoms.exists_eq_polynomialPoint (RingHom.id K) 1 y hy' hr
    have hc0 : c.asIdeal = ⊥ := Ideal.eq_bot_of_prime c.asIdeal
    have hnot : ¬ a ∉ c.asIdeal := by
      rw [← projectiveLine.polynomialPoint_mem_range_polynomialChartι_iff_of_ne K
        (f := RingHom.id K) (i := 1) (j := 0) (by decide) a c]
      exact hmem
    have hamem : a ∈ c.asIdeal := not_not.mp hnot
    have ha0 : a = 0 := by simpa [hc0] using hamem
    subst ha0
    refine ⟨Iso.refl _, ?_, ?_⟩
    · simp
    · simp

end

lemma exists_factor_irreducibleComponent_of_mem
    {K : Type u} [Field K] {X : Scheme.{u}} [IsNoetherian X]
    {E : Set X} (hE : E ∈ irreducibleComponents X)
    (f : Spec (.of K) ⟶ X) (hf : f (IsLocalRing.closedPoint K) ∈ E) :
    ∃ g : Spec (.of K) ⟶ X.irreducibleComponent E hE,
      g ≫ X.irreducibleComponentι E hE = f := by
  let I := X.irreducibleComponentIdeal E hE
  change ∃ g : Spec (.of K) ⟶ I.subscheme, g ≫ I.subschemeι = f
  rw [← Stacks.Divisors.le_ker_iff_factorsThrough I f]
  apply AlgebraicGeometry.Scheme.IdealSheafData.le_ker_of_forall_exists I f
  intro p
  have hp_eq : p = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  have hfp : f p ∈ E := by rw [hp_eq]; exact hf
  obtain ⟨U, hfU⟩ := Stacks.Divisors.exists_affineOpens_mem (X := X) (f p)
  refine ⟨U, f ⁻¹ᵁ U.val, le_rfl, hfU, ?_⟩
  have hpre : f ⁻¹ᵁ U.val = ⊤ := by
    ext q
    constructor
    · intro _; trivial
    · intro _
      have hq : q = p := Subsingleton.elim _ _
      rw [hq]
      exact hfU
  have hP : IsAffineOpen (f ⁻¹ᵁ U.val) := by
    rw [hpre]
    exact isAffineOpen_top _
  have hpU : p ∈ f ⁻¹ᵁ U.val := hfU
  have hcc := Stacks.AlgebraicGeometry.comap_primeIdealOf_app f U.property hP hpU
  -- hcc : comap (f.app U) (hP.primeIdealOf ...) = U.primeIdealOf ...
  have hP0 : ((hP.primeIdealOf ⟨p, hpU⟩).asIdeal) = ⊥ := by
    let e : Γ(Spec (.of K), f ⁻¹ᵁ U.val) ≃+* K :=
      ((Spec (.of K)).presheaf.mapIso (eqToIso hpre.symm).op).commRingCatIsoToRingEquiv.trans
        (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
    ext x
    simp only [Ideal.mem_bot]
    constructor
    · intro hx
      by_contra hx0
      have hne : e x ≠ 0 := by
        intro h
        apply hx0
        apply e.injective
        rw [h, map_zero]
      have huK : IsUnit (e x) := isUnit_iff_ne_zero.mpr hne
      have hu : IsUnit x :=
        (MulEquiv.isUnit_map (f := e.toMulEquiv)).mp (by simpa using huK)
      exact (hP.primeIdealOf ⟨p, hpU⟩).isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hx hu)
    · intro hx; rw [hx]; exact (hP.primeIdealOf ⟨p, hpU⟩).asIdeal.zero_mem
  have hker : RingHom.ker (f.app U.val).hom =
      (U.property.primeIdealOf ⟨f p, hfU⟩).asIdeal := by
    rw [← hcc]
    change RingHom.ker (f.app U.val).hom =
      Ideal.comap (f.app U.val).hom (hP.primeIdealOf ⟨p, hpU⟩).asIdeal
    rw [hP0]
    rfl
  have happ : f.appLE U.val (f ⁻¹ᵁ U.val) le_rfl = f.app U.val := by
    rw [Scheme.Hom.appLE_eq_app]
  have hfps : f p ∈ I.support := by
    change f p ∈ E
    exact hfp
  rw [happ, hker]
  exact Stacks.AlgebraicGeometry.ideal_le_primeIdealOf I U.property hfU hfps


end HodgeAtoms

namespace HodgeAtoms

noncomputable section


theorem exists_iso_projectiveLine_of_irreducibleComponent
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) [PrestableFamily p] [IsNoetherian X]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    {E : Set X} (hE : E ∈ irreducibleComponents X)
    (f : Spec (.of K) ⟶ X) (hfbase : f ≫ p = 𝟙 _)
    (hfmem : f (IsLocalRing.closedPoint K) ∈ E) :
    ∃ (e : X.irreducibleComponent E hE ≅ projectiveLine K)
      (fC : Spec (.of K) ⟶ X.irreducibleComponent E hE),
      fC ≫ X.irreducibleComponentι E hE = f ∧
      e.hom ≫ (projectiveLine K ↘ Spec (.of K)) =
        X.irreducibleComponentι E hE ≫ p ∧
      fC ≫ e.hom = projectiveLine.polynomialPoint K (RingHom.id K) 1 0 := by
  let C := X.irreducibleComponent E hE
  let i := X.irreducibleComponentι E hE
  letI : C.Over (Spec (.of K)) := ⟨i ≫ p⟩
  have hsm : Smooth (i ≫ p) :=
    HodgeAtoms.Stack.smooth_irreducibleComponent_of_prestable_genusZero K p hX hE
  have hgeom : AlgebraicGeometry.GeometricallyReduced p :=
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.geometricallyReduced
      (inferInstance : TauCeti.AlgebraicGeometry.PrestableFamily p).atWorstNodalOfRelativeDimensionOne
  haveI : AlgebraicGeometry.IsReduced (pullback p (𝟙 (Spec (.of K)))) :=
    AlgebraicGeometry.pullback_of_geometrically hgeom.geometrically_isReduced K (𝟙 _)
  haveI : AlgebraicGeometry.IsReduced X :=
    AlgebraicGeometry.isReduced_of_isOpenImmersion (inv (pullback.fst p (𝟙 (Spec (.of K)))))
  have hred : AlgebraicGeometry.IsReduced (X.irreducibleComponentIdeal E hE).subscheme := by
    rw [Scheme.irreducibleComponentIdeal_def]
    exact AlgebraicGeometry.Scheme.Hom.isReduced_image _
  haveI : AlgebraicGeometry.IsReduced C := hred
  haveI : IrreducibleSpace C := inferInstance
  haveI : AlgebraicGeometry.IsIntegral C :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  haveI : IsProper (C ↘ Spec (.of K)) := by
    change IsProper (i ≫ p)
    infer_instance
  haveI : IsNoetherian C := Stacks.AlgebraicGeometry.isNoetherian_of_isProper K (C ↘ Spec (.of K))
  have hpure : TauCeti.IsPureDimensional 1 X :=
    ((TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field (K := K) (d := 1) p).mp
      inferInstance).2
  have hdimE : topologicalKrullDim E = 1 := by
    have h := TauCeti.isPureDimensional_iff.mp hpure E hE
    exact_mod_cast h
  have hdimC : topologicalKrullDim C = 1 := by
    let I := X.irreducibleComponentIdeal E hE
    have hsupp : (I.support : Set X) = E := by
      ext x
      constructor
      · intro hx
        have hx' : x ∈ I.support := hx
        rw [← Scheme.IdealSheafData.mem_supportSet_iff_mem_support] at hx'
        exact hx'
      · intro hx
        have hx' : x ∈ I.supportSet := hx
        rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support] at hx'
        exact hx'
    have hhomeo : I.subscheme ≃ₜ (I.support : Set X) :=
      (Homeomorph.Set.univ I.subscheme).symm.trans
        ((I.subschemeι.isClosedEmbedding.isEmbedding.homeomorphImage _).trans
          (Homeomorph.setCongr (by rw [Set.image_univ, I.range_subschemeι])))
    have h1 := hhomeo.isHomeomorph.topologicalKrullDim_eq
    rw [hsupp] at h1
    exact h1.trans hdimE
  haveI : C.IsCurveOver K :=
    Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hdimC⟩
  haveI : Smooth (C ↘ Spec (.of K)) := hsm
  haveI : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk y) :=
    fun y => TauCeti.AlgebraicGeometry.isDiscreteValuationRing_stalk_of_smooth K y
  have hC1 : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit C.ringCatSheaf) 1) :=
    HodgeAtoms.subsingleton_cohomology_one_irreducibleComponent_of_subsingleton K p hX hE
  have hfin : Module.finrank K (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial C).obj 1) = 0 := by
    rw [InvertibleSheaf.trivial_obj,
      Scheme.Modules.finrank_cohomology_congr K (TauCeti.SheafOfModules.freePUnitIsoUnit _) 1]
    letI : Module K (Scheme.Modules.Cohomology
        (SheafOfModules.unit C.ringCatSheaf) 1) :=
      Scheme.Modules.cohomologyBaseModule K C (SheafOfModules.unit C.ringCatSheaf) 1
    have := hC1
    exact Module.finrank_zero_of_subsingleton
  obtain ⟨fC, hfC⟩ := exists_factor_irreducibleComponent_of_mem hE f hfmem
  have hfCbase : fC ≫ (C ↘ Spec (.of K)) = 𝟙 _ := by
    change fC ≫ (i ≫ p) = 𝟙 _
    rw [← Category.assoc, hfC, hfbase]
  obtain ⟨e0, he0⟩ :=
    AlgebraicGeometry.Scheme.exists_iso_projectiveLine_of_genus_eq_zero_of_section
      (X := C) (k := K) hfin (s := fC) hfCbase
  have hbase0 : e0.hom ≫ (projectiveLine K ↘ Spec (.of K)) =
      C ↘ Spec (.of K) := (Scheme.Hom.isOver_iff (Spec (.of K))).mp he0
  let y : Spec (.of K) ⟶ projectiveLine K := fC ≫ e0.hom
  have hy : y ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ := by
    show (fC ≫ e0.hom) ≫ _ = 𝟙 _
    rw [Category.assoc, hbase0]
    exact hfCbase
  obtain ⟨τ, hτover, hτy⟩ := exists_automorphism_send_to_infinity K y hy
  refine ⟨e0.trans τ, fC, hfC, ?_, ?_⟩
  · show (e0.hom ≫ τ.hom) ≫ (projectiveLine K ↘ Spec (.of K)) = _
    rw [Category.assoc, hτover, hbase0]
    rfl
  · show fC ≫ (e0.hom ≫ τ.hom) = _
    rw [← Category.assoc]
    exact hτy

end

end HodgeAtoms
