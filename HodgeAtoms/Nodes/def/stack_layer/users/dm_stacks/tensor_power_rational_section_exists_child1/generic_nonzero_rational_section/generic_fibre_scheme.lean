module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents
import StacksFrontier.AlgebraicGeometry.Etale.DescentEffectivity.HenselianCase
import StacksFrontier.AlgebraicGeometry.Groupoids.GroupSchemeProperties.InvariantAffineOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_equiv_rel_exists_invariant_affine_open.generic_orbit

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The base change of a morphism from an affine scheme to the spectrum of a field is
quasi-compact: the morphism from the field spectrum is affine (its source has one point),
hence so is its base change, and the fibre over the field is compact. -/
private theorem quasiCompact_snd_pullback_spec {B U : Scheme.{u}} [IsAffine U]
    (π : U ⟶ B) {K : Type u} [Field K] (g1 : Spec (CommRingCat.of K) ⟶ B) :
    QuasiCompact (pullback.snd π g1) := by
  classical
  have hg1aff : IsAffineHom g1 := by
    refine ⟨fun V _ => ?_⟩
    by_cases hpt : IsLocalRing.closedPoint K ∈ g1 ⁻¹ᵁ V
    · have heq : g1 ⁻¹ᵁ V = ⊤ := by
        apply top_unique
        intro x _
        have hx : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
        rw [hx]
        exact hpt
      rw [heq]
      exact isAffineOpen_top _
    · have heq : g1 ⁻¹ᵁ V = ⊥ := by
        apply le_antisymm _ bot_le
        intro x hx
        have hx2 : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
        rw [hx2] at hx
        exact (hpt hx).elim
      rw [heq]
      exact isAffineOpen_bot _
  have : CompactSpace ↥(pullback π g1) := by
    have h1 : QuasiCompact (pullback.fst π g1) := by infer_instance
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst π g1)
  infer_instance

/-- A finite pair map makes the first fibre quasi-compact over the generic point. -/
private theorem quasiCompact_genericFibre_of_finite_pair {B U G : Scheme.{u}} [IsAffine U]
    [AlgebraicGeometry.IsIntegral U] (π : U ⟶ B) (f1 f2 : G ⟶ U) (hf : f1 ≫ π = f2 ≫ π)
    (hfin : IsFinite (pullback.lift f1 f2 hf)) :
    QuasiCompact (pullback.snd f1 (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U)) := by
  classical
  set η := TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U with hη
  have : QuasiCompact (pullback.snd π (η ≫ π)) := quasiCompact_snd_pullback_spec π (η ≫ π)
  -- The generic fibre `P` maps finitely to the fibre of `π` over the generic point's image.
  set F := pullback π (η ≫ π) with hF
  set j : F ⟶ pullback π π := pullback.lift (pullback.snd π (η ≫ π) ≫ η)
    (pullback.fst π (η ≫ π)) (by rw [Category.assoc]; exact pullback.condition.symm) with hj
  set PtoF : pullback f1 η ⟶ F := pullback.lift (pullback.fst f1 η ≫ f2)
    (pullback.snd f1 η) (by
      rw [Category.assoc, ← hf, ← Category.assoc, pullback.condition, Category.assoc]) with hPtoF
  have hPtoFfst : PtoF ≫ pullback.fst π (η ≫ π) = pullback.fst f1 η ≫ f2 :=
    pullback.lift_fst ..
  have hPtoFsnd : PtoF ≫ pullback.snd π (η ≫ π) = pullback.snd f1 η :=
    pullback.lift_snd ..
  set homPF : pullback j (pullback.lift f1 f2 hf) ⟶ pullback f1 η :=
    pullback.lift (pullback.snd j (pullback.lift f1 f2 hf)) (pullback.fst j _ ≫
      pullback.snd π (η ≫ π)) (by
        calc pullback.snd j (pullback.lift f1 f2 hf) ≫ f1
            = pullback.snd j (pullback.lift f1 f2 hf) ≫
                (pullback.lift f1 f2 hf ≫ pullback.fst π π) := by rw [pullback.lift_fst]
          _ = (pullback.snd j (pullback.lift f1 f2 hf) ≫
                pullback.lift f1 f2 hf) ≫ pullback.fst π π := (Category.assoc ..).symm
          _ = (pullback.fst j (pullback.lift f1 f2 hf) ≫ j) ≫ pullback.fst π π := by
            rw [pullback.condition]
          _ = pullback.fst j (pullback.lift f1 f2 hf) ≫ (j ≫ pullback.fst π π) :=
            Category.assoc ..
          _ = pullback.fst j (pullback.lift f1 f2 hf) ≫
              (pullback.snd π (η ≫ π) ≫ η) := by rw [hj, pullback.lift_fst]
          _ = (pullback.fst j (pullback.lift f1 f2 hf) ≫
              pullback.snd π (η ≫ π)) ≫ η := (Category.assoc ..).symm) with hhomPF
  set invPF : pullback f1 η ⟶ pullback j (pullback.lift f1 f2 hf) :=
    pullback.lift PtoF (pullback.fst f1 η) (by
        apply pullback.hom_ext
        · calc (PtoF ≫ j) ≫ pullback.fst π π = PtoF ≫ (j ≫ pullback.fst π π) :=
              Category.assoc ..
            _ = PtoF ≫ (pullback.snd π (η ≫ π) ≫ η) := by rw [hj, pullback.lift_fst]
            _ = pullback.snd f1 η ≫ η := by rw [← Category.assoc, hPtoFsnd]
            _ = pullback.fst f1 η ≫ f1 := pullback.condition.symm
            _ = pullback.fst f1 η ≫ (pullback.lift f1 f2 hf ≫ pullback.fst π π) := by
              rw [pullback.lift_fst]
            _ = (pullback.fst f1 η ≫ pullback.lift f1 f2 hf) ≫ pullback.fst π π :=
              (Category.assoc ..).symm
        · calc (PtoF ≫ j) ≫ pullback.snd π π = PtoF ≫ (j ≫ pullback.snd π π) :=
              Category.assoc ..
            _ = PtoF ≫ pullback.fst π (η ≫ π) := by rw [hj, pullback.lift_snd]
            _ = pullback.fst f1 η ≫ f2 := hPtoFfst
            _ = pullback.fst f1 η ≫ (pullback.lift f1 f2 hf ≫ pullback.snd π π) := by
              rw [pullback.lift_snd]
            _ = (pullback.fst f1 η ≫ pullback.lift f1 f2 hf) ≫ pullback.snd π π :=
              (Category.assoc ..).symm) with hinvPF
  have hhom_inv : homPF ≫ invPF = 𝟙 (pullback j (pullback.lift f1 f2 hf)) := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [hhomPF, hinvPF, hPtoFfst, Category.assoc]
        calc pullback.snd j (pullback.lift f1 f2 hf) ≫ f2
            = pullback.snd j (pullback.lift f1 f2 hf) ≫
                (pullback.lift f1 f2 hf ≫ pullback.snd π π) := by rw [pullback.lift_snd]
          _ = (pullback.snd j (pullback.lift f1 f2 hf) ≫
                pullback.lift f1 f2 hf) ≫ pullback.snd π π := (Category.assoc ..).symm
          _ = (pullback.fst j (pullback.lift f1 f2 hf) ≫ j) ≫ pullback.snd π π := by
            rw [pullback.condition]
          _ = pullback.fst j (pullback.lift f1 f2 hf) ≫ (j ≫ pullback.snd π π) :=
            Category.assoc ..
          _ = pullback.fst j (pullback.lift f1 f2 hf) ≫ pullback.fst π (η ≫ π) := by
            rw [hj, pullback.lift_snd]
      · calc ((homPF ≫ invPF) ≫ pullback.fst j (pullback.lift f1 f2 hf)) ≫
            pullback.snd π (η ≫ π)
            = homPF ≫ ((invPF ≫ pullback.fst j (pullback.lift f1 f2 hf)) ≫
                pullback.snd π (η ≫ π)) := by
              rw [Category.assoc, Category.assoc, Category.assoc]
          _ = homPF ≫ (PtoF ≫ pullback.snd π (η ≫ π)) := by
              rw [hinvPF, pullback.lift_fst]
          _ = homPF ≫ pullback.snd f1 η := by rw [hPtoFsnd]
          _ = pullback.fst j (pullback.lift f1 f2 hf) ≫ pullback.snd π (η ≫ π) := by
              rw [hhomPF, pullback.lift_snd]
          _ = (𝟙 (pullback j (pullback.lift f1 f2 hf)) ≫
                pullback.fst j (pullback.lift f1 f2 hf)) ≫ pullback.snd π (η ≫ π) := by
              rw [Category.id_comp]
    · simp [hhomPF, hinvPF, Category.assoc]
  have hinv_hom : invPF ≫ homPF = 𝟙 (pullback f1 η) := by
    apply pullback.hom_ext <;>
      simp [hhomPF, hinvPF, hPtoFsnd, Category.assoc]
  have : IsFinite PtoF := by
    have h1 : PtoF = invPF ≫ pullback.fst j (pullback.lift f1 f2 hf) :=
      (pullback.lift_fst PtoF (pullback.fst f1 η) _).symm
    rw [h1]
    have : IsIso invPF := ⟨homPF, hinv_hom, hhom_inv⟩
    infer_instance

  rw [← hPtoFsnd]
  infer_instance

/-- The generic fibre of the first of two étale maps with finite pair map is finite
étale, and its other projection also factors through the generic point. -/
@[blueprint "generic_fibre_scheme_etale_pair"]
theorem exists_finiteEtaleAlgebra_genericFibre {B U G : Scheme.{u}} [IsAffine U]
    [AlgebraicGeometry.IsIntegral U] [Nonempty U] (π : U ⟶ B)
    (f1 f2 : G ⟶ U) [Etale f1] [Etale f2] (hf : f1 ≫ π = f2 ≫ π)
    (hfin : IsFinite (CategoryTheory.Limits.pullback.lift f1 f2 hf)) :
    ∃ (A : Type u) (instA : CommRing A) (instAlg : Algebra U.functionField A)
      (instEt : Algebra.Etale U.functionField A) (instFin : Module.Finite U.functionField A),
      letI := instA
      letI := instAlg
      letI := instEt
      letI := instFin
      ∃ (e : Spec (CommRingCat.of A) ≅
          CategoryTheory.Limits.pullback f1 (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U))
        (e2 : U.functionField →+* A),
        e.hom ≫ CategoryTheory.Limits.pullback.snd f1
            (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) =
          Spec.map (CommRingCat.ofHom (algebraMap U.functionField A)) ∧
        e.hom ≫ CategoryTheory.Limits.pullback.fst f1
            (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) ≫ f2 =
          Spec.map (CommRingCat.ofHom e2) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
  classical
  set η := TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U with hη
  have : QuasiCompact (pullback.snd f1 η) :=
    quasiCompact_genericFibre_of_finite_pair π f1 f2 hf hfin
  have : Etale (pullback.snd f1 η) := by infer_instance
  have : LocallyQuasiFinite (pullback.snd f1 η) := by infer_instance
  have : IsFinite (pullback.snd f1 η) := IsFinite.of_locallyQuasiFinite _
  have : IsAffine (pullback f1 η) := isAffine_of_isAffineHom (pullback.snd f1 η)
  obtain ⟨A, instA, χ, eP, heP⟩ := Stacks.AlgebraicGeometry.exists_iso_spec_comp_specMap_eq
    (pullback.snd f1 η)
  let : Algebra U.functionField A := χ.toAlgebra
  have hχmap : Spec.map (CommRingCat.ofHom χ) = eP.inv ≫ pullback.snd f1 η :=
    (Iso.eq_inv_comp eP).mpr heP
  have : IsIso eP.inv := inferInstanceAs (IsIso eP.inv)
  have : Etale eP.inv := by infer_instance
  have : Etale (Spec.map (CommRingCat.ofHom χ)) :=
    hχmap.symm ▸ MorphismProperty.comp_mem @Etale eP.inv (pullback.snd f1 η)
      inferInstance inferInstance
  have : IsFinite (Spec.map (CommRingCat.ofHom χ)) :=
    hχmap.symm ▸ MorphismProperty.comp_mem @IsFinite eP.inv (pullback.snd f1 η)
      inferInstance inferInstance
  have hEtA : Algebra.Etale U.functionField A :=
    (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom χ)).mp inferInstance
  have hFinA : Module.Finite U.functionField A :=
    (IsFinite.SpecMap_iff (CommRingCat.ofHom χ)).mp inferInstance
  -- The two scheme morphisms from `Spec A` to the chart, and their ring homs.
  set m2 : Spec (CommRingCat.of A) ⟶ U := eP.inv ≫ pullback.fst f1 η ≫ f2 with hm2
  let φ2 := m2.appTop.hom
  have hunit : ∀ a : Γ(U, ⊤), a ≠ 0 → IsUnit (φ2 a) := by
    intro a ha
    apply Stacks.AlgebraicGeometry.isUnit_of_basicOpen_eq_top (m2.appTop a)
    refine (Scheme.preimage_basicOpen m2 a).symm.trans ?_
    apply top_unique
    intro q _
    have hs : f1 (pullback.fst f1 η (eP.inv q)) = genericPoint U := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      have hgen : IsGenericPoint (η (pullback.snd f1 η (eP.inv q))) Set.univ := by
        apply Set.eq_univ_of_forall
        intro x
        rw [mem_closure_iff]
        intro o ho hx
        let V : U.Opens := ⟨o, ho⟩
        have : Nonempty V := ⟨x, hx⟩
        have hm : pullback.snd f1 η (eP.inv q) ∈ η ⁻¹ᵁ V := by
          have hpre : η ⁻¹ᵁ V = ⊤ :=
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_preimage V
          rw [hpre]
          trivial
        exact ⟨_, hm, Set.mem_singleton _⟩
      exact hgen.eq (genericPoint_spec ↥U)
    have ht : m2 q = genericPoint U :=
      etale_pair_apply_eq_genericPoint f1 f2 _ hs
    show m2 q ∈ U.basicOpen a
    rw [ht]
    exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem_basicOpen ha
  -- Assemble `e2` from the fraction-ring universal property.
  have : IsFractionRing Γ(U, ⊤) U.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen U ⊤
      (isAffineOpen_top U)
  set gA : Γ(Spec (CommRingCat.of A), ⊤) →+* A :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom with hgA
  set φ2A : Γ(U, ⊤) →+* A := gA.comp φ2 with hφ2A
  set e2 : U.functionField →+* A := IsLocalization.lift (g := φ2A)
    (fun b => by
      have hb0 : (b : Γ(U, ⊤)) ≠ 0 := (mem_nonZeroDivisors_iff_ne_zero).mp b.property
      exact (hunit b hb0).map gA) with he2def
  have he2comp : e2.comp (algebraMap Γ(U, ⊤) U.functionField) = φ2A :=
    IsLocalization.lift_comp _
  have hm2eq : m2 = Spec.map (CommRingCat.ofHom e2) ≫ η := by
    apply AlgebraicGeometry.ext_of_isAffine
    have happTop : m2.appTop = (Spec.map (CommRingCat.ofHom e2) ≫ η).appTop := by
      apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of A)).hom).mp
      apply CommRingCat.hom_ext
      show gA.comp m2.appTop.hom = gA.comp (Spec.map (CommRingCat.ofHom e2) ≫ η).appTop.hom
      have hnat : gA.comp (Spec.map (CommRingCat.ofHom e2)).appTop.hom =
          e2.comp (Scheme.ΓSpecIso U.functionField).hom.hom :=
        congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e2))
      have hθ : (Scheme.ΓSpecIso U.functionField).hom.hom.comp η.appTop.hom =
          algebraMap Γ(U, ⊤) U.functionField := by
        have hcat : η.appTop ≫ (Scheme.ΓSpecIso U.functionField).hom =
            U.germToFunctionField ⊤ := by
          calc η.appTop ≫ (Scheme.ΓSpecIso U.functionField).hom
              = (U.germToFunctionField ⊤ ≫ (Scheme.ΓSpecIso U.functionField).inv ≫
                  (Spec U.functionField).presheaf.map (homOfLE le_top).op) ≫
                  (Scheme.ΓSpecIso U.functionField).hom := by
                show ((TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U).app ⊤) ≫
                    (Scheme.ΓSpecIso U.functionField).hom = _
                rw [TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_app]
                rfl
            _ = U.germToFunctionField ⊤ := by
                simp [Category.assoc]
        have h2 := congrArg CommRingCat.Hom.hom hcat
        simpa [CommRingCat.hom_comp, RingHom.algebraMap_toAlgebra] using h2
      calc gA.comp m2.appTop.hom = φ2A := by rw [hφ2A]
        _ = e2.comp (algebraMap Γ(U, ⊤) U.functionField) := he2comp.symm
        _ = e2.comp ((Scheme.ΓSpecIso U.functionField).hom.hom.comp η.appTop.hom) := by
          rw [hθ]
        _ = (e2.comp (Scheme.ΓSpecIso U.functionField).hom.hom).comp η.appTop.hom :=
          (RingHom.comp_assoc ..).symm
        _ = (gA.comp (Spec.map (CommRingCat.ofHom e2)).appTop.hom).comp η.appTop.hom := by
          rw [hnat]
        _ = gA.comp ((Spec.map (CommRingCat.ofHom e2)).appTop.hom.comp η.appTop.hom) :=
          RingHom.comp_assoc ..
        _ = gA.comp (Spec.map (CommRingCat.ofHom e2) ≫ η).appTop.hom := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
    exact happTop
  have key1 : eP.inv ≫ pullback.snd f1 η =
      Spec.map (CommRingCat.ofHom (algebraMap U.functionField A)) := by
    rw [← hχmap]
    congr 1
  have key2 : eP.inv ≫ pullback.fst f1 η ≫ f2 =
      Spec.map (CommRingCat.ofHom e2) ≫ η := hm2eq
  exact ⟨A, instA, χ.toAlgebra, hEtA, hFinA, eP.symm, e2, key1, key2⟩

end HodgeAtoms.Stack
