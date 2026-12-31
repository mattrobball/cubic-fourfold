module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.finite_of_finite_sections
import StacksFrontier.AlgebraicGeometry.Artin.ContractionSolutionCurveFamilyFlatStalk
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalBridges.BaseChange
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- Base change of the generic fibre along a field-valued point over the
generic point does not change the finrank of global functions: for
`s : U ⟶ A` with `A` integral, the generic fibre over `A` reduced and
locally quasi-finite over the function field, and `φ : Spec F ⟶ A` sending
the closed point to the generic point, the `F`-dimension of the global
functions of `U ×_A Spec F` equals the `K(A)`-dimension of the global
functions of the generic fibre (both zero when infinite). -/
@[blueprint "generic_pullback_finrank_base_change"]
theorem genericPullback_finrank_baseChange {U A : Scheme.{u}} (s : U ⟶ A)
    (hA : AlgebraicGeometry.IsIntegral A)
    (F : Type u) [Field F] (φ : Spec (CommRingCat.of F) ⟶ A)
    (hφ : φ (IsLocalRing.closedPoint F) = genericPoint A)
    (hred : AlgebraicGeometry.IsReduced (Limits.pullback s (A.fromSpecStalk (genericPoint A))))
    (hlqf : LocallyQuasiFinite
      (Limits.pullback.snd s (A.fromSpecStalk (genericPoint A)))) :
    (letI : Algebra F ((Limits.pullback s φ).presheaf.obj (op ⊤)) :=
        ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫
          (Limits.pullback.snd s φ).appTop).hom.toAlgebra;
      Module.finrank F ((Limits.pullback s φ).presheaf.obj (op ⊤))) =
    (letI : Algebra A.functionField
            ((Limits.pullback s (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso A.functionField).inv ≫
              (Limits.pullback.snd s (A.fromSpecStalk (genericPoint A))).appTop).hom.toAlgebra;
      Module.finrank A.functionField
        ((Limits.pullback s (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤))) := by
  classical
  haveI : AlgebraicGeometry.IsIntegral A := hA
  obtain ⟨α, -, hα⟩ :=
    Stacks.AlgebraicGeometry.exists_eq_SpecMap_comp_fromSpecStalk φ hφ
  letI := α.hom.toAlgebra
  let ψ : Spec (CommRingCat.of F) ⟶ Spec A.functionField := Spec.map α
  have hψ : ψ ≫ A.fromSpecStalk (genericPoint A) = φ := hα
  letI : Algebra A.functionField
      ((Limits.pullback s (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤)) :=
    ((Scheme.ΓSpecIso A.functionField).inv ≫
      (Limits.pullback.snd s (A.fromSpecStalk (genericPoint A))).appTop).hom.toAlgebra
  letI : Algebra F ((Limits.pullback s φ).presheaf.obj (op ⊤)) :=
    ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫
      (Limits.pullback.snd s φ).appTop).hom.toAlgebra
  haveI : LocallyQuasiFinite
      (Limits.pullback.snd s (A.fromSpecStalk (genericPoint A))) := hlqf
  let c : Limits.pullback s φ ⟶
      Limits.pullback s (A.fromSpecStalk (genericPoint A)) :=
    Limits.pullback.lift (Limits.pullback.fst s φ)
      (Limits.pullback.snd s φ ≫ ψ) (by
        rw [Category.assoc, hψ]
        exact Limits.pullback.condition)
  have hpb : CategoryTheory.IsPullback c (Limits.pullback.snd s φ)
      (Limits.pullback.snd s (A.fromSpecStalk (genericPoint A))) ψ := by
    have hright : CategoryTheory.IsPullback
        (Limits.pullback.fst s (A.fromSpecStalk (genericPoint A)))
        (Limits.pullback.snd s (A.fromSpecStalk (genericPoint A))) s
        (A.fromSpecStalk (genericPoint A)) :=
      CategoryTheory.IsPullback.of_hasPullback _ _
    have houter : CategoryTheory.IsPullback
        (c ≫ Limits.pullback.fst s (A.fromSpecStalk (genericPoint A)))
        (Limits.pullback.snd s φ) s (ψ ≫ A.fromSpecStalk (genericPoint A)) := by
      rw [Limits.pullback.lift_fst, hψ]
      exact CategoryTheory.IsPullback.of_hasPullback _ _
    exact (CategoryTheory.IsPullback.paste_horiz_iff hright
      (Limits.pullback.lift_snd _ _ _)).mp houter
  have hψmap : ψ = Spec.map (CommRingCat.ofHom (algebraMap A.functionField F)) := by
    have hαeq : CommRingCat.ofHom (algebraMap A.functionField F) = α := by
      ext x
      rfl
    rw [hαeq]
  have hlib : QuasiCompact
        (Limits.pullback.snd s (A.fromSpecStalk (genericPoint A))) →
      QuasiSeparated
        (Limits.pullback.snd s (A.fromSpecStalk (genericPoint A))) →
      (letI : Algebra F ((Limits.pullback s φ).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫
            (Limits.pullback.snd s φ).appTop).hom.toAlgebra;
        Module.finrank F ((Limits.pullback s φ).presheaf.obj (op ⊤))) =
      (letI : Algebra A.functionField
              ((Limits.pullback s (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤)) :=
              ((Scheme.ΓSpecIso A.functionField).inv ≫
                (Limits.pullback.snd s (A.fromSpecStalk (genericPoint A))).appTop).hom.toAlgebra;
        Module.finrank A.functionField
          ((Limits.pullback s (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤))) := by
    intro hqc hqs
    haveI : QuasiCompact
        (Limits.pullback.snd s (A.fromSpecStalk (genericPoint A))) := hqc
    haveI : QuasiSeparated
        (Limits.pullback.snd s (A.fromSpecStalk (genericPoint A))) := hqs
    rw [hψmap] at hpb
    exact Stacks.AlgebraicGeometry.finrank_globalSections_baseChange A.functionField F
      (Limits.pullback.snd s (A.fromSpecStalk (genericPoint A))) c
      (Limits.pullback.snd s φ) hpb
  by_cases hfinη : Module.Finite A.functionField
      ((Limits.pullback s (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤))
  · haveI := hfinη
    have hfinmorph : IsFinite
        (Limits.pullback.snd s (A.fromSpecStalk (genericPoint A))) :=
      HodgeAtoms.isFinite_of_locallyQuasiFinite_of_finite_sections
        (Limits.pullback.snd s (A.fromSpecStalk (genericPoint A))) rfl
    haveI := hfinmorph
    exact hlib inferInstance inferInstance
  · by_cases hfinF : Module.Finite F ((Limits.pullback s φ).presheaf.obj (op ⊤))
    · haveI := hfinF
      have hlqfF : LocallyQuasiFinite (Limits.pullback.snd s φ) :=
        CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hlqf
      haveI : LocallyQuasiFinite (Limits.pullback.snd s φ) := hlqfF
      have hfinmorphF : IsFinite (Limits.pullback.snd s φ) :=
        HodgeAtoms.isFinite_of_locallyQuasiFinite_of_finite_sections
          (Limits.pullback.snd s φ) rfl
      have hQψ : (Surjective ⊓ Flat ⊓ QuasiCompact) ψ := by
        rw [hψmap]
        exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
      have hfinmorph : IsFinite
          (Limits.pullback.snd s (A.fromSpecStalk (genericPoint A))) :=
        CategoryTheory.MorphismProperty.of_isPullback_of_descendsAlong
          (P := @IsFinite.{u})
          (Q := (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u} :
            CategoryTheory.MorphismProperty Scheme.{u})) hpb.flip hQψ
          hfinmorphF
      haveI := hfinmorph
      exact hlib inferInstance inferInstance
    · have hη0 : Module.finrank A.functionField
          ((Limits.pullback s (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤)) = 0 :=
        Module.finrank_of_infinite_dimensional hfinη
      have hF0 : Module.finrank F ((Limits.pullback s φ).presheaf.obj (op ⊤)) = 0 :=
        Module.finrank_of_infinite_dimensional hfinF
      change Module.finrank F ((Limits.pullback s φ).presheaf.obj (op ⊤)) =
        Module.finrank A.functionField
          ((Limits.pullback s (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤))
      rw [hF0, hη0]

end HodgeAtoms.Stack
