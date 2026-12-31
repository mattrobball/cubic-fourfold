module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import Hironaka.Scheme.Modules.IdealSheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.canonical_section_zero_scheme.canonical_section_affine_image"]
theorem canonical_section_affine_image
    (X : Scheme.{u})
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartierIdeal) :
    let mon : MonoidalCategory X.Modules :=
      TauCeti.SheafOfModules.monoidalCategory X.sheaf
    let mc : MonoidalClosed X.Modules :=
      TauCeti.SheafOfModules.monoidalClosed X.sheaf
    let N : X.Modules := I.toModules
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let inclusion : I.toModules ⟶ O :=
      Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
    let L : X.Modules :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        I hI |>.obj
    let c : O ⟶ L :=
      (@ihom.adjunction X.Modules (inferInstance) mon N
        (mc.closed N)).homEquiv O O
        ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
          mon.toMonoidalCategoryStruct N).hom ≫ inclusion)
    let s : Γ(L, ⊤) := c.app ⊤ (1 : Γ(X, ⊤))
    (hRange : ∀ U : X.affineOpens,
      Set.range (fun t : Γ(I.toModules, U) =>
        (inclusion.val.app (op (U : X.Opens))) t) = {a | a ∈ I.ideal U}) →
    ∀ U : X.affineOpens,
      Ideal.span (Set.range fun φ : Module.Dual Γ(X, U) Γ(L, U) =>
        φ (L.presheaf.map
          (homOfLE (show (U : X.Opens) ≤ ⊤ from le_top)).op s)) = I.ideal U := by
  intro mon mc N O inclusion L c s _hRange U
  exact _root_.section_preserving_ideal_affine_image X L c I hI (Iso.refl _)
    (Category.comp_id _) U

end AlgebraicGeometry.Scheme.IdealSheafData

open AlgebraicGeometry.Scheme.IdealSheafData

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.canonical_section_zero_scheme"]
theorem canonical_section_zero_scheme
    (X : Scheme.{u}) (I : X.IdealSheafData) (hI : I.IsEffectiveCartierIdeal) :
    let mon : MonoidalCategory X.Modules :=
      TauCeti.SheafOfModules.monoidalCategory X.sheaf
    let mc : MonoidalClosed X.Modules :=
      TauCeti.SheafOfModules.monoidalClosed X.sheaf
    let N : X.Modules := I.toModules
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let inclusion : I.toModules ⟶ O :=
      Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
    let L : X.Modules :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        I hI |>.obj
    let c : O ⟶ L :=
      (@ihom.adjunction X.Modules (inferInstance) mon N
        (mc.closed N)).homEquiv O O
        ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
          mon.toMonoidalCategoryStruct N).hom ≫ inclusion)
    let s : Γ(L, ⊤) := c.app ⊤ (1 : Γ(X, ⊤))
    let J : X.IdealSheafData := Scheme.IdealSheafData.ofIdeals fun U =>
      Ideal.span (Set.range fun φ : Module.Dual Γ(X, U) Γ(L, U) =>
        φ (L.presheaf.map
          (homOfLE (show (U : X.Opens) ≤ ⊤ from le_top)).op s))
    J = I ∧
    «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition»
        X L (by
          intro x
          have hInvertible : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L := by
            simpa only [L, HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»] using
              HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible»
                I hI
          obtain ⟨ι, W, hW, hTriv⟩ :=
            TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mp
              hInvertible
          have hxCover : x ∈ ⨆ i, W i := by
            rw [hW]
            exact Opens.mem_top x
          obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxCover
          obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
            X.isBasis_affineOpens.exists_subset_of_mem_open hxi (W i).2
          let U : X.affineOpens := ⟨V, hV⟩
          have hRange :
              Set.range (U.1.ι : (U : Scheme) ⟶ X) ⊆
                Set.range ((W i).ι : (W i : Scheme) ⟶ X) := by
            rintro y ⟨z, rfl⟩
            exact ⟨⟨z.1, hVW z.2⟩, rfl⟩
          let k : (U : Scheme) ⟶ (W i : Scheme) :=
            IsOpenImmersion.lift (W i).ι U.1.ι hRange
          have hComp : k ≫ (W i).ι = U.1.ι :=
            IsOpenImmersion.lift_fac (W i).ι U.1.ι hRange
          have hTrivialization :
              SheafOfModules.unit U.1.toScheme.ringCatSheaf ≅
                (Scheme.Modules.restrictFunctor U.1.ι).obj L := by
            exact (Scheme.Modules.restrictUnitIso k).symm ≪≫
              ((Scheme.Modules.restrictFunctor k).mapIso (hTriv i).some) ≪≫
                (((Scheme.Modules.restrictFunctorComp k (W i).ι).app L).symm) ≪≫
                  ((Scheme.Modules.restrictFunctorCongr hComp).app L)
          exact ⟨U, hxV, ⟨hTrivialization.symm⟩⟩)
        s = I.subscheme ∧
      Over.mk J.subschemeι = Over.mk I.subschemeι := by
  classical
  let : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
  let : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
  let N : X.Modules := I.toModules
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let inclusion : I.toModules ⟶ O :=
    (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage I.toSubmodule.ι
  let L : X.Modules :=
    HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
      I hI |>.obj
  let c : O ⟶ L :=
    (ihom.adjunction N).homEquiv O O ((rightUnitor N).hom ≫ inclusion)
  let s : Γ(L, ⊤) := c.app ⊤ (1 : Γ(X, ⊤))
  have hRange : ∀ U : X.affineOpens,
      Set.range (fun t : Γ(I.toModules, U) =>
        (inclusion.val.app (op (U : X.Opens))) t) = {s | s ∈ I.ideal U} := by
    intro U
    have hincl (t : Γ(I.toModules, U)) :
        (inclusion.val.app (op (U : X.Opens))) t =
          ((I.toModulesSectionsEquiv U t : I.ideal U) : Γ(X, U)) := by
      rfl
    ext a
    constructor
    · rintro ⟨t, ht⟩
      change (inclusion.val.app (op (U : X.Opens))) t = a at ht
      subst a
      change (inclusion.val.app (op (U : X.Opens))) t ∈ I.ideal U
      rw [hincl t]
      exact (I.toModulesSectionsEquiv U t).property
    · intro ha
      refine ⟨(I.toModulesSectionsEquiv U).symm ⟨a, ha⟩, ?_⟩
      change (inclusion.val.app (op (U : X.Opens)))
        ((I.toModulesSectionsEquiv U).symm ⟨a, ha⟩) = a
      rw [hincl]
      change (I.toModulesSectionsEquiv U
        ((I.toModulesSectionsEquiv U).symm ⟨a, ha⟩) : Γ(X, U)) = a
      rw [LinearEquiv.apply_symm_apply]
  let F : ∀ U : X.affineOpens, Ideal Γ(X, U) := fun U =>
    Ideal.span (Set.range fun φ : Module.Dual Γ(X, U) Γ(L, U) =>
      φ (L.presheaf.map
        (homOfLE (show (U : X.Opens) ≤ ⊤ from le_top)).op s))
  have hF : F = I.ideal := by
    funext U
    simpa only [F, L, O, N, s, c] using
      canonical_section_affine_image X I hI hRange U
  have hJ : Scheme.IdealSheafData.ofIdeals F = I := by
    rw [hF, Scheme.IdealSheafData.ofIdeals_ideal]
  have hJ' : HodgeAtoms.sectionZeroSchemeIdeal X L s = I :=
    (HodgeAtoms.sectionZeroSchemeIdeal_def X L s).trans hJ
  exact ⟨hJ, congrArg (fun J : X.IdealSheafData => J.subscheme) hJ',
    congrArg (fun J : X.IdealSheafData => Over.mk J.subschemeι) hJ⟩

end
