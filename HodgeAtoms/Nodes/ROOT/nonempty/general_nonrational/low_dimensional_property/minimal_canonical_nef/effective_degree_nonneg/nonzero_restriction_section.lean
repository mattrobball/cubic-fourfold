module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.canonical_section_zero_scheme
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Hironaka.Scheme.ProjectiveBundle.Defs
import Hironaka.Scheme.Smooth.ExceptionalBundle
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open scoped AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section"]
theorem nonzero_restriction_section
    (S : Scheme) (p : S ⟶ Spec (CommRingCat.of ℂ))
    [SmoothOfRelativeDimension 2 p] [ConnectedSpace S]
    [IsGrothendieckProjective p]
    (C : Scheme) [IsIntegral C]
    (hC : topologicalKrullDim C = 1)
    (i : C ⟶ S) [IsClosedImmersion i]
    (I : S.IdealSheafData) (hI : I.IsEffectiveCartierIdeal)
    (hgeneric : i (genericPoint C) ∉ Set.range I.subschemeι) :
    let mon : MonoidalCategory S.Modules :=
      TauCeti.SheafOfModules.monoidalCategory S.sheaf
    let mc : MonoidalClosed S.Modules :=
      TauCeti.SheafOfModules.monoidalClosed S.sheaf
    let N : S.Modules := I.toModules
    let O : S.Modules := SheafOfModules.unit S.ringCatSheaf
    let inclusion : I.toModules ⟶ O :=
      Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
    let L : S.Modules :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        I hI |>.obj
    let c : O ⟶ L :=
      (@ihom.adjunction S.Modules (inferInstance) mon N
        (mc.closed N)).homEquiv O O
        ((@MonoidalCategoryStruct.rightUnitor S.Modules (inferInstance)
          mon.toMonoidalCategoryStruct N).hom ≫ inclusion)
    let s : Γ(L, ⊤) := c.app ⊤ (1 : Γ(S, ⊤))
    (show Γ((Scheme.Modules.pullback i).obj L, ⊤) from
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L).app ⊤ s) ≠ 0 := by
  classical
  let mon : MonoidalCategory S.Modules :=
    TauCeti.SheafOfModules.monoidalCategory S.sheaf
  let mc : MonoidalClosed S.Modules :=
    TauCeti.SheafOfModules.monoidalClosed S.sheaf
  let N : S.Modules := I.toModules
  let O : S.Modules := SheafOfModules.unit S.ringCatSheaf
  let inclusion : I.toModules ⟶ O :=
    Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
  let L : S.Modules :=
    HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
      I hI |>.obj
  let c : O ⟶ L :=
    (@ihom.adjunction S.Modules (inferInstance) mon N
      (mc.closed N)).homEquiv O O
      ((@MonoidalCategoryStruct.rightUnitor S.Modules (inferInstance)
        mon.toMonoidalCategoryStruct N).hom ≫ inclusion)
  let s : Γ(L, ⊤) := c.app ⊤ (1 : Γ(S, ⊤))
  have hInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S L := by
    simpa only [L, HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»] using
      HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible»
        I hI
  let Linv : TauCeti.AlgebraicGeometry.InvertibleSheaf S := ⟨L, hInv⟩
  have hLocal : ∀ x : S, ∃ U : S.affineOpens, x ∈ U.1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.1.ι).obj L ≅
        SheafOfModules.unit U.1.toScheme.ringCatSheaf) := by
    intro x
    obtain ⟨ι, W, hW, hTriv⟩ :=
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mp
        hInv
    have hxCover : x ∈ ⨆ i, W i := by
      rw [hW]
      exact Opens.mem_top x
    obtain ⟨j, hxj⟩ := Opens.mem_iSup.mp hxCover
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open hxj (W j).2
    let U : S.affineOpens := ⟨V, hV⟩
    have hRange : Set.range (U.1.ι : (U : Scheme) ⟶ S) ⊆
        Set.range ((W j).ι : (W j : Scheme) ⟶ S) := by
      rintro y ⟨z, rfl⟩
      exact ⟨⟨z.1, hVW z.2⟩, rfl⟩
    let k : (U : Scheme) ⟶ (W j : Scheme) :=
      IsOpenImmersion.lift (W j).ι U.1.ι hRange
    have hComp : k ≫ (W j).ι = U.1.ι :=
      IsOpenImmersion.lift_fac (W j).ι U.1.ι hRange
    have hTrivialization :
        SheafOfModules.unit U.1.toScheme.ringCatSheaf ≅
          (Scheme.Modules.restrictFunctor U.1.ι).obj L := by
      exact (Scheme.Modules.restrictUnitIso k).symm ≪≫
        ((Scheme.Modules.restrictFunctor k).mapIso (hTriv j).some) ≪≫
          (((Scheme.Modules.restrictFunctorComp k (W j).ι).app L).symm) ≪≫
            ((Scheme.Modules.restrictFunctorCongr hComp).app L)
    exact ⟨U, hxV, ⟨hTrivialization.symm⟩⟩
  have hvanish :=
    «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback»
      S Linv hLocal s C i
  change (show Γ((Scheme.Modules.pullback i).obj L, ⊤) from
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L).app ⊤ s) ≠ 0
  intro hzero
  obtain ⟨g, hg⟩ := hvanish.mp hzero
  have hpoint := congrArg (fun f : C ⟶ S => f (genericPoint C)) hg
  let cert :=
    «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal»
      S Linv s
  let J : S.IdealSheafData := Classical.choose cert
  have hspec := Classical.choose_spec cert
  have hpull := hspec.2.2.1 hLocal
  have hRange : ∀ U : S.affineOpens,
      Set.range (fun t : Γ(I.toModules, U) =>
        (inclusion.val.app (op (U : S.Opens))) t) = {a | a ∈ I.ideal U} := by
    intro U
    have hincl (t : Γ(I.toModules, U)) :
        (inclusion.val.app (op (U : S.Opens))) t =
          ((I.toModulesSectionsEquiv U t : I.ideal U) : Γ(S, U)) := by
      rfl
    ext a
    constructor
    · rintro ⟨t, ht⟩
      change (inclusion.val.app (op (U : S.Opens))) t = a at ht
      subst a
      change (inclusion.val.app (op (U : S.Opens))) t ∈ I.ideal U
      rw [hincl t]
      exact (I.toModulesSectionsEquiv U t).property
    · intro ha
      refine ⟨(I.toModulesSectionsEquiv U).symm ⟨a, ha⟩, ?_⟩
      change (inclusion.val.app (op (U : S.Opens)))
        ((I.toModulesSectionsEquiv U).symm ⟨a, ha⟩) = a
      rw [hincl]
      change (I.toModulesSectionsEquiv U
        ((I.toModulesSectionsEquiv U).symm ⟨a, ha⟩) : Γ(S, U)) = a
      rw [LinearEquiv.apply_symm_apply]
  let F : ∀ U : S.affineOpens, Ideal Γ(S, U) := fun U =>
    Ideal.span (Set.range fun φ : Module.Dual Γ(S, U) Γ(Linv.obj, U) =>
      φ (Linv.obj.presheaf.map
        (homOfLE (show (U : S.Opens) ≤ ⊤ from le_top)).op s))
  have hF : F = I.ideal := by
    funext U
    simpa only [F, Linv, L, s] using
      AlgebraicGeometry.Scheme.IdealSheafData.canonical_section_affine_image
        S I hI hRange U
  have hJI : J = I := by
    ext U x
    rw [hspec.2.1 U]
    exact Iff.of_eq (congrArg (fun K : Ideal Γ(S, U) => x ∈ K) (congrFun hF U))
  have hcomp : eqToHom (congrArg Scheme.IdealSheafData.subscheme hJI) ≫
      I.subschemeι = J.subschemeι :=
    AlgebraicGeometry.eqToHom_subschemeι hJI
  have hmap :
      (g ≫ eqToHom hpull.symm ≫
        eqToHom (congrArg Scheme.IdealSheafData.subscheme hJI)) ≫ I.subschemeι = i := by
    rw [← hcomp] at hg
    simpa [Category.assoc] using hg
  have himage : i (genericPoint C) ∈ Set.range I.subschemeι := by
    refine ⟨(g ≫ eqToHom hpull.symm ≫
      eqToHom (congrArg Scheme.IdealSheafData.subscheme hJI)) (genericPoint C), ?_⟩
    exact congrArg (fun f : C ⟶ S => f (genericPoint C)) hmap
  exact (hgeneric himage).elim

end
