module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.projective_resolution_of_integral_variety
public import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.component_normalization_iso»
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.DevissageChow
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Every integral scheme proper over `Spec ℂ` of dimension `d + 1` admits a proper dominant
morphism from a smooth integral projective scheme of dimension `d + 1`. -/
theorem exists_smoothProjective_cover_of_proper_scheme
    (Z : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral Z.left] [IsProper Z.hom]
    (d : ℕ) (hZdim : topologicalKrullDim Z.left = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ (U : Over (Spec (CommRingCat.of ℂ))) (g : U.left ⟶ Z.left),
      IsIntegral U.left ∧ IsNormalScheme U.left ∧ IsProjective U.hom ∧
      IsProper g ∧ IsDominant g ∧ g ≫ Z.hom = U.hom ∧
      topologicalKrullDim U.left = ((d + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  let fZ : Z.left ⟶ Spec (CommRingCat.of ℂ) := Z.hom
  haveI : IsNoetherian (Spec (CommRingCat.of ℂ)) := inferInstance
  obtain ⟨X', π, U₀, hπprop, hπsurj, hπproj, hU₀dense, hπiso⟩ :=
    Stacks.AlgebraicGeometry.exists_isProjectiveMorphism_denseChowModification fZ
  haveI : IsProper π := hπprop
  haveI : Nonempty (U₀ : Scheme) := hU₀dense.nonempty.to_subtype
  have hηU : genericPoint Z.left ∈ U₀ := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U₀
  set ηU : (U₀ : Scheme) := ⟨genericPoint Z.left, hηU⟩ with hηUdef
  set W₀ : X'.Opens := π ⁻¹ᵁ U₀ with hW₀def
  set ξU : (W₀ : Scheme) := (asIso (π ∣_ U₀)).inv ηU with hξUdef
  set ξ' : X' := W₀.ι ξU with hξ'def
  have hcompπ : W₀.ι ≫ π = (π ∣_ U₀) ≫ U₀.ι :=
    (AlgebraicGeometry.morphismRestrict_ι π U₀).symm
  have hπξU : (π ∣_ U₀) ξU = ηU := by
    change ((asIso (π ∣_ U₀)).hom) ((asIso (π ∣_ U₀)).inv ηU) = ηU
    have h := congrArg (fun f : (U₀ : Scheme) ⟶ (U₀ : Scheme) => f ηU)
      (asIso (π ∣_ U₀)).inv_hom_id
    rw [Scheme.Hom.comp_apply] at h
    exact h
  have hπξ : π ξ' = genericPoint Z.left := by
    have h1 : π ξ' = ((π ∣_ U₀) ≫ U₀.ι) ξU := by
      rw [← hcompπ]; rfl
    rw [h1, Scheme.Hom.comp_apply, hπξU]; rfl
  set V' := AlgebraicGeometry.cycleComponent X' ξ' with hV'def
  set ι' : V' ⟶ X' := AlgebraicGeometry.cycleComponentι X' ξ' with hι'def
  haveI : AlgebraicGeometry.IsIntegral V' := inferInstance
  haveI : AlgebraicGeometry.IsClosedImmersion ι' := inferInstance
  set π' : V' ⟶ Z.left := ι' ≫ π with hπ'def
  haveI : IsProper π' := inferInstance
  set f' : V' ⟶ Spec (CommRingCat.of ℂ) := π' ≫ fZ with hf'def
  have hι'gen : ι' (genericPoint V') = ξ' :=
    HodgeAtoms.Chow.cycleComponentι_genericPoint ξ'
  have hπ'gen : π' (genericPoint V') = genericPoint Z.left := by
    rw [hπ'def, Scheme.Hom.comp_apply, hι'gen, hπξ]
  have hV'dim : topologicalKrullDim V' = ((d + 1 : ℕ) : WithBot ℕ∞) := by
    have hheight : Order.height ξ' = (((d + 1 : ℕ) : ℕ∞)) := by
      have hη : Order.height (genericPoint Z.left) = (((d + 1 : ℕ) : ℕ∞)) := by
        have h := IsGenericPoint.height_eq_topologicalKrullDim (genericPoint_spec Z.left)
        rw [hZdim] at h
        exact_mod_cast h
      haveI : IsOpenImmersion (π ∣_ U₀) := inferInstance
      letI : Z.left.Over (Spec (.of ℂ)) := ⟨fZ⟩
      haveI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType fZ)
      letI : (U₀ : Scheme).Over (Spec (.of ℂ)) := ⟨U₀.ι ≫ fZ⟩
      haveI : LocallyOfFiniteType ((U₀ : Scheme) ↘ Spec (.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType (U₀.ι ≫ fZ))
      have h1 : Order.height ηU = (((d + 1 : ℕ) : ℕ∞)) := by
        have h := TauCeti.AlgebraicGeometry.height_apply_of_isOpenImmersion ℂ U₀.ι ηU
        have hιη : U₀.ι ηU = genericPoint Z.left := rfl
        rw [hιη, hη] at h
        exact h.symm
      have h2 : Order.height ξU = (((d + 1 : ℕ) : ℕ∞)) := by
        have h := TauCeti.AlgebraicGeometry.height_apply_of_isOpenImmersion ℂ (π ∣_ U₀) ξU
        rw [hπξU, h1] at h
        exact h.symm
      letI : X'.Over (Spec (.of ℂ)) := ⟨π ≫ fZ⟩
      haveI : LocallyOfFiniteType (X' ↘ Spec (.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType (π ≫ fZ))
      have h3 := TauCeti.AlgebraicGeometry.height_apply_of_isOpenImmersion ℂ W₀.ι ξU
      rw [h2] at h3
      exact h3
    rw [AlgebraicGeometry.topologicalKrullDim_cycleComponent, hheight]; rfl
  have hProj' : IsProjective f' := by
    obtain ⟨n, iX, hiXclosed, hiXeq⟩ := hπproj
    have hiXeq' : iX ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (.of ℂ)) = π ≫ fZ := hiXeq
    have hcompι : AlgebraicGeometry.IsClosedImmersion (ι' ≫ iX) := by
      let _ := (inferInstance : AlgebraicGeometry.IsClosedImmersion ι')
      let _ := hiXclosed
      infer_instance
    refine ⟨⟨@ProjectiveSpace.Presentation.mk _ _ f' n (ι' ≫ iX) hcompι ?_⟩⟩
    refine (CategoryTheory.Category.assoc ι' iX _).trans ?_
    rw [hiXeq']
    simp only [hf'def, hπ'def, CategoryTheory.Category.assoc]
  obtain ⟨T, r, ⟨hTint, hTproj⟩, hTsmooth, _hTconn, hTdim, hrproj, ⟨pT, hpT⟩, _⟩ :=
    projective_resolution_of_integral_variety V' f' ⟨inferInstance, hProj'⟩ (d + 1) hV'dim
  haveI : IsIntegral T := hTint
  haveI : SmoothOfRelativeDimension (d + 1) (r ≫ f') := hTsmooth
  haveI : Smooth (r ≫ f') := SmoothOfRelativeDimension.smooth (d + 1) (r ≫ f')
  have hTnorm : IsNormalScheme T := isNormalScheme_of_smooth_over_field (r ≫ f')
  have hrDom : IsDominant r := by
    have hne : Nonempty (pT.source : Scheme) := pT.dense_source.nonempty.to_subtype
    have htargetDom : IsDominant pT.target.ι := ⟨by
      rw [denseRange_iff_closure_range, Scheme.Opens.range_ι]
      exact pT.dense_target.closure_eq⟩
    have hcompDom : IsDominant (pT.source.ι ≫ r) := hpT ▸ inferInstance
    exact IsDominant.of_comp pT.source.ι r
  have hrgen : r (genericPoint T) = genericPoint V' :=
    (AlgebraicGeometry.isDominant_iff_genericPoint_eq).mp hrDom
  have hπ'Dom : IsDominant π' :=
    (AlgebraicGeometry.isDominant_iff_genericPoint_eq).mpr hπ'gen
  haveI : IsProper r := inferInstance
  have hgDom : IsDominant (r ≫ π') := by
    have hgen : (r ≫ π') (genericPoint T) = genericPoint Z.left := by
      rw [Scheme.Hom.comp_apply, hrgen, hπ'gen]
    exact (AlgebraicGeometry.isDominant_iff_genericPoint_eq).mpr hgen
  refine ⟨Over.mk (r ≫ f'), r ≫ π', hTint, hTnorm, hTproj, ?_, hgDom, ?_, hTdim⟩
  · exact inferInstance
  · rfl

end HodgeAtoms.Stack
