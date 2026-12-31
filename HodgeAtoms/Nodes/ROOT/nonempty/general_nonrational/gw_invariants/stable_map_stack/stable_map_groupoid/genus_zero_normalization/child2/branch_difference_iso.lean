module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.branch_difference
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_difference.child6.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms

universe u

noncomputable section

/-- For an isomorphism `φ : X' ⟶ X`, the transported residue-field map of `φ ≫ f` at `x'` is
bijective exactly when that of `f` at `φ x'` is. -/
theorem bijective_residueFieldMap_comp_iff {X' X Y : Scheme.{u}} (φ : X' ⟶ X) [IsIso φ]
    (f : X ⟶ Y) (q : Y) (x' : X') (hx : f (φ x') = q) (hx' : (φ ≫ f) x' = q) :
    Function.Bijective
        (((Y.residueFieldCongr hx').inv ≫ (φ ≫ f).residueFieldMap x').hom) ↔
      Function.Bijective
        (((Y.residueFieldCongr hx).inv ≫ f.residueFieldMap (φ x')).hom) := by
  subst hx
  have h : ((Y.residueFieldCongr hx').inv ≫ (φ ≫ f).residueFieldMap x').hom =
      (φ.residueFieldMap x').hom.comp
        (((Y.residueFieldCongr rfl).inv ≫ f.residueFieldMap (φ x')).hom) := by
    simp [Scheme.residueFieldMap_comp]
  rw [h, RingHom.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso (φ.residueFieldMap x')).of_comp_iff' _

/-- The transported residue value at `x'` of the pullback along `φ` of a section `s` is the
transported residue value of `s` at `φ x'`. -/
private theorem transported_evaluation_comp {X' X Y : Scheme.{u}} (φ : X' ⟶ X) (f : X ⟶ Y)
    (q : Y) (x' : X') (hx : f (φ x') = q) (hx' : (φ ≫ f) x' = q)
    (h : Function.Bijective (((Y.residueFieldCongr hx).inv ≫ f.residueFieldMap (φ x')).hom))
    (h' : Function.Bijective
      (((Y.residueFieldCongr hx').inv ≫ (φ ≫ f).residueFieldMap x').hom))
    (V : X.Opens) (hV : φ x' ∈ V) (s : Γ(X, V)) :
    (RingEquiv.ofBijective _ h').symm (X'.evaluation (φ ⁻¹ᵁ V) x' hV (φ.app V s)) =
      (RingEquiv.ofBijective _ h).symm (X.evaluation V (φ x') hV s) := by
  have hfac (z : Y.residueField q) : (RingEquiv.ofBijective _ h') z =
      φ.residueFieldMap x' ((RingEquiv.ofBijective _ h) z) := by
    subst hx
    simp [Scheme.residueFieldMap_comp]
  apply (RingEquiv.ofBijective _ h').injective
  rw [RingEquiv.apply_symm_apply, hfac, RingEquiv.apply_symm_apply]
  exact (Scheme.evaluation_naturality_apply φ x' hV s).symm

/-- The ordered residue-difference map of `φ ≫ f`, restricted to sections pulled back along `φ`,
is the ordered residue-difference map of `f` at the images of the two points. -/
theorem nodalNormalizationBranchDifferenceComponent_comp {X' X Y : Scheme.{u}} (φ : X' ⟶ X)
    (f : X ⟶ Y) (q : Y) (y₀ y₁ : X')
    (hy₀ : f (φ y₀) = q) (hy₁ : f (φ y₁) = q)
    (hy₀' : (φ ≫ f) y₀ = q) (hy₁' : (φ ≫ f) y₁ = q)
    (h₀ : Function.Bijective
      (((Y.residueFieldCongr hy₀).inv ≫ f.residueFieldMap (φ y₀)).hom))
    (h₁ : Function.Bijective
      (((Y.residueFieldCongr hy₁).inv ≫ f.residueFieldMap (φ y₁)).hom))
    (h₀' : Function.Bijective
      (((Y.residueFieldCongr hy₀').inv ≫ (φ ≫ f).residueFieldMap y₀).hom))
    (h₁' : Function.Bijective
      (((Y.residueFieldCongr hy₁').inv ≫ (φ ≫ f).residueFieldMap y₁).hom)) :
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let OX' : X'.Modules := SheafOfModules.unit X'.ringCatSheaf
    let v : OX ⟶ (Scheme.Modules.pushforward φ).obj OX' :=
      SheafOfModules.unitToPushforwardObjUnit φ.toRingCatSheafHom
    ((Scheme.Modules.pushforward f).map v ≫
        (Scheme.Modules.pushforwardComp φ f).hom.app OX') ≫
      nodalNormalizationBranchDifferenceComponent X' Y (φ ≫ f) q y₀ y₁ hy₀' hy₁' h₀' h₁' =
      nodalNormalizationBranchDifferenceComponent X Y f q (φ y₀) (φ y₁) hy₀ hy₁ h₀ h₁ := by
  intro OX OX' v
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  by_cases hq : q ∈ U
  · ext s
    apply (Y.skyscraperResidueFieldEquiv q hq).injective
    refine (nodalNormalizationBranchDifferenceComponent_app X' Y (φ ≫ f) q y₀ y₁ hy₀' hy₁' h₀' h₁'
      hq (φ.app (f ⁻¹ᵁ U) s)).trans ?_
    refine Eq.trans ?_ (nodalNormalizationBranchDifferenceComponent_app X Y f q (φ y₀) (φ y₁)
      hy₀ hy₁ h₀ h₁ hq s).symm
    have hV₀ : φ y₀ ∈ f ⁻¹ᵁ U := by
      change f (φ y₀) ∈ U
      rwa [hy₀]
    have hV₁ : φ y₁ ∈ f ⁻¹ᵁ U := by
      change f (φ y₁) ∈ U
      rwa [hy₁]
    exact congrArg₂ (· - ·)
      (transported_evaluation_comp φ f q y₀ hy₀ hy₀' h₀ h₀' (f ⁻¹ᵁ U) hV₀ s)
      (transported_evaluation_comp φ f q y₁ hy₁ hy₁' h₁ h₁' (f ⁻¹ᵁ U) hV₁ s)
  · ext s
    exact (Y.subsingleton_skyscraperResidueField q hq).elim _ _

/-- Short exactness of the branch-difference sequence is unchanged by replacing the source of the
morphism by an isomorphic scheme over the target. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.branch_difference_iso"]
theorem branchDifference_shortExact_of_iso {X X' Y : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y)
    (φ : X' ≅ X) (hφ : φ.hom ≫ f = f') {ι : Type u} [Finite ι] (q : ι → Y)
    (x' : ι → Fin 2 → X') (hx : ∀ i j, f (φ.hom (x' i j)) = q i)
    (hx' : ∀ i j, f' (x' i j) = q i)
    [HasBiproduct (fun i => Y.skyscraperResidueField (q i))]
    (hS : ∃ hbij : ∀ i j, Function.Bijective
        (((Y.residueFieldCongr (hx i j)).inv ≫ f.residueFieldMap (φ.hom (x' i j))).hom),
      let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
      let u : O ⟶ (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) :=
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
      ∃ w : u ≫ branchDifference f q (fun i j => φ.hom (x' i j)) hx hbij = 0,
        (ShortComplex.mk u _ w).ShortExact) :
    ∃ hbij' : ∀ i j, Function.Bijective
        (((Y.residueFieldCongr (hx' i j)).inv ≫ f'.residueFieldMap (x' i j)).hom),
      let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
      let u' : O ⟶ (Scheme.Modules.pushforward f').obj (SheafOfModules.unit X'.ringCatSheaf) :=
        SheafOfModules.unitToPushforwardObjUnit f'.toRingCatSheafHom
      ∃ w' : u' ≫ branchDifference f' q x' hx' hbij' = 0,
        (ShortComplex.mk u' _ w').ShortExact := by
  subst hφ
  obtain ⟨hbij, w, hS⟩ := hS
  have hbij' : ∀ i j, Function.Bijective
      (((Y.residueFieldCongr (hx' i j)).inv ≫ (φ.hom ≫ f).residueFieldMap (x' i j)).hom) :=
    fun i j => (bijective_residueFieldMap_comp_iff φ.hom f (q i) (x' i j) (hx i j) (hx' i j)).mpr
      (hbij i j)
  refine ⟨hbij', ?_⟩
  intro O u'
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let OX' : X'.Modules := SheafOfModules.unit X'.ringCatSheaf
  let u : O ⟶ (Scheme.Modules.pushforward f).obj OX :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  let v : OX ⟶ (Scheme.Modules.pushforward φ.hom).obj OX' :=
    SheafOfModules.unitToPushforwardObjUnit φ.hom.toRingCatSheafHom
  have hv : IsIso v := Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U =>
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (ConcreteCategory.bijective_of_isIso (φ.hom.app U))
  let θ : (Scheme.Modules.pushforward f).obj OX ⟶
      (Scheme.Modules.pushforward (φ.hom ≫ f)).obj OX' :=
    (Scheme.Modules.pushforward f).map v ≫
      (Scheme.Modules.pushforwardComp φ.hom f).hom.app OX'
  have hθ : IsIso θ := inferInstance
  have hu : u ≫ θ = u' := Scheme.Modules.unitToPushforwardObjUnit_comp φ.hom f
  have hδ : θ ≫ branchDifference (φ.hom ≫ f) q x' hx' hbij' =
      branchDifference f q (fun i j => φ.hom (x' i j)) hx hbij := by
    refine biproduct.hom_ext _ _ fun i => ?_
    rw [branchDifference, branchDifference, Category.assoc, biproduct.lift_π, biproduct.lift_π]
    exact nodalNormalizationBranchDifferenceComponent_comp φ.hom f (q i) _ _ _ _ _ _ _ _ _ _
  have w' : u' ≫ branchDifference (φ.hom ≫ f) q x' hx' hbij' = 0 := by
    rw [← hu, Category.assoc, hδ]
    exact w
  refine ⟨w', ShortComplex.shortExact_of_iso ?_ hS⟩
  exact ShortComplex.isoMk (Iso.refl _) (asIso θ) (Iso.refl _)
    ((Category.id_comp _).trans hu.symm) (hδ.trans (Category.comp_id _).symm)

end

end HodgeAtoms
