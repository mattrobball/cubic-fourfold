module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_chart_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula

/-!
# Values of the linear form of a point of the normal cone on conormal classes
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The class in the conormal sheaf over `i⁻¹ W` of a section over `W` of the ideal of `i`. -/
private noncomputable def conormalClass {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] (W : T.Opens) (x : Γ(i.ker.sheaf, W)) :
    Γ(i.conormal.obj, i ⁻¹ᵁ W) :=
  Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ W)
    (i.pullbackSections i.ker.sheaf W x)

/-- The value of the linear form of a point of the normal cone, on a chart over an affine open `W`, on
the class of a function `x` of the ideal is the pullback of the degree-one class of `x`. -/
private theorem linearForm_conormalClass {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] (S : Over U) (c : S ⟶ Over.mk i.normalConeToBase)
    (W : T.affineOpens) (hS : (⊤ : S.left.Opens) ≤ S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1))
    (χ : S.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded))
    (hχ : c.left ≫ HodgeAtoms.normalConeAmbientComparison i =
      χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).cover.f W)
    (x : ↥(i.ker.ideal W ^ 1)) (hx : (x : Γ(T, W.1)) ∈ i.ker.sections W.1) :
    (relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal S
        (c ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver)).app ⊤
      (S.hom.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ W.1) ⊤ hS
        (conormalClass i W.1 (i.ker.sectionMk x hx))) =
      χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)) := by
  let ℓ := relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal S
    (c ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver)
  have hc : c.left ≫ (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
      pullback.fst (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).toBase i =
      χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).cover.f W :=
    (congrArg (c.left ≫ ·) (HodgeAtoms.normalConeAmbientGluingIso_spec i)).trans hχ
  have h := (isNormalConeDegreeOneEmbedding_canonical i).chart_eval S c W χ hc x
  dsimp only at h
  have hm : (normalConeCanonicalDegreeOne i).app (op S) c ≫
      (Scheme.Modules.pullbackObjUnitIso S.hom).hom = ℓ := by
    refine (congrArg (· ≫ (Scheme.Modules.pullbackObjUnitIso S.hom).hom)
      (normalConeCanonicalDegreeOne_app i S c)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (ℓ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _))
  let F : ((Scheme.Modules.pullback S.hom).obj i.conormal.obj ⟶ 𝟙_ S.left.Modules) →
      Γ(S.left, S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)) := fun k =>
    ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
      (i.conormalObjIsoPullbackKer.inv ≫
        (Scheme.Modules.pullbackPushforwardAdjunction S.hom).homEquiv _ _ k)).app W.1
      (i.ker.sectionMk x hx)
  have h₁ : F ℓ = S.left.presheaf.map (S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
      (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))) :=
    (congrArg F hm).symm.trans h
  have h₂ : F ℓ = ℓ.app (S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)) (S.hom.pullbackSections i.conormal.obj (i ⁻¹ᵁ W.1)
      (conormalClass i W.1 (i.ker.sectionMk x hx))) :=
    (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply i _ W.1 _).trans
      (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply S.hom ℓ (i ⁻¹ᵁ W.1) _)
  have h' := h₂.symm.trans h₁
  have h'' := congrArg (S.left.presheaf.map (homOfLE hS).op) h'
  have hr : S.left.presheaf.map (homOfLE hS).op
      (S.left.presheaf.map (S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
        (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)))) =
      χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)) := by
    rw [← CommRingCat.comp_apply, ← S.left.presheaf.map_comp,
      Subsingleton.elim ((S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op ≫ (homOfLE hS).op) (𝟙 (op ⊤)),
      S.left.presheaf.map_id]
    rfl
  refine Eq.trans ?_ (h''.trans hr)
  refine (congrArg (fun z => Scheme.Modules.Hom.app ℓ ⊤ z)
    (Scheme.Hom.pullbackSectionsLE_apply (g := S.hom) (M := i.conormal.obj)
      (U := i ⁻¹ᵁ W.1) (V := ⊤) (hV := hS) (s := conormalClass i W.1 (i.ker.sectionMk x hx)))).trans ?_
  exact congrArg (fun k => k (S.hom.pullbackSections i.conormal.obj (i ⁻¹ᵁ W.1)
    (conormalClass i W.1 (i.ker.sectionMk x hx)))) (ℓ.mapPresheaf.naturality (homOfLE hS).op)

/-- Let `i'` be the base change of `i` along `r` and let `c'` and `c` be points of the two normal cones
whose linear forms correspond under the comparison of the conormal sheaves. On charts over affine opens
`V` and `W` with `V` mapping to `W`, the pullback along `c` of the degree-one class of a function `x` of
the ideal is the pullback along `c'` of the degree-one class of the pullback of `x`. -/
theorem degreeOne_class_base_change {U U' T T' : Scheme.{u}}
    {i : U ⟶ T} {i' : U' ⟶ T'} {g : U' ⟶ U} {r : T' ⟶ T}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    (sq : IsPullback i' g r i) (S : Over U') (c' : S ⟶ Over.mk i'.normalConeToBase)
    (c : (Over.map g).obj S ⟶ Over.mk i.normalConeToBase)
    (hc : relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal ((Over.map g).obj S)
        (c ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) =
      (Scheme.Modules.pullbackComp S.hom g).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullback S.hom).map (conormalCartesianMap sq) ≫
          relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal S
            (c' ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver))
    (W : T.affineOpens) (V : T'.affineOpens) (hVW : V.1 ≤ r ⁻¹ᵁ W.1)
    (hS : (⊤ : S.left.Opens) ≤ S.hom ⁻¹ᵁ (i' ⁻¹ᵁ V.1))
    (χ : S.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded))
    (hχ : c.left ≫ HodgeAtoms.normalConeAmbientComparison i =
      χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).cover.f W)
    (χ' : S.left ⟶ Spec (CommRingCat.of (i'.ker.ideal V).AssociatedGraded))
    (hχ' : c'.left ≫ HodgeAtoms.normalConeAmbientComparison i' =
      χ' ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i'.ker)).cover.f V)
    (x : ↥(i.ker.ideal W ^ 1)) (x' : ↥(i'.ker.ideal V ^ 1))
    (hx' : (x' : Γ(T', V.1)) = r.appLE W.1 V.1 hVW x) :
    χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)) =
      χ'.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x')) := by
  have hx₁ : (x : Γ(T, W.1)) ∈ i.ker.sections W.1 := by
    simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property
  have hx₂ : (x' : Γ(T', V.1)) ∈ i'.ker.sections V.1 := by
    simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x'.property
  have hO : i' ⁻¹ᵁ V.1 ≤ g ⁻¹ᵁ (i ⁻¹ᵁ W.1) := by
    have h₁ : i' ⁻¹ᵁ V.1 ≤ i' ⁻¹ᵁ (r ⁻¹ᵁ W.1) := i'.preimage_mono hVW
    have h₂ : i' ⁻¹ᵁ (r ⁻¹ᵁ W.1) = g ⁻¹ᵁ (i ⁻¹ᵁ W.1) := by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq.w]
    exact h₁.trans h₂.le
  have hS₀ : (⊤ : S.left.Opens) ≤ (S.hom ≫ g) ⁻¹ᵁ (i ⁻¹ᵁ W.1) := hS.trans (S.hom.preimage_mono hO)
  let ℓ' := relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal S
    (c' ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver)
  let σ := conormalClass i W.1 (i.ker.sectionMk x hx₁)
  let σ' := conormalClass i' V.1 (i'.ker.sectionMk x' hx₂)
  have e₁ := linearForm_conormalClass i ((Over.map g).obj S) c W hS₀ χ hχ x hx₁
  have e₂ := linearForm_conormalClass i' S c' V hS χ' hχ' x' hx₂
  have e₃ : (conormalCartesianMap sq).app (i' ⁻¹ᵁ V.1)
      (g.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ W.1) (i' ⁻¹ᵁ V.1) hO σ) = σ' := by
    have hm : conormalCartesianMap sq = conormalSquareMap sq.w :=
      conormalCartesianMap_eq_conormalSquareMap sq
    rw [hm]
    refine (HodgeAtoms.conormalSquareMap_app_pullbackSectionsLE sq.w W.1 V.1 hVW
      (i.ker.sectionMk x hx₁) (i'.ker.sectionMk x' hx₂) ?_ (i' ⁻¹ᵁ V.1) hO le_rfl).trans ?_
    · exact (i'.ker.sheafι_app_sectionMk _ hx₂).trans (hx'.trans
        (congrArg (r.appLE W.1 V.1 hVW) (i.ker.sheafι_app_sectionMk _ hx₁).symm))
    · exact congrArg _ (Scheme.Hom.pullbackSectionsLE_self i' i'.ker.sheaf V.1 _)
  have e₄ := Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE g i.conormal.obj
    (i ⁻¹ᵁ W.1) S.hom (i' ⁻¹ᵁ V.1) hO (conormalCartesianMap sq) hS σ
  refine e₁.symm.trans (Eq.trans ?_ e₂)
  have e₅ := congrArg (fun k => Scheme.Modules.Hom.app k ⊤
    ((S.hom ≫ g).pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ W.1) ⊤ hS₀ σ)) hc
  refine e₅.trans ?_
  refine (congrArg (ℓ'.app ⊤) e₄).trans ?_
  exact congrArg (fun k => ℓ'.app ⊤ (S.hom.pullbackSectionsLE i'.conormal.obj (i' ⁻¹ᵁ V.1) ⊤ hS k)) e₃

end HodgeAtoms.Stack
