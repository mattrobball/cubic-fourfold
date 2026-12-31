module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.functor_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.good_truncation_nat_iso_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.truncGE_exactComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.map_goodTruncation_inclusion

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isGoodTruncationComparison
public noncomputable section
open CategoryTheory Limits HomologicalComplex

namespace HodgeAtoms.Stack
universe t t'

/-- One inclusion on the original representative computes every good truncation
comparison after an exact functor. The lower truncation is identified compatibly
with both the projection and this fixed inclusion. -/
theorem goodTruncation_globalInclusion {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory.{t} A] (K : CochainComplex A ℤ) :
    let d := (goodTruncationArrow A).obj K
    ∃ i : (cochainDoubleFunctor A 0).obj d ⟶ K.truncGE 0,
    ∀ {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory.{t'} B]
      (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F],
    let W := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let L : CochainComplex B ℤ := W.obj K
    let b := F.mapArrow.obj d
    let T := DerivedCategory.TStructure.t (C := B)
    ∀ (X : DerivedCategory.{t'} B) (rep : DerivedCategory.Q.obj L ≅ X)
      (ν : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj b) ≅
        (T.truncLE 1).obj ((T.truncGE 0).obj X)),
    isGoodTruncationComparison L X rep b (goodTruncationArrowMapIso F K) ν →
    ∃ lo : DerivedCategory.Q.obj (W.obj (K.truncGE 0)) ≅ (T.truncGE 0).obj X,
      DerivedCategory.Q.map (W.map (K.πTruncGE 0)) ≫ lo.hom = rep.hom ≫ (T.truncGEπ 0).app X ∧
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ W.map i) ≫
        lo.hom = ν.hom ≫ (T.truncLEι 1).app ((T.truncGE 0).obj X) := by
  intro d
  obtain ⟨_, _, i, _, hi₀, hi₁, _⟩ :=
    exists_isGoodTruncationComparison K _ (Iso.refl _) d (Iso.refl _)
  refine ⟨i, ?_⟩
  intro B _ _ _ F _ _ _ W L b T X rep ν hν
  obtain ⟨lo, j, hπ, hj₀, hj₁, hι⟩ := hν
  obtain ⟨u, hu⟩ := truncGE_exactComparison F K
  have he := map_goodTruncation_inclusion F K d (Iso.refl _) i j u hu hi₀ hi₁
    (by simpa using! hj₀) (by simpa using! hj₁)
  refine ⟨(DerivedCategory.Q.mapIso u).symm ≪≫ lo, ?_, ?_⟩
  · rw [← hu, Functor.map_comp, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      ← Functor.mapIso_hom, Iso.hom_inv_id_assoc, hπ]
  · rw [← he, Functor.map_comp, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      ← Functor.mapIso_hom, Iso.hom_inv_id_assoc, hι]

end HodgeAtoms.Stack
