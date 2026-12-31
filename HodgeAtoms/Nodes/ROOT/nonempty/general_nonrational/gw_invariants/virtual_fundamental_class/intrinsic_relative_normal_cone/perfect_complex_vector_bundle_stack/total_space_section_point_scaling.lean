module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.big_flat_quotient_total_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.big_flat_quotient_total_equivalence_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Multiplying a section of the pullback of a finite locally free sheaf `M` over `T : Over V`
by a global regular function `r` on `T` corresponds, under `totalSpaceSectionPoint`, to
applying the scalar multiplication morphism of the total space of `M` by the `𝔸¹`-point
corresponding to `r`. -/
theorem totalSpaceSectionPoint_smul
    {V : Scheme.{u}} (M : FiniteLocallyFreeSheaf V) (T : Over V)
    (r : Γ(T.left, ⊤)) (s : Γ((Scheme.Modules.pullback T.hom).obj M.obj, ⊤)) :
    totalSpaceSectionPoint M T (r • s) =
      CartesianMonoidalCategory.lift ((AffineSpace.homAsOverEquiv T).symm (fun _ => r))
        (totalSpaceSectionPoint M T s) ≫
        relativeSpecSymmetricAlgebraSMul
          ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M.dual) := by
  apply (totalSpaceHomEquiv M T).injective
  rw [totalSpaceSectionPoint_def, Equiv.apply_symm_apply,
    totalSpaceHomEquiv_lift_comp_smul, totalSpaceSectionPoint_def,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact unitHomEquivTop_symm_smul ((Scheme.Modules.pullback T.hom).obj M.obj) r s

set_option backward.isDefEq.respectTransparency false in
/-- For any functor `G` equipped with the atlas isomorphism `α` of
`exists_bigFlat_quotient_total_equivalence_atlas`, the image under `G` of the trivial-torsor
atlas object at a scaled section `r • s` is isomorphic, over the same morphism to `T`, to the
trivial-torsor object at the scalar-multiplied total-space point of `s` by `r`. -/
theorem bigFlat_quotient_atlas_scaling
    {V : Scheme.{0}} (M₀ M₁ : FiniteLocallyFreeSheaf V) (d : M₀ ⟶ M₁) :
    let J := Scheme.fppfTopology.over V
    let A : Sheaf J AddCommGrpCat.{0} := ⟨M₀.obj.bigPresheaf.presheaf, isSheaf_bigPresheaf_fppf M₀⟩
    let B : Sheaf J AddCommGrpCat.{0} := ⟨M₁.obj.bigPresheaf.presheaf, isSheaf_bigPresheaf_fppf M₁⟩
    let dA : A ⟶ B :=
      ObjectProperty.homMk
        ((PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj).map
          ((Scheme.bigPresheafFunctor V).map d.hom))
    let Gp := (vectorBundleTranslationAction d).1.X
    let P := (vectorBundleTranslationAction d).2.X
    letI : GrpObj Gp := (vectorBundleTranslationAction d).1.grp
    letI : ModObj Gp P := (vectorBundleTranslationAction d).2.mod
    haveI : Smooth Gp.hom := SmoothAmbientConeQuotient.smooth_totalSpaceScheme M₀
    ∀ (G : (abelianQuotientStack J A B dA).CoGrothendieck ⥤
        (quotientSlice Gp P).CoGrothendieck)
      (α : ∀ (T : Over V) (s : (B.over T).obj.obj (op (Over.mk (𝟙 T)))),
        G.obj ⟨T, trivialQuotientObject J A B dA T s⟩ ≅
          ⟨T, trivialQuotientStackObjAt Gp P T (totalSpaceSectionPoint M₁ T s)⟩)
      (T : Over V) (r : Γ(T.left, ⊤))
      (s : Γ((Scheme.Modules.pullback T.hom).obj M₁.obj, ⊤)),
      ∃ iso : G.obj ⟨T, trivialQuotientObject J A B dA T (r • s)⟩ ≅
          ⟨T, trivialQuotientStackObjAt Gp P T
            (CartesianMonoidalCategory.lift ((AffineSpace.homAsOverEquiv T).symm (fun _ => r))
              (totalSpaceSectionPoint M₁ T s) ≫
              relativeSpecSymmetricAlgebraSMul
                ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M₁.dual))⟩,
        (Pseudofunctor.CoGrothendieck.forget (quotientSlice Gp P)).map iso.hom =
          (Pseudofunctor.CoGrothendieck.forget (quotientSlice Gp P)).map (α T (r • s)).hom := by
  intro J A B dA Gp P G α T r s
  let : GrpObj Gp := (vectorBundleTranslationAction d).1.grp
  let : ModObj Gp P := (vectorBundleTranslationAction d).2.mod
  have : Smooth Gp.hom := SmoothAmbientConeQuotient.smooth_totalSpaceScheme M₀
  let heq : (⟨T, trivialQuotientStackObjAt Gp P T (totalSpaceSectionPoint M₁ T (r • s))⟩ :
      (quotientSlice Gp P).CoGrothendieck) =
      ⟨T, trivialQuotientStackObjAt Gp P T
        (CartesianMonoidalCategory.lift ((AffineSpace.homAsOverEquiv T).symm (fun _ => r))
          (totalSpaceSectionPoint M₁ T s) ≫
          relativeSpecSymmetricAlgebraSMul
            ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M₁.dual))⟩ :=
    congrArg (fun p => (⟨T, trivialQuotientStackObjAt Gp P T p⟩ :
      (quotientSlice Gp P).CoGrothendieck)) (totalSpaceSectionPoint_smul M₁ T r s)
  refine ⟨α T (r • s) ≪≫ eqToIso heq, ?_⟩
  rw [Iso.trans_hom, Functor.map_comp, eqToIso.hom, eqToHom_map]
  have hbase : congrArg (Pseudofunctor.CoGrothendieck.forget (quotientSlice Gp P)).obj heq = rfl :=
    Subsingleton.elim _ _
  rw [hbase, eqToHom_refl, Category.comp_id]

end HodgeAtoms.Stack

end
