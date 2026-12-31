module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.derivedSliceUnique
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition

public noncomputable section
open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

/-- A roof remains a roof on changing the slice. The comparison on the smaller
slice is characterized by pullback along the restriction equivalence. -/
theorem sliceRestrictionPaste {C D : Type 1} [SmallCategory C] [SmallCategory D]
    (ρ : LocallyDiscrete Dᵒᵖ ⥤ᵖ LocallyDiscrete Cᵒᵖ)
    {A B E P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1,2}}
    {A' B' E' E'' P' : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{1,2}}
    (l : A ⟶ B) (r : A ⟶ E) (d : B ⟶ P) (z : P ⟶ E)
    (a : ρ.comp A ⟶ A') (b : ρ.comp B ⟶ B') (e : ρ.comp E ⟶ E')
    (l' : A' ⟶ B') (r' : A' ⟶ E') (t : E' ⟶ E'')
    (i : P' ⟶ ρ.comp P) (s : ρ.comp P ⟶ P') (z' : P' ⟶ E'')
    (ha : ∀ X, (a.app X).toFunctor.IsEquivalence)
    (hb : ∀ X, (b.app X).toFunctor.IsEquivalence)
    (h : Nonempty (l ≫ d ≫ z ≅ r))
    (hl : Nonempty (ρ.whiskerLeft l ≫ b ≅ a ≫ l'))
    (hr : Nonempty (ρ.whiskerLeft r ≫ e ≅ a ≫ r'))
    (hi : Nonempty (s ≫ i ≅ 𝟙 _))
    (hz : Nonempty (((i ≫ ρ.whiskerLeft z) ≫ e) ≫ t ≅ z')) :
    ∃ c : B' ⟶ E'', Nonempty (b ≫ c ≅ ρ.whiskerLeft d ≫ s ≫ z') ∧
        Nonempty (l' ≫ c ≅ r' ≫ t) := by
  let F := ρ.precomposition Cat.{1,2}
  let Z : s ≫ z' ≅ F.map z ≫ e ≫ t :=
    whiskerLeftIso s hz.some.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ((α_ _ _ _).symm ≪≫
        whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso hi.some _ ≪≫ (λ_ _)) e) t ≪≫
      (α_ _ _ _)
  let p := F.map d ≫ s ≫ z'
  let c := b.equivalenceOfIsEquivalence.inv ≫ p
  let H : b ≫ c ≅ p :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso b.equivalenceOfIsEquivalence.unit.symm p ≪≫ (λ_ _)
  refine ⟨c, ⟨H⟩, iso_of_whiskerLeft_comp_iso_of_app_isEquivalence (η := a) ?_⟩
  let K : F.map l ≫ F.map d ≫ F.map z ≅ F.map r :=
    whiskerLeftIso _ (F.mapComp d z).symm ≪≫ (F.mapComp l (d ≫ z)).symm ≪≫ F.map₂Iso h.some
  exact ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso hl.some.symm c ≪≫ (α_ _ _ _) ≪≫
    whiskerLeftIso (F.map l) (H ≪≫ whiskerLeftIso (F.map d) Z ≪≫ (α_ _ _ _).symm) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso K (e ≫ t) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso hr.some t ≪≫ (α_ _ _ _)⟩

end HodgeAtoms.Stack.CotangentLocal
