module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.etale_over_dm
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.comparison_iso
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.representable_etale_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api

public section

set_option autoImplicit false

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

/-- The identity of a stack is representable étale. -/
private theorem isRepresentableEtale_id (X : StackInGroupoids.{u}) :
    IsRepresentableWith (HoldsViaSome @Etale) (𝟙 X.toSchPseudofunctor) := by
  refine IsRepresentableWith.of_fiberwiseEquiv (𝟙 X)
    (StackInGroupoids.Hom.isFiberwiseEquiv_id X) _ fun T => ?_
  refine (holdsViaSome_iff_exists _).mpr ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, ?_⟩
  have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by simp
  rw [hid]
  exact inferInstanceAs (Etale (𝟙 T))

/-- A representable étale morphism of stacks is representable flat. -/
private theorem isRepresentableFlat_of_etale {F G : SchPseudofunctor.{u}} {h : F ⟶ G}
    (etale : IsRepresentableWith (HoldsViaSome @Etale) h) :
    IsRepresentableWith (HoldsViaSome @Flat) h := by
  refine ⟨etale.1, etale.2.1, fun T t => (etale.2.2 T t).imp fun _ hR => ?_⟩
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).mp hR
  exact (holdsViaSome_iff_exists _).mpr ⟨π, inferInstance⟩

/-- The 2-cell of the square obtained by pasting two squares side by side. -/
private def pastedCell {𝓑 : Type*} [Bicategory 𝓑] {X₂ X₁ X₀ S₂ S₁ S₀ : 𝓑} {g' : X₂ ⟶ X₁}
    {g : X₁ ⟶ X₀} {f : X₀ ⟶ S₀} {f' : X₁ ⟶ S₁} {f'' : X₂ ⟶ S₂} {h : S₁ ⟶ S₀} {h' : S₂ ⟶ S₁}
    (e : g ≫ f ≅ f' ≫ h) (e' : g' ≫ f' ≅ f'' ≫ h') : (g' ≫ g) ≫ f ≅ f'' ≫ (h' ≫ h) :=
  (α_ g' g f).trans ((Bicategory.whiskerLeftIso g' e).trans ((α_ g' f' h).symm.trans
    ((Bicategory.whiskerRightIso e' h).trans (α_ f'' h' h))))

/-- The 2-cell from a section of a 2-fibre product followed by the second projection. -/
private def sectionCell {X S S' : SchPseudofunctor.{u}} (f : X ⟶ S) (h : S' ⟶ S) (f' : X ⟶ S')
    (e : 𝟙 X ≫ f ≅ f' ≫ h) :
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h (𝟙 X) f' e ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h ≅ f' ≫ 𝟙 S' :=
  TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f h (𝟙 X) f' e ≪≫ (ρ_ f').symm

private theorem sectionCell_heq {X S S' : SchPseudofunctor.{u}} (f : X ⟶ S) (h : S' ⟶ S)
    (f' : X ⟶ S') (e : 𝟙 X ≫ f ≅ f' ≫ h) :
    HEq (sectionCell f h f' e) (ρ_ (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h (𝟙 X) f' e ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h)).symm := by
  refine modificationIso_heq rfl
    (congrArg (· ≫ 𝟙 S') (twoFiberProductLift_snd f h (𝟙 X) f' e).symm) _ _
    fun V x => heq_of_eq ?_
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.comp_id _

/-- Identities around a morphism to a value of a functor cancel. -/
private theorem comp_map_id_eq {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] (F : 𝒜 ⥤ ℬ) {a : ℬ}
    {b : 𝒜} (m : a ⟶ F.obj b) :
    𝟙 a ≫ m ≫ 𝟙 (F.obj b) ≫ F.map (𝟙 b ≫ 𝟙 b) ≫ 𝟙 (F.obj b) = m := by
  simp

/-- Pasting the square of the section with the canonical square of the 2-fibre product gives the
square from which the section was made. -/
private theorem pastedCell_section_heq {X S S' : SchPseudofunctor.{u}} (f : X ⟶ S) (h : S' ⟶ S)
    (f' : X ⟶ S') (e : 𝟙 X ≫ f ≅ f' ≫ h) :
    HEq (pastedCell (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f h) (sectionCell f h f' e))
      e := by
  refine modificationIso_heq
    (congrArg (· ≫ f) (twoFiberProductLift_fst f h (𝟙 X) f' e))
    (congrArg (f' ≫ ·) (strongTrans_id_comp_eq h)) _ _ fun V x => heq_of_eq ?_
  exact comp_map_id_eq (h.app V).toFunctor (b := (f'.app V).toFunctor.obj x)
    ((e.hom.as.app V).toNatTrans.app x)

section

variable {X S X' S' : StackInGroupoids.{u}}
  (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
  (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))]

/-- Invertibility of the comparison only depends on the square, up to equality of its sides. -/
private theorem descent_isIso_of_eq
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {g g₁ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h h₁ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hg : g = g₁) (hh : h = h₁) (e : g ≫ f ≅ f' ≫ h) (e₁ : g₁ ≫ f ≅ f' ≫ h₁) (he : HEq e e₁)
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    (H : IsIso (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val) :
    IsIso (RelativeDmCotangentDescent hX hX' hS hS' f f' g₁ h₁ e₁ A A').val := by
  subst hg hh
  obtain rfl := eq_of_heq he
  exact H

/-- The étale comparison over a fixed base, for a composite known up to equality. -/
private theorem descent_isIso_of_etale_source
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (s : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hs : IsRepresentableWith (HoldsViaSome @Etale) s)
    (f' : X'.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (hf : s ≫ p = f')
    (e : s ≫ p ≅ f' ≫ 𝟙 S.toSchPseudofunctor) (he : HEq e (ρ_ (s ≫ p)).symm)
    (A : RelativeDmCotangentPresentation p) (A' : RelativeDmCotangentPresentation f') :
    IsIso (RelativeDmCotangentDescent hX hX' hS hS p f' s
      (𝟙 S.toSchPseudofunctor) e A A').val := by
  subst hf
  obtain rfl := eq_of_heq he
  exact relativeDmCotangent_etale_isIso hX hX' hS p s hs A A'

/-- The canonical square of the 2-fibre product with a representable étale morphism of bases
has an invertible comparison. -/
private theorem descent_isIso_fibre_product
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (etale : IsRepresentableWith (HoldsViaSome @Etale) h)
    (hY : IsDeligneMumford (twoFibreProductStack f h))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing (twoFibreProductStack f h)))]
    (A : RelativeDmCotangentPresentation f)
    (B : RelativeDmCotangentPresentation (X := twoFibreProductStack f h) (S := S')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h)) :
    IsIso (RelativeDmCotangentDescent (X := X) (S := S) (X' := twoFibreProductStack f h)
      (S' := S') hX hY hS hS' f
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) h
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f h) A B).val := by
  have hflat := isRepresentableFlat_of_etale etale
  refine stackCotangentFlatBaseChange_comparison_iso hX hY hS hS' f _ h
    ⟨hflat.1, hflat.2.1, fun T t => (hflat.2.2 T t).imp fun _ _ => trivial⟩ _
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f h) (Or.inr hflat) (fun T => ?_) A B _ _
  change (𝟭 (Limits.CategoricalPullback (f.app ⟨Opposite.op T⟩).toFunctor
    (h.app ⟨Opposite.op T⟩).toFunctor)).IsEquivalence
  infer_instance

/-- The comparison over a pasted square is an isomorphism when the comparisons over the two
squares are. -/
private theorem descent_isIso_pastedCell {X'' S'' : StackInGroupoids.{u}}
    (hX'' : IsDeligneMumford X'') (hS'' : IsAlgebraicStack S'')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X''))]
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g' : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
    (h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (e : g ≫ f ≅ f' ≫ h) (e' : g' ≫ f' ≅ f'' ≫ h')
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation f')
    (C : RelativeDmCotangentPresentation f'')
    (hu : IsIso (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A B).val)
    (hv : IsIso (RelativeDmCotangentDescent hX' hX'' hS' hS'' f' f'' g' h' e' B C).val) :
    IsIso (RelativeDmCotangentDescent hX hX'' hS hS'' f f'' (g' ≫ g) (h' ≫ h)
      (pastedCell e e') A C).val :=
  (congrArg (fun m => IsIso m)
    (relativeDmCotangent_pasting hX hX' hX'' hS hS' hS'' g h g' h' e e' A B C).2.1).mpr
      inferInstance

end

/-- Composing the base of a morphism from a Deligne–Mumford stack with a representable étale
morphism of algebraic stacks induces an isomorphism on descended relative cotangent complexes. -/
@[blueprint "relative_dm_cotangent_etale_base"]
theorem relativeDmCotangent_etaleBase_isIso
    {X S S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : StackInGroupoids.Hom X S) (f' : StackInGroupoids.Hom X S')
    (h : StackInGroupoids.Hom S' S)
    (e : ((𝟙 X : StackInGroupoids.Hom X X) ≫ f :
      X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) ≅ f' ≫ h)
    (etale : IsRepresentableWith (HoldsViaSome @Etale) h)
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))] :
    IsIso (RelativeDmCotangentDescent (X := X) (S := S) (X' := X) (S' := S')
      hX hX hS hS' f f' (𝟙 X : StackInGroupoids.Hom X X) h e A A').val := by
  have hp₁ : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) :=
    isRepresentableEtale_twoFiberProduct_fst etale X.isGroupoid f
  have hs : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h (𝟙 X.toSchPseudofunctor) f' e) :=
    isRepresentableEtale_of_comp _ _ hp₁ (by
      rw [twoFiberProductLift_fst]
      exact isRepresentableEtale_id X)
  have hY : IsDeligneMumford (twoFibreProductStack f h) := isDeligneMumford_of_representableEtale
    (twoFibreProduct_isAlgebraicStack f h hX.isAlgebraicStack hS hS') hX _ hp₁
  refine hS'.nonempty_smoothAtlas.elim fun a => ?_
  let B : RelativeDmCotangentPresentation (X := twoFibreProductStack f h) (S := S')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hY hS' a
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (EtaleRing (twoFibreProductStack f h))) := smallEtaleHasDerivedCategory _
  exact descent_isIso_of_eq hX hX hS hS' (twoFiberProductLift_fst f h _ f' e)
    (strongTrans_id_comp_eq h) _ e (pastedCell_section_heq f h f' e) A A'
    (descent_isIso_pastedCell hX hY hS hS' hX hS' _ h _ _ _ (sectionCell f h f' e) A B A'
      (descent_isIso_fibre_product hX hS hS' f h etale hY A B)
      (descent_isIso_of_etale_source hY hX hS' _ _ hs f' (twoFiberProductLift_snd f h _ f' e)
        (sectionCell f h f' e) (sectionCell_heq f h f' e) B A'))

end HodgeAtoms.Stack
