module

public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Data.Fintype.Card
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.equivalence_hom_repr_etale

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_lift_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.relative_diagonal_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Equivalence
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Base change of a representable smooth morphism along an arbitrary morphism of
groupoid-valued pseudofunctors is representable smooth. -/
theorem coneSpecialization_smoothFst {X Y Y' : SchPseudofunctor.{u}}
    {f : X.StrongTrans Y} (hf : IsRepresentableWith (HoldsViaSome @Smooth) f)
    (hY' : IsGroupoidValued Y') (g : Y'.StrongTrans Y) :
    IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f) := by
  obtain ⟨hX, _, ht⟩ := (isRepresentableWith_iff _).mp hf
  refine (isRepresentableWith_iff _).mpr ⟨?_, hY', fun T t => ?_⟩
  · intro T
    refine ⟨fun {x y} k => ?_⟩
    exact (CategoricalPullback.isIso_iff _ _ k).mpr
      ⟨(hY' T).all_isIso k.fst, (hX T).all_isIso k.snd⟩
  · obtain ⟨R, hR⟩ := ht T (t.vcomp g)
    let π := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f
    let s := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} π t
    let p := TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g f t
    let r := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} (t.vcomp g) f
    let σ := s ≫ p ≫ r
    let _ : ∀ b, (σ.app b).toFunctor.IsEquivalence := fun b =>
      @Functor.isEquivalence_trans _ _ _ _ _ _ (s.app b).toFunctor
        ((p.app b).toFunctor ⋙ (r.app b).toFunctor)
        (TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} π t b)
        (@Functor.isEquivalence_trans _ _ _ _ _ _ (p.app b).toFunctor (r.app b).toFunctor
          (TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app.{u + 1, u}
            g f t b)
          (TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} (t.vcomp g) f b))
    let e := σ.equivalenceOfIsEquivalence
    let R' : SpaceRep π t :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ (e.inv.app ⟨b⟩).toFunctor
        isEquivalence := fun b => by
          have hx := R.isEquivalence b
          have he : (e.inv.app ⟨b⟩).toFunctor.IsEquivalence := by
            rw [σ.equivalenceOfIsEquivalence_inv_app]
            exact (σ.app ⟨b⟩).toFunctor.asEquivalence.isEquivalence_inverse
          exact @Functor.isEquivalence_trans _ _ _ _ _ _ (R.equiv b) (e.inv.app ⟨b⟩).toFunctor hx he
        naturality := fun {b b'} u =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R.naturality u) _ ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv b) (Cat.Hom.toNatIso (e.inv.naturality u.toLoc)) ≪≫
            (Functor.associator _ _ _).symm }
    have hbase : R'.toBase = R.toBase := by
      ext b x
      have k : (σ.app ⟨b⟩).toFunctor.obj (R'.objOf x) ⟶ R.objOf x :=
        (e.counit.hom.as.app ⟨b⟩).toNatTrans.app (R.objOf x)
      have kt : (R'.objOf x).snd ⟶ (R.objOf x).snd := k.snd
      exact (R'.toBase_app b x).trans
        ((Pseudofunctor.ofPresheaf.eq_of_hom kt).trans (R.toBase_app b x).symm)
    exact ⟨R', hbase.symm ▸ hR⟩

open TauCeti.Stack.twoFiberProduct
local notation "RepEt" => IsRepresentableWith (HoldsViaSome @Etale)

/-- A map with representable smooth composite through a representable
étale morphism is representable smooth. -/
theorem coneSpecialization_smoothCancel {A B H : SchPseudofunctor.{u}}
    (a : A ⟶ B) (b : B ⟶ H) (hb : RepEt b) (hab : IsRepresentableWith (HoldsViaSome @Smooth) (a ≫ b)) :
    IsRepresentableWith (HoldsViaSome @Smooth) a := by
  have hA := ((isRepresentableWith_iff _).mp hab).1
  have hB := ((isRepresentableWith_iff _).mp hb).1
  let δ := relativeStackDiagonal.{u, u + 1} b
  obtain ⟨e₁, e₂, -⟩ := Classical.choose_spec
    ((twoFibreProduct_universal.{u, u + 1} b b B).1 (𝟙 _) (𝟙 _) (Iso.refl _))
  have h₁ : δ ≫ fst.{u + 1, u} b b ≅ 𝟙 B := e₁
  have h₂ : δ ≫ snd.{u + 1, u} b b ≅ 𝟙 B := e₂
  obtain ⟨m, -, hm, ⟨hfst⟩, -⟩ := repEtale_twoFiberProduct_lift a δ
    (isRepresentableEtale_relativeStackDiagonal hb) h₂ hB hA
  let s := snd.{u + 1, u} (𝟙 B) a
  have hs : ∀ x, (s.app x).toFunctor.IsEquivalence := by
    intro x
    have : ((𝟙 B : B ⟶ B).app x).toFunctor.IsEquivalence :=
      inferInstanceAs (𝟭 (B.obj x)).IsEquivalence
    exact isEquivalence_snd_app.{u + 1, u} (𝟙 B) a x
  let E := s.equivalenceOfIsEquivalence
  have hu : 𝟙 A ≅ E.inv ≫ s := by
    rw [← Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom s]
    exact E.counit.symm
  have hp := coneSpecialization_smoothFst hab hB b
  have hm' : IsRepresentableWith (HoldsViaSome @Smooth) m := by
    refine ⟨hm.1, hm.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hm.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  have he := compositionRepresentableSmooth _ _ hm' hp
  have hi : m ≫ fst.{u + 1, u} b (a ≫ b) ≅ s ≫ a :=
    hfst ≪≫ Bicategory.whiskerLeftIso _ h₁ ≪≫ (ρ_ _) ≪≫
      (ρ_ _).symm ≪≫ (iso.{u + 1, u} (𝟙 B) a)
  have ht := (isRepresentableWith_of_iso hi he).comp_equivalence E.symm
  exact isRepresentableWith_of_iso
    ((α_ E.inv s a).symm ≪≫ Bicategory.whiskerRightIso hu.symm a ≪≫ (λ_ a)) ht

end HodgeAtoms.Stack
