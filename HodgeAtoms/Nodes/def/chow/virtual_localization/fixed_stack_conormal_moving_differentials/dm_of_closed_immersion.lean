module

public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack_of_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- The source of a morphism representable by algebraic spaces into a Deligne–Mumford stack is
again a Deligne–Mumford stack. -/
theorem isDeligneMumford_of_representable {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hY : IsDeligneMumford Y) : IsDeligneMumford X where
  isAlgebraicStack := isAlgebraicStack_of_representable f hf hY.isAlgebraicStack
  exists_etale_atlas := by
    obtain ⟨U, p, hpEt, hpSurj⟩ := hY.exists_etale_atlas
    obtain ⟨R, -⟩ := hf.2.2 U p
    let e : StackInGroupoids.Hom
        (TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf
          ⟨R.space, R.isAlgebraicSpace.isSheaf⟩) (twoFibreProductStack f p) :=
      R.bicategoricalEquivalence.hom
    let fst : TauCeti.Stack.twoFiberProduct f p ⟶ X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f p
    have hfstEt : IsRepresentableWith (HoldsViaSome @Etale) fst :=
      twoFibreProductFst_isRepresentableWith f p hpEt
    have hfstSurj : IsRepresentableWith (HoldsViaSome @Surjective) fst :=
      twoFibreProductFst_isRepresentableWith f p hpSurj
    have he : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf
          ⟨R.space, R.isAlgebraicSpace.isSheaf⟩)
        (Y := twoFibreProductStack f p) e := by
      refine (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr
        fun T => ?_
      exact CategoryTheory.Bicategory.Equivalence.isEquivalence_hom_app
        R.bicategoricalEquivalence ⟨op T⟩
    have hcEt : IsRepresentableWith (HoldsViaSome @Etale) (e.vcomp fst) :=
      IsRepresentableWith.precomp_fiberwiseEquiv e he fst hfstEt
    have hcSurj : IsRepresentableWith (HoldsViaSome @Surjective) (e.vcomp fst) :=
      IsRepresentableWith.precomp_fiberwiseEquiv e he fst hfstSurj
    let V : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
    have hsub : ∀ {c : LocallyDiscrete (Scheme.{u})ᵒᵖ}
        {x y : (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj c} (a b : x ⟶ y), a = b :=
      fun _ _ => Subsingleton.elim _ _
    let e' : (ofAlgSpace V).toSchPseudofunctor.StrongTrans
        (TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf
          ⟨R.space, R.isAlgebraicSpace.isSheaf⟩).toSchPseudofunctor :=
      { app := fun _ => Cat.Hom.ofFunctor (𝟭 _)
        naturality := fun _ =>
          Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => hsub _ _))
        naturality_naturality := fun {a b u v} η => by
          obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
          obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
          apply Cat.Hom₂.ext; apply NatTrans.ext; funext x; exact hsub _ _
        naturality_id := fun _ => by
          apply Cat.Hom₂.ext; apply NatTrans.ext; funext x; exact hsub _ _
        naturality_comp := fun _ _ => by
          apply Cat.Hom₂.ext; apply NatTrans.ext; funext x; exact hsub _ _ }
    have he' : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv e' :=
      (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff e').mpr fun T => by
        show Functor.IsEquivalence
          (𝟭 ((ofAlgSpace V).toSchPseudofunctor.obj ⟨op T⟩))
        infer_instance
    have hcEt' : IsRepresentableWith (HoldsViaSome @Etale) (e'.vcomp (e.vcomp fst)) :=
      IsRepresentableWith.precomp_fiberwiseEquiv e' he' (e.vcomp fst) hcEt
    have hcSurj' : IsRepresentableWith (HoldsViaSome @Surjective) (e'.vcomp (e.vcomp fst)) :=
      IsRepresentableWith.precomp_fiberwiseEquiv e' he' (e.vcomp fst) hcSurj
    obtain ⟨W, q, hqEt, hqSurj⟩ := algebraicSpace_hasEtaleAtlas V
    exact ⟨W, q.vcomp (e'.vcomp (e.vcomp fst)),
      compositionRepresentableEtale q _ hqEt hcEt',
      compositionRepresentableSurjective q _ hqEt hqSurj hcSurj'⟩

end HodgeAtoms
