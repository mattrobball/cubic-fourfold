module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp

/-! # Smooth atlases from algebraic-space smooth covers -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If an algebraic space maps representably, smoothly and surjectively to a stack in groupoids,
then that stack has a smooth atlas. -/
@[blueprint "def.stack_layer.users.normal_cone.smooth_atlas_of_algebraic_space_smooth_surj"]
theorem smoothAtlas_of_algebraicSpace_smoothSurj
    {X : StackInGroupoids.{u}} {R : SchemePresheaf.{u}}
    (hR : IsAlgebraicSpace R)
    (c : Pseudofunctor.ofPresheaf.{u + 1} R ⟶ X.toSchPseudofunctor)
    (hcSm : IsRepresentableWith (HoldsViaSome @Smooth) c)
    (hcSurj : IsRepresentableWith (HoldsViaSome @Surjective) c) :
    Nonempty (SmoothAtlas X.toSchPseudofunctor) := by
  let V : AlgSpace.{u} := ⟨R, hR⟩
  have hsub : ∀ {c : LocallyDiscrete (Scheme.{u})ᵒᵖ}
      {x y : (Pseudofunctor.ofPresheaf.{u + 1} R).obj c} (f g : x ⟶ y), f = g := by
    intro c x y f g
    exact Subsingleton.elim _ _
  let e : (ofAlgSpace V).toSchPseudofunctor.StrongTrans
      (TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf
        ⟨R, hR.isSheaf⟩).toSchPseudofunctor :=
    { app := fun b => Cat.Hom.ofFunctor (𝟭 _)
      naturality := fun {a b} u =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun x => Iso.refl _)
          (fun _ => hsub _ _))
      naturality_naturality := fun {a b u v} η => by
        obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
        exact hsub _ _
      naturality_id := fun b => by
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
        exact hsub _ _
      naturality_comp := fun {a b c} u v => by
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
        exact hsub _ _ }
  have he : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv e :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr fun T => by
      show Functor.IsEquivalence
        ((𝟭 ((ofAlgSpace V).toSchPseudofunctor.obj ⟨Opposite.op T⟩)))
      infer_instance
  have hcSm' : IsRepresentableWith (HoldsViaSome @Smooth) (e ≫ c) :=
    IsRepresentableWith.precomp_fiberwiseEquiv e he c hcSm
  have hcSurj' : IsRepresentableWith (HoldsViaSome @Surjective) (e ≫ c) :=
    IsRepresentableWith.precomp_fiberwiseEquiv e he c hcSurj
  obtain ⟨U, p, hpEt, hpSurj⟩ := algebraicSpace_hasEtaleAtlas V
  refine ⟨⟨U, p.vcomp (e ≫ c), ?_, ?_⟩⟩
  · exact compositionRepresentableEtaleSmooth p _ hpEt hcSm'
  · exact compositionRepresentableSurjective p _ hpEt hpSurj hcSurj'

end HodgeAtoms.Stack
