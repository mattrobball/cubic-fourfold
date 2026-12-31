module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.rank_locus_equiv_fibrewise
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
universe u
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_coneDefect {C W Y' Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom C W) (t : StackInGroupoids.Hom W Y')
    (i : StackInGroupoids.Hom Y' Y) (hi : IsClosedImmersion i)
    (L : C.toSchPseudofunctor.CoGrothendieck ⥤ Y'.toSchPseudofunctor.CoGrothendieck)
    (A : L ≅ map q ⋙ map t)
    (R : L ⋙ map i ⟶ (map q ⋙ map t) ⋙ map i)
    (hR : ∀ x, (R.app x).base = (A.hom.app x).base) :
    ∃ μ : map q ⋙ map t ⟶ map q ⋙ map t, (∀ x, (μ.app x).base = 𝟙 _) ∧
      ∀ x, (map i).map (A.hom.app x ≫ μ.app x) = R.app x := by
  obtain ⟨hfull,hfaith⟩ := isClosedImmersion_map_fullyFaithful i hi
  let m := Functor.whiskerRight A.inv (map i) ≫ R
  let μ : map q ⋙ map t ⟶ map q ⋙ map t :=
    { app := fun x => (map i).preimage (m.app x)
      naturality := fun x y f => by
        apply (map i).map_injective
        rw [Functor.map_comp,Functor.map_comp,Functor.map_preimage,Functor.map_preimage]
        exact m.naturality f }
  have he (x) : (map i).map (μ.app x) = (map i).map (A.inv.app x) ≫ R.app x :=
    (map i).map_preimage _
  refine ⟨μ,fun x => ?_,fun x => ?_⟩
  · have e : (μ.app x).base = (A.inv.app x).base ≫ (R.app x).base :=
      congrArg (fun f => f.base) (he x)
    rw [e,hR]
    exact congrArg (fun f => f.base) (A.inv_hom_id_app x)
  · rw [Functor.map_comp,he,← Category.assoc,← Functor.map_comp,A.hom_inv_id_app,
      CategoryTheory.Functor.map_id,Category.id_comp]
end HodgeAtoms.Stack
