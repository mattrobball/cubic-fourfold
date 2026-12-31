module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.cotangent
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_change
public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The relative loop is the identity on the incoming absolute cotangent
arrow, since the loop over a scheme has only one possible value. -/
theorem bigJFixed_loop_absolute {X D : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack (schemeStack S)) (hD : IsAlgebraicStack D)
    (q : St X ⟶ St D) (γ : St D ⟶ St (schemeStack S)) (η : q ≅ q)
    (G : RelativeDmCotangentPresentation (q ≫ γ)) (R : RelativeDmCotangentPresentation q)
    (u : RelativeDmCotangentPresentationMap G R (𝟙 (St X)) γ (λ_ (q ≫ γ))) :
    let i := dmDerivedPullbackIdentityIso X hX
    let e := (λ_ q) ≪≫ η ≪≫ (ρ_ q).symm
    let A := i.inv.app (R.cotangentObject hX hD) ≫
      (RelativeDmCotangentDescent hX hX hD hD _ _ (𝟙 _) (𝟙 _) e R R).val
    let d := relativeDmCotangentChangeBaseMap γ _ u hX hD hS
    𝟙 _ ≫ d = d ≫ A := by
  intro i e A d
  let f := q ≫ γ
  let a := (λ_ f) ≪≫ (ρ_ f).symm
  have he : (λ_ f) ≪≫ whiskerRightIso η γ ≪≫ (ρ_ f).symm = a := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro b
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    obtain ⟨b⟩ := b
    exact (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (T := b.unop) (F := yoneda.obj S)
      (M := ((𝟙 (St X) ≫ f).app (.mk b)).toFunctor.obj x)
      (N := ((f ≫ 𝟙 (St (schemeStack S))).app (.mk b)).toFunctor.obj x)).elim _ _
  have hi := (relativeDmCotangent_pasting hX hX hX hS hS hS
    (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) a a G G G).1
  have h := bigJFixed_loop_change hX hS hD q γ η G R u
  dsimp only at h
  rw [he,hi,Iso.inv_hom_id_app] at h
  exact h

end HodgeAtoms.Stack
