module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_weight_zero_morphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.movingWeightBundle_topChernCap_isUnit_of_surj
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_surj.main
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_bundle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.dual_summand
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.rank_summand
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_sum_dual
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
/-- The rankwise Euler operator is invertible when the dual is a summand of a sum of
nonzero character twists of a constant-rank bundle. -/
theorem movingWeight_dual_summand_bijective {k : Type} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F)) :
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let X : AffineEquivariantDMStack k 1 := ⟨F, A, hF⟩
    let Q := (stackActionQuotient G F A).X
    ∀ (desc : (stackActionQuotientSlicePresentation G F
        (A.restrictGroup (yonedaGrp.map (𝟙 G)))).1 ⟶ F.val)
      (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F A (𝟙 _) desc)
      (N : StackFiniteLocallyFreeModule Q)
      (l : List (Fin 1 →₀ ℤ)) (n : ℕ) (E : StackFiniteLocallyFreeModule (OnBase F).X)
      (_ : ∀ χ ∈ l, χ ≠ 0) (_ : ∀ x, ∀ t : x.base, (E.pullback x).rank t = n)
      (C : StackFiniteLocallyFreeModule Q)
      (_ : Nonempty ((stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_dual N) C).carrier ≅
            (movingWeightBundle X
              (trivialActionQuotientProjection G F desc hd).left l fun _ => E).carrier)),
      Function.Bijective (localizedRankwiseTopChernCap X N) := by
  intro G A X Q desc hd N l n E hl hE C hC
  let p : StackInGroupoids.Hom Q (OnBase F).X :=
    (trivialActionQuotientProjection G F desc hd).left
  have d := movingWeightBundle_dual_carrierIso (k := k) X p l E
  refine (exists_biprod_iso_of_dual_summand N C
    (movingWeightBundle X p l (fun _ => E))
    (movingWeightBundle X p (l.map fun χ => -χ) (fun _ => stackFiniteLocallyFree_dual E))
    hC.some d.some).elim fun C' e' => ?_
  let l' := l.map fun χ => -χ
  have hE' := stackFiniteLocallyFree_dual_rank E n hE
  have hl' : ∀ χ ∈ l', χ ≠ 0 := by
    intro χ hχ
    obtain ⟨χ, h, rfl⟩ := List.mem_map.mp hχ
    exact neg_ne_zero.mpr (hl χ h)
  exact localizedRankwiseTopChernCap_bijective_of_summand (k := k) (r := 1) X N C'
    (movingWeightBundle X p l' (fun _ => stackFiniteLocallyFree_dual E)) e'.some
    (l'.attach.map fun _ => n).sum
    (movingWeightBundle_rank X p l' (fun _ => stackFiniteLocallyFree_dual E) (fun _ => n)
      fun _ => hE')
    (movingWeightBundle_topChernCap_isUnit_of_surj (r := 1) (desc := desc) F hF hd l' hl'
      (fun _ => stackFiniteLocallyFree_dual E) (fun _ => n) (fun _ => hE')
      fun Y hY m => projProductHyperplanePullbackSurj_holds Y hY m)

end HodgeAtoms
