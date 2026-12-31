module
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_sum_dual
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.split_sum
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.map_forget.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback_map_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pullback_exact

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false

theorem bigJFixed_pulled_weight_product {k : Type u} [Field k] {r : ℕ}
    (Q Z : AffineEquivariantDMStack k r) (f : Q.action.action ⟶ Z.action.action)
    {S : StackInGroupoids.{u}}
    (π : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) Z.stack Z.action).X S)
    (characters : List (Fin r →₀ ℤ))
    (bundle : {χ // χ ∈ characters} → StackFiniteLocallyFreeModule S)
    (rank : {χ // χ ∈ characters} → ℕ)
    (hasRank : ∀ χ x, ∀ t : x.base, ((bundle χ).pullback x).rank t = rank χ) :
    localizedEquivariantChernCap Q (stackFiniteLocallyFree_pullback (equivariantQuotientMap Q Z f)
      (movingWeightBundle Z π characters bundle)) (characters.attach.map rank).sum =
      localizedEquivariantChowCap Q (characters.attach.map fun χ =>
        characterWeightEulerFactor Q (stackFiniteLocallyFree_pullback
          ((equivariantQuotientMap Q Z f).vcomp π) (bundle χ)) (rank χ)
          (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
            (-χ.val))).prod := by
  let p := equivariantQuotientMap Q Z f
  refine Eq.trans ?_ (localizedEquivariantChernCap_movingWeightBundle Q (p.vcomp π)
    characters bundle rank hasRank)
  refine localizedEquivariantChernCap_eq_of_carrierIso Q _ _ _
    (stackFiniteLocallyFree_pullback_rank p _ _ (movingWeightBundle_rank Z π characters bundle rank hasRank))
    (movingWeightBundle_rank Q (p.vcomp π) characters bundle rank hasRank) ?_ _
  have zero (X : StackInGroupoids.{u}) : IsZero (stackFiniteLocallyFree_zero X).carrier := by
    let M := stackFiniteLocallyFree_zero X
    have h : ∀ y, IsZero (M.pullback y).obj := stackFiniteLocallyFree_zero_pullback_obj_isZero
    have comparison {y z : X.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ y) :
        M.carrier.val.obj (op z) ≃ Γ((Scheme.Modules.pullback f.base).obj (M.pullback y).obj, ⊤) := by
      let i := (PresheafOfModules.evaluation _ (op (Over.mk f))).mapIso (M.pullbackIso y)
      exact ((CategoryTheory.forget _).mapIso i).toEquiv
    apply (IsZero.iff_id_eq_zero _).mpr
    ext y a
    let F := SheafOfModules.evaluation y.unop.base.ringCatSheaf (op ⊤)
    let : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    have hsub := ModuleCat.subsingleton_of_isZero (F.map_isZero (h y.unop))
    let j := F.mapIso ((Scheme.Modules.pullbackId y.unop.base).app (M.pullback y.unop).obj)
    exact (comparison (𝟙 y.unop)).injective
      (((CategoryTheory.forget _).mapIso j).toEquiv.injective (@Subsingleton.elim _ hsub _ _))

  have sums {U V : StackInGroupoids.{u}} (g : StackInGroupoids.Hom U V)
      {idx : Type} (l : List idx) (M : idx → StackFiniteLocallyFreeModule V)
      (N : idx → StackFiniteLocallyFreeModule U)
      (e : ∀ i, Nonempty ((stackFiniteLocallyFree_pullback g (M i)).carrier ≅ (N i).carrier)) :
      Nonempty ((stackFiniteLocallyFree_pullback g ((l.map M).foldr stackFiniteLocallyFree_biprod
        (stackFiniteLocallyFree_zero V))).carrier ≅
        ((l.map N).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero U)).carrier) := by
    induction l with
    | nil =>
      have hp : IsZero (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_zero V)).carrier := by
        apply (IsZero.iff_id_eq_zero _).mpr
        rw [← stackFiniteLocallyFree_pullbackMap_id, (zero V).eq_of_src (𝟙 _) 0,
          stackFiniteLocallyFree_pullbackMap_zero]
      exact ⟨hp.iso (zero U)⟩
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact ⟨(stackFiniteLocallyFree_pullback_biprod g _ _).some ≪≫
        (stackFiniteLocallyFree_biprod_carrierIso_of_carrierIso (e i) ih).some⟩
  rw [movingWeightBundle_eq, movingWeightBundle_eq]
  refine (sums p characters.attach _ _ ?_).some
  intro i
  let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
  refine ⟨(stackFiniteLocallyFree_pullback_tensor_carrierIso p _ _).some ≪≫
    (stackFiniteLocallyFree_tensor_carrierIso_of_carrierIso ?_ ?_).some⟩
  · exact stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso p π (p.vcomp π) (Iso.refl _) _
  · exact stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso p _ _
      (stackActionQuotientMap_forget_iso G Q.stack Z.stack Q.action Z.action f).some _

end HodgeAtoms
