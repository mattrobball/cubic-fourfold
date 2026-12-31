module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fold_unitor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fold_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.atlas_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.presentation_ext

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
set_option quotPrecheck false
local notation "Pairs" A:arg B:arg h:arg =>
  Σ k : (B).base.U ⟶ (A).base.U, SchemeMap k ≫ (A).base.map ≅ (B).base.map ≫ h

variable {X S Y T W U : StackInGroupoids.{u}}
  {f : St X ⟶ St S} {q : St Y ⟶ St T} {m : St W ⟶ St U}
  {A : RelativeDmCotangentPresentation f} {B : RelativeDmCotangentPresentation q}
  {C : RelativeDmCotangentPresentation m}
  {g g' : St Y ⟶ St X} {h : St T ⟶ St S}
  {e : g ≫ f ≅ q ≫ h} {e' : g' ≫ f ≅ q ≫ h}
  (P : RelativeDmCotangentPresentationMap A B g h e)
  (R : RelativeDmCotangentPresentationMap A B g' h e')

/-- Transport along a common base change preserves equality of the base
atlas data even when the source comparisons differ. -/
theorem bigJFixed_smooth_base_transport
    {j : St Y ⟶ St X} {l : St T ⟶ St S} (α : g ≅ j) (α' : g' ≅ j) (β : h ≅ l)
    (w : j ≫ f ≅ q ≫ l)
    (hc : whiskerRightIso α f ≪≫ w = e ≪≫ whiskerLeftIso q β)
    (hd : whiskerRightIso α' f ≪≫ w = e' ≪≫ whiskerLeftIso q β)
    (h₁ : (⟨P.baseMap,P.baseComm⟩ : Pairs A B h) = ⟨R.baseMap,R.baseComm⟩) :
    (⟨(P.transport α β w hc).baseMap,(P.transport α β w hc).baseComm⟩ : Pairs A B l) =
      ⟨(R.transport α' β w hd).baseMap,(R.transport α' β w hd).baseComm⟩ := by
  rw [RelativeDmCotangentPresentationMap.transport_basePair,
    RelativeDmCotangentPresentationMap.transport_basePair]
  exact congrArg (fun x : Pairs A B h =>
    (⟨x.1,x.2 ≪≫ whiskerLeftIso B.base.map β⟩ : Pairs A B l)) h₁

end HodgeAtoms.Stack
