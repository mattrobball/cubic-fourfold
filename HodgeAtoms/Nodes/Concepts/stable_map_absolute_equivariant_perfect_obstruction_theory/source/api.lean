module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofEtaleAtlas
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.pot_transport_arrow

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The source of the chosen relative presentation factors through the chosen
étale atlas of the Deligne–Mumford stack. -/
theorem ofSmoothAtlas_source_factor
    {X B : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X B)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (a : SmoothAtlas B.toSchPseudofunctor) :
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := g) hX hB a
    let H := hX.exists_etale_atlas
    ∃ l : I.source.U ⟶ H.choose,
      Nonempty (ofPresheafHom (yoneda.map l) ≫ H.choose_spec.choose ≅ I.source.map) := by
  let H := hX.exists_etale_atlas
  let R := relativeDmCotangentAtlas_exists hB g a H.choose_spec.choose
    H.choose_spec.choose_spec.1 H.choose_spec.choose_spec.2
  exact ⟨R.choose_spec.choose_spec.choose, R.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1⟩

/-- The relative stable-map theory uses a source chart which maps to the
absolute étale atlas, compatibly with its morphism to the moduli stack. -/
theorem stableMapRelativePOTData_source_factor
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    (baseDim : ℤ) (M : StackOver S)
    {B C U : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M.X) (ρ : StackInGroupoids.Hom U C)
    (eComm : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (ρ.vcomp q))
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := U) y baseDim M p q π ρ eComm isTargetLift) :
    let H := D.hM.exists_etale_atlas
    ∃ l : D.pot.presentation.source.U ⟶ H.choose,
      Nonempty (ofPresheafHom (yoneda.map l) ≫ H.choose_spec.choose ≅ D.pot.presentation.source.map) := by
  obtain ⟨_, _, hPres, _⟩ := (targetIso_obs_extract y baseDim M p q π ρ eComm D).2
  rw [hPres]
  exact ofSmoothAtlas_source_factor p D.hM D.hB D.a

end HodgeAtoms.Stack
