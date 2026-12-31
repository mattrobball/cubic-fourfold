module
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.restricted_naturality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms



attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Tor" S:max r:max => splitTorusOver S (ULift.{0} (Fin r))

/-- The marked projection to the relative theory on the ambient stack
restricts to a morphism preserving each torus weight on the component. -/
theorem bigJFixed_projection_weights {S : Scheme.{0}} {T : Grp (Over S)} {r : ℕ}
  (ρ : (Tor S r).X ⟶ T.X) (F X : FppfSliceStack S)
    (i : StackOver.Hom (OnBase F) (OnBase X))
  (act : DmStackGroupAction (G := T.X) (OnBase X).X (OnBase X).toBase)
  {aX : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
  (fix : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
    (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
    (groupSchemeActionProductMap T.X i).left.vcomp aX))
  (θ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X; aX, act.smul))
  (hX : IsDeligneMumford (OnBase X).X) (hF : IsDeligneMumford (OnBase F).X)
  (hTX : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase X)).X)
  (C : HasChangeGroupCells ρ i act fix θ)
  (hTTX : IsDeligneMumford (tripDom (G := T.X) (OnBase X).toBase))
  {K L : DerivedCategory (DifferentialStackModules (OnBase X).X)}
  (d : EquivariantActionGroupoidDescent S T.X hX act K hTX
    (smallEtaleHasDerivedCategory _) hTTX (smallEtaleHasDerivedCategory _))
  (e : EquivariantActionGroupoidDescent S T.X hX act L hTX
    (smallEtaleHasDerivedCategory _) hTTX (smallEtaleHasDerivedCategory _))
  (f : K ⟶ L) (hf : IsEquivariantDerivedHom hX act d e f) :
  let G := Tor S r
  let hGF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF
  let hGGF := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF
  let H := dmStackDerivedPullback i.left hX hF
  ∀ (d' : EquivariantActionGroupoidDescent S G.X hF (trivialDmStackGroupAction G F)
      (H.obj K) hGF (smallEtaleHasDerivedCategory _) hGGF (smallEtaleHasDerivedCategory _)),
    IsChangeGroupDescent ρ F X i act fix θ hX hF hTX hGF K d.descentIso d'.descentIso →
    ∃ e' : EquivariantActionGroupoidDescent S G.X hF (trivialDmStackGroupAction G F)
        (H.obj L) hGF (smallEtaleHasDerivedCategory _) hGGF (smallEtaleHasDerivedCategory _),
      IsChangeGroupDescent ρ F X i act fix θ hX hF hTX hGF L e.descentIso e'.descentIso ∧
      ∀ χ, H.map f ≫ derivedWeightProjector r F hF _ e' χ =
        derivedWeightProjector r F hF _ d' χ ≫ H.map f := by
  intro G hGF hGGF H d' hd
  obtain ⟨e',he⟩ := HasChangeGroupCells.exists_descent hX hF hTX hGF L C hTTX hGGF e
  refine ⟨e',he,?_⟩
  have h : IsEquivariantDerivedHom hF (trivialDmStackGroupAction G F) d' e' (H.map f) := by
    apply (isEquivariantDerivedHom_iff ..).mpr
    rw [(isChangeGroupDescent_iff ..).mp hd, (isChangeGroupDescent_iff ..).mp he]
    exact fixedObstructionDescentIso_natural _ _ _ _ _ _ _ _ _ _ _ _ f d.descentIso e.descentIso
      ((isEquivariantDerivedHom_iff ..).mp hf)
  exact (splitTorus_derivedWeightDecomposition r F hF).2.2.1 d' e' (H.map f) h

end HodgeAtoms
