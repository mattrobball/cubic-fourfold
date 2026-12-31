module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_r_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

set_option backward.isDefEq.respectTransparency false in
/-- If the second projection `π₂ P J` of a categorical pullback is an equivalence, then so is
the second projection of the iterated categorical pullbacks
`π₂ (π₂ P R) (π₂ J R)`: an object or morphism of the iterated pullback combines into one
of `P ⊡ J`, the `R`-components are transported along the structure isomorphisms, and the
hypothesis applies. -/
private lemma sndSnd_isEquivalence_of_isEquivalence_snd
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] {D : Type u₄} [Category.{v₄} D]
    {P : A ⥤ C} {J : B ⥤ C} {R : D ⥤ C}
    (h : (Limits.CategoricalPullback.π₂ P J).IsEquivalence) :
    (Limits.CategoricalPullback.π₂ (Limits.CategoricalPullback.π₂ P R)
      (Limits.CategoricalPullback.π₂ J R)).IsEquivalence := by
  have hw1 : ∀ {x y : Limits.CategoricalPullback (Limits.CategoricalPullback.π₂ P R)
        (Limits.CategoricalPullback.π₂ J R)} (f : x ⟶ y),
      R.map f.snd.snd ≫ y.snd.iso.inv = x.snd.iso.inv ≫ J.map f.snd.fst := by
    intro x y f
    calc R.map f.snd.snd ≫ y.snd.iso.inv
        = x.snd.iso.inv ≫ (x.snd.iso.hom ≫ R.map f.snd.snd) ≫ y.snd.iso.inv := by simp
      _ = x.snd.iso.inv ≫ (J.map f.snd.fst ≫ y.snd.iso.hom) ≫ y.snd.iso.inv := by
          rw [← f.snd.w]
      _ = x.snd.iso.inv ≫ J.map f.snd.fst := by simp [Category.assoc]
  have hmk : ∀ {x y : Limits.CategoricalPullback (Limits.CategoricalPullback.π₂ P R)
        (Limits.CategoricalPullback.π₂ J R)} (f : x ⟶ y),
      P.map f.fst.fst ≫ y.fst.iso.hom ≫ R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom ≫ y.snd.iso.inv =
        x.fst.iso.hom ≫ R.map (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫ x.snd.iso.inv ≫ J.map f.snd.fst := by
    intro x y f
    calc P.map f.fst.fst ≫ y.fst.iso.hom ≫ R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom ≫ y.snd.iso.inv
        = (x.fst.iso.hom ≫ R.map f.fst.snd) ≫ R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom ≫ y.snd.iso.inv := by
          rw [← Category.assoc (P.map f.fst.fst) y.fst.iso.hom
            (R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom ≫ y.snd.iso.inv), f.fst.w, Category.assoc]
      _ = x.fst.iso.hom ≫ R.map (f.fst.snd ≫ (y.iso : y.fst.snd ≅ y.snd.snd).hom) ≫ y.snd.iso.inv := by
          rw [Category.assoc,
            ← Category.assoc (R.map f.fst.snd) (R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom)
              y.snd.iso.inv,
            ← Functor.map_comp]
      _ = x.fst.iso.hom ≫ R.map (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫ R.map f.snd.snd ≫ y.snd.iso.inv := by
          have fw : f.fst.snd ≫ (y.iso : y.fst.snd ≅ y.snd.snd).hom =
              (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫ f.snd.snd := by
            have h := f.w
            simp only [Limits.CategoricalPullback.π₂_map] at h
            exact h
          rw [fw, Functor.map_comp, Category.assoc]
      _ = x.fst.iso.hom ≫ R.map (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫ x.snd.iso.inv ≫ J.map f.snd.fst := by
          rw [hw1 f]
  refine ⟨?_, ?_, ?_⟩
  · -- Faithful: the `B`-component determines the `A`-component by faithfulness of
    -- `π₂ P J` on combined morphisms, and the `D`-component of the first factor by
    -- cancelling the structure isomorphism.
    refine ⟨fun {x y} f g hfg => ?_⟩
    have hsnd : f.snd = g.snd := hfg
    have hsndfst : f.snd.fst = g.snd.fst :=
      congrArg Limits.CategoricalPullback.Hom.fst hsnd
    have hsndsnd : f.snd.snd = g.snd.snd :=
      congrArg Limits.CategoricalPullback.Hom.snd hsnd
    have hD : f.fst.snd = g.fst.snd := by
      have fw : f.fst.snd ≫ (y.iso : y.fst.snd ≅ y.snd.snd).hom =
          (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫ f.snd.snd := by
        have h := f.w
        simp only [Limits.CategoricalPullback.π₂_map] at h
        exact h
      have gw : g.fst.snd ≫ (y.iso : y.fst.snd ≅ y.snd.snd).hom =
          (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫ g.snd.snd := by
        have h := g.w
        simp only [Limits.CategoricalPullback.π₂_map] at h
        exact h
      exact (cancel_mono (y.iso : y.fst.snd ≅ y.snd.snd).hom).mp (by rw [fw, gw, hsndsnd])
    have hfst : f.fst.fst = g.fst.fst := by
      have h1 : (Limits.CategoricalPullback.π₂ P J).map
          (⟨f.fst.fst, f.snd.fst, by
            show P.map f.fst.fst ≫ y.fst.iso.hom ≫
                R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom ≫ y.snd.iso.inv =
              (x.fst.iso.hom ≫ R.map (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫
                x.snd.iso.inv) ≫ J.map f.snd.fst
            simp only [Category.assoc]
            exact hmk f⟩ : (⟨x.fst.fst, x.snd.fst,
              x.fst.iso ≪≫ R.mapIso (x.iso : x.fst.snd ≅ x.snd.snd) ≪≫ x.snd.iso.symm⟩ :
              Limits.CategoricalPullback P J) ⟶ ⟨y.fst.fst, y.snd.fst,
              y.fst.iso ≪≫ R.mapIso (y.iso : y.fst.snd ≅ y.snd.snd) ≪≫ y.snd.iso.symm⟩) =
        (Limits.CategoricalPullback.π₂ P J).map
          (⟨g.fst.fst, g.snd.fst, by
            show P.map g.fst.fst ≫ y.fst.iso.hom ≫
                R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom ≫ y.snd.iso.inv =
              (x.fst.iso.hom ≫ R.map (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫
                x.snd.iso.inv) ≫ J.map g.snd.fst
            simp only [Category.assoc]
            exact hmk g⟩ : (⟨x.fst.fst, x.snd.fst,
              x.fst.iso ≪≫ R.mapIso (x.iso : x.fst.snd ≅ x.snd.snd) ≪≫ x.snd.iso.symm⟩ :
              Limits.CategoricalPullback P J) ⟶ ⟨y.fst.fst, y.snd.fst,
              y.fst.iso ≪≫ R.mapIso (y.iso : y.fst.snd ≅ y.snd.snd) ≪≫ y.snd.iso.symm⟩) := by
        simp only [Limits.CategoricalPullback.π₂_map]
        exact hsndfst
      have h2 := h.faithful.map_injective h1
      exact congrArg (fun φ => φ.fst) h2
    exact Limits.CategoricalPullback.hom_ext
      (Limits.CategoricalPullback.hom_ext hfst hD) hsnd
  · -- Full: lift the `B`-component through `π₂ P J`; the `D`-component of the first
    -- factor is transported along the structure isomorphisms.
    refine ⟨fun {x y} ψ => ?_⟩
    obtain ⟨φ, hφ⟩ := h.full.map_surjective
      (X := (⟨x.fst.fst, x.snd.fst,
        x.fst.iso ≪≫ R.mapIso (x.iso : x.fst.snd ≅ x.snd.snd) ≪≫ x.snd.iso.symm⟩ :
        Limits.CategoricalPullback P J))
      (Y := (⟨y.fst.fst, y.snd.fst,
        y.fst.iso ≪≫ R.mapIso (y.iso : y.fst.snd ≅ y.snd.snd) ≪≫ y.snd.iso.symm⟩ :
        Limits.CategoricalPullback P J)) ψ.fst
    have hφsnd : φ.snd = ψ.fst := hφ
    have hw1ψ : R.map (ψ : x.snd ⟶ y.snd).snd ≫ y.snd.iso.inv =
        x.snd.iso.inv ≫ J.map ψ.fst := by
      have ψw : J.map ψ.fst ≫ y.snd.iso.hom =
          x.snd.iso.hom ≫ R.map (ψ : x.snd ⟶ y.snd).snd :=
        ψ.w
      calc R.map (ψ : x.snd ⟶ y.snd).snd ≫ y.snd.iso.inv
          = x.snd.iso.inv ≫ (x.snd.iso.hom ≫ R.map (ψ : x.snd ⟶ y.snd).snd) ≫
              y.snd.iso.inv := by simp
        _ = x.snd.iso.inv ≫ (J.map ψ.fst ≫ y.snd.iso.hom) ≫ y.snd.iso.inv := by
            rw [← ψw]
        _ = x.snd.iso.inv ≫ J.map ψ.fst := by simp [Category.assoc]
    have hstar : P.map φ.fst ≫ y.fst.iso.hom ≫
          R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom ≫ y.snd.iso.inv =
        x.fst.iso.hom ≫ R.map (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫ x.snd.iso.inv ≫
          J.map ψ.fst := by
      have h1 := φ.w
      rw [hφsnd] at h1
      calc P.map φ.fst ≫ y.fst.iso.hom ≫ R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom ≫
            y.snd.iso.inv
          = P.map φ.fst ≫ (y.fst.iso ≪≫ R.mapIso (y.iso : y.fst.snd ≅ y.snd.snd) ≪≫
              y.snd.iso.symm).hom := rfl
        _ = (x.fst.iso ≪≫ R.mapIso (x.iso : x.fst.snd ≅ x.snd.snd) ≪≫
              x.snd.iso.symm).hom ≫ J.map ψ.fst := h1
        _ = x.fst.iso.hom ≫ R.map (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫ x.snd.iso.inv ≫
              J.map ψ.fst := by
            show ((x.fst.iso.hom ≫ R.map (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫
                x.snd.iso.inv) ≫ J.map ψ.fst) =
              x.fst.iso.hom ≫ R.map (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫ x.snd.iso.inv ≫
                J.map ψ.fst
            simp only [Category.assoc]
    have hstep : P.map φ.fst ≫ y.fst.iso.hom ≫
          R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom =
        x.fst.iso.hom ≫ R.map (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫
          R.map (ψ : x.snd ⟶ y.snd).snd := by
      calc P.map φ.fst ≫ y.fst.iso.hom ≫ R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom
          = (P.map φ.fst ≫ y.fst.iso.hom ≫ R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom ≫
              y.snd.iso.inv) ≫ y.snd.iso.hom := by simp [Category.assoc]
        _ = (x.fst.iso.hom ≫ R.map (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫ x.snd.iso.inv ≫
              J.map ψ.fst) ≫ y.snd.iso.hom := by rw [hstar]
        _ = x.fst.iso.hom ≫ R.map (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫
              R.map (ψ : x.snd ⟶ y.snd).snd := by
            rw [← hw1ψ]
            simp [Category.assoc]
    refine ⟨⟨⟨φ.fst, (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫
      (ψ : x.snd ⟶ y.snd).snd ≫ y.iso.inv, ?_⟩, ψ, ?_⟩, rfl⟩
    · exact (cancel_mono (R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom)).mp (by
        calc (P.map φ.fst ≫ y.fst.iso.hom) ≫ R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom
            = P.map φ.fst ≫ y.fst.iso.hom ≫
                R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom := Category.assoc ..
          _ = x.fst.iso.hom ≫ R.map (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫
                R.map (ψ : x.snd ⟶ y.snd).snd := hstep
          _ = (x.fst.iso.hom ≫ R.map ((x.iso : x.fst.snd ≅ x.snd.snd).hom ≫
                (ψ : x.snd ⟶ y.snd).snd ≫ y.iso.inv)) ≫
                R.map (y.iso : y.fst.snd ≅ y.snd.snd).hom := by
              simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
                Functor.map_id, Category.comp_id])
    · show ((x.iso : x.fst.snd ≅ x.snd.snd).hom ≫ (ψ : x.snd ⟶ y.snd).snd ≫
          y.iso.inv) ≫ (y.iso : y.fst.snd ≅ y.snd.snd).hom =
        (x.iso : x.fst.snd ≅ x.snd.snd).hom ≫ (ψ : x.snd ⟶ y.snd).snd
      simp [Category.assoc]
  · -- Essentially surjective: hit the `B`-component in `P ⊡ J` and transport its
    -- structure isomorphism to `R`-component.
    refine ⟨fun b => ?_⟩
    obtain ⟨xhat, ⟨i⟩⟩ := h.essSurj.mem_essImage b.fst
    exact ⟨⟨⟨xhat.fst, b.snd, xhat.iso ≪≫ J.mapIso i ≪≫ b.iso⟩, b, Iso.refl _⟩,
      ⟨Iso.refl _⟩⟩

/-- The birational open of the restricted datum: restrict the birational open `V̄` of
`ν̄` along `r` to `V̄ ×_{W̄} W`, with its second projection to `W`. It is a representable
open immersion (base change of `V̄ ⟶ W̄`), its point map has dense range (the dense
range of `V̄ ⟶ W̄` meets the nonempty open range of `r`), and the second projection
`(S̄ ×_{W̄} W) ×_W V' ⟶ V'` is a fibrewise equivalence, being the base change of the
corresponding projection for `ν̄`. -/
@[blueprint "localization_normalization_restrict_birational"]
theorem localizationNormalizationRestrictBirational
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (Wbar : IntegralClosedSubstack X)
    (νbar : normalizationDatum X Wbar)
    (r : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1) (Wbar.W.toStackOver X))
    (hcart : Nonempty (TwoCartesianSquareAt (Wbar.W.inclusionOver X).left
      (Z₀.openComplement X).2.left r.left (W.W.inclusionOver (Z₀.openComplement X).1).left)) :
    dmStackOpenImmersion (W.W.toStackOver (Z₀.openComplement X).1)
        (StackOver.twoFibreProduct νbar.birationalOpenMap r)
        (StackOver.twoFibreProductSnd νbar.birationalOpenMap r) ∧
      (letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      DenseRange (Classical.choose
        (points_map_continuous (Y := W.W.toStack)
          (StackOver.twoFibreProductSnd νbar.birationalOpenMap r).left))) ∧
      StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := twoFibreProductStack (StackOver.twoFibreProductSnd νbar.nu r).left
          (StackOver.twoFibreProductSnd νbar.birationalOpenMap r).left)
        (Y := (StackOver.twoFibreProduct νbar.birationalOpenMap r).X)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (StackOver.twoFibreProductSnd νbar.nu r).left
          (StackOver.twoFibreProductSnd νbar.birationalOpenMap r).left) := by
  have hW := closedSubstack_inherits_stack_properties (Z₀.openComplement X).1 W
  have hWbar := closedSubstack_inherits_stack_properties X Wbar
  have hbir := νbar.birationalOpenImmersion
  have hV' : IsSeparatedDMFiniteType (StackOver.twoFibreProduct νbar.birationalOpenMap r) :=
    twoFibreProduct_dmFiniteType ⟨hW.1, hW.2.1, hW.2.2⟩ ⟨hWbar.1, hWbar.2.1, hWbar.2.2⟩
      ⟨hbir.2.1, hbir.2.2.2.1, hbir.2.2.2.2.2.1⟩ r νbar.birationalOpenMap
  have hsq := isTwoCartesian_swap
    (stackTwoFibreProductCartesianCell_isTwoCartesian νbar.birationalOpenMap.left r.left)
  have hrep := representableOpenImmersion_of_twoCartesian hsq hbir.2.2.2.2.2.2
  have hopen : dmStackOpenImmersion (W.W.toStackOver (Z₀.openComplement X).1)
      (StackOver.twoFibreProduct νbar.birationalOpenMap r)
      (StackOver.twoFibreProductSnd νbar.birationalOpenMap r) :=
    ⟨hW.1, hV'.1, hW.2.1, hV'.2.1, hW.2.2, hV'.2.2, hrep⟩
  refine ⟨hopen, ?_, ?_⟩
  · -- Density: the point range of the second projection is open (it is a representable
    -- open immersion), nonempty (a point of `W` whose image in `W̄` lies in the dense
    -- birational open lifts to a point of the fibre product), hence dense in the
    -- irreducible point space of `W`.
    have hirr : @IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) := W.irreducible
    haveI := hirr
    obtain ⟨p0⟩ : Nonempty (dmFiniteTypeProperStacks.points W.W.toStack) :=
      @IrreducibleSpace.toNonempty _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) hirr
    set ψ := Classical.choose (points_map_continuous
      (StackOver.twoFibreProductSnd νbar.birationalOpenMap r).left) with hψdef
    set ρ := Classical.choose (points_map_continuous r.left) with hρdef
    set ι := Classical.choose (points_map_continuous (Y := Wbar.W.toStack)
      νbar.birationalOpenMap.left) with hιdef
    have hfψ := (Classical.choose_spec (points_map_continuous
      (StackOver.twoFibreProductSnd νbar.birationalOpenMap r).left)).2
    have hfρ := (Classical.choose_spec (points_map_continuous r.left)).2
    have hψopen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (Set.range ψ) :=
      representableOpenImmersion_points_range_isOpen _ hrep ψ hfψ
    have hρopen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Wbar.W.toStack)
        (Set.range ρ) :=
      representableOpenImmersion_points_range_isOpen _ (localizationOpenRRepresentable
        X Z₀ W Wbar r hcart) ρ hfρ
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Wbar.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Wbar.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    obtain ⟨q, hq⟩ := νbar.birationalDense.exists_mem_open hρopen ⟨ρ p0, p0, rfl⟩
    obtain ⟨p, hp⟩ := hq
    obtain ⟨a, rfl⟩ := Quot.exists_rep p
    obtain ⟨b, rfl⟩ := Quot.exists_rep q
    have hEq : (Quot.mk _ ⟨a.S, a.isSpecOfField,
          (r.left.app (.mk (op a.S))).toFunctor.obj a.x⟩ :
          dmFiniteTypeProperStacks.points (Wbar.W.toStackOver X).X) =
        Quot.mk _ ⟨b.S, b.isSpecOfField,
          (νbar.birationalOpenMap.left.app (.mk (op b.S))).toFunctor.obj b.x⟩ := by
      exact (pointsMap_mk r.left a.S a.isSpecOfField a.x).symm.trans
        (hp.trans (pointsMap_mk νbar.birationalOpenMap.left b.S b.isSpecOfField b.x))
    obtain ⟨L, hL, i, jj, ⟨e⟩⟩ := (stackPoints_exact).mp hEq
    have θR : (r.left.app (.mk (op L))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x) ≅
        (Wbar.W.toStack.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
          ((r.left.app (.mk (op a.S))).toFunctor.obj a.x) :=
      (Cat.Hom.toNatIso (r.left.naturality i.op.toLoc)).app a.x
    have θJ : (νbar.birationalOpenMap.left.app (.mk (op L))).toFunctor.obj
          ((νbar.birationalOpen.X.toSchPseudofunctor.map jj.op.toLoc).toFunctor.obj b.x) ≅
        (Wbar.W.toStack.toSchPseudofunctor.map jj.op.toLoc).toFunctor.obj
          ((νbar.birationalOpenMap.left.app (.mk (op b.S))).toFunctor.obj b.x) :=
      (Cat.Hom.toNatIso (νbar.birationalOpenMap.left.naturality jj.op.toLoc)).app b.x
    let ptV' : dmFiniteTypeProperStacks.points
        (StackOver.twoFibreProduct νbar.birationalOpenMap r).X :=
      Quot.mk _ ⟨L, hL, (⟨(νbar.birationalOpen.X.toSchPseudofunctor.map
            jj.op.toLoc).toFunctor.obj b.x,
          (W.W.toStack.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x,
          θJ ≪≫ e.symm ≪≫ θR.symm⟩ :
        Limits.CategoricalPullback
          (νbar.birationalOpenMap.left.app (.mk (op L))).toFunctor
          (r.left.app (.mk (op L))).toFunctor)⟩
    exact hψopen.dense ⟨ψ ptV', ptV', rfl⟩
  · -- Fibrewise equivalence: on each fibre this is the iterated categorical pullback
    -- projection of the generic lemma, applied to the birationality of `νbar`.
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => ?_
    have hT : (Limits.CategoricalPullback.π₂ (νbar.nu.left.app (.mk (op T))).toFunctor
        (νbar.birationalOpenMap.left.app (.mk (op T))).toFunctor).IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp νbar.birationalProjectionEquivalence T
    exact sndSnd_isEquivalence_of_isEquivalence_snd hT

end HodgeAtoms.Stack
