module

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property.of_slice_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- A common slice presentation for two proper maps, with both quotient squares
using the same descent of the trivial action on the source. -/
theorem bigJFixed_cap_presentation (B₀ : StackOver S) (hB : IsSeparatedDMFiniteType B₀)
    (Q₀ : FppfSliceStack S) (hQ : IsSeparatedDMFiniteType (OnBase Q₀))
    (F : FppfSliceStack S) (hF : IsSeparatedDMFiniteType (OnBase F))
    (incB : StackOver.Hom B₀ (OnBase Q₀)) (hi : IsProperMorphismDMStacks hB hQ incB)
    (qF : StackOver.Hom B₀ (OnBase F)) (hp : IsProperMorphismDMStacks hB hF qF)
    {dQ : _} (hdQ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) Q₀ Q₀
      (trivialCoherentAction (yonedaGrp.obj Tgrp) Q₀.val) (𝟙 _) dQ)
    {dπ : _} (hdπ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) dπ) :
    ∃ (G : FppfSliceStack S) (hg : IsSeparatedDMFiniteType (OnBase G))
      (cov : StackOver.Hom (OnBase G) B₀),
    cov.left.IsFiberwiseEquiv ∧ IsProperMorphismDMStacks hg hB cov ∧
    ∃ (d : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) d)
      (g : StackOver.Hom (OnBase G) (OnBase F))
      (inc : StackOver.Hom (OnBase G) (OnBase Q₀)),
    IsProperMorphismDMStacks hg hQ inc ∧ IsProperMorphismDMStacks hg hF g ∧
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (cov.left.vcomp incB.left) inc.left) ∧
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (cov.left.vcomp qF.left) g.left) ∧
    let X := trivialEquivariantDMStack G hg 1
    let Q := trivialEquivariantDMStack Q₀ hQ 1
    let Z := trivialEquivariantDMStack F hF 1
    let q := (trivialActionQuotientProjection Tgrp G d hd).left
    let πQ := (trivialActionQuotientProjection Tgrp Q₀ dQ hdQ).left
    let π := (trivialActionQuotientProjection Tgrp F dπ hdπ).left
    ∃ (inc₀ : X.action.action ⟶ Q.action.action),
      IsProperMorphismDMStacks X.isDM Q.isDM
        (coherentActionUnderlyingMap Tgrp X.stack X.action Q.stack Q.action inc₀) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc.left)
        ((equivariantQuotientMap X Q inc₀).vcomp πQ)) ∧
    ∃ f : X.action.action ⟶ Z.action.action,
      IsProperMorphismDMStacks X.isDM Z.isDM
        (coherentActionUnderlyingMap Tgrp X.stack X.action Z.stack Z.action f) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g.left)
        ((equivariantQuotientMap X Z f).vcomp π)) := by
  let G : FppfSliceStack S := ⟨B₀.sliceProperty.fullsubcategory,
    fun U => B₀.sliceProperty_isGroupoid U, B₀.sliceProperty_isStack⟩
  obtain ⟨cov,he⟩ := StackOver.ofSlice_sliceProperty_equiv B₀
  obtain ⟨inv,hv⟩ := equivalence_invariance_inverse cov he
  have hg := isSeparatedDMFiniteType_of_isFiberwiseEquiv inv hv hB
  have hc := (equiv_isProper_flat_pureDimensionZero hg hB cov he).1
  obtain ⟨d,hd⟩ := torsorQuotientCoconeDescent (𝟙 Tgrp) G G
    (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _)
  have hinc := dmStackProperComposition hg hB hQ cov incB hc hi
  have hq := dmStackProperComposition hg hB hF cov qF hc hp
  obtain ⟨inc₀,h₀,cell⟩ := bigJFixed_projection_proper Q₀ hQ G hg hd hdQ _ hinc
  exact ⟨G,hg,cov,he,hc,d,hd,_,_,hinc,hq,⟨Iso.refl _⟩,⟨Iso.refl _⟩,inc₀,h₀,cell,
    bigJFixed_projection_proper F hF G hg hd hdπ _ hq⟩
end HodgeAtoms
