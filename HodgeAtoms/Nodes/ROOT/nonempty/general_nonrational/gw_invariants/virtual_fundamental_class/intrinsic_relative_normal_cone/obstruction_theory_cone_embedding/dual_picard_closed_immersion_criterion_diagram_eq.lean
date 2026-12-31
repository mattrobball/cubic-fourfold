module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api.dmStackDualPicard_eq

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

universe u v w

/-- Transport of the description of a pseudofunctor as a quotient Picard diagram across an equality
of topologies, with the sheafification instances left free. -/
private theorem diagram_eq_of_topology_eq {C : Type u} [Category.{v} C]
    {J J' : GrothendieckTopology C}
    [i₁ : HasSheafify J AddCommGrpCat.{w}] [i₁' : HasSheafify J' AddCommGrpCat.{w}]
    [i₂ : ∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [i₃ : ∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [i₂' : ∀ U : C, HasWeakSheafify (J'.over U) (Type w)]
    [i₃' : ∀ U : C, (J'.over U).WEqualsLocallyBijective (Type w)]
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max u v w, max u v w (w + 1)}}
    {K' : CochainComplex (Sheaf J' AddCommGrpCat.{w}) ℤ}
    (h : P = (derivedPicardDiagram J' K').diagram) (e : J' = J)
    {K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ} (hK : HEq K' K)
    {H : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ → PicardStackDiagram Cᵒᵖ}
    (hH : H = derivedPicardDiagram J) : P = (H K).diagram := by
  subst e
  obtain rfl : i₁ = i₁' := Subsingleton.elim _ _
  obtain rfl : i₂ = i₂' := Subsingleton.elim _ _
  obtain rfl : i₃ = i₃' := Subsingleton.elim _ _
  obtain rfl := eq_of_heq hK
  subst hH
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The dual Picard stack of `E` is the diagram, for any presentation `H` of the quotient Picard
diagrams of complexes, of the chosen representative of the underlying abelian big fppf dual. -/
theorem dualPicardCriterionDiagramEq
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    [∀ U : AsSmall.{1} F.CoGrothendieck,
      HasWeakSheafify ((FlatTopology(F, site)).over U) (Type 1)]
    [∀ U : AsSmall.{1} F.CoGrothendieck,
      ((FlatTopology(F, site)).over U).WEqualsLocallyBijective (Type 1)]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (H : CochainComplex (Sheaf FlatTopology(F, site) AddCommGrpCat.{1}) ℤ →
      PicardStackDiagram (AsSmall.{1} F.CoGrothendieck)ᵒᵖ)
    (hH : H = derivedPicardDiagram FlatTopology(F, site)) :
    dmStackDualPicard F hF hStk site hDM v E =
      (H ((DerivedCategory.Q (C := Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).objPreimage
        ((SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))).mapDerivedCategory.obj
          ((DmStackDualComplex F hF hStk site hDM v
            (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E))))).diagram :=
  diagram_eq_of_topology_eq (J := FlatTopology(F, site)) (hH := hH)
    (h := dmStackDualPicard_eq_diagram F hF hStk site hDM v E) (e := rfl) (hK := HEq.rfl)

end HodgeAtoms
