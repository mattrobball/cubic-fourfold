module

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.definition.api
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.cell_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.torus_cell_rigidity
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.uniqueness
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.restricted_naturality
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- If two restricted descent isomorphisms are natural for a morphism of complexes, and the
naturality square for the second one agrees with that for the first after derived pullback along
a unit section, then the two naturality squares agree. -/
@[blueprint "HodgeAtoms.IsRestrictedActionGroupoidIso.natural_of_unit"]
theorem IsRestrictedActionGroupoidIso.natural_of_unit
    {F X TF TX A U : StackInGroupoids.{u}} {g : StackInGroupoids.Hom TX A}
    {i : StackInGroupoids.Hom F X} {coord : StackInGroupoids.Hom U A}
    {g' : StackInGroupoids.Hom TF U} {p a : StackInGroupoids.Hom TX X}
    {p' a' : StackInGroupoids.Hom TF F} {w : StackInGroupoids.Hom F TF}
    (lift : ∀ (m₁ m₂ : StackInGroupoids.Hom TF TX) (_ : m₁.vcomp g = m₂.vcomp g)
      (b : Cell(TF, X; m₁.vcomp p, m₂.vcomp p)), ∃ s : Cell(TF, TX; m₁, m₂),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s p = b)
    (Ea : w.vcomp a' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (rigid : ∀ α β : Cell(TF, X; a'.vcomp i, a'.vcomp i),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) w α =
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) w β → α = β)
    {hX : IsDeligneMumford X} {hF : IsDeligneMumford F}
    {hTX : IsDeligneMumford TX} {hTF : IsDeligneMumford TF}
    {K : DerivedCategory (DifferentialStackModules X)}
    {δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K}
    {ε : (dmStackDerivedPullback p' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj K) ≅
      (dmStackDerivedPullback a' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj K)}
    {L : DerivedCategory (DifferentialStackModules X)}
    {η : (dmStackDerivedPullback p hX hTX).obj L ≅ (dmStackDerivedPullback a hX hTX).obj L}
    {ζ : (dmStackDerivedPullback p' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj L) ≅
      (dmStackDerivedPullback a' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj L)}
    (h₁ : IsRestrictedActionGroupoidIso i coord g g' p a p' a' hX hF hTX hTF K δ ε)
    (h₂ : IsRestrictedActionGroupoidIso i coord g g' p a p' a' hX hF hTX hTF L η ζ)
    (f : K ⟶ L)
    (hf : (dmStackDerivedPullback p hX hTX).map f ≫ η.hom =
      δ.hom ≫ (dmStackDerivedPullback a hX hTX).map f) :
    let u := (dmStackDerivedPullback i hX hF).map f
    let l := (dmStackDerivedPullback p' hF hTF).map u ≫ ζ.hom
    let r := ε.hom ≫ (dmStackDerivedPullback a' hF hTF).map u
    (dmStackDerivedPullback w hTF hF).map l = (dmStackDerivedPullback w hTF hF).map r →
      l = r := by
  intro u l r hw
  obtain ⟨m₁, e₁, b₁, c₁, rfl⟩ := (isRestrictedActionGroupoidIso_iff ..).mp h₁
  obtain ⟨m₂, e₂, b₂, c₂, rfl⟩ := (isRestrictedActionGroupoidIso_iff ..).mp h₂
  obtain ⟨s, hs⟩ := lift m₁ m₂ (e₁.trans e₂.symm) (b₁.symm ≪≫ b₂)
  let sa := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s a
  let c : Cell(TF, X; a'.vcomp i, m₁.vcomp a) := c₂ ≪≫ sa.symm
  have hb : b₁ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s p = b₂ := by
    rw [hs, Iso.self_symm_id_assoc]
  have hc : c ≪≫ sa = c₂ := by
    change (c₂ ≪≫ sa.symm) ≪≫ sa = c₂
    rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  obtain ⟨g, hg⟩ := exists_whiskerLeft_section_eq (B := SchPseudofunctor.{u}) w a' i Ea
    (c ≪≫ c₁.symm)
  have hg' : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' g = c ≪≫ c₁.symm :=
    rigid _ _ hg
  have hc' : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' g ≪≫ c₁ = c := by
    rw [hg', Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  -- Align the second descent isomorphism to the first map, with the new action cell `c`.
  have hchangeL := fixedObstructionDescentIso_change_map i hX hF hTX hTF p a p' a' s b₁ c L η
  rw [hb, hc] at hchangeL
  -- Change its action cell back from `whiskerLeftIso a' g ≪≫ c₁` to `c₁`.
  have hafterL := fixedObstructionDescentIso_change_after i hX hF hTX hTF m₁ p a p' a' g b₁ c₁ L η
  rw [hc'] at hafterL
  -- Naturality on the common first cells.
  have hnat := fixedObstructionDescentIso_natural i m₁ p a p' a' b₁ c₁ hX hF hTX hTF f δ η hf
  have hA : ((dmStackDerivedPullback p' hF hTF).map ((dmStackDerivedPullback i hX hF).map f) ≫
        (fixedObstructionDescentIso i m₂ p a p' a' b₂ c₂ hX hF hTX hTF L η).hom) ≫
      (dmStackDerivedPullback a' hF hTF).map ((dmEtaleDerivedTwoMorphism hX hF g).hom.app L) =
      (fixedObstructionDescentIso i m₁ p a p' a' b₁ c₁ hX hF hTX hTF K δ).hom ≫
        (dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map f) := by
    rw [hchangeL, Category.assoc, hafterL]
    exact hnat
  have hw' : (dmStackDerivedPullback w hTF hF).map
        ((dmStackDerivedPullback p' hF hTF).map ((dmStackDerivedPullback i hX hF).map f) ≫
          (fixedObstructionDescentIso i m₂ p a p' a' b₂ c₂ hX hF hTX hTF L η).hom) =
      (dmStackDerivedPullback w hTF hF).map
        ((fixedObstructionDescentIso i m₁ p a p' a' b₁ c₁ hX hF hTX hTF K δ).hom ≫
          (dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map f)) := hw
  have h1 := congrArg (dmStackDerivedPullback w hTF hF).map hA
  rw [Functor.map_comp] at h1
  have e1 : (dmStackDerivedPullback w hTF hF).map
        ((fixedObstructionDescentIso i m₁ p a p' a' b₁ c₁ hX hF hTX hTF K δ).hom ≫
          (dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map f)) =
      (dmStackDerivedPullback w hTF hF).map
          (fixedObstructionDescentIso i m₁ p a p' a' b₁ c₁ hX hF hTX hTF K δ).hom ≫
        (dmStackDerivedPullback w hTF hF).map
          ((dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map f)) :=
    Functor.map_comp _ _ _
  have h2 : (dmStackDerivedPullback w hTF hF).map
        (fixedObstructionDescentIso i m₁ p a p' a' b₁ c₁ hX hF hTX hTF K δ).hom ≫
      ((dmStackDerivedPullback w hTF hF).map
          ((dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map f)) ≫
        (dmStackDerivedPullback w hTF hF).map
          ((dmStackDerivedPullback a' hF hTF).map ((dmEtaleDerivedTwoMorphism hX hF g).hom.app L))) =
      (dmStackDerivedPullback w hTF hF).map
          (fixedObstructionDescentIso i m₁ p a p' a' b₁ c₁ hX hF hTX hTF K δ).hom ≫
        (dmStackDerivedPullback w hTF hF).map
          ((dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map f)) := by
    calc (dmStackDerivedPullback w hTF hF).map
          (fixedObstructionDescentIso i m₁ p a p' a' b₁ c₁ hX hF hTX hTF K δ).hom ≫
        ((dmStackDerivedPullback w hTF hF).map
            ((dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map f)) ≫
          (dmStackDerivedPullback w hTF hF).map
            ((dmStackDerivedPullback a' hF hTF).map ((dmEtaleDerivedTwoMorphism hX hF g).hom.app L)))
        = ((dmStackDerivedPullback w hTF hF).map
            (fixedObstructionDescentIso i m₁ p a p' a' b₁ c₁ hX hF hTX hTF K δ).hom ≫
          (dmStackDerivedPullback w hTF hF).map
            ((dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map f))) ≫
          (dmStackDerivedPullback w hTF hF).map
            ((dmStackDerivedPullback a' hF hTF).map ((dmEtaleDerivedTwoMorphism hX hF g).hom.app L)) :=
        (Category.assoc _ _ _).symm
      _ = (dmStackDerivedPullback w hTF hF).map
            ((fixedObstructionDescentIso i m₁ p a p' a' b₁ c₁ hX hF hTX hTF K δ).hom ≫
              (dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map f)) ≫
          (dmStackDerivedPullback w hTF hF).map
            ((dmStackDerivedPullback a' hF hTF).map ((dmEtaleDerivedTwoMorphism hX hF g).hom.app L)) := by
          rw [e1]
      _ = (dmStackDerivedPullback w hTF hF).map
            ((dmStackDerivedPullback p' hF hTF).map ((dmStackDerivedPullback i hX hF).map f) ≫
              (fixedObstructionDescentIso i m₂ p a p' a' b₂ c₂ hX hF hTX hTF L η).hom) ≫
          (dmStackDerivedPullback w hTF hF).map
            ((dmStackDerivedPullback a' hF hTF).map ((dmEtaleDerivedTwoMorphism hX hF g).hom.app L)) := by
          rw [hw']
      _ = (dmStackDerivedPullback w hTF hF).map
            ((fixedObstructionDescentIso i m₁ p a p' a' b₁ c₁ hX hF hTX hTF K δ).hom ≫
              (dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map f)) := h1
      _ = (dmStackDerivedPullback w hTF hF).map
            (fixedObstructionDescentIso i m₁ p a p' a' b₁ c₁ hX hF hTX hTF K δ).hom ≫
          (dmStackDerivedPullback w hTF hF).map
            ((dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map f)) := e1
  have hmain := (cancel_epi ((dmStackDerivedPullback w hTF hF).map
    (fixedObstructionDescentIso i m₁ p a p' a' b₁ c₁ hX hF hTX hTF K δ).hom)).mp h2
  have huv : (dmStackDerivedPullback w hTF hF).map
        ((dmStackDerivedPullback a' hF hTF).map
          ((dmStackDerivedPullback i hX hF).map f ≫ (dmEtaleDerivedTwoMorphism hX hF g).hom.app L)) =
      (dmStackDerivedPullback w hTF hF).map
        ((dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map f)) := by
    rw [Functor.map_comp, Functor.map_comp]
    exact hmain
  have hs1 := dmDerivedPullbackSectionIso_naturality hF hTF Ea
    ((dmStackDerivedPullback i hX hF).map f ≫ (dmEtaleDerivedTwoMorphism hX hF g).hom.app L)
  have hs2 := dmDerivedPullbackSectionIso_naturality hF hTF Ea
    ((dmStackDerivedPullback i hX hF).map f)
  have h3 : (dmDerivedPullbackSectionIso hF hTF Ea ((dmStackDerivedPullback i hX hF).obj K)).hom ≫
        ((dmStackDerivedPullback i hX hF).map f ≫ (dmEtaleDerivedTwoMorphism hX hF g).hom.app L) =
      (dmDerivedPullbackSectionIso hF hTF Ea ((dmStackDerivedPullback i hX hF).obj K)).hom ≫
        (dmStackDerivedPullback i hX hF).map f := by
    rw [← hs1, ← hs2, huv]
  have hu : (dmStackDerivedPullback i hX hF).map f ≫ (dmEtaleDerivedTwoMorphism hX hF g).hom.app L =
      (dmStackDerivedPullback i hX hF).map f :=
    (cancel_epi (dmDerivedPullbackSectionIso hF hTF Ea ((dmStackDerivedPullback i hX hF).obj K)).hom).mp h3
  have hrA : ((fixedObstructionDescentIso i m₁ p a p' a' b₁ c₁ hX hF hTX hTF K δ).hom ≫
        (dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map f)) ≫
      (dmStackDerivedPullback a' hF hTF).map ((dmEtaleDerivedTwoMorphism hX hF g).hom.app L) =
      (fixedObstructionDescentIso i m₁ p a p' a' b₁ c₁ hX hF hTX hTF K δ).hom ≫
        (dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map f) := by
    rw [Category.assoc, ← Functor.map_comp, hu]
  show (dmStackDerivedPullback p' hF hTF).map ((dmStackDerivedPullback i hX hF).map f) ≫
      (fixedObstructionDescentIso i m₂ p a p' a' b₂ c₂ hX hF hTX hTF L η).hom =
    (fixedObstructionDescentIso i m₁ p a p' a' b₁ c₁ hX hF hTX hTF K δ).hom ≫
      (dmStackDerivedPullback a' hF hTF).map ((dmStackDerivedPullback i hX hF).map f)
  exact (cancel_mono ((dmStackDerivedPullback a' hF hTF).map
    ((dmEtaleDerivedTwoMorphism hX hF g).hom.app L))).mp (hA.trans hrA.symm)

end HodgeAtoms
