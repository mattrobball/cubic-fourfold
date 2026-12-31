module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.equiv_class
import HodgeAtoms.Nodes.Concepts.relative_perfect_obstruction_theory_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- Composing on the left with `j` an isomorphism between a composite and a map. -/
theorem nonempty_iso_comp_assoc {F G H L : SchPseudofunctor.{0}} (j : F ⟶ G) (m : G ⟶ H) (t : H ⟶ L)
    (a : G ⟶ L) (h : Nonempty (m ≫ t ≅ a)) : Nonempty (j ≫ a ≅ (j ≫ m) ≫ t) := by
  obtain ⟨c⟩ := h
  exact ⟨Bicategory.whiskerLeftIso j c.symm ≪≫ (Bicategory.associator j m t).symm⟩

/-- Let `m` followed by `t` be isomorphic to `a`. If `g` followed by the composite of `j`, `m` and `t` is
isomorphic to `u`, then so is the composite of `g`, `j` and `a`. -/
theorem nonempty_iso_comp_of_comp_iso {Q U X B A : SchPseudofunctor.{0}} (g : Q ⟶ U) (j : U ⟶ X) (m : X ⟶ B)
    (t : B ⟶ A) (a : X ⟶ A) (h : Nonempty (m ≫ t ≅ a)) (u : Q ⟶ A)
    (c : Nonempty (g ≫ (j ≫ m) ≫ t ≅ u)) : Nonempty ((g ≫ j) ≫ a ≅ u) := by
  obtain ⟨c⟩ := c
  obtain ⟨d⟩ := nonempty_iso_comp_assoc j m t a h
  exact ⟨Bicategory.associator g j a ≪≫ Bicategory.whiskerLeftIso g d ≪≫ c⟩

/-- If `m` followed by `t` is isomorphic to `a`, then `j` followed by `a` is isomorphic to the composite of
`j`, `m` and `t`. -/
theorem nonempty_iso_comp_of_iso {U X B A : StackOver S} (j : StackOver.Hom U X) (m : StackOver.Hom X B)
    (t : StackOver.Hom B A) (a : StackOver.Hom X A)
    (h : Nonempty ((m.left ≫ t.left : X.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅ a.left))
    (q : StackOver.Hom U B) (hq : q.left = j.left.vcomp m.left)
    (test : StackOver.Hom U A) (ht : test.left = q.left.vcomp t.left) :
    Nonempty ((j.left ≫ a.left : U.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅ test.left) := by
  rw [ht, hq]
  exact nonempty_iso_comp_assoc (F := U.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor)
    (H := B.X.toSchPseudofunctor) (L := A.X.toSchPseudofunctor) j.left m.left t.left a.left h

/-- Let the obstruction theory `G` over `q : U ⟶ Z` be restricted to a regular point `i` of `A` along
`t : Z ⟶ A`. Suppose the fibres of `U` and `Z` over `i` are equivalent to `X` and `B`, every restriction of `G` to
these fibres is a pullback of the obstruction theory `D` of `X ⟶ B`, and the Gysin image of the class of `G` is
the pullback of a class `α` of `X`. Then `α` is the virtual class of `D`. -/
theorem virtualClass_eq_of_specialization {X B U Z A Q : StackOver S} {b : ℤ} {r₁ r₀ s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (hU : IsSeparatedDMFiniteType U) (hZ : SmoothAlgebraicStackOfDimension Z (b + 1))
    (hA : IsSeparatedDMFiniteType A) (hQ : IsSeparatedDMFiniteType Q)
    (p : StackOver.Hom X B) (q : StackOver.Hom U Z) (t : StackOver.Hom Z A) (i : StackOver.Hom Q A)
    (hi : IsStackRegularClosedImmersionOfCodimension 1 i.left)
    (D : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) p.left hX.1 hB.1)
    (V : BehrendFantechiConeWitness (E := D) hX hB p s₁ s₀)
    (G : RelativePerfectObstructionTheory (X := U.X) (Y := Z.X) q.left hU.1 hZ.1)
    (hr : G.HasRanks r₁ r₀) (W : BehrendFantechiConeWitness (E := G) hU hZ q r₁ r₀)
    (hd : (s₀ : ℤ) - s₁ = (r₀ : ℤ) - r₁) (α : rationalChowGroup X.X (b + s₀ - s₁)) :
    let test : StackOver.Hom U A := @CategoryStruct.comp _ _ U.toOver Z.toOver A.toOver q t
    ∀ (s : StackOver.Hom (StackOver.twoFibreProduct test i) X) (hs : s.left.IsFiberwiseEquiv)
      (f : StackOver.Hom (StackOver.twoFibreProduct t i) B) (hf : f.left.IsFiberwiseEquiv)
      (_ : ∃ (p' : StackOver.Hom (StackOver.twoFibreProduct test i) (StackOver.twoFibreProduct t i))
        (e : _), IsObstructionBaseChangeSquare q p' (StackOver.twoFibreProductFst test i)
          (StackOver.twoFibreProductFst t i) e)
      (_ : ∀ (hQ' : IsDeligneMumford (StackOver.twoFibreProduct test i).X)
        (hC : IsAlgebraicStack (StackOver.twoFibreProduct t i).X)
        (p' : StackOver.Hom (StackOver.twoFibreProduct test i) (StackOver.twoFibreProduct t i))
        (e : ((StackOver.twoFibreProductFst test i).left ≫ q.left :
          (StackOver.twoFibreProduct test i).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) ≅
            p'.left ≫ (StackOver.twoFibreProductFst t i).left)
        (F : RelativePerfectObstructionTheory (X := (StackOver.twoFibreProduct test i).X)
          (Y := (StackOver.twoFibreProduct t i).X) p'.left hQ' hC),
        G.IsBaseChangeCompatible F (StackOver.twoFibreProductFst test i).left
          (StackOver.twoFibreProductFst t i).left e →
        ∃ e' : (s.left ≫ p.left : (StackOver.twoFibreProduct test i).X.toSchPseudofunctor ⟶
            B.X.toSchPseudofunctor) ≅ p'.left ≫ f.left, D.IsBaseChangeCompatible F s.left f.left e')
      (_ : ∀ (sflat : IsFlatMorphismDMStacks s.left) (spure : IsPureRelativeDimensionDMStacks s.left 0),
        rationalChowReindex
          (show b + 1 + (r₀ : ℤ) - r₁ - ((1 : ℕ) : ℤ) = b + s₀ - s₁ + ((0 : ℕ) : ℤ) by push_cast; omega)
          (refinedGysin hQ hA hU i test 1 hi _ (behrendFantechiVirtualClass hU hZ q G W)) =
        rationalChowFlatPullback (twoFibreProduct_dmFiniteType hQ hA hU i test) hX s sflat 0 spure _ α),
      α = behrendFantechiVirtualClass hX hB p D V := by
  intro test s hs f hf hsq hc hg
  have hP : IsSeparatedDMFiniteType (StackOver.twoFibreProduct test i) :=
    twoFibreProduct_dmFiniteType hQ hA hU i test
  obtain ⟨-, sflat, spure⟩ := equiv_isProper_flat_pureDimensionZero hP hX s hs
  have hC : SmoothAlgebraicStackOfDimension (StackOver.twoFibreProduct t i) (b + 1 - ((1 : ℕ) : ℤ)) :=
    smoothAlgebraicStackOfDimension_of_isFiberwiseEquiv hB f hf (by push_cast; omega)
  obtain ⟨p', e, sq⟩ := hsq
  obtain ⟨sq0, apex, first, second, comm⟩ := id sq
  obtain ⟨G', -, compat, hr'⟩ := G.exists_compatibleBaseChange (hX' := hP.1) (hB' := hC.1)
    (StackOver.twoFibreProductFst test i).left (StackOver.twoFibreProductFst t i).left e
    sq0 apex first second comm
    (RelativeDmCotangentPresentation.ofSmoothAtlas hP.1 hC.1 hC.1.nonempty_smoothAtlas.some)
  obtain ⟨W'⟩ := relativeBehrendFantechiConePresentation hP hC p' G'
    (G'.coneHypotheses_of_hasRanks hP hC p' (hr' _ _ hr))
  have spec := behrendFantechiVirtualClass_regularSpecialization hU hQ hA hZ q t i hi G W
    hC p' e sq G' compat W'
  obtain ⟨e', compat'⟩ := hc hP.1 hC.1 p' e G' compat
  refine virtualClass_eq_of_equiv hX hP hB hC p p' s f hs hf sflat spure e' D G' compat' V W'
    (by push_cast; omega) hd α ?_
  refine Eq.trans ?_ spec
  exact (congrArg _ (hg sflat spure).symm).trans (rationalChowReindex_trans _ _ _)

end HodgeAtoms.Stack
