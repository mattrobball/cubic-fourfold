module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
public import HodgeAtoms.Nodes.«def».chow.transverse_gysin.zero_divisor
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.EtaleLocalizationStabilizerMembership
open CategoryTheory.Pseudofunctor (CoGrothendieck)

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal curve, as a stack over the complex numbers. -/
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver S₀)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The point of the universal curve is a node that separates the first mark from the next two marks. -/
local notation "Sep(" Y "," s "," e "," β "," V "," k "," ν ")" =>
  ∃ (I : Finset (Fin s)) (δ₁ δ₂ : H₂(Y))
    (x : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(I.card + 2),δ₁))
    (y : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(Iᶜ.card + 3),δ₂))
    (g : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(s + 3),β))
    (G : OneNodeCutGluing Y (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I) x y g),
    G.IsNode V ν

local notation "val(" f "," T "," x ")" => (Pseudofunctor.StrongTrans.app f ⟨op T⟩).toFunctor.obj x

/-- A reduced closed subscheme of a prestable family supported on the nonsmooth locus is unramified over the base. -/
theorem unramified_of_reduced_into_nodes
    {B C Q : Scheme.{0}} (f : C ⟶ B) [PrestableFamily f] (l : Q ⟶ C)
    [AlgebraicGeometry.IsClosedImmersion l] [IsReduced Q]
    (h : ∀ q : Q, l q ∉ f.smoothLocus) : Unramified (l ≫ f) := by
  have aff {R : Type} [CommRing R] {X Z : Scheme.{0}} (b : X ⟶ Spec (.of R))
      [PrestableFamily b] (j : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] [IsReduced Z]
      (hj : ∀ z : Z, j z ∉ b.smoothLocus) : Unramified (j ≫ b) := by
    let : X.Over (Spec (.of R)) := OverClass.ofHom b
    have hn : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of R)) :=
      PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := b)
    have hs : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R)) := hn.syntomic
    have ha : AffineAtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of R)) :=
      (atWorstNodalOfRelativeDimensionOne_iff_of_iso_spec _ (Iso.refl _)).mp hn
    let I := X.singularLocus R
    have hu : Unramified (I.subschemeι ≫ b) := ha.unramified_singularLocus
    have incl : Set.range j ⊆ Set.range I.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.support_singularLocus_eq_compl_smoothLocus]
      rintro _ ⟨z,rfl⟩
      exact hj z
    obtain ⟨k,hk⟩ := Stacks.AlgebraicGeometry.exists_lift_of_immersion_of_isReduced I.subschemeι j incl
    have : AlgebraicGeometry.IsClosedImmersion (k ≫ I.subschemeι) := hk.symm ▸ inferInstanceAs
      (AlgebraicGeometry.IsClosedImmersion j)
    have : AlgebraicGeometry.IsClosedImmersion k := AlgebraicGeometry.IsClosedImmersion.of_comp k I.subschemeι
    rw [← hk, Category.assoc]
    infer_instance
  refine IsZariskiLocalAtTarget.of_openCover (P := @Unramified) B.affineOpenCover.openCover ?_
  intro i
  let a := B.affineOpenCover.f i
  let p := pullback.fst f a
  let b := pullback.snd f a
  let k := pullback.fst l p
  let j := pullback.snd l p
  have hpre : PrestableFamily b := PrestableFamily.of_isPullback (IsPullback.of_hasPullback f a)
  have : IsReduced (pullback l p) := isReduced_of_isOpenImmersion k
  have hj : ∀ z : (pullback l p : Scheme), j z ∉ b.smoothLocus := by
    intro z
    have hb := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
      (IsPullback.of_hasPullback f a) (Or.inr inferInstance)
    have he : l (k z) = p (j z) :=
      congrArg (fun m : pullback l p ⟶ C => m z) (pullback.condition (f := l) (g := p))
    rw [show b.smoothLocus = _ from hb]
    change p (j z) ∉ f.smoothLocus
    rw [← he]
    exact h _
  have : Unramified (j ≫ b) := aff (R := B.affineOpenCover.X i) b j hj
  change Unramified (pullback.snd (l ≫ f) a)
  rw [← pullbackRightPullbackFstIso_inv_snd_snd f a l]
  exact Unramified.unramified_comp (j ≫ b)

end HodgeAtoms
