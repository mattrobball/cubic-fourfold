module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_embedding.cone_map
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies.exists_iso_lift_of_fibrewiseFF
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_embedding.fibre_functor
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.mono_lift
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful

/-! # The normal cone of the pulled-back immersion embeds in the pulled-back cone -/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

private theorem nonempty_paste_zero {C A' D D₀ P A : SchPseudofunctor.{u}} (c : C ⟶ A') (z : A' ⟶ A)
    (j : C ⟶ D) (m : D ⟶ D₀) (p : D₀ ⟶ A) (k : c ≫ z ≅ j ≫ (m ≫ p)) (e : D ⟶ P) (s : P ⟶ D₀)
    (es : e ≫ s ≅ m) : Nonempty (c ≫ z ≅ ((j ≫ e) ≫ s) ≫ p) :=
  ⟨k ≪≫ (α_ j m p).symm ≪≫ Bicategory.whiskerRightIso
    (Bicategory.whiskerLeftIso j es.symm ≪≫ (α_ j e s).symm) p⟩

private theorem nonempty_paste_param {D D₀ P A : SchPseudofunctor.{u}} (m : D ⟶ D₀) (p : D₀ ⟶ A)
    (e : D ⟶ P) (s : P ⟶ D₀) (es : e ≫ s ≅ m) (q : D ⟶ A) (hq : m ≫ p = q) :
    Nonempty (e ≫ (s ≫ p) ≅ q) :=
  ⟨(α_ e s p).symm ≪≫ Bicategory.whiskerRightIso es p ≪≫ eqToIso hq⟩

private theorem nonempty_paste_centre {C N W Z P D : SchPseudofunctor.{u}} (b : C ⟶ N) (r : N ⟶ W)
    (w : W ⟶ Z) (v : N ⟶ P) (f : P ⟶ Z) (j : C ⟶ D) (e : D ⟶ P) (q : D ⟶ Z) (y : C ⟶ W)
    (vf : v ≫ f ≅ r ≫ w) (h : b ≫ v ≅ j ≫ e) (ef : e ≫ f ≅ q) (hy : y ≫ w ≅ j ≫ q) :
    Nonempty ((b ≫ r) ≫ w ≅ y ≫ w) :=
  ⟨α_ b r w ≪≫ Bicategory.whiskerLeftIso b vf.symm ≪≫ (α_ b v f).symm ≪≫
    Bicategory.whiskerRightIso h f ≪≫ α_ j e f ≪≫ Bicategory.whiskerLeftIso j ef ≪≫ hy.symm⟩

private theorem nonempty_paste_fibre {C N C₀ D₀ P D : SchPseudofunctor.{u}} (b : C ⟶ N) (t : N ⟶ C₀)
    (j₀ : C₀ ⟶ D₀) (v : N ⟶ P) (s : P ⟶ D₀) (j : C ⟶ D) (e : D ⟶ P) (m : D ⟶ D₀)
    (vs : v ≫ s ≅ t ≫ j₀) (h : b ≫ v ≅ j ≫ e) (es : e ≫ s ≅ m) :
    Nonempty ((b ≫ t) ≫ j₀ ≅ j ≫ m) :=
  ⟨α_ b t j₀ ≪≫ Bicategory.whiskerLeftIso b vs.symm ≪≫ (α_ b v s).symm ≪≫
    Bicategory.whiskerRightIso h s ≪≫ α_ j e s ≪≫ Bicategory.whiskerLeftIso j es⟩

/-- An isomorphism of morphisms of stacks gives isomorphisms of the values on objects. -/
private theorem nonempty_iso_app {A B : SchPseudofunctor.{u}} {f f' : A ⟶ B} (h : Nonempty (f ≅ f'))
    (T : Scheme.{u}) (x : A.obj ⟨op T⟩) :
    Nonempty ((f.app ⟨op T⟩).toFunctor.obj x ≅ (f'.app ⟨op T⟩).toFunctor.obj x) :=
  h.map fun k => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp k ⟨op T⟩)).app x

/-- A commutative square of stacks whose vertical maps are fully faithful is 2-Cartesian if its objects
are those of the lower left corner coming from the upper right corner. -/
private theorem isTwoCartesian_of_fullyFaithful {C N D P : StackInGroupoids.{u}}
    (b : StackInGroupoids.Hom C N) (j : StackInGroupoids.Hom C D) (v : StackInGroupoids.Hom N P)
    (e : StackInGroupoids.Hom D P)
    (c : @Iso (C.toSchPseudofunctor ⟶ P.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (b.vcomp v) (j.vcomp e))
    (hv : ∀ S : Scheme.{u}, (v.app ⟨op S⟩).toFunctor.Faithful ∧ (v.app ⟨op S⟩).toFunctor.Full)
    (hj : ∀ S : Scheme.{u}, (j.app ⟨op S⟩).toFunctor.Faithful ∧ (j.app ⟨op S⟩).toFunctor.Full)
    (h : ∀ (S : Scheme.{u}) (n : N.toSchPseudofunctor.obj ⟨op S⟩) (d : D.toSchPseudofunctor.obj ⟨op S⟩),
      Nonempty ((v.app ⟨op S⟩).toFunctor.obj n ≅ (e.app ⟨op S⟩).toFunctor.obj d) →
        ∃ a, Nonempty ((j.app ⟨op S⟩).toFunctor.obj a ≅ d)) :
    IsTwoCartesian b j v e := by
  refine ⟨{
    isGroupoidValued_source := N.isGroupoid
    isGroupoidValued_target := P.isGroupoid
    isGroupoidValued_base := D.isGroupoid
    apex := C.toSchPseudofunctor
    fst := b
    snd := j
    comm := c
    isEquivalence := fun s => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  have := (hv s.unop).1
  have := (hv s.unop).2
  have := (hj s.unop).1
  have := (hj s.unop).2
  exact isEquivalence_of_fullyFaithful (v.app ⟨s⟩).toFunctor (e.app ⟨s⟩).toFunctor _
    (j.app ⟨s⟩).toFunctor (Iso.refl _) (h s.unop)

/-- Let `i : Y' ⟶ Y` be a closed immersion, `g : Z ⟶ Y`, and `W = Z ×_Y Y'`. Let `D₀` and `D` be
deformations of `i` and of `W ⟶ Z`, and `N` the pullback to `W` of the zero fibre `C₀` of `D₀`. There is a map
`m : D ⟶ D₀` over `g` preserving the parameter, and the zero fibre of `D` is a closed substack of `N` over
`W`, compatibly with `m`. -/
theorem exists_coneEmbedding {K : Type u} [Field K]
    {Y' Y Z N : StackOver (Spec (CommRingCat.of K))}
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y)
    (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (D₀ : StackDeformationSpace i) (D : StackDeformationSpace (StackOver.twoFibreProductFst g i))
    (hD₀ : IsSeparatedDMFiniteType D₀.total) (hD : IsSeparatedDMFiniteType D.total)
    (t : StackOver.Hom N (D₀.zero.toStackOver D₀.total))
    (pr : StackOver.Hom N (StackOver.twoFibreProduct g i))
    (hN : IsTwoCartesian t.left pr.left D₀.zeroProjection.left (StackOver.twoFibreProductSnd g i).left) :
    ∃ m : StackOver.Hom D.total D₀.total,
      m.left.vcomp D₀.parameter = D.parameter ∧
      Nonempty (@Iso (D.total.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (m.left.vcomp D₀.projection.left) (D.projection.left.vcomp g.left)) ∧
      ∃ embed : StackOver.Hom (D.zero.toStackOver D.total) N,
        IsClosedImmersion embed.left ∧
        Nonempty (@Iso ((D.zero.toStackOver D.total).X.toSchPseudofunctor ⟶
            (StackOver.twoFibreProduct g i).X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory
          (embed.left.vcomp pr.left) D.zeroProjection.left) ∧
        Nonempty (@Iso ((D.zero.toStackOver D.total).X.toSchPseudofunctor ⟶
            D₀.total.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory
          ((embed.left.vcomp t.left).vcomp (D₀.zero.inclusionOver D₀.total).left)
          ((D.zero.inclusionOver D.total).left.vcomp m.left)) := by
  have sq : IsTwoCartesian (StackOver.twoFibreProductSnd g i).left
      (StackOver.twoFibreProductFst g i).left i.left g.left :=
    isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian g.left i.left)
  obtain ⟨m, hmp, hmg, ⟨e, he, ⟨ef⟩, ⟨es⟩⟩, -, -⟩ :=
    stackDeformation_baseChange g (StackOver.twoFibreProductSnd g i) sq D₀ D hY hZ hD₀ hD
  obtain ⟨v, hv, ⟨vf⟩, ⟨vs⟩, hess⟩ := exists_coneMap i g D₀ t pr hN
  refine ⟨m, hmp, hmg, ?_⟩
  let j := D.zero.inclusionOver D.total
  have hj : IsClosedImmersion j.left := D.zero.isClosedImmersion
  let z : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) _ :=
    schemeStackMap (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 _) fun _ => 0)
  have hφw : (j.left.vcomp e.left).vcomp (StackOver.twoFibreProduct g D₀.projection).toBase =
      (D.zero.toStackOver D.total).toBase :=
    (vcomp_assoc_schemeStack j.left e.left _).symm.trans
      ((congrArg (fun k : StackInGroupoids.Hom D.total.X (schemeStack (Spec (CommRingCat.of K))) =>
        j.left.vcomp k) (Over.w e)).trans (Over.w j))
  let φ : StackOver.Hom (D.zero.toStackOver D.total) (StackOver.twoFibreProduct g D₀.projection) :=
    Over.homMk (j.left.vcomp e.left) hφw
  -- the zero fibre of `D` lands where the parameter vanishes
  have hφ : ∀ (S : Scheme.{u}) (x : (D.zero.toStackOver D.total).X.toSchPseudofunctor.obj ⟨op S⟩),
      ∃ y : N.X.toSchPseudofunctor.obj ⟨op S⟩,
        Nonempty ((v.left.app ⟨op S⟩).toFunctor.obj y ≅ (φ.left.app ⟨op S⟩).toFunctor.obj x) := by
    intro S x
    obtain ⟨k⟩ := D.zero_isFibre.twoCell
    rw [← hmp] at k
    obtain ⟨c, hc⟩ := D₀.exists_zero_lift S _
      (((D.zero.toStackOver D.total).toBase.app ⟨op S⟩).toFunctor.obj x)
      (nonempty_iso_app (nonempty_paste_zero (D.zero.toStackOver D.total).toBase z j.left m.left
        D₀.parameter k e.left (StackOver.twoFibreProductSnd g D₀.projection).left es) S x)
    exact hess S _ c hc
  obtain ⟨embed, ⟨ζ⟩⟩ := exists_factor_closedImmersion v hv φ hφ
  have hcart : IsTwoCartesian embed.left j.left v.left e.left := by
    refine isTwoCartesian_of_fullyFaithful embed.left j.left v.left e.left ζ
      (isClosedImmersion_fibrewise_fullyFaithful v.left hv)
      (isClosedImmersion_fibrewise_fullyFaithful j.left hj) fun S n d ⟨l⟩ => ?_
    obtain ⟨k₀⟩ := D₀.zero_isFibre.twoCell
    obtain ⟨l₁⟩ := nonempty_iso_app (nonempty_paste_base t.left (D₀.zero.toStackOver D₀.total).toBase z
      (D₀.zero.inclusionOver D₀.total).left D₀.parameter k₀ v.left
      (StackOver.twoFibreProductSnd g D₀.projection).left vs) S n
    obtain ⟨l₂⟩ := nonempty_iso_app (nonempty_paste_param m.left D₀.parameter e.left
      (StackOver.twoFibreProductSnd g D₀.projection).left es D.parameter hmp) S d
    exact D.exists_zero_lift S d _ ⟨l₁ ≪≫ (((StackOver.twoFibreProductSnd g D₀.projection).left.vcomp
      D₀.parameter).app ⟨op S⟩).toFunctor.mapIso l ≪≫ l₂⟩
  refine ⟨embed, ?_, ?_, ?_⟩
  · exact (isClosedImmersion_iff_isRepresentableWith embed.left).2
      (isRepresentableWith_fst_of_isTwoCartesian hcart
        ((isClosedImmersion_iff_isRepresentableWith e.left).1 he))
  · obtain ⟨c⟩ := D.zeroProjection_comm
    obtain ⟨k⟩ := nonempty_paste_centre embed.left pr.left (StackOver.twoFibreProductFst g i).left
      v.left (StackOver.twoFibreProductFst g D₀.projection).left j.left e.left D.projection.left
      D.zeroProjection.left vf ζ ef c
    obtain ⟨η, -⟩ := HodgeAtoms.IntrinsicConeDescent.exists_iso_lift_of_fibrewiseFF
      (StackOver.twoFibreProductFst g i).left (fun b =>
        (isClosedImmersion_fibrewise_fullyFaithful _ D.centreClosed b.as.unop).symm) k
    exact ⟨η⟩
  · exact nonempty_paste_fibre embed.left t.left (D₀.zero.inclusionOver D₀.total).left v.left
      (StackOver.twoFibreProductSnd g D₀.projection).left j.left e.left m.left vs ζ es

end HodgeAtoms.Stack
