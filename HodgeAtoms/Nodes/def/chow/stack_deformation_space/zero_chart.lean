module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
import HodgeAtoms.Nodes.«def».chow.deformation_space.zero_section
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.mono_lift
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_cancel_full
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_embedding.cone_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

/-!
# Charts of the zero fibre of a stack deformation space

Over a scheme chart `T ⟶ Z` on which the deformation space is represented by a scheme `E` over the
affine line of `T`, the zero fibre of the stack deformation space is represented by the zero fibre
of `E`, compatibly with the projection to the centre.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The zero section of the affine line commutes with base change. -/
private theorem isPullback_zeroSection {T B : Scheme.{u}} (b : T ⟶ B) :
    IsPullback (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 T) fun _ => 0) b
      (AffineSpace.map PUnit.{u + 1} b)
      (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 B) fun _ => 0) := by
  have hw : (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 T) fun _ => 0) ≫
      AffineSpace.map PUnit.{u + 1} b =
        b ≫ AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 B) fun _ => 0 := by
    refine AffineSpace.hom_ext ?_ fun k => ?_
    · rw [Category.assoc, Category.assoc, AffineSpace.map_over, AffineSpace.homOfVector_over,
        AffineSpace.homOfVector_over_assoc, Category.id_comp, Category.comp_id]
    · rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        CommRingCat.comp_apply, AffineSpace.map_appTop_coord, AffineSpace.homOfVector_appTop_coord,
        AffineSpace.homOfVector_appTop_coord, map_zero]
  refine IsPullback.of_right (h₁₂ := 𝔸(PUnit.{u + 1}; T) ↘ T) (h₂₂ := 𝔸(PUnit.{u + 1}; B) ↘ B)
    (v₁₃ := b) ?_ hw (AffineSpace.isPullback_map b).flip
  rw [AffineSpace.homOfVector_over, AffineSpace.homOfVector_over]
  exact IsPullback.of_horiz_isIso ⟨(Category.id_comp b).trans (Category.comp_id b).symm⟩

/-- A monomorphism of schemes is fully faithful on the associated stacks. -/
private theorem schemeStackMap_fullyFaithful_of_mono {U T : Scheme.{u}} (i : U ⟶ T) [Mono i]
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((schemeStackMap i).app b).toFunctor.Full ∧ ((schemeStackMap i).app b).toFunctor.Faithful := by
  refine ⟨⟨fun {x y} f => ?_⟩, ⟨fun {x y f g} _ => Discrete.hom_eq⟩⟩
  have h : x.down.as ≫ i = y.down.as ≫ i := Discrete.Hom.eq f
  exact ⟨Discrete.Hom.mk ((cancel_mono i).mp h), Discrete.hom_eq⟩

/-- Let the deformation space of `w : W ⟶ Z` be represented over `t : T ⟶ Z` by `e : E ⟶ 𝔸¹_T`, and
let `U ⟶ T` represent `W`. If `C` is the zero fibre of `E` and `C ⟶ T` factors through `U`, then
`C ⟶ U` represents the projection of the zero fibre of the deformation space to `W`. -/
theorem StackDeformationSpace.exists_zero_chart {B : Scheme.{u}} {W Z : StackOver B}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w) {T U : Scheme.{u}} {i : U ⟶ T}
    [Mono i] (b : T ⟶ B)
    {j : StackInGroupoids.Hom (schemeStack U) W.X} {t : StackInGroupoids.Hom (schemeStack T) Z.X}
    (hj : IsTwoCartesian j (schemeStackMap i) w.left t)
    {E C : Scheme.{u}} {e : E ⟶ 𝔸(PUnit.{u + 1}; T)}
    {a : StackInGroupoids.Hom (schemeStack E) D.total.X}
    (ha : IsTwoCartesian a (schemeStackMap (e ≫ (𝔸(PUnit.{u + 1}; T) ↘ T))) D.projection.left t)
    (hp : a.vcomp D.parameter = schemeStackMap (e ≫ AffineSpace.map PUnit.{u + 1} b))
    {s : C ⟶ E} {π : C ⟶ U}
    (hs : IsPullback s (π ≫ i) e (AffineSpace.homOfVector (𝟙 T) fun _ => 0)) :
    ∃ c : StackInGroupoids.Hom (schemeStack C) (D.zero.toStackOver D.total).X,
      Nonempty (@Iso ((schemeStack C).toSchPseudofunctor ⟶ D.total.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (c.vcomp (D.zero.inclusionOver D.total).left)
        ((schemeStackMap s).vcomp a)) ∧
      IsTwoCartesian c (schemeStackMap π) D.zeroProjection.left j := by
  let z : B ⟶ 𝔸(PUnit.{u + 1}; B) := AffineSpace.homOfVector (𝟙 B) fun _ => 0
  let g : C ⟶ B := (π ≫ i) ≫ b
  have hpb : IsPullback s g (e ≫ AffineSpace.map PUnit.{u + 1} b) z :=
    hs.paste_vert (isPullback_zeroSection b)
  have hparam : ((schemeStackMap s).vcomp a).vcomp D.parameter =
      schemeStackMap (g ≫ z) :=
    (vcomp_assoc_schemeStack (schemeStackMap s) a D.parameter).symm.trans
      ((congrArg (fun k => (schemeStackMap s).vcomp k) hp).trans
        ((schemeStackMap_comp_eq _ _).symm.trans (congrArg schemeStackMap hpb.w)))
  have hz : z ≫ (𝔸(PUnit.{u + 1}; B) ↘ B) = 𝟙 B := AffineSpace.homOfVector_over _ _
  let G : StackOver B := ⟨schemeStack C, schemeStackMap g⟩
  have hover : ((schemeStackMap s).vcomp a).vcomp D.total.toBase = schemeStackMap g :=
    (congrArg (fun k => ((schemeStackMap s).vcomp a).vcomp k) D.parameter_over.symm).trans
      ((vcomp_assoc_schemeStack ((schemeStackMap s).vcomp a) D.parameter
        (schemeStackMap (𝔸(PUnit.{u + 1}; B) ↘ B))).trans
        ((congrArg (fun k => k.vcomp (schemeStackMap (𝔸(PUnit.{u + 1}; B) ↘ B))) hparam).trans
          ((schemeStackMap_comp_eq _ _).symm.trans (congrArg schemeStackMap
            ((Category.assoc _ _ _).trans ((congrArg (fun k => g ≫ k) hz).trans
              (Category.comp_id g)))))))
  let φ : StackOver.Hom G D.total := Over.homMk ((schemeStackMap s).vcomp a) hover
  have hlift : ∀ (S : Scheme.{u}) (x : G.X.toSchPseudofunctor.obj ⟨op S⟩),
      ∃ y : (D.zero.toStackOver D.total).X.toSchPseudofunctor.obj ⟨op S⟩,
        Nonempty (((D.zero.inclusionOver D.total).left.app ⟨op S⟩).toFunctor.obj y ≅
          (φ.left.app ⟨op S⟩).toFunctor.obj x) := by
    intro S x
    refine D.exists_zero_lift S ((φ.left.app ⟨op S⟩).toFunctor.obj x)
      (((schemeStackMap g).app ⟨op S⟩).toFunctor.obj x) ⟨eqToIso ?_⟩
    have h := hparam.trans (schemeStackMap_comp_eq g z)
    exact (congrArg (fun k : StackInGroupoids.Hom (schemeStack C)
      (schemeStack 𝔸(PUnit.{u + 1}; B)) => (k.app ⟨op S⟩).toFunctor.obj x) h).symm
  obtain ⟨ψ, ⟨ζ⟩⟩ := exists_factor_closedImmersion (D.zero.inclusionOver D.total)
    D.zero.isClosedImmersion φ hlift
  refine ⟨ψ.left, ⟨ζ⟩, ?_⟩
  have h1 : IsTwoCartesian ψ.left (schemeStackMap s) (D.zero.inclusionOver D.total).left a :=
    isTwoCartesian_paste_cancel_scheme 𝔸(PUnit.{u + 1}; B)
      (topR := (D.zero.toStackOver D.total).toBase) (right := schemeStackMap z)
      (botR := D.parameter) (topO := schemeStackMap g)
      (botO := schemeStackMap (e ≫ AffineSpace.map PUnit.{u + 1} b))
      (Over.w ψ).symm hp.symm D.zero_isFibre (schemePullbackIsTwoCartesian hpb.flip) ζ
  have htop : (schemeStackMap π).vcomp (schemeStackMap i) = (schemeStackMap s).vcomp
      (schemeStackMap (e ≫ (𝔸(PUnit.{u + 1}; T) ↘ T))) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, ← Category.assoc, hs.w, Category.assoc,
      AffineSpace.homOfVector_over, Category.comp_id]
  have h2 : IsTwoCartesian ((schemeStackMap π).vcomp (schemeStackMap i)) ψ.left t
      ((D.zero.inclusionOver D.total).left.vcomp D.projection.left) :=
    isTwoCartesian_paste_left (isTwoCartesian_swap ha) (isTwoCartesian_swap h1) htop rfl
  obtain ⟨k⟩ := D.zeroProjection_comm
  have h3 : IsTwoCartesian ((schemeStackMap π).vcomp (schemeStackMap i)) ψ.left t
      (D.zeroProjection.left.vcomp w.left) := isTwoCartesian_of_iso_bottom k.symm h2
  obtain ⟨eR⟩ := hj.twoCell
  refine isTwoCartesian_swap (isTwoCartesian_cancel_full
    (schemeStackMap_fullyFaithful_of_mono i) (fun S => ?_) eR.symm h3)
  exact (isClosedImmersion_fibrewise_fullyFaithful w.left D.centreClosed S.as.unop).symm

end HodgeAtoms.Stack
