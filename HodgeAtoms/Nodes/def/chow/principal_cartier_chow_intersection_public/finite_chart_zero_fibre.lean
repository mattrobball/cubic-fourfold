module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.AffineSpace
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.ZeroScheme
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CapChernDivisorUnit
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_coefficient
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.finite_closed_lift
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme

/-! # The zero fibre of a finite chart -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pull back a closed fibre along a map from a scheme. The two projections
to the zero section agree because that section is a monomorphism. -/
theorem cartier_scheme_fibre_lift {B A Y W : Scheme.{u}}
    {D : StackInGroupoids.{u}} (C : ClosedSubstack D)
    [C.objects.IsClosedUnderMapObj]
    (s : B ⟶ A) (π : A ⟶ B) (hπ : s ≫ π = 𝟙 B)
    (z : StackInGroupoids.Hom C.toStack (schemeStack B))
    (t : StackInGroupoids.Hom D (schemeStack A))
    (p : StackInGroupoids.Hom (schemeStack Y) D) (i : W ⟶ Y) (v : W ⟶ B)
    (hr : IsTwoCartesian z C.objects.ι (schemeStackMap s) t)
    (ho : IsTwoCartesian (schemeStackMap v) (schemeStackMap i)
      (schemeStackMap s) (p.vcomp t)) :
    ∃ q : StackInGroupoids.Hom (schemeStack W) C.toStack,
      q.vcomp C.objects.ι = (schemeStackMap i).vcomp p ∧
      IsTwoCartesian q (schemeStackMap i) C.objects.ι p := by
  classical
  let a := (schemeStackMap i).vcomp p
  obtain ⟨cell, he⟩ := hr.exists_lift_isEquivalence
  obtain ⟨co⟩ := ho.twoCell
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (schemeStackMap s) t z C.objects.ι cell
  have hm : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (schemeStack W).toSchPseudofunctor.obj b), C.objects.prop b ((a.app b).toFunctor.obj x) := by
    intro b x
    let h := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp co b)).app x
    let y : Limits.CategoricalPullback ((schemeStackMap s).app b).toFunctor
        (t.app b).toFunctor :=
      ⟨((schemeStackMap v).app b).toFunctor.obj x, (a.app b).toFunctor.obj x, h⟩
    letI : (L.app b).toFunctor.EssSurj := (he b.as).essSurj
    let w := (L.app b).toFunctor.objPreimage y
    let e := (L.app b).toFunctor.objObjPreimageIso y
    have eD : w.obj ≅ (a.app b).toFunctor.obj x := by
      refine ⟨e.hom.snd, e.inv.snd, ?_, ?_⟩
      · exact congrArg Limits.CategoricalPullback.Hom.snd e.hom_inv_id
      · exact congrArg Limits.CategoricalPullback.Hom.snd e.inv_hom_id
    haveI : (C.objects.prop b).IsClosedUnderIsomorphisms :=
      C.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms b
    exact (C.objects.prop b).prop_of_iso eD w.property
  let q := C.lift a hm
  have hq : q.vcomp C.objects.ι = a := C.lift_comp_inclusion a hm
  have htop : schemeStackMap v = q.vcomp z := by
    obtain ⟨r, hr', _⟩ := schemeStackHom_representation (T := W) (B := B) (q.vcomp z)
    let b : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op W⟩
    let x : (schemeStack W).toSchPseudofunctor.obj b := ⟨⟨𝟙 W⟩⟩
    have h₁ := hom_eq (yoneda.obj A) (T := W)
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp co b)).hom.app x)
    have h₂ := hom_eq (yoneda.obj A) (T := W)
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell b)).hom.app
        ((q.app b).toFunctor.obj x))
    have hs : (𝟙 W ≫ v) ≫ s = (𝟙 W ≫ r) ≫ s := by
      change pt (yoneda.obj A) (T := W)
          (((schemeStackMap v).vcomp (schemeStackMap s)).app b |>.toFunctor.obj x) =
        pt (yoneda.obj A) (T := W)
          (((schemeStackMap r).vcomp (schemeStackMap s)).app b |>.toFunctor.obj x)
      rw [← hr']
      exact h₁.trans h₂.symm
    have hvr := congrArg (fun f : W ⟶ A => f ≫ π) hs
    simp only [Category.id_comp, Category.assoc, hπ, Category.comp_id] at hvr
    rw [hr', hvr]
  refine ⟨q, hq, ?_⟩
  exact isTwoCartesian_paste_cancel_scheme A htop rfl hr ho (eqToIso hq)

/-- The restriction of the finite chart to its closed fibre is proper as a map
over the ground field, even when the parameter is not a map over the field. -/
theorem cartier_closed_chart_proper {K : Type u} [Field K]
    {D : StackOver (Spec (CommRingCat.of K))} (C : ClosedSubstack D.X)
    (hC : IsSeparatedDMFiniteType (C.toStackOver D))
    {Z Y : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of K))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (p : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map f))) D)
    (hfin : IsRepresentableWith
      (fun {A : SchemePresheaf.{u}} {T : Scheme.{u}} (q : A ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ A), IsFinite (yoneda.preimage (e.hom ≫ q))) p.left)
    (i : Y ⟶ Z) [AlgebraicGeometry.IsClosedImmersion i]
    (r : StackInGroupoids.Hom (schemeStack Y) C.toStack)
    (hr : r.vcomp (C.inclusionOver D).left = (schemeStackMap i).vcomp p.left) :
    let X := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (i ≫ f)))
    ∃ (hX : IsSeparatedDMFiniteType X) (q : StackOver.Hom X (C.toStackOver D)),
      q.left = r ∧ IsProperMorphismDMStacks hX hC q ∧
      IsRepresentableWith
        (fun {A : SchemePresheaf.{u}} {T : Scheme.{u}} (a : A ⟶ yoneda.obj T) =>
          ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ A), IsFinite (yoneda.preimage (e.hom ≫ a))) q.left := by
  intro X
  let U := Over.mk (i ≫ f)
  have : IsSeparated U.hom := inferInstanceAs (IsSeparated (i ≫ f))
  have : LocallyOfFiniteType U.hom := inferInstanceAs (LocallyOfFiniteType (i ≫ f))
  have : QuasiCompact U.hom := inferInstanceAs (QuasiCompact (i ≫ f))
  have hX : IsSeparatedDMFiniteType X := schemeStackOver_dm_ft U
  let q : StackOver.Hom X (C.toStackOver D) := StackOver.Hom.mk' r (by
    intro T x
    change D.str (((r.vcomp (C.inclusionOver D).left).app ⟨op T⟩).toFunctor.obj x) = _
    rw [hr]
    exact (p.str_app T (((schemeStackMap i).app ⟨op T⟩).toFunctor.obj x)).trans
      (Category.assoc x.down.as i f))
  have hq := finite_closed_lift (V := D) C (hT := f) p
      ⟨hfin.1, hfin.2.1, fun T t =>
        let ⟨R, hR⟩ := hfin.2.2 T t
        ⟨R, (IntegralSubstack.finite_presheaf_iff _).mpr hR⟩⟩ i q hr
  have hf : IsRepresentableWith
      (fun {A : SchemePresheaf.{u}} {T : Scheme.{u}} (a : A ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ A), IsFinite (yoneda.preimage (e.hom ≫ a))) q.left :=
    ⟨hq.1, hq.2.1, fun T t =>
      let ⟨R, hR⟩ := hq.2.2 T t
      ⟨R, (IntegralSubstack.finite_presheaf_iff _).mp hR⟩⟩
  refine ⟨hX, q, rfl, ?_, hf⟩
  exact ⟨isProperMorphismDMStacks_of_representable_finite_qc hX hC q hf,
    isProperMorphismDMStacks_of_representable_finite_lft hX hC q hf,
    isProperMorphismDMStacks_of_representable_finite_separated hX hC q hf,
    isProperMorphismDMStacks_of_representable_finite_closed hX hC q hf⟩

/-- Let `C` be the zero fibre of a function `t` on `D`, and `p : Z → D` a finite map from a separated
finite-type scheme. The function pulls back to a function `g` on `Z`, and the zero scheme `I` of `g`
is the fibre product of `Z` and `C` over `D`, with a finite map `q : I → C`. -/
theorem exists_finiteChart_zeroFibre {K : Type u} [Field K]
    {D : StackOver (Spec (CommRingCat.of K))} (C : ClosedSubstack D.X)
    (hC : IsSeparatedDMFiniteType (C.toStackOver D))
    (t : StackInGroupoids.Hom D.X (schemeStack 𝔸(PUnit.{u + 1}; Spec (.of K))))
    (z : StackInGroupoids.Hom C.toStack (schemeStack (Spec (.of K))))
    (hz : IsTwoCartesian z (C.inclusionOver D).left
      (schemeStackMap (AffineSpace.homOfVector (𝟙 (Spec (.of K))) fun _ => 0)) t)
    {Z : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of K))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (p : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map f))) D)
    (hfin : IsRepresentableWith
      (fun {A : SchemePresheaf.{u}} {T : Scheme.{u}} (q : A ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ A), IsFinite (yoneda.preimage (e.hom ≫ q))) p.left) :
    ∃ τ : Z ⟶ 𝔸(PUnit.{u + 1}; Spec (.of K)), p.left.vcomp t = schemeStackMap τ ∧
      let g := τ.appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit)
      let I := Stacks.Divisors.zeroScheme Z (Stacks.AlgebraicGeometry.Scheme.unitModule Z) g
      let XI := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (I.subschemeι ≫ f)))
      ∃ (hI : IsSeparatedDMFiniteType XI) (q : StackOver.Hom XI (C.toStackOver D)),
        IsProperMorphismDMStacks hI hC q ∧
        q.left.vcomp (C.inclusionOver D).left = (schemeStackMap I.subschemeι).vcomp p.left ∧
        IsTwoCartesian q.left (schemeStackMap I.subschemeι) (C.inclusionOver D).left p.left := by
  obtain ⟨τ, hτ, _⟩ := schemeStackHom_representation
    (T := Z) (B := 𝔸(PUnit.{u + 1}; Spec (.of K))) (p.left.vcomp t)
  refine ⟨τ, hτ, ?_⟩
  intro g I XI
  let v := I.subschemeι ≫ τ ≫ 𝔸(PUnit.{u + 1}; Spec (.of K)) ↘ Spec (.of K)
  have hpb : IsTwoCartesian (schemeStackMap v) (schemeStackMap I.subschemeι)
      (schemeStackMap (AffineSpace.homOfVector (𝟙 (Spec (.of K))) fun _ => 0))
      (p.left.vcomp t) := by
    rw [hτ]
    exact schemePullbackIsTwoCartesian (cartier_coordinate_pullback τ).flip
  haveI : C.objects.IsClosedUnderMapObj := C.isClosedUnderMapObj
  obtain ⟨r, hr, hcart⟩ := cartier_scheme_fibre_lift C
    (AffineSpace.homOfVector (𝟙 (Spec (.of K))) fun _ : PUnit.{u + 1} => 0)
    (𝔸(PUnit.{u + 1}; Spec (.of K)) ↘ Spec (.of K)) (AffineSpace.homOfVector_over _ _)
    z t p.left I.subschemeι v hz hpb
  obtain ⟨hI, q, hqr, hq, -⟩ := cartier_closed_chart_proper C hC f p hfin I.subschemeι r hr
  subst hqr
  exact ⟨hI, q, hq, hr, hcart⟩

end HodgeAtoms.Stack
