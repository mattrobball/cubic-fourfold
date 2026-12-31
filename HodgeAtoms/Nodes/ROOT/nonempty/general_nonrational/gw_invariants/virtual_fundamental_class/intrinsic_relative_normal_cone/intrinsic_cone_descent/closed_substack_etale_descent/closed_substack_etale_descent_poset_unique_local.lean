module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.morphism_identifies
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
import TauCeti.CategoryTheory.Sites.Descent.IsStack
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

local notation "fibre(" W ", " T ")" => (W).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
set_option hygiene false in
local notation "fst[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
set_option hygiene false in
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
set_option hygiene false in
local notation "comm[" f ", " g "]" => twoFibreProductComm.{u, u + 1} f g
local notation "restrict(" W ", " f ", " z ")" =>
  ((W).toSchPseudofunctor.map (f).op.toLoc).toFunctor.obj (z)

set_option maxRecDepth 2048 in
@[blueprint "closed_substack_etale_descent_poset_unique_local"]
theorem closedSubstack_etale_descent_poset_unique_local {S : Scheme.{u}}
    {X Z : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hZ : IsAlgebraicStack Z)
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {I : Type u} (U : I → Scheme.{u}) (s : ∀ i, U i ⟶ S)
    (v : ∀ i, (schemeStack (U i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hvOver : ∀ i, v i ≫ p ≅ HodgeAtoms.schemeStackMap (s i))
    (hvEtale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hvSurj : ∀ (T : Scheme.{u}) (x : fibre(X, T)),
      (SmoothArtin.localClosure Scheme.etaleTopology
        (⟨fun T ↦ ⨆ i : I, (saturatedImage (v i)).prop T⟩ :
          X.toSchPseudofunctor.ObjectProperty)).prop ⟨op T⟩ x) :

    let Zᵢ := fun i ↦ twoFibreProductStack π (v i)
    let r := fun i ↦ fst[π, v i]
    let Compatible := { D : ∀ i, ClosedSubstack (Zᵢ i) //
      ∀ i j, inverseImage (fst[r i, r j]) (D i).objects =
        inverseImage (snd[r i, r j]) (D j).objects }
    let inclusion : ∀ {W : StackInGroupoids.{u}} (D : ClosedSubstack W),
        D.toStack.toSchPseudofunctor ⟶ W.toSchPseudofunctor := fun {W} D ↦
      let P : W.toSchPseudofunctor.ObjectProperty := D.objects
      letI : P.IsClosedUnderMapObj := D.isClosedUnderMapObj
      P.ι
    let chartImage := fun (D : Compatible) ↦
      (⟨fun T ↦ ⨆ i : I, (saturatedImage (inclusion (D.val i) ≫ r i)).prop T⟩ :
        Z.toSchPseudofunctor.ObjectProperty)
    let localMembership := fun (D : Compatible) (T : Scheme.{u}) (z : fibre(Z, T))
        (R : Scheme.Cover.{u, u} Scheme.etalePrecoverage T) ↦
      ∀ a : R.I₀, ∃ i : I,
        (saturatedImage (inclusion (D.val i) ≫ r i)).prop ⟨op (R.X a)⟩
          (restrict(Z, R.f a, z))
    ∀ (D : Compatible) (E E' : ClosedSubstack Z),
      (∀ (T : Scheme.{u}) (z : fibre(Z, T)),
        E'.objects.prop ⟨op T⟩ z ↔
          (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)).prop ⟨op T⟩ z) →
      (∀ (T : Scheme.{u}) (z : fibre(Z, T)),
        ∃ R : Scheme.Cover.{u, u} Scheme.etalePrecoverage T, ∀ a : R.I₀,
          ∃ (i : I) (y : fibre(schemeStack (U i), R.X a))
            (e : (atTest(π, R.X a)).obj (restrict(Z, R.f a, z)) ≅
              (atTest(v i, R.X a)).obj y),
            (D.val i).objects.prop ⟨op (R.X a)⟩ ⟨restrict(Z, R.f a, z), y, e⟩ ↔
              E.objects.prop ⟨op (R.X a)⟩ (restrict(Z, R.f a, z))) →
      E = E' := by
  intro Zi r Compatible inclusion chartImage localMembership D E E' hE' hloc
  -- Transfer across charts: compatibility identifies the fibre over a point of `Z`
  -- in every chart lying over it.
  have transfer : ∀ {T' : Scheme.{u}} (z' : fibre(Z, T')) {i j : I}
      (y : fibre(schemeStack (U i), T'))
      (e : (atTest(π, T')).obj z' ≅ (atTest(v i, T')).obj y),
      (saturatedImage (inclusion (D.val j) ≫ r j)).prop ⟨op T'⟩ z' →
        (D.val i).objects.prop ⟨op T'⟩ ⟨z', y, e⟩ := by
    intro T' z' i j y e hj
    obtain ⟨q, ⟨σ⟩⟩ :=
      (saturatedImage_prop_iff (inclusion (D.val j) ≫ r j) ⟨op T'⟩ z').mp hj
    -- The point in the `j`-th chart lying over `z'`, and its membership in `D j`.
    have hpj : (D.val j).objects.prop ⟨op T'⟩
        (((inclusion (D.val j)).app ⟨op T'⟩).toFunctor.obj q) := q.property
    have hσ : ((r j).app ⟨op T'⟩).toFunctor.obj
        (((inclusion (D.val j)).app ⟨op T'⟩).toFunctor.obj q) ≅ z' := σ
    -- The point of the double fibre product over `T'` pairing the two chart points.
    let t : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (r i) (r j)).obj ⟨op T'⟩ :=
      ⟨⟨z', y, e⟩, ((inclusion (D.val j)).app ⟨op T'⟩).toFunctor.obj q, hσ.symm⟩
    have ht : (inverseImage (fst[r i, r j]) (D.val i).objects).prop ⟨op T'⟩ t ↔
        (inverseImage (snd[r i, r j]) (D.val j).objects).prop ⟨op T'⟩ t := by
      rw [D.property i j]
    exact ht.mpr hpj
  -- A point of a local chart lying in its closed substack lies in the chart image.
  have pair_to_chart : ∀ {T' : Scheme.{u}} (z' : fibre(Z, T')) {i : I}
      (y : fibre(schemeStack (U i), T'))
      (e : (atTest(π, T')).obj z' ≅ (atTest(v i, T')).obj y),
      (D.val i).objects.prop ⟨op T'⟩ ⟨z', y, e⟩ →
        (chartImage D).prop ⟨op T'⟩ z' := by
    intro T' z' i y e hD
    simp only [chartImage]
    have hsat := saturatedImage_obj_mem (inclusion (D.val i) ≫ r i) ⟨op T'⟩
      (⟨⟨z', y, e⟩, hD⟩ : ((D.val i).toStack.toSchPseudofunctor).obj ⟨op T'⟩)
    exact (ObjectProperty.prop_iSup_iff _ z').mpr ⟨i, hsat⟩
  have chart_exists : ∀ {T' : Scheme.{u}} {z' : fibre(Z, T')},
      (chartImage D).prop ⟨op T'⟩ z' →
        ∃ j : I, (saturatedImage (inclusion (D.val j) ≫ r j)).prop ⟨op T'⟩ z' := by
    intro T' z' h
    simp only [chartImage] at h
    exact (ObjectProperty.prop_iSup_iff _ z').mp h
  have chart_of_sat : ∀ {T' : Scheme.{u}} {z' : fibre(Z, T')} {j : I},
      (saturatedImage (inclusion (D.val j) ≫ r j)).prop ⟨op T'⟩ z' →
        (chartImage D).prop ⟨op T'⟩ z' := by
    intro T' z' j h
    simp only [chartImage]
    exact (ObjectProperty.prop_iSup_iff _ z').mpr ⟨j, h⟩
  -- The chart image is saturated and stable under restriction.
  have chart_iso : ∀ {T' : Scheme.{u}} {x : fibre(Z, T')} {y : fibre(Z, T')}, (x ≅ y) →
      (chartImage D).prop ⟨op T'⟩ x → (chartImage D).prop ⟨op T'⟩ y := by
    intro T' x y e h
    obtain ⟨j, hj⟩ := chart_exists h
    obtain ⟨q, ⟨σ⟩⟩ :=
      (saturatedImage_prop_iff (inclusion (D.val j) ≫ r j) ⟨op T'⟩ x).mp hj
    apply chart_of_sat (j := j)
    apply (saturatedImage_prop_iff (inclusion (D.val j) ≫ r j) ⟨op T'⟩ y).mpr
    exact ⟨q, ⟨σ.trans e⟩⟩
  have chart_stable : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) {z : fibre(Z, T)},
      (chartImage D).prop ⟨op T⟩ z →
        (chartImage D).prop ⟨op T'⟩ (restrict(Z, f, z)) := by
    intro T' T f z h
    obtain ⟨j, hj⟩ := chart_exists h
    obtain ⟨q, ⟨σ⟩⟩ :=
      (saturatedImage_prop_iff (inclusion (D.val j) ≫ r j) ⟨op T⟩ z).mp hj
    apply chart_of_sat (j := j)
    apply (saturatedImage_prop_iff (inclusion (D.val j) ≫ r j) ⟨op T'⟩ _).mpr
    have e1 := (Cat.Hom.toNatIso
      ((inclusion (D.val j) ≫ r j).naturality f.op.toLoc)).app q
    have e2 := (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso σ
    exact ⟨(((D.val j).toStack.toSchPseudofunctor).map f.op.toLoc).toFunctor.obj q,
      ⟨e1 ≪≫ e2⟩⟩
  -- `E` is local for the étale topology: its full subpseudofunctor is an fppf stack,
  -- hence an étale stack.
  have hE_local : SmoothArtin.IsLocalObjectProperty Scheme.etaleTopology E.objects := by
    letI := E.isClosedUnderIsomorphisms
    letI := E.isClosedUnderMapObj
    letI := Z.isStack
    letI : Z.toSchPseudofunctor.IsStack Scheme.etaleTopology :=
      Pseudofunctor.IsStack.of_le Scheme.etaleTopology_le_fppfTopology
    have hstack : E.objects.fullsubcategory.IsStack Scheme.etaleTopology := by
      letI := E.isStack
      exact Pseudofunctor.IsStack.of_le Scheme.etaleTopology_le_fppfTopology
    exact (SmoothArtin.fullsubcategory_isStack_iff Scheme.etaleTopology
      (fun S => Z.isGroupoid S.unop) E.objects).mp hstack
  have E_ofArrows_local : ∀ {T : Scheme.{u}} (z : fibre(Z, T))
      (R : Scheme.Cover.{u, u} Scheme.etalePrecoverage T),
      (∀ a : R.I₀, E.objects.prop ⟨op (R.X a)⟩ (restrict(Z, R.f a, z))) →
        E.objects.prop ⟨op T⟩ z := by
    intro T z R hR
    letI := E.isClosedUnderIsomorphisms
    letI := E.isClosedUnderMapObj
    apply hE_local z (Sieve.ofArrows R.X R.f)
    · exact Scheme.Cover.mem_grothendieckTopology R
    · intro T' f hf
      obtain ⟨a, g, hg⟩ := (Sieve.mem_ofArrows_iff R.X R.f f).mp hf
      subst hg
      have h1 : E.objects.prop ⟨op T'⟩
          ((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            (restrict(Z, R.f a, z))) :=
        E.objects.map_obj (hR a) g.op.toLoc
      have ecomp := (Cat.Hom.toNatIso
        (Z.toSchPseudofunctor.mapComp (R.f a).op.toLoc g.op.toLoc)).app z
      exact ((E.objects.prop _).prop_iff_of_iso ecomp).mpr h1
  have chart_to_E : ∀ (T : Scheme.{u}) (z : fibre(Z, T)),
      (chartImage D).prop ⟨op T⟩ z → E.objects.prop ⟨op T⟩ z := by
    intro T z hz
    obtain ⟨R, hR⟩ := hloc T z
    apply E_ofArrows_local z R
    intro a
    obtain ⟨i2, y2, e2, hiff⟩ := hR a
    apply hiff.mp
    obtain ⟨j, hj⟩ := chart_exists (chart_stable (R.f a) hz)
    exact transfer _ y2 e2 hj
  have E_to_local : ∀ (T : Scheme.{u}) (z : fibre(Z, T)),
      E.objects.prop ⟨op T⟩ z →
        (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)).prop ⟨op T⟩ z := by
    intro T z hzE
    obtain ⟨R, hR⟩ := hloc T z
    show ∃ S : Sieve T, S ∈ Scheme.etaleTopology T ∧
      ∀ ⦃T' : Scheme.{u}⦄ (f : T' ⟶ T), S f →
        (chartImage D).prop ⟨op T'⟩ (restrict(Z, f, z))
    refine ⟨Sieve.ofArrows R.X R.f, Scheme.Cover.mem_grothendieckTopology R, ?_⟩
    intro T' f hf
    obtain ⟨a, g, hg⟩ := (Sieve.mem_ofArrows_iff R.X R.f f).mp hf
    subst hg
    letI := E.isClosedUnderMapObj
    have hE_a : E.objects.prop ⟨op (R.X a)⟩ (restrict(Z, R.f a, z)) :=
      E.objects.map_obj hzE (R.f a).op.toLoc
    obtain ⟨i, y, e, hiff⟩ := hR a
    have hchart_a := pair_to_chart _ y e (hiff.mpr hE_a)
    have hchart_g := chart_stable g hchart_a
    have ecomp := (Cat.Hom.toNatIso
      (Z.toSchPseudofunctor.mapComp (R.f a).op.toLoc g.op.toLoc)).app z
    exact chart_iso ecomp.symm hchart_g
  have local_to_E : ∀ (T : Scheme.{u}) (z : fibre(Z, T)),
      (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)).prop ⟨op T⟩ z →
        E.objects.prop ⟨op T⟩ z := by
    intro T z hz
    obtain ⟨S, hS, hSP⟩ := hz
    apply hE_local z S hS
    intro T' f hf
    exact chart_to_E T' _ (hSP f hf)
  apply ClosedSubstack.ext
  have hprop : ∀ X x, E.objects.prop X x ↔ E'.objects.prop X x :=
    fun X x => ⟨fun h => (hE' _ x).mpr (E_to_local _ x h),
      fun h => local_to_E _ x ((hE' _ x).mp h)⟩
  have hfield : E.objects.prop = E'.objects.prop :=
    funext fun X => funext fun x => propext (hprop X x)
  exact congrArg Pseudofunctor.ObjectProperty.mk hfield

end HodgeAtoms.IntrinsicConeDescent
