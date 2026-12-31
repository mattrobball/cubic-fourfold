module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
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
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import TauCeti.CategoryTheory.Sites.Descent.IsStack
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates.api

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
@[blueprint "closed_substack_etale_descent_poset_descend_fppf_local"]
theorem closedSubstack_etale_descent_poset_descend_fppf_local {S : Scheme.{u}}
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
    ∀ (D : Compatible),
      SmoothArtin.IsLocalObjectProperty Scheme.fppfTopology
        (SmoothArtin.localClosure Scheme.etaleTopology (chartImage D)) := by
  intro Zᵢ r Compatible inclusion chartImage D
  have hchartIso : (chartImage D).IsClosedUnderIsomorphisms := by
    refine ⟨fun X ↦ ⟨fun {x x'} e0 hx ↦ ?_⟩⟩
    obtain ⟨j, hj⟩ := (ObjectProperty.prop_iSup_iff _ _).mp hx
    refine (ObjectProperty.prop_iSup_iff _ _).mpr ⟨j, ?_⟩
    rw [saturatedImage_prop] at hj ⊢
    obtain ⟨w, ⟨e⟩⟩ := hj
    exact ⟨w, ⟨e ≪≫ e0⟩⟩
  haveI : (chartImage D).IsClosedUnderIsomorphisms := hchartIso
  have hchartMap : (chartImage D).IsClosedUnderMapObj := by
    refine ⟨fun {X Y} {M} hM f ↦ ?_⟩
    obtain ⟨j, hj⟩ := (ObjectProperty.prop_iSup_iff _ _).mp hM
    refine (ObjectProperty.prop_iSup_iff _ _).mpr ⟨j, ?_⟩
    rw [saturatedImage_prop] at hj ⊢
    obtain ⟨w, ⟨e⟩⟩ := hj
    exact ⟨((D.val j).toStack.toSchPseudofunctor.map f).toFunctor.obj w,
      ⟨(inclusion (D.val j) ≫ r j).naturalityObjIso f w ≪≫
        (Z.toSchPseudofunctor.map f).toFunctor.mapIso e⟩⟩
  haveI : (chartImage D).IsClosedUnderMapObj := hchartMap
  set P : Z.toSchPseudofunctor.ObjectProperty :=
    SmoothArtin.localClosure Scheme.etaleTopology (chartImage D) with hPdef
  haveI : Z.toSchPseudofunctor.IsStack Scheme.fppfTopology := Z.isStack
  haveI : Z.toSchPseudofunctor.IsStack Scheme.etaleTopology :=
    Pseudofunctor.IsStack.of_le AlgebraicGeometry.Scheme.etaleTopology_le_fppfTopology
  obtain ⟨_, hPmap, hPiso, hPlocEtale, hPcontains, _, _, _, _, _, _⟩ :=
    SmoothArtin.local_saturated_predicates Scheme.etaleTopology
      (fun S ↦ Z.isGroupoid S.unop) (chartImage D)
  haveI : P.IsClosedUnderMapObj := hPmap
  haveI : P.IsClosedUnderIsomorphisms := hPiso
  have key1 : ∀ {j : I} {T' : Scheme.{u}} (q : (Zᵢ j).toSchPseudofunctor.obj ⟨op T'⟩),
      (chartImage D).prop ⟨op T'⟩ (((r j).app ⟨op T'⟩).toFunctor.obj q) →
      (D.val j).objects.prop ⟨op T'⟩ q := by
    intro j T' q hq
    obtain ⟨k, hk⟩ := (ObjectProperty.prop_iSup_iff _ _).mp hq
    rw [saturatedImage_prop_iff] at hk
    obtain ⟨d, ⟨e⟩⟩ := hk
    have hd : (D.val k).objects.prop ⟨op T'⟩
        (((inclusion (D.val k)).app ⟨op T'⟩).toFunctor.obj d) := d.property
    let w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (r j) (r k)).obj ⟨op T'⟩ :=
      ⟨q, ((inclusion (D.val k)).app ⟨op T'⟩).toFunctor.obj d, e.symm⟩
    have hcomp := congrArg (fun Q ↦ Q.prop ⟨op T'⟩ w) (D.property j k)
    have hiff : (D.val j).objects.prop ⟨op T'⟩
        (((fst[r j, r k]).app ⟨op T'⟩).toFunctor.obj w) ↔
        (D.val k).objects.prop ⟨op T'⟩
        (((snd[r j, r k]).app ⟨op T'⟩).toFunctor.obj w) :=
      (inverseImage_prop_iff _ _ _ _).symm.trans
        ((iff_of_eq hcomp).trans (inverseImage_prop_iff _ _ _ _))
    exact hiff.mpr hd
  have hlocDi_fppf : ∀ i : I, SmoothArtin.IsLocalObjectProperty
      Scheme.fppfTopology (D.val i).objects := by
    intro i
    haveI : (D.val i).objects.IsClosedUnderIsomorphisms :=
      (D.val i).isClosedUnderIsomorphisms
    haveI : (D.val i).objects.IsClosedUnderMapObj := (D.val i).isClosedUnderMapObj
    haveI : (Zᵢ i).toSchPseudofunctor.IsStack Scheme.fppfTopology := (Zᵢ i).isStack
    haveI : (D.val i).objects.fullsubcategory.IsStack Scheme.fppfTopology :=
      (D.val i).isStack
    exact (SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
      (fun S ↦ (Zᵢ i).isGroupoid S.unop) (D.val i).objects).mp inferInstance
  have hlocDi_etale : ∀ i : I, SmoothArtin.IsLocalObjectProperty
      Scheme.etaleTopology (D.val i).objects := by
    intro i
    haveI : (D.val i).objects.IsClosedUnderIsomorphisms :=
      (D.val i).isClosedUnderIsomorphisms
    haveI : (D.val i).objects.IsClosedUnderMapObj := (D.val i).isClosedUnderMapObj
    haveI : (Zᵢ i).toSchPseudofunctor.IsStack Scheme.fppfTopology := (Zᵢ i).isStack
    haveI : (Zᵢ i).toSchPseudofunctor.IsStack Scheme.etaleTopology :=
      Pseudofunctor.IsStack.of_le AlgebraicGeometry.Scheme.etaleTopology_le_fppfTopology
    haveI : (D.val i).objects.fullsubcategory.IsStack Scheme.fppfTopology :=
      (D.val i).isStack
    haveI : (D.val i).objects.fullsubcategory.IsStack Scheme.etaleTopology :=
      Pseudofunctor.IsStack.of_le AlgebraicGeometry.Scheme.etaleTopology_le_fppfTopology
    exact (SmoothArtin.fullsubcategory_isStack_iff Scheme.etaleTopology
      (fun S ↦ (Zᵢ i).isGroupoid S.unop) (D.val i).objects).mp inferInstance
  intro T z S hS hSz
  obtain ⟨R, hRcov⟩ := (SmoothArtin.localClosure_saturatedImages_iff v
    ((π.app ⟨op T⟩).toFunctor.obj z)).mp
    (hvSurj T ((π.app ⟨op T⟩).toFunctor.obj z))
  have hsieve : Sieve.generate (Presieve.ofArrows R.X R.f) ∈ Scheme.etaleTopology T :=
    (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mpr ⟨R, Sieve.le_generate _⟩
  refine hPlocEtale z _ hsieve ?_
  rintro T' _ ⟨_, g, _, ⟨a⟩, rfl⟩
  obtain ⟨i, hi⟩ := hRcov a
  rw [saturatedImage_prop_iff] at hi
  obtain ⟨y, ⟨e⟩⟩ := hi
  set za : fibre(Z, R.X a) := restrict(Z, R.f a, z) with hza
  have enat : ((π.app ⟨op (R.X a)⟩).toFunctor.obj za) ≅
      restrict(X, R.f a, ((π.app ⟨op T⟩).toFunctor.obj z)) :=
    (Cat.Hom.toNatIso (π.naturality (R.f a).op.toLoc)).app z
  let pa : (Zᵢ i).toSchPseudofunctor.obj ⟨op (R.X a)⟩ := ⟨za, y, enat ≪≫ e.symm⟩
  have hpa : (D.val i).objects.prop ⟨op (R.X a)⟩ pa := by
    refine hlocDi_fppf i pa (S.pullback (R.f a)) ?_ ?_
    · exact Scheme.fppfTopology.pullback_stable _ hS
    · intro T'' k hk
      have hP1 : P.prop ⟨op T''⟩ (restrict(Z, k ≫ R.f a, z)) := hSz (k ≫ R.f a) hk
      have hiso1 : (restrict(Z, k ≫ R.f a, z)) ≅ (restrict(Z, k, za)) :=
        (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp (R.f a).op.toLoc
          k.op.toLoc)).app z
      haveI := hPiso.isClosedUnderIsomorphisms ⟨op T''⟩
      have hP2 : P.prop ⟨op T''⟩ (restrict(Z, k, za)) :=
        (P.prop ⟨op T''⟩).prop_of_iso hiso1 hP1
      obtain ⟨S2, hS2, hS2P⟩ := hP2
      set pak : (Zᵢ i).toSchPseudofunctor.obj ⟨op T''⟩ :=
        ((Zᵢ i).toSchPseudofunctor.map k.op.toLoc).toFunctor.obj pa with hpak
      refine hlocDi_etale i pak S2 hS2 ?_
      intro T''' l hl
      set pakl : (Zᵢ i).toSchPseudofunctor.obj ⟨op T'''⟩ :=
        ((Zᵢ i).toSchPseudofunctor.map l.op.toLoc).toFunctor.obj pak with hpakl
      have hchart : (chartImage D).prop ⟨op T'''⟩
          (restrict(Z, l, restrict(Z, k, za))) := hS2P l hl
      have hnat1 : ((r i).app ⟨op T''⟩).toFunctor.obj pak ≅
          restrict(Z, k, za) :=
        (Cat.Hom.toNatIso ((r i).naturality k.op.toLoc)).app pa
      have hnat2 : ((r i).app ⟨op T'''⟩).toFunctor.obj pakl ≅
          restrict(Z, l, ((r i).app ⟨op T''⟩).toFunctor.obj pak) :=
        (Cat.Hom.toNatIso ((r i).naturality l.op.toLoc)).app pak
      haveI := hchartIso.isClosedUnderIsomorphisms ⟨op T'''⟩
      have hchart2 : (chartImage D).prop ⟨op T'''⟩
          (((r i).app ⟨op T'''⟩).toFunctor.obj pakl) :=
        ((chartImage D).prop ⟨op T'''⟩).prop_of_iso
          (hnat2 ≪≫ (Z.toSchPseudofunctor.map l.op.toLoc).toFunctor.mapIso
            hnat1).symm hchart
      exact key1 _ hchart2
  have hzaP : P.prop ⟨op (R.X a)⟩ za := by
    apply hPcontains
    refine (ObjectProperty.prop_iSup_iff _ _).mpr ⟨i, ?_⟩
    rw [saturatedImage_prop_iff]
    exact ⟨⟨pa, hpa⟩, ⟨Iso.refl _⟩⟩
  have hP3 : P.prop ⟨op T'⟩ (restrict(Z, g, za)) :=
    P.map_obj hzaP g.op.toLoc
  have hiso3 : (restrict(Z, g ≫ R.f a, z)) ≅ (restrict(Z, g, za)) :=
    (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp (R.f a).op.toLoc
      g.op.toLoc)).app z
  haveI := hPiso.isClosedUnderIsomorphisms ⟨op T'⟩
  exact (P.prop ⟨op T'⟩).prop_of_iso hiso3.symm hP3

end HodgeAtoms.IntrinsicConeDescent
