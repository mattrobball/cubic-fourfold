module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.OrderOfElement
import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.quasi_compact_toYoneda_id
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_point_aut_card_eq

/-!
# Stabilizer order at a generic field point of an étale chart

For an integral, separated, finite-type Deligne–Mumford stack `X` over a base scheme `B`
whose closed substack `hX.W` contains every object of `X`, and a nonempty integral étale
scheme chart `t : U ⟶ X`, every automorphism of `t(x)` at a field-valued point
`x = Spec η ≫ fromSpecFunctionField U : Spec L ⟶ U` over the generic point of `U` has
order dividing `genericStabilizerOrder X hX`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- At a field-valued point factoring through the generic point of a nonempty integral étale
chart `t : U ⟶ X` of an integral Deligne–Mumford stack `X`, every automorphism has order
dividing `genericStabilizerOrder X hX`. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.generic_chart_point_aut_pow_eq_one"]
theorem genericChartPoint_aut_pow_eq_one {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X)
    (hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      hX.W.objects.prop T x)
    {U : Scheme.{u}} [AlgebraicGeometry.IsIntegral U] [Nonempty U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    {L : Type u} [Field L] (η : U.functionField →+* L)
    (g : Aut ((t.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
      (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom η) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U))))) :
    g ^ IntegralSubstack.genericStabilizerOrder X hX = 1 := by
  classical
  let x : Spec (CommRingCat.of L) ⟶ U :=
    Spec.map (CommRingCat.ofHom η) ≫
      TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U
  let Ω : Type u := AlgebraicClosure L
  let incl : L →+* Ω := algebraMap L Ω
  let ψ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L) :=
    Spec.map (CommRingCat.ofHom incl)
  let Uobj : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj U, t, ht⟩
  have hW : IsAlgebraicSpace (chartFibrePresheaf Uobj Uobj) :=
    chartFibrePresheaf_isAlgebraicSpace X.X hX.isDeligneMumford Uobj Uobj
  obtain ⟨P_U, P_a, hP_a⟩ := hW.exists_etaleAtlas
  let π : EtalePresentation (chartFibrePresheaf Uobj Uobj) := ⟨P_U, P_a, hP_a⟩
  have hinjF : Function.Injective ((chartFibrePresheaf Uobj Uobj).map ψ.op) :=
    HodgeAtoms.Stack.StacksBridge.injective_map_specMap_of_isAlgebraicSpace hW π incl
  let xL : (schemeStack U).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of L))⟩ :=
    ULift.up (Discrete.mk x)
  let xΩRaw : (schemeStack U).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of Ω))⟩ :=
    ((schemeStack U).toSchPseudofunctor.map ψ.op.toLoc).toFunctor.obj xL
  let ηψ : (t.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj xΩRaw ≅
      (X.X.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.obj
        ((t.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj xL) :=
    (Cat.Hom.toNatIso (t.naturality ψ.op.toLoc)).app xL
  let φ : Aut ((t.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj xL) →*
      Aut ((t.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj xΩRaw) :=
    { toFun := fun e =>
        Aut.of (ηψ ≪≫ (X.X.toSchPseudofunctor.map ψ.op.toLoc).toFunctor.mapIso e.asIso ≪≫
          ηψ.symm)
      map_one' := by
        apply Aut.ext
        apply Iso.ext
        simp
      map_mul' := fun e₁ e₂ => by
        apply Aut.ext
        apply Iso.ext
        simp [Aut.mul_asIso] }
  have hinjφ : Function.Injective φ := by
    intro e₁ e₂ he
    let p₁ : (chartFibrePresheaf Uobj Uobj).obj (op (Spec (CommRingCat.of L))) :=
      ⟨Discrete.mk x, Discrete.mk x, e₁.asIso⟩
    let p₂ : (chartFibrePresheaf Uobj Uobj).obj (op (Spec (CommRingCat.of L))) :=
      ⟨Discrete.mk x, Discrete.mk x, e₂.asIso⟩
    have hmap_eq : (chartFibrePresheaf Uobj Uobj).map ψ.op p₁ =
        (chartFibrePresheaf Uobj Uobj).map ψ.op p₂ := by
      refine categoricalPullback_small_eq_of_hom
        (c := (chartFibrePresheaf Uobj Uobj).map ψ.op p₁)
        (d := (chartFibrePresheaf Uobj Uobj).map ψ.op p₂) ⟨𝟙 _, 𝟙 _, ?_⟩
      have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} t t ψ.op
        (⟨ULift.up p₁.fst, ULift.up p₁.snd, p₁.iso⟩ :
          Limits.CategoricalPullback (t.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor
            (t.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor)
      have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} t t ψ.op
        (⟨ULift.up p₂.fst, ULift.up p₂.snd, p₂.iso⟩ :
          Limits.CategoricalPullback (t.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor
            (t.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor)
      have hiso1 : ((chartFibrePresheaf Uobj Uobj).map ψ.op p₁).iso.hom = (φ e₁).asIso.hom :=
        h1
      have hiso2 : ((chartFibrePresheaf Uobj Uobj).map ψ.op p₂).iso.hom = (φ e₂).asIso.hom :=
        h2
      rw [hiso1, hiso2, he]
      erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    have hp : p₁ = p₂ := hinjF hmap_eq
    have hiso : p₁.iso ≍ p₂.iso := by rw [hp]
    exact Aut.ext (eq_of_heq hiso)
  have hxΩ : xΩRaw = ULift.up (Discrete.mk (ψ ≫ x)) := by
    apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
      (P := yoneda.obj U) (op (Spec (CommRingCat.of Ω)))).injective
    exact (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
      (P := yoneda.obj U) ψ.op.toLoc xL).trans (by
        show (yoneda.obj U).map ψ.op x = ψ ≫ x
        rfl)
  let t' : StackInGroupoids.Hom (schemeStack U) hX.W.toStack :=
    hX.W.lift t (fun T z => hall T _)
  have ht' : IsRepresentableWith (HoldsViaSome @Etale) t' := by
    refine ⟨ht.1, fun T => hX.W.toStack.isGroupoid T, fun T a => ?_⟩
    let _ : (hX.W.objects : X.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
      hX.W.isClosedUnderMapObj
    let ι := CategoryTheory.Pseudofunctor.ObjectProperty.ι hX.W.objects
    let aX : (schemeStack T).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.vcomp a ι
    obtain ⟨R, hR⟩ := ht.2.2 T aX
    let E : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback (t.app ⟨b⟩).toFunctor (aX.app ⟨b⟩).toFunctor ⥤
          Limits.CategoricalPullback (t'.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor :=
      fun b =>
        { obj := fun p =>
            ⟨p.fst, p.snd,
              { hom := ObjectProperty.homMk p.iso.hom
                inv := ObjectProperty.homMk p.iso.inv
                hom_inv_id := by apply ObjectProperty.hom_ext; exact p.iso.hom_inv_id
                inv_hom_id := by apply ObjectProperty.hom_ext; exact p.iso.inv_hom_id }⟩
          map := fun f => ⟨f.fst, f.snd, by apply ObjectProperty.hom_ext; exact f.w⟩
          map_id := fun _ => by ext <;> rfl
          map_comp := fun _ _ => by ext <;> rfl }
    let Einv : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback (t'.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor ⥤
          Limits.CategoricalPullback (t.app ⟨b⟩).toFunctor (aX.app ⟨b⟩).toFunctor :=
      fun b =>
        { obj := fun p =>
            ⟨p.fst, p.snd,
              { hom := p.iso.hom.hom
                inv := p.iso.inv.hom
                hom_inv_id := congrArg (fun m => m.hom) p.iso.hom_inv_id
                inv_hom_id := congrArg (fun m => m.hom) p.iso.inv_hom_id }⟩
          map := fun f => ⟨f.fst, f.snd, congrArg (fun m => m.hom) f.w⟩
          map_id := fun _ => by ext <;> rfl
          map_comp := fun _ _ => by ext <;> rfl }
    let Eequiv : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback (t.app ⟨b⟩).toFunctor (aX.app ⟨b⟩).toFunctor ≌
          Limits.CategoricalPullback (t'.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor := fun b =>
      CategoryTheory.Equivalence.mk (E b) (Einv b)
        (NatIso.ofComponents (fun p =>
          { hom := ⟨𝟙 _, 𝟙 _, by
              erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]
              rfl⟩
            inv := ⟨𝟙 _, 𝟙 _, by
              erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]
              rfl⟩
            hom_inv_id := by ext <;> exact Category.id_comp _
            inv_hom_id := by ext <;> exact Category.id_comp _ })
          (fun _ => by ext <;> exact (Category.comp_id _).trans (Category.id_comp _).symm))
        (NatIso.ofComponents (fun p =>
          { hom := ⟨𝟙 _, 𝟙 _, by
              apply ObjectProperty.hom_ext
              erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]
              rfl⟩
            inv := ⟨𝟙 _, 𝟙 _, by
              apply ObjectProperty.hom_ext
              erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]
              rfl⟩
            hom_inv_id := by ext <;> exact Category.id_comp _
            inv_hom_id := by ext <;> exact Category.id_comp _ })
          (fun _ => by ext <;> exact (Category.comp_id _).trans (Category.id_comp _).symm))
    have ha_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
        (s : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩),
        (aX.naturality u.toLoc).inv.toNatTrans.app s =
          ((a.naturality u.toLoc).inv.toNatTrans.app s).hom := by
      intro b b' u s
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
      erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.id_comp]
      rfl
    have hEnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t aX u ⋙ E b' ≅
          E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t' a u := fun {b b'} u =>
      NatIso.ofComponents (fun p =>
        have hiso_eq :
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t' a u).obj ((E b).obj p)).iso.hom.hom =
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t aX u).obj p).iso.hom := by
          have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} t aX u p
          have h2 := congrArg (fun m => m.hom)
            (twoFibreProduct_map_obj_iso_hom.{u, u + 1} t' a u ((E b).obj p))
          change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t' a u).obj
              ((E b).obj p)).iso.hom.hom =
            (t.naturality u.toLoc).hom.toNatTrans.app p.fst ≫
              (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map p.iso.hom ≫
                ((a.naturality u.toLoc).inv.toNatTrans.app p.snd).hom at h2
          rw [← ha_nat u p.snd] at h2
          exact h2.trans h1.symm
        { hom := ⟨𝟙 _, 𝟙 _, by
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]
            apply ObjectProperty.hom_ext
            exact hiso_eq⟩
          inv := ⟨𝟙 _, 𝟙 _, by
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]
            apply ObjectProperty.hom_ext
            exact hiso_eq.symm⟩
          hom_inv_id := by ext <;> exact Category.id_comp _
          inv_hom_id := by ext <;> exact Category.id_comp _ })
        (fun _ => by ext <;> exact (Category.comp_id _).trans (Category.id_comp _).symm)
    let R' : SpaceRep t' a :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ E b
        isEquivalence := fun b =>
          @Functor.isEquivalence_trans _ _ _ _ _ _ (R.equiv b) (E b)
            (R.isEquivalence b) (Eequiv b).isEquivalence_functor
        naturality := fun {b b'} u =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R.naturality u) (E b') ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv b) (hEnat u) ≪≫
            (Functor.associator _ _ _).symm }
    refine ⟨R', ?_⟩
    exact hR
  let w : hX.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of Ω))⟩ :=
    (t'.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
      (ULift.up (Discrete.mk (ψ ≫ x)))
  have hgenw :
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points hX.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology hX.W.toStack
      closure {StackPoints.ofObj w (IsLocalRing.closedPoint Ω)} = Set.univ := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points hX.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology hX.W.toStack
    have hpt1 : StackPoints.ofObj w (IsLocalRing.closedPoint Ω) =
        StackPoints.ofScheme t' ((ψ ≫ x) (IsLocalRing.closedPoint Ω)) :=
      StackPoints.ofObj_app_schemeMap t' (ψ ≫ x) (IsLocalRing.closedPoint Ω)
    have hpt2 : (ψ ≫ x) (IsLocalRing.closedPoint Ω) = genericPoint U := by
      have hval : ∀ p : Spec U.functionField,
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U p = genericPoint U := by
        intro p
        have hdense : Dense ({TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U p} :
            Set U) := by
          rw [dense_iff_inter_open]
          intro V hVopen hVne
          obtain ⟨v, hv⟩ := hVne
          have _ : Nonempty (⟨V, hVopen⟩ : U.Opens) := ⟨⟨v, hv⟩⟩
          have hpre := TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_preimage
            (X := U) (⟨V, hVopen⟩ : U.Opens)
          have hmem : p ∈ (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) ⁻¹ᵁ
              (⟨V, hVopen⟩ : U.Opens) := by
            rw [hpre]
            exact trivial
          exact ⟨_, hmem, Set.mem_singleton _⟩
        exact ((genericPoint_spec U).eq hdense.closure_eq).symm
      exact hval ((ψ ≫ Spec.map (CommRingCat.ofHom η)) (IsLocalRing.closedPoint Ω))
    rw [hpt1, hpt2]
    have hopen : IsOpenMap (StackPoints.ofScheme t') := etaleChart_isOpenMap t' ht'
    have hcont : Continuous (StackPoints.ofScheme t') := by
      rw [continuous_def]
      intro s hs
      exact (StackPoints.isOpen_iff_ofScheme.1 hs) U t'
    have _ : IrreducibleSpace (dmFiniteTypeProperStacks.points hX.W.toStack) := hX.irreducible
    rw [Set.eq_univ_iff_forall]
    intro z
    rw [mem_closure_iff]
    intro V hV hzV
    have hrange_open : IsOpen (Set.range (StackPoints.ofScheme t')) := hopen.isOpen_range
    have hrange_ne : (Set.range (StackPoints.ofScheme t')).Nonempty := Set.range_nonempty _
    have hne1 : ((Set.univ : Set (dmFiniteTypeProperStacks.points hX.W.toStack)) ∩ V).Nonempty :=
      ⟨z, Set.mem_univ z, hzV⟩
    have hne2 : ((Set.univ : Set (dmFiniteTypeProperStacks.points hX.W.toStack)) ∩
        Set.range (StackPoints.ofScheme t')).Nonempty := by
      obtain ⟨y, hy⟩ := hrange_ne
      exact ⟨y, Set.mem_univ y, hy⟩
    obtain ⟨_, _, hyV, u, rfl⟩ :=
      (IrreducibleSpace.isIrreducible_univ
        (dmFiniteTypeProperStacks.points hX.W.toStack)).isPreirreducible
        V (Set.range (StackPoints.ofScheme t')) hV hrange_open hne1 hne2
    have hpre_open : IsOpen ((StackPoints.ofScheme t') ⁻¹' V) := hcont.isOpen_preimage V hV
    have hgen_mem : genericPoint U ∈ (StackPoints.ofScheme t') ⁻¹' V :=
      (genericPoint_spec U).mem_open_set_iff hpre_open |>.2 ⟨u, Set.mem_univ u, hyV⟩
    exact ⟨StackPoints.ofScheme t' (genericPoint U), hgen_mem, Set.mem_singleton _⟩
  obtain ⟨_, hcard⟩ := genericPoint_aut_card_eq hX Ω w hgenw
  let wX := (t.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
    (ULift.up (Discrete.mk (ψ ≫ x)))
  let eW : Aut wX ≃* Aut w :=
    { toFun := fun e =>
        Aut.of
          { hom := ObjectProperty.homMk e.asIso.hom
            inv := ObjectProperty.homMk e.asIso.inv
            hom_inv_id := by apply ObjectProperty.hom_ext; exact e.asIso.hom_inv_id
            inv_hom_id := by apply ObjectProperty.hom_ext; exact e.asIso.inv_hom_id }
      invFun := fun e =>
        Aut.of
          { hom := e.asIso.hom.hom
            inv := e.asIso.inv.hom
            hom_inv_id := congrArg (fun m => m.hom) e.asIso.hom_inv_id
            inv_hom_id := congrArg (fun m => m.hom) e.asIso.inv_hom_id }
      left_inv := fun e => by apply Aut.ext; apply Iso.ext; rfl
      right_inv := fun e => by apply Aut.ext; apply Iso.ext; apply ObjectProperty.hom_ext; rfl
      map_mul' := fun e₁ e₂ => by
        apply Aut.ext; apply Iso.ext; apply ObjectProperty.hom_ext
        simp only [Aut.mul_asIso]
        rfl }
  let eqObj : (t.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj xΩRaw ≅ wX :=
    eqToIso (congrArg (t.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj hxΩ)
  let eRaw : Aut ((t.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj xΩRaw) ≃* Aut wX :=
    { toFun := fun e => Aut.of (eqObj.symm ≪≫ e.asIso ≪≫ eqObj)
      invFun := fun e => Aut.of (eqObj ≪≫ e.asIso ≪≫ eqObj.symm)
      left_inv := fun e => by apply Aut.ext; apply Iso.ext; simp
      right_inv := fun e => by apply Aut.ext; apply Iso.ext; simp
      map_mul' := fun e₁ e₂ => by apply Aut.ext; apply Iso.ext; simp [Aut.mul_asIso] }
  have hpowW : (eW (eRaw (φ g))) ^ IntegralSubstack.genericStabilizerOrder X hX = 1 := by
    rw [← hcard]
    exact pow_card_eq_one'
  have hpowRaw : (φ g) ^ IntegralSubstack.genericStabilizerOrder X hX = 1 := by
    apply eRaw.injective
    apply eW.injective
    rw [map_pow, map_pow, map_one, map_one]
    exact hpowW
  apply hinjφ
  rw [map_pow, map_one]
  exact hpowRaw

end HodgeAtoms.Stack
