module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.basis_cycle
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.exists_postcomp_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.map_ofObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_functor_iso_of_vcomp_incl_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_exists_of_source_equiv
import HodgeAtoms.Nodes.«def».stack_layer.grpdIso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


attribute [local instance] CategoryTheory.uliftCategory

/-- Ported from the private `pullIntegralSubstack` in
`equiv_integral_substacks_and_fiber_degree` (same proof, following it), made
public here: transporting an integral closed substack along a quasi-inverse
pair of morphisms of stacks. -/
theorem pullIntegralSubstack_of_modifications {K : Type u} [Field K]
    {S₁ S₂ : StackOver (Spec (CommRingCat.of K))}
    (hS₂_sep : dmFiniteTypeProperStacks.IsSeparatedStack S₂)
    (hS₂_ft : dmFiniteTypeProperStacks.IsFiniteTypeStack S₂)
    (hS₂_dm : IsDeligneMumford S₂.X)
    (F : StackOver.Hom S₁ S₂) (G : StackOver.Hom S₂ S₁)
    (ηFG : Pseudofunctor.StrongTrans.Modification
      (F.left.vcomp G.left) (Pseudofunctor.StrongTrans.id _))
    (ηGF : Pseudofunctor.StrongTrans.Modification
      (G.left.vcomp F.left) (Pseudofunctor.StrongTrans.id _))
    (D₁ : IntegralClosedSubstack S₁) :
    ∃ D₂ : IntegralClosedSubstack S₂,
      D₂.dimension = D₁.dimension ∧
      ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (s : S₂.X.toSchPseudofunctor.obj T),
        D₂.W.objects.prop T s ↔ D₁.W.objects.prop T ((G.left.app T).toFunctor.obj s) := by
  classical
  let P₁ : S₁.X.toSchPseudofunctor.ObjectProperty := D₁.W.objects
  have hP₁_iso : P₁.IsClosedUnderIsomorphisms := D₁.W.isClosedUnderIsomorphisms
  have hP₁_res : P₁.IsClosedUnderMapObj := D₁.W.isClosedUnderMapObj
  have hP₁_stack : P₁.fullsubcategory.IsStack Scheme.fppfTopology :=
    D₁.W.isStack
  have hP₁_cl : IsClosedImmersion (X := D₁.W.toStack) (Y := S₁.X) P₁.ι :=
    D₁.W.isClosedImmersion
  let P₂ : S₂.X.toSchPseudofunctor.ObjectProperty :=
    ⟨fun T s => D₁.W.objects.prop T ((G.left.app T).toFunctor.obj s)⟩
  have hP₂_iso : P₂.IsClosedUnderIsomorphisms :=
    ⟨fun T => ⟨fun {x y} e hx =>
      @ObjectProperty.prop_of_iso _ _ (P₁.prop T) (hP₁_iso.isClosedUnderIsomorphisms T) _ _
        ((G.left.app T).toFunctor.mapIso e) hx⟩⟩
  have hP₂_res : P₂.IsClosedUnderMapObj :=
    ⟨fun {T S x} hx g =>
      @ObjectProperty.prop_of_iso _ _ (P₁.prop S) (hP₁_iso.isClosedUnderIsomorphisms S) _ _
        ((Cat.Hom.toNatIso (G.left.naturality g)).symm.app x) (hP₁_res.map_obj hx g)⟩
  have hP₂_stack : P₂.fullsubcategory.IsStack Scheme.fppfTopology := by
    have hLoc₁ := (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff
      Scheme.fppfTopology (fun T => S₁.X.isGroupoid T.unop) P₁).1 hP₁_stack
    refine (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff
      Scheme.fppfTopology (fun T => S₂.X.isGroupoid T.unop) P₂).2 ?_
    intro T x R hR hlocal
    apply hLoc₁ ((G.left.app ⟨op T⟩).toFunctor.obj x) R hR
    intro S g hg
    exact @ObjectProperty.prop_of_iso _ _ (P₁.prop ⟨op S⟩)
      (hP₁_iso.isClosedUnderIsomorphisms ⟨op S⟩) _ _
      ((Cat.Hom.toNatIso (G.left.naturality g.op.toLoc)).app x) (hlocal g hg)
  let C₂Stack : StackInGroupoids.{u} :=
    ⟨P₂.fullsubcategory, objectProperty_fullsubcategory_isGroupoid S₂.X P₂, hP₂_stack⟩
  let F_C : StackInGroupoids.Hom D₁.W.toStack C₂Stack :=
    { app := fun T =>
        ({ obj := fun x =>
            ⟨(F.left.app T).toFunctor.obj x.obj, by
              exact @ObjectProperty.prop_of_iso _ _ (P₁.prop T)
                (hP₁_iso.isClosedUnderIsomorphisms T) _ _
                (@grpdIso _ _ ((S₁.X).isGroupoid (T.as).unop) _ _ ((ηFG.app T).toNatTrans.app x.obj)).symm x.property⟩
           map := fun {x y} k => ⟨(F.left.app T).toFunctor.map k.hom⟩
           map_id := fun x => by apply InducedCategory.hom_ext; exact (F.left.app T).toFunctor.map_id x.obj
           map_comp := fun k l => by apply InducedCategory.hom_ext; exact (F.left.app T).toFunctor.map_comp k.hom l.hom } :
          D₁.W.toStack.toSchPseudofunctor.obj T ⥤ C₂Stack.toSchPseudofunctor.obj T).toCatHom
      naturality := fun {a b} u => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x =>
          { hom := ⟨(F.left.naturality u).hom.toNatTrans.app x.obj⟩
            inv := ⟨(F.left.naturality u).inv.toNatTrans.app x.obj⟩
            hom_inv_id := by apply InducedCategory.hom_ext; exact congrArg (fun α => α.toNatTrans.app x.obj) (F.left.naturality u).hom_inv_id
            inv_hom_id := by apply InducedCategory.hom_ext; exact congrArg (fun α => α.toNatTrans.app x.obj) (F.left.naturality u).inv_hom_id })
        (fun {x y} k => by apply InducedCategory.hom_ext; exact (Cat.Hom.toNatIso (F.left.naturality u)).hom.naturality k.hom))
      naturality_naturality := fun {a b f g} η => by
        obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        ext x; apply InducedCategory.hom_ext; simp
      naturality_id := fun a => by
        ext x; apply InducedCategory.hom_ext
        exact congrArg (fun α => α.toNatTrans.app x.obj) (F.left.naturality_id a)
      naturality_comp := fun {a b c} u v => by
        ext x; apply InducedCategory.hom_ext
        exact congrArg (fun α => α.toNatTrans.app x.obj) (F.left.naturality_comp u v) }
  let G_C : StackInGroupoids.Hom C₂Stack D₁.W.toStack :=
    { app := fun T =>
        ({ obj := fun y => ⟨(G.left.app T).toFunctor.obj y.obj, y.property⟩
           map := fun {x y} k => ⟨(G.left.app T).toFunctor.map k.hom⟩
           map_id := fun x => by apply InducedCategory.hom_ext; exact (G.left.app T).toFunctor.map_id x.obj
           map_comp := fun k l => by apply InducedCategory.hom_ext; exact (G.left.app T).toFunctor.map_comp k.hom l.hom } :
          C₂Stack.toSchPseudofunctor.obj T ⥤ D₁.W.toStack.toSchPseudofunctor.obj T).toCatHom
      naturality := fun {a b} u => Cat.Hom.isoMk (NatIso.ofComponents
        (fun y =>
          { hom := ⟨(G.left.naturality u).hom.toNatTrans.app y.obj⟩
            inv := ⟨(G.left.naturality u).inv.toNatTrans.app y.obj⟩
            hom_inv_id := by apply InducedCategory.hom_ext; exact congrArg (fun α => α.toNatTrans.app y.obj) (G.left.naturality u).hom_inv_id
            inv_hom_id := by apply InducedCategory.hom_ext; exact congrArg (fun α => α.toNatTrans.app y.obj) (G.left.naturality u).inv_hom_id })
        (fun {x y} k => by apply InducedCategory.hom_ext; exact (Cat.Hom.toNatIso (G.left.naturality u)).hom.naturality k.hom))
      naturality_naturality := fun {a b f g} η => by
        obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        ext x; apply InducedCategory.hom_ext; simp
      naturality_id := fun a => by
        ext x; apply InducedCategory.hom_ext
        exact congrArg (fun α => α.toNatTrans.app x.obj) (G.left.naturality_id a)
      naturality_comp := fun {a b c} u v => by
        ext x; apply InducedCategory.hom_ext
        exact congrArg (fun α => α.toNatTrans.app x.obj) (G.left.naturality_comp u v) }
  let ηFC_GC : Pseudofunctor.StrongTrans.Modification
      (F_C.vcomp G_C) (Pseudofunctor.StrongTrans.id _) :=
    { app := fun T =>
        ({ app := fun x => ⟨(ηFG.app T).toNatTrans.app x.obj⟩
           naturality := fun {x y} k => by apply InducedCategory.hom_ext; exact (ηFG.app T).toNatTrans.naturality k.hom } :
          ((F_C.vcomp G_C).app T).toFunctor ⟶
            ((Pseudofunctor.StrongTrans.id D₁.W.toStack.toSchPseudofunctor).app T).toFunctor).toCatHom₂
      naturality := fun {a b} u => by
        ext x; apply InducedCategory.hom_ext
        have h1 := congrArg (fun α => α.toNatTrans.app x.obj) (ηFG.naturality u)
        change (ηFG.app b).toNatTrans.app _ ≫
            ((Pseudofunctor.StrongTrans.id S₁.X.toSchPseudofunctor).naturality u).hom.toNatTrans.app x.obj =
          ((F.left.vcomp G.left).naturality u).hom.toNatTrans.app x.obj ≫
            (S₁.X.toSchPseudofunctor.map u).toFunctor.map ((ηFG.app a).toNatTrans.app x.obj) at h1
        erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h1
        change (ηFG.app b).toNatTrans.app _ ≫
            (((Pseudofunctor.StrongTrans.id D₁.W.toStack.toSchPseudofunctor).naturality u).hom.toNatTrans.app x).hom =
          (((F_C.vcomp G_C).naturality u).hom.toNatTrans.app x).hom ≫
            (S₁.X.toSchPseudofunctor.map u).toFunctor.map ((ηFG.app a).toNatTrans.app x.obj)
        erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
        exact h1 }
  let ηGC_FC : Pseudofunctor.StrongTrans.Modification
      (G_C.vcomp F_C) (Pseudofunctor.StrongTrans.id _) :=
    { app := fun T =>
        ({ app := fun y => ⟨(ηGF.app T).toNatTrans.app y.obj⟩
           naturality := fun {x y} k => by apply InducedCategory.hom_ext; exact (ηGF.app T).toNatTrans.naturality k.hom } :
          ((G_C.vcomp F_C).app T).toFunctor ⟶
            ((Pseudofunctor.StrongTrans.id C₂Stack.toSchPseudofunctor).app T).toFunctor).toCatHom₂
      naturality := fun {a b} u => by
        ext y; apply InducedCategory.hom_ext
        have h1 := congrArg (fun α => α.toNatTrans.app y.obj) (ηGF.naturality u)
        change (ηGF.app b).toNatTrans.app _ ≫
            ((Pseudofunctor.StrongTrans.id S₂.X.toSchPseudofunctor).naturality u).hom.toNatTrans.app y.obj =
          ((G.left.vcomp F.left).naturality u).hom.toNatTrans.app y.obj ≫
            (S₂.X.toSchPseudofunctor.map u).toFunctor.map ((ηGF.app a).toNatTrans.app y.obj) at h1
        erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h1
        change (ηGF.app b).toNatTrans.app _ ≫
            (((Pseudofunctor.StrongTrans.id C₂Stack.toSchPseudofunctor).naturality u).hom.toNatTrans.app y).hom =
          (((G_C.vcomp F_C).naturality u).hom.toNatTrans.app y).hom ≫
            (S₂.X.toSchPseudofunctor.map u).toFunctor.map ((ηGF.app a).toNatTrans.app y.obj)
        erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
        exact h1 }
  have hP₂_cl : IsClosedImmersion (X := C₂Stack) (Y := S₂.X) P₂.ι := by
    refine ⟨C₂Stack.isGroupoid, S₂.X.isGroupoid, ?_⟩
    intro T t
    obtain ⟨R₁, hR₁⟩ := hP₁_cl.2.2 T (t.vcomp G.left)
    let p1 : StackInGroupoids.Hom D₁.W.toStack S₁.X := P₁.ι
    let F_st : StackInGroupoids.Hom S₁.X S₂.X := F.left
    let G_st : StackInGroupoids.Hom S₂.X S₁.X := G.left
    obtain ⟨R₁', hS, hR₁'_base⟩ := exists_postcompSpaceRep p1 F_st G_st ηFG ηGF t R₁
    let ηSq : Pseudofunctor.StrongTrans.Modification
        (F_C.vcomp P₂.ι) (p1.vcomp F_st) :=
      { app := fun T => ({ app := fun x => 𝟙 ((F.left.app T).toFunctor.obj x.obj)
                           naturality := fun {x y} k => by erw [Category.id_comp, Category.comp_id]; rfl } :
          ((F_C.vcomp P₂.ι).app T).toFunctor ⟶ ((p1.vcomp F_st).app T).toFunctor).toCatHom₂
        naturality := fun {a b} u => by
          ext x
          change 𝟙 _ ≫ ((p1.vcomp F_st).naturality u).hom.toNatTrans.app x =
            ((F_C.vcomp P₂.ι).naturality u).hom.toNatTrans.app x ≫
              (S₂.X.toSchPseudofunctor.map u).toFunctor.map (𝟙 _)
          erw [Category.id_comp, (S₂.X.toSchPseudofunctor.map u).toFunctor.map_id, Category.comp_id,
            Pseudofunctor.StrongTrans.comp_naturality_hom_app,
            Pseudofunctor.StrongTrans.comp_naturality_hom_app]
          have h1 : (P₂.ι.naturality u).hom.toNatTrans.app ((F_C.app a).toFunctor.obj x) = 𝟙 _ := rfl
          have h2 : (p1.naturality u).hom.toNatTrans.app x = 𝟙 _ := rfl
          erw [h1, h2, (F_st.app b).toFunctor.map_id, Category.id_comp, Category.comp_id]
          rfl }
    obtain ⟨R₂, e, he⟩ := SpaceRep.exists_of_sourceEquiv F_C G_C ηFC_GC ηGC_FC ηSq R₁'
    refine ⟨R₂, ?_⟩
    rw [he]
    haveI : (MorphismProperty.presheaf.{u} @AlgebraicGeometry.IsClosedImmersion).RespectsIso :=
      MorphismProperty.relative_respectsIso @AlgebraicGeometry.IsClosedImmersion
    refine (MorphismProperty.cancel_left_of_respectsIso
      (MorphismProperty.presheaf.{u} @AlgebraicGeometry.IsClosedImmersion) e.hom _).2 ?_
    cases R₁' with | mk sp isSp eqv isEq nat =>
    dsimp only at hS hR₁'_base
    subst hS
    change MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (SpaceRep.toBase _)
    rw [eq_of_heq hR₁'_base]
    exact hR₁
  let C₂ : ClosedSubstack S₂.X := ⟨P₂, hP₂_iso, hP₂_res, hP₂_stack, hP₂_cl⟩
  have hIrred₂ :
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points C₂.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology C₂.toStack
      IrreducibleSpace (dmFiniteTypeProperStacks.points C₂.toStack) := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points D₁.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology D₁.W.toStack
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points C₂.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology C₂.toStack
    have _ : IrreducibleSpace (dmFiniteTypeProperStacks.points D₁.W.toStack) := D₁.irreducible
    obtain ⟨fPt, hfPt_cont, hfPt_sch⟩ := points_map_continuous (Y := C₂.toStack) F_C
    have hSurj : Function.Surjective fPt := by
      refine Quot.ind fun a => ?_
      let gObj := (G_C.app ⟨op a.S⟩).toFunctor.obj a.x
      refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, gObj⟩, ?_⟩
      obtain ⟨L, hL, ⟨eL⟩⟩ := a.isSpecOfField
      let _ : Field L := hL.toField
      let ptS : a.S := eL.inv (IsLocalRing.closedPoint L)
      have hptS_eq : ∀ {Z : StackInGroupoids.{u}}
          (z : Z.toSchPseudofunctor.obj ⟨op a.S⟩),
          StackPoints.ofObj z ptS = Quot.mk _ ⟨a.S, a.isSpecOfField, z⟩ := by
        intro Z z
        apply Quot.sound
        refine ⟨Spec (a.S.residueField ptS),
          ⟨a.S.residueField ptS, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, a.S.fromSpecResidueField ptS, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId _)).app _
      rw [← hptS_eq gObj, points_map_ofObj F_C fPt hfPt_sch]
      rw [hptS_eq]
      apply Quot.sound
      let eObj : (F_C.app ⟨op a.S⟩).toFunctor.obj gObj ≅ a.x :=
        @grpdIso _ _ ((C₂.toStack).isGroupoid _) _ _ ((ηGC_FC.app ⟨op a.S⟩).toNatTrans.app a.x)
      refine ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (C₂.toStack.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso eObj
    have hNe : Nonempty (dmFiniteTypeProperStacks.points C₂.toStack) :=
      ⟨fPt (Classical.choice D₁.irreducible.toNonempty)⟩
    exact @IrreducibleSpace.mk _ _ ⟨by
      rw [← hSurj.range_eq, ← Set.image_univ]
      exact IsPreirreducible.image PreirreducibleSpace.isPreirreducible_univ
        fPt hfPt_cont.continuousOn⟩ hNe
  have hTransferAtlas : ∀ {A₁ A₂ : StackInGroupoids.{u}}
      (eA : StackInGroupoids.Hom A₁ A₂) (eA' : StackInGroupoids.Hom A₂ A₁)
      (ηAA' : Pseudofunctor.StrongTrans.Modification
        (eA.vcomp eA') (Pseudofunctor.StrongTrans.id _))
      (ηA'A : Pseudofunctor.StrongTrans.Modification
        (eA'.vcomp eA) (Pseudofunctor.StrongTrans.id _))
      {U : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) A₁)
      {P : BaseHomProperty.{u}},
      IsRepresentableWith P p → IsRepresentableWith P (p.vcomp eA) := by
    intro A₁ A₂ eA eA' ηAA' ηA'A U p P hp
    refine ⟨hp.1, A₂.isGroupoid, ?_⟩
    intro T t
    obtain ⟨R₁, hR₁⟩ := hp.2.2 T (t.vcomp eA')
    obtain ⟨R₂, hS, hB⟩ := exists_postcompSpaceRep p eA eA' ηAA' ηA'A t R₁
    refine ⟨R₂, ?_⟩
    cases R₂ with | mk sp isSp eqv isEq nat =>
    dsimp only at hS hB
    subst hS
    rw [eq_of_heq hB]
    exact hR₁
  have hAtlas₂ : ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) C₂.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p := by
    obtain ⟨U, p, hEt, hSurj⟩ := D₁.etaleAtlas_exists
    exact ⟨U, p.vcomp F_C,
      hTransferAtlas F_C G_C ηFC_GC ηGC_FC p hEt,
      hTransferAtlas F_C G_C ηFC_GC ηGC_FC p hSurj⟩
  have hRed₂ : ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) C₂.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p →
        IsRepresentableWith (HoldsViaSome @Surjective) p →
          IsReduced U := by
    intro U p hEt hSurj
    exact D₁.etaleAtlases_reduced U (p.vcomp G_C)
      (hTransferAtlas G_C F_C ηGC_FC ηFC_GC p hEt)
      (hTransferAtlas G_C F_C ηGC_FC ηFC_GC p hSurj)
  have hDim₂ : ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) C₂.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p →
        IsRepresentableWith (HoldsViaSome @Surjective) p →
          topologicalKrullDim U = D₁.dimension := by
    intro U p hEt hSurj
    exact D₁.dimension_eq_atlas U (p.vcomp G_C)
      (hTransferAtlas G_C F_C ηGC_FC ηFC_GC p hEt)
      (hTransferAtlas G_C F_C ηGC_FC ηFC_GC p hSurj)
  exact ⟨⟨hS₂_sep, hS₂_ft, hS₂_dm, C₂, hIrred₂, hAtlas₂, hRed₂, D₁.dimension, hDim₂⟩,
    rfl, fun T s => Iff.rfl⟩

/-- Fact (a) : for a fibrewise equivalence `e : X ⟶ Y` over a field with inverse
equivalence `ē` satisfying `ē ≫ e ≅ 𝟙`, and an integral closed substack `V` of `Y`
of dimension `m ≥ 0`, there is a unique inverse-image component `Z` of `V` along
`e`; moreover `Z` is the reduced image of `V` under `ē`: there is a proper morphism
`r : V ⟶ Z` with dense image on points whose composite with the inclusion of `Z`
is isomorphic to the inclusion of `V` followed by `ē`.

This is a missing lemma for `equiv_flat_pullback_basis_eq_pushforward_single`;
see its node. Proof: the other composite `e ≫ ē ≅ 𝟙` holds since right
inverses of a fibrewise equivalence are unique up to isomorphism, so
`pullIntegralSubstack_of_modifications` (ported above from the private
`pullIntegralSubstack` in `equiv_integral_substacks_and_fiber_degree`)
transports `V` along the quasi-inverse pair `(ē, e)` to an integral closed
substack `Z` of `X` of the same dimension whose objects over `T` are exactly
those sent by `e` into `V`: that is containment and maximality for an
inverse-image component, and uniqueness follows by antisymmetry. The
morphism `r : V ⟶ Z` is the lift of `ē` through `Z` objectwise by the same
characterization (using `ē ≫ e ≅ 𝟙`); it is proper since it is a fibrewise
equivalence (inverse the lift of `e`, via cancellation along inclusions),
commutes by
`ClosedSubstack.lift_comp_inclusion`, and has dense image since every field
point of `Z` is the `r`-image of its `e`-image in `V` up to the isomorphism
`e ≫ ē ≅ 𝟙`. -/
@[blueprint "equiv_inverse_image_component_unique"]
theorem exists_unique_inverseImageComponent_of_isEquivalence
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y) (heEquiv : e.left.IsFiberwiseEquiv)
    (ē : StackOver.Hom Y X) (hēEquiv : ē.left.IsFiberwiseEquiv)
    (hcomp : Nonempty (((show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        ē.left) ≫ (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        e.left)) ≅ 𝟙 Y.X.toSchPseudofunctor))
    (hēProper : IsProperMorphismDMStacks hY hX ē)
    (m : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat m : ℕ∞)) (hm : 0 ≤ m) :
    ∃ Z : IntegralClosedSubstack X,
      Z.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧
      IsInverseImageComponent e V Z ∧
      (∀ Z' : IntegralClosedSubstack X, IsInverseImageComponent e V Z' → Z' = Z) ∧
      ∃ r : StackOver.Hom (V.W.toStackOver Y) (Z.W.toStackOver X),
        IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties Y V)
          (closedSubstack_inherits_stack_properties X Z) r ∧
        Nonempty (((show V.W.toStack.toSchPseudofunctor ⟶ Z.W.toStack.toSchPseudofunctor from
            r.left) ≫
            (show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
              (Z.W.inclusionOver X).left)) ≅
          ((show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
              (V.W.inclusionOver Y).left) ≫
            (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from ē.left))) ∧
        @Dense (dmFiniteTypeProperStacks.points Z.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
          {y | ∃ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points Z.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
  classical
  -- The other composite: right inverses of `e` are unique up to isomorphism.
  have heApp : ∀ S : Scheme.{u}, (e.left.app (.mk (op S))).toFunctor.IsEquivalence :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp heEquiv
  haveI : ∀ a : LocallyDiscrete (Scheme.{u})ᵒᵖ, (e.left.app a).toFunctor.IsEquivalence := by
    intro a
    cases a with | mk b =>
    cases b with | op S => exact heApp S
  obtain ⟨E, hEhom⟩ : ∃ E : Bicategory.Equivalence X.X.toSchPseudofunctor
      Y.X.toSchPseudofunctor, E.hom = e.left :=
    ⟨e.left.equivalenceOfIsEquivalence,
      Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom (η := e.left)⟩
  have hcomp' : Nonempty (((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        e.left) ≫ (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        ē.left)) ≅ 𝟙 X.X.toSchPseudofunctor) := by
    have hēinv : (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        ē.left) ≅ E.inv := by
      calc (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from ē.left)
          ≅ (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
              ē.left) ≫ 𝟙 X.X.toSchPseudofunctor := ((CategoryTheory.Bicategory.rightUnitor (B := SchPseudofunctor.{u}) _)).symm
        _ ≅ (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
              ē.left) ≫ (E.hom ≫ E.inv) := Bicategory.whiskerLeftIso _ E.unit
        _ ≅ ((show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
              ē.left) ≫ (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
              e.left)) ≫ E.inv := by
            rw [hEhom]
            exact ((CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u}) _ _ _)).symm
        _ ≅ (𝟙 Y.X.toSchPseudofunctor) ≫ E.inv :=
            Bicategory.whiskerRightIso hcomp.some _
        _ ≅ E.inv := Bicategory.leftUnitor _
    refine ⟨?_⟩
    calc (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from e.left) ≫
          (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from ē.left)
        ≅ E.hom ≫ E.inv := by
          rw [hEhom]
          exact Bicategory.whiskerLeftIso _ hēinv
      _ ≅ 𝟙 X.X.toSchPseudofunctor := E.unit.symm
  have η1 : Pseudofunctor.StrongTrans.Modification (ē.left.vcomp e.left)
      (Pseudofunctor.StrongTrans.id _) := hcomp.some.hom.as
  have η2 : Pseudofunctor.StrongTrans.Modification (e.left.vcomp ē.left)
      (Pseudofunctor.StrongTrans.id _) := hcomp'.some.hom.as
  -- Transport `V` along `(ē, e)`.
  obtain ⟨Z, hZdim_eq, hZprop⟩ :=
    pullIntegralSubstack_of_modifications hX.2.1 hX.2.2 hX.1 ē e η1 η2 V
  have hcont : IsContainedInInverseImage e.left V.W Z.W :=
    (isContainedInInverseImage_iff e.left V.W Z.W).mpr fun T s hs =>
      (inverseImage_prop_iff e.left V.W.objects T s).mpr ((hZprop T s).mp hs)
  have hle_of_contained : ∀ Z' : IntegralClosedSubstack X,
      IsContainedInInverseImage e.left V.W Z'.W → Z'.W ≤ Z.W := by
    intro Z' hZ'
    apply ClosedSubstack.le_iff.mpr
    intro T s hs
    exact (hZprop T s).mpr (isContainedInInverseImage_apply hZ' T s hs)
  have hcompZ : IsInverseImageComponent e V Z :=
    ⟨hcont, fun Z' hZ' _ => hle_of_contained Z' hZ'⟩
  have integral_ext : ∀ (U₁ U₂ : IntegralClosedSubstack X), U₁.W = U₂.W → U₁ = U₂ := by
    intro U₁ U₂ hW
    cases U₁ with | mk s1 f1 d1 W1 i1 a1 r1 dim1 da1 =>
    cases U₂ with | mk s2 f2 d2 W2 i2 a2 r2 dim2 da2 =>
    dsimp at hW
    subst hW
    have hdim : dim1 = dim2 := by
      obtain ⟨A, p, hpE, hpS⟩ := a1
      exact (da1 A p hpE hpS).symm.trans (da2 A p hpE hpS)
    subst hdim
    rfl
  have huniq : ∀ Z' : IntegralClosedSubstack X,
      IsInverseImageComponent e V Z' → Z' = Z := by
    intro Z' hZ'
    have hle1 : Z'.W ≤ Z.W := hle_of_contained Z' hZ'.1
    have hle2 : Z.W ≤ Z'.W := hZ'.2 Z hcont hle1
    exact integral_ext Z' Z (le_antisymm hle1 hle2)
  -- The morphism `r : V ⟶ Z` is the lift of `ē`.
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : V.W.toStack.toSchPseudofunctor.obj T),
      Z.W.objects.prop T (((Pseudofunctor.StrongTrans.vcomp
        (V.W.inclusionOver Y).left ē.left).app T).toFunctor.obj w) := by
    intro T w
    apply (hZprop T _).mpr
    change V.W.objects.prop T ((e.left.app T).toFunctor.obj
      ((ē.left.app T).toFunctor.obj w.obj))
    have hiso : (e.left.app T).toFunctor.obj ((ē.left.app T).toFunctor.obj w.obj) ≅
        w.obj := by
      let m : ((ē.left.vcomp e.left).app T).toFunctor.obj w.obj ⟶ w.obj :=
        (hcomp.some.hom.as.app T).toNatTrans.app w.obj
      have hm := (Y.X.isGroupoid (T.as).unop).all_isIso m
      exact @asIso _ _ _ _ m hm
    haveI : (V.W.objects.prop T).IsClosedUnderIsomorphisms :=
      V.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    exact (V.W.objects.prop T).prop_of_iso hiso.symm w.property
  let r : StackOver.Hom (V.W.toStackOver Y) (Z.W.toStackOver X) :=
    V.W.liftOver Z.W ē hmem
  have hriso : Nonempty (((show V.W.toStack.toSchPseudofunctor ⟶
        Z.W.toStack.toSchPseudofunctor from r.left) ≫
        (show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (Z.W.inclusionOver X).left)) ≅
      ((show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left) ≫
        (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from ē.left))) :=
    ⟨eqToIso (Z.W.lift_comp_inclusion
      ((V.W.inclusionOver Y).left.vcomp ē.left) hmem)⟩
  -- Properness of `r` via the restricted inverse `s` over `e`: both are
  -- fibrewise equivalences, hence proper.
  have hs_mem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : Z.W.toStack.toSchPseudofunctor.obj T),
      V.W.objects.prop T (((Pseudofunctor.StrongTrans.vcomp
        (Z.W.inclusionOver X).left e.left).app T).toFunctor.obj z) :=
    fun T z => (hZprop T z.obj).mp z.property
  let s : StackOver.Hom (Z.W.toStackOver X) (V.W.toStackOver Y) :=
    Z.W.liftOver V.W e hs_mem
  have hsiso : Nonempty (((show Z.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from s.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left)) ≅
      ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (Z.W.inclusionOver X).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from e.left))) :=
    ⟨eqToIso (V.W.lift_comp_inclusion
      ((Z.W.inclusionOver X).left.vcomp e.left) hs_mem)⟩
  have hA1 : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((r.left.vcomp s.left).vcomp (V.W.inclusionOver Y).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp (V.W.inclusionOver Y).left)) := by
    letI : Category (Pseudofunctor.StrongTrans V.W.toStack.toSchPseudofunctor
        Y.X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    refine ⟨?_⟩
    exact (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        r.left s.left (V.W.inclusionOver Y).left) ≪≫
      (CategoryTheory.Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        r.left hsiso.some) ≪≫
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        r.left (Z.W.inclusionOver X).left e.left).symm ≪≫
      (CategoryTheory.Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        hriso.some e.left) ≪≫
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        (V.W.inclusionOver Y).left ē.left e.left) ≪≫
      (CategoryTheory.Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (V.W.inclusionOver Y).left hcomp.some) ≪≫
      (CategoryTheory.Bicategory.rightUnitor (B := SchPseudofunctor.{u})
        (V.W.inclusionOver Y).left) ≪≫
      (CategoryTheory.Bicategory.leftUnitor (B := SchPseudofunctor.{u})
        (V.W.inclusionOver Y).left).symm
  have hA2 : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((s.left.vcomp r.left).vcomp (Z.W.inclusionOver X).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp (Z.W.inclusionOver X).left)) := by
    letI : Category (Pseudofunctor.StrongTrans Z.W.toStack.toSchPseudofunctor
        X.X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    refine ⟨?_⟩
    exact (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        s.left r.left (Z.W.inclusionOver X).left) ≪≫
      (CategoryTheory.Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        s.left hriso.some) ≪≫
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        s.left (V.W.inclusionOver Y).left ē.left).symm ≪≫
      (CategoryTheory.Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        hsiso.some ē.left) ≪≫
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        (Z.W.inclusionOver X).left e.left ē.left) ≪≫
      (CategoryTheory.Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (Z.W.inclusionOver X).left hcomp'.some) ≪≫
      (CategoryTheory.Bicategory.rightUnitor (B := SchPseudofunctor.{u})
        (Z.W.inclusionOver X).left) ≪≫
      (CategoryTheory.Bicategory.leftUnitor (B := SchPseudofunctor.{u})
        (Z.W.inclusionOver X).left).symm
  have hrEquiv : r.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff r.left).mpr fun T => by
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso V.W hA1 T
      obtain ⟨η2⟩ := nonempty_functorIso_of_vcomp_incl_iso Z.W hA2 T
      exact Functor.IsEquivalence.mk' (s.left.app ⟨op T⟩).toFunctor η1.symm η2
  have hrproper : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties Y V)
      (closedSubstack_inherits_stack_properties X Z) r :=
    (equiv_isProper_flat_pureDimensionZero (closedSubstack_inherits_stack_properties Y V)
      (closedSubstack_inherits_stack_properties X Z) r hrEquiv).1
  have hdense : @Dense (dmFiniteTypeProperStacks.points Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      {y | ∃ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points Z.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField,
            (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_forall
    intro q
    apply subset_closure
    induction q using Quot.ind with
    | mk b =>
      refine ⟨⟨b.S, b.isSpecOfField, ⟨(e.left.app ⟨op b.S⟩).toFunctor.obj b.x.obj,
        (hZprop _ _).mp b.x.property⟩⟩, ?_⟩
      refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      have hisoX : b.x.obj ≅ (ē.left.app ⟨op b.S⟩).toFunctor.obj
          ((e.left.app ⟨op b.S⟩).toFunctor.obj b.x.obj) := by
        let m : ((e.left.vcomp ē.left).app ⟨op b.S⟩).toFunctor.obj b.x.obj ⟶ b.x.obj :=
          (hcomp'.some.hom.as.app ⟨op b.S⟩).toNatTrans.app b.x.obj
        have hm := (X.X.isGroupoid b.S).all_isIso m
        exact (@asIso _ _ _ _ m hm).symm
      have hisoZ : b.x ≅ (r.left.app ⟨op b.S⟩).toFunctor.obj
          (show V.W.toStack.toSchPseudofunctor.obj ⟨op b.S⟩ from
            ⟨(e.left.app ⟨op b.S⟩).toFunctor.obj b.x.obj,
              (hZprop _ _).mp b.x.property⟩) := by
        apply (Z.W.objects.prop ⟨op b.S⟩).fullyFaithfulι.preimageIso
        change b.x.obj ≅ (ē.left.app ⟨op b.S⟩).toFunctor.obj
          ((e.left.app ⟨op b.S⟩).toFunctor.obj b.x.obj)
        exact hisoX
      exact (Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app b.x ≪≫ hisoZ ≪≫
        ((Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app _).symm
  refine ⟨Z, ?_, hcompZ, huniq, r, hrproper, hriso, hdense⟩
  rw [hZdim_eq]
  exact hV

end HodgeAtoms.Stack
