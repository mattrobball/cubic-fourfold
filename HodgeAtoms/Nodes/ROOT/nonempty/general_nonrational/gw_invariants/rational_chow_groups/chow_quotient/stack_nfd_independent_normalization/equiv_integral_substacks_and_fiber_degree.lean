module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.exists_postcomp_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.map_ofObj
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import Hironaka.Scheme.Smooth.ExceptionalBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_exists_of_source_equiv
import HodgeAtoms.Nodes.«def».stack_layer.grpdIso

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open _root_.HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private theorem pullIntegralSubstack {K : Type u} [Field K]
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
          AlgebraicGeometry.IsReduced U := by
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

noncomputable abbrev restrictClosedSubstackHom {S₁ S₂ : StackInGroupoids.{u}}
    (F : StackInGroupoids.Hom S₁ S₂)
    (C₁ : ClosedSubstack S₁) (C₂ : ClosedSubstack S₂)
    (hMap : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : C₁.toStack.toSchPseudofunctor.obj T),
      C₂.objects.prop T ((F.app T).toFunctor.obj x.obj)) :
    StackInGroupoids.Hom C₁.toStack C₂.toStack :=
  letI : (C₁.objects : S₁.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    C₁.isClosedUnderMapObj
  C₂.lift (C₁.objects.ι.vcomp F) hMap

noncomputable def restrictClosedSubstackModId {S₁ S₂ : StackInGroupoids.{u}}
    (F : StackInGroupoids.Hom S₁ S₂) (G : StackInGroupoids.Hom S₂ S₁)
    (ηFG : Pseudofunctor.StrongTrans.Modification (F.vcomp G) (Pseudofunctor.StrongTrans.id _))
    (C₁ : ClosedSubstack S₁) (C₂ : ClosedSubstack S₂)
    (hF : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : C₁.toStack.toSchPseudofunctor.obj T),
      C₂.objects.prop T ((F.app T).toFunctor.obj x.obj))
    (hG : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : C₂.toStack.toSchPseudofunctor.obj T),
      C₁.objects.prop T ((G.app T).toFunctor.obj y.obj)) :
    Pseudofunctor.StrongTrans.Modification
      ((restrictClosedSubstackHom F C₁ C₂ hF).vcomp (restrictClosedSubstackHom G C₂ C₁ hG))
      (Pseudofunctor.StrongTrans.id _) :=
  letI : (C₁.objects : S₁.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    C₁.isClosedUnderMapObj
  letI : (C₂.objects : S₂.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    C₂.isClosedUnderMapObj
  let F_D := restrictClosedSubstackHom F C₁ C₂ hF
  let G_D := restrictClosedSubstackHom G C₂ C₁ hG
  let appFun (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((F_D.vcomp G_D).app T).toFunctor ⟶
        ((Pseudofunctor.StrongTrans.id C₁.toStack.toSchPseudofunctor).app T).toFunctor :=
    ((C₁.objects.prop T).fullyFaithfulι.whiskeringRight
      (C₁.toStack.toSchPseudofunctor.obj T)).preimage
      (Functor.whiskerLeft (C₁.objects.prop T).ι (ηFG.app T).toNatTrans)
  { app := fun T => (appFun T).toCatHom₂
    naturality := fun {a b} u => by
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply (C₁.objects.prop b).fullyFaithfulι.map_injective
      have happ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (z : C₁.toStack.toSchPseudofunctor.obj T),
          (C₁.objects.prop T).ι.map ((appFun T).app z) = (ηFG.app T).toNatTrans.app z.obj :=
        fun T z => congrArg (fun α => α.app z)
          (((C₁.objects.prop T).fullyFaithfulι.whiskeringRight
            (C₁.toStack.toSchPseudofunctor.obj T)).map_preimage
            (X := ((F_D.vcomp G_D).app T).toFunctor)
            (Y := ((Pseudofunctor.StrongTrans.id C₁.toStack.toSchPseudofunctor).app T).toFunctor)
            (Functor.whiskerLeft (C₁.objects.prop T).ι (ηFG.app T).toNatTrans))
      let φF : StackInGroupoids.Hom C₁.toStack S₂ := C₁.objects.ι.vcomp F
      let φG : StackInGroupoids.Hom C₂.toStack S₁ := C₂.objects.ι.vcomp G
      have hFIncl : F_D.vcomp C₂.objects.ι = φF := by
        change (C₂.lift φF hF).vcomp C₂.objects.ι = φF
        exact ClosedSubstack.lift_comp_inclusion C₂ φF hF
      have hGIncl : G_D.vcomp C₁.objects.ι = φG := by
        change (C₁.lift φG hG).vcomp C₁.objects.ι = φG
        exact ClosedSubstack.lift_comp_inclusion C₁ φG hG
      have hFNat : (C₂.objects.prop b).ι.map ((F_D.naturality u).hom.toNatTrans.app x) =
          (F.naturality u).hom.toNatTrans.app x.obj := by
        have h' : ∀ {ψ₁ ψ₂ : StackInGroupoids.Hom C₁.toStack S₂} (_ : ψ₁ = ψ₂),
            HEq ((ψ₁.naturality u).hom.toNatTrans.app x) ((ψ₂.naturality u).hom.toNatTrans.app x) := by
          rintro ψ₁ _ rfl; rfl
        have h : ((F_D.vcomp C₂.objects.ι).naturality u).hom.toNatTrans.app x =
            (φF.naturality u).hom.toNatTrans.app x :=
          eq_of_heq (h' hFIncl)
        have hL : ((F_D.vcomp C₂.objects.ι).naturality u).hom.toNatTrans.app x =
            (C₂.objects.prop b).ι.map ((F_D.naturality u).hom.toNatTrans.app x) ≫
              (C₂.objects.ι.naturality u).hom.toNatTrans.app ((F_D.app a).toFunctor.obj x) :=
          Pseudofunctor.StrongTrans.comp_naturality_hom_app F_D C₂.objects.ι u x
        have hR : (φF.naturality u).hom.toNatTrans.app x =
            (F.app b).toFunctor.map ((C₁.objects.ι.naturality u).hom.toNatTrans.app x) ≫
              (F.naturality u).hom.toNatTrans.app x.obj :=
          Pseudofunctor.StrongTrans.comp_naturality_hom_app C₁.objects.ι F u x
        rw [hL, hR] at h
        have hι₂ : (C₂.objects.ι.naturality u).hom.toNatTrans.app ((F_D.app a).toFunctor.obj x) =
            𝟙 _ := rfl
        have hι₁ : (C₁.objects.ι.naturality u).hom.toNatTrans.app x = 𝟙 _ := rfl
        rw [hι₂, hι₁] at h
        erw [(F.app b).toFunctor.map_id, Category.comp_id, Category.id_comp] at h
        exact h
      have hGNat : (C₁.objects.prop b).ι.map
            ((G_D.naturality u).hom.toNatTrans.app ((F_D.app a).toFunctor.obj x)) =
          (G.naturality u).hom.toNatTrans.app ((F.app a).toFunctor.obj x.obj) := by
        have h' : ∀ {ψ₁ ψ₂ : StackInGroupoids.Hom C₂.toStack S₁} (_ : ψ₁ = ψ₂),
            HEq ((ψ₁.naturality u).hom.toNatTrans.app ((F_D.app a).toFunctor.obj x))
              ((ψ₂.naturality u).hom.toNatTrans.app ((F_D.app a).toFunctor.obj x)) := by
          rintro ψ₁ _ rfl; rfl
        have h : ((G_D.vcomp C₁.objects.ι).naturality u).hom.toNatTrans.app ((F_D.app a).toFunctor.obj x) =
            (φG.naturality u).hom.toNatTrans.app ((F_D.app a).toFunctor.obj x) :=
          eq_of_heq (h' hGIncl)
        have hL : ((G_D.vcomp C₁.objects.ι).naturality u).hom.toNatTrans.app ((F_D.app a).toFunctor.obj x) =
            (C₁.objects.prop b).ι.map ((G_D.naturality u).hom.toNatTrans.app ((F_D.app a).toFunctor.obj x)) ≫
              (C₁.objects.ι.naturality u).hom.toNatTrans.app
                ((G_D.app a).toFunctor.obj ((F_D.app a).toFunctor.obj x)) :=
          Pseudofunctor.StrongTrans.comp_naturality_hom_app G_D C₁.objects.ι u ((F_D.app a).toFunctor.obj x)
        have hR : (φG.naturality u).hom.toNatTrans.app ((F_D.app a).toFunctor.obj x) =
            (G.app b).toFunctor.map ((C₂.objects.ι.naturality u).hom.toNatTrans.app ((F_D.app a).toFunctor.obj x)) ≫
              (G.naturality u).hom.toNatTrans.app ((F.app a).toFunctor.obj x.obj) :=
          Pseudofunctor.StrongTrans.comp_naturality_hom_app C₂.objects.ι G u ((F_D.app a).toFunctor.obj x)
        rw [hL, hR] at h
        have hι₁ : (C₁.objects.ι.naturality u).hom.toNatTrans.app
            ((G_D.app a).toFunctor.obj ((F_D.app a).toFunctor.obj x)) = 𝟙 _ := rfl
        have hι₂ : (C₂.objects.ι.naturality u).hom.toNatTrans.app ((F_D.app a).toFunctor.obj x) =
            𝟙 _ := rfl
        rw [hι₁, hι₂] at h
        erw [(G.app b).toFunctor.map_id, Category.comp_id, Category.id_comp] at h
        exact h
      have h1 := congrArg (fun α => α.toNatTrans.app x.obj) (ηFG.naturality u)
      have hFG : ((F.vcomp G).naturality u).hom.toNatTrans.app x.obj =
          (G.app b).toFunctor.map ((F.naturality u).hom.toNatTrans.app x.obj) ≫
            (G.naturality u).hom.toNatTrans.app ((F.app a).toFunctor.obj x.obj) :=
        Pseudofunctor.StrongTrans.comp_naturality_hom_app F G u x.obj
      change (ηFG.app b).toNatTrans.app _ ≫
          ((Pseudofunctor.StrongTrans.id S₁.toSchPseudofunctor).naturality u).hom.toNatTrans.app x.obj =
        ((F.vcomp G).naturality u).hom.toNatTrans.app x.obj ≫
          (S₁.toSchPseudofunctor.map u).toFunctor.map ((ηFG.app a).toNatTrans.app x.obj) at h1
      rw [hFG] at h1
      have hL2 : (C₁.objects.prop b).ι.map
            (((Pseudofunctor.StrongTrans.id C₁.toStack.toSchPseudofunctor).naturality u).hom.toNatTrans.app x) =
          ((Pseudofunctor.StrongTrans.id S₁.toSchPseudofunctor).naturality u).hom.toNatTrans.app x.obj :=
        rfl
      have hR2 : (C₁.objects.prop b).ι.map
            ((C₁.toStack.toSchPseudofunctor.map u).toFunctor.map ((appFun a).app x)) =
          (S₁.toSchPseudofunctor.map u).toFunctor.map ((ηFG.app a).toNatTrans.app x.obj) := by
        change (S₁.toSchPseudofunctor.map u).toFunctor.map
            ((C₁.objects.prop a).ι.map ((appFun a).app x)) = _
        rw [happ a x]
        rfl
      have hR1 : (C₁.objects.prop b).ι.map (((F_D.vcomp G_D).naturality u).hom.toNatTrans.app x) =
          (G.app b).toFunctor.map ((F.naturality u).hom.toNatTrans.app x.obj) ≫
            (G.naturality u).hom.toNatTrans.app ((F.app a).toFunctor.obj x.obj) := by
        have hFDGD : ((F_D.vcomp G_D).naturality u).hom.toNatTrans.app x =
            (G_D.app b).toFunctor.map ((F_D.naturality u).hom.toNatTrans.app x) ≫
              (G_D.naturality u).hom.toNatTrans.app ((F_D.app a).toFunctor.obj x) :=
          Pseudofunctor.StrongTrans.comp_naturality_hom_app F_D G_D u x
        rw [hFDGD]
        change (G.app b).toFunctor.map
            ((C₂.objects.prop b).ι.map ((F_D.naturality u).hom.toNatTrans.app x)) ≫
          (C₁.objects.prop b).ι.map
            ((G_D.naturality u).hom.toNatTrans.app ((F_D.app a).toFunctor.obj x)) = _
        rw [hFNat, hGNat]
        rfl
      change (C₁.objects.prop b).ι.map
            ((appFun b).app ((C₁.toStack.toSchPseudofunctor.map u).toFunctor.obj x)) ≫
          (C₁.objects.prop b).ι.map
            (((Pseudofunctor.StrongTrans.id C₁.toStack.toSchPseudofunctor).naturality u).hom.toNatTrans.app x) =
        (C₁.objects.prop b).ι.map (((F_D.vcomp G_D).naturality u).hom.toNatTrans.app x) ≫
          (C₁.objects.prop b).ι.map
            ((C₁.toStack.toSchPseudofunctor.map u).toFunctor.map ((appFun a).app x))
      rw [happ b ((C₁.toStack.toSchPseudofunctor.map u).toFunctor.obj x), hL2, hR1, hR2]
      exact h1 }

private noncomputable def restrictClosedSubstackComm {B : Scheme.{u}}
    (X : StackOver B) (W : ClosedSubstack X.X)
    {S₁ S₂ : StackOver B}
    (ν₁ : StackOver.Hom S₁ (ClosedSubstack.toStackOver X W))
    (ν₂ : StackOver.Hom S₂ (ClosedSubstack.toStackOver X W))
    (Φ : StackOver.Hom S₁ S₂)
    (ηΦν : Pseudofunctor.StrongTrans.Modification (Φ.left.vcomp ν₂.left) ν₁.left)
    (C₁ : ClosedSubstack S₁.X) (C₂ : ClosedSubstack S₂.X)
    (hΦ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : C₁.toStack.toSchPseudofunctor.obj T),
      C₂.objects.prop T ((Φ.left.app T).toFunctor.obj x.obj)) :
    Pseudofunctor.StrongTrans.Modification
      ((restrictClosedSubstackHom Φ.left C₁ C₂ hΦ).vcomp
        ((ClosedSubstack.inclusionOver S₂ C₂).left.vcomp
          (ν₂.left.vcomp (ClosedSubstack.inclusionOver X W).left)))
      ((ClosedSubstack.inclusionOver S₁ C₁).left.vcomp
        (ν₁.left.vcomp (ClosedSubstack.inclusionOver X W).left)) := by
  let I₁ := (ClosedSubstack.inclusionOver S₁ C₁).left
  let I₂ := (ClosedSubstack.inclusionOver S₂ C₂).left
  let I_W := (ClosedSubstack.inclusionOver X W).left
  let Φ_D := restrictClosedSubstackHom Φ.left C₁ C₂ hΦ
  letI : (C₁.objects : S₁.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    C₁.isClosedUnderMapObj
  letI : (C₂.objects : S₂.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    C₂.isClosedUnderMapObj
  let φΦ : StackInGroupoids.Hom C₁.toStack S₂.X :=
    (Pseudofunctor.ObjectProperty.ι C₁.objects).vcomp Φ.left
  have hΦincl : Φ_D.vcomp I₂ = I₁.vcomp Φ.left := by
    change (C₂.lift φΦ hΦ).vcomp (Pseudofunctor.ObjectProperty.ι C₂.objects) = φΦ
    exact ClosedSubstack.lift_comp_inclusion C₂ φΦ hΦ
  letI : Category (StackInGroupoids.Hom C₁.toStack X.toOver.left) :=
    Pseudofunctor.StrongTrans.homCategory
  letI : Category (StackInGroupoids.Hom S₁.toOver.left
      (ClosedSubstack.toStackOver X W).toOver.left) :=
    Pseudofunctor.StrongTrans.homCategory
  let eSource : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (Φ_D.vcomp (I₂.vcomp (ν₂.left.vcomp I_W)))
        ((I₁.vcomp (Φ.left.vcomp ν₂.left)).vcomp I_W) :=
    (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
      Φ_D I₂ (ν₂.left.vcomp I_W)).symm ≪≫
      CategoryTheory.Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hΦincl)
        (ν₂.left.vcomp I_W) ≪≫
      CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        I₁ Φ.left (ν₂.left.vcomp I_W) ≪≫
      CategoryTheory.Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) I₁
        (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
          Φ.left ν₂.left I_W).symm ≪≫
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        I₁ (Φ.left.vcomp ν₂.left) I_W).symm
  let ηΦνHom : Pseudofunctor.StrongTrans.Hom (Φ.left.vcomp ν₂.left) ν₁.left :=
    ⟨ηΦν⟩
  let η := CategoryTheory.Bicategory.whiskerRight (B := SchPseudofunctor.{u})
    (CategoryTheory.Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) I₁ ηΦνHom) I_W
  exact (eSource.hom ≫ η ≫
    (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u}) I₁ ν₁.left I_W).hom).as

private theorem equiv_fiber_degree_eq {K F : Type u} [Field K] [Field F]
    (X : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack X)
    (ν₁ ν₂ : normalizationDatum X W)
    (Φ : StackOver.Hom ν₁.source ν₂.source)
    (Ψ : StackOver.Hom ν₂.source ν₁.source)
    (ηΦΨ : Pseudofunctor.StrongTrans.Modification
      (Φ.left.vcomp Ψ.left) (Pseudofunctor.StrongTrans.id _))
    (ηΨΦ : Pseudofunctor.StrongTrans.Modification
      (Ψ.left.vcomp Φ.left) (Pseudofunctor.StrongTrans.id _))
    (ηΦν : Pseudofunctor.StrongTrans.Modification
      (Φ.left.vcomp ν₂.nu.left) ν₁.nu.left)
    (ηΨν : Pseudofunctor.StrongTrans.Modification
      (Ψ.left.vcomp ν₁.nu.left) ν₂.nu.left)
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X)
    (D₁ : IntegralClosedSubstack ν₁.source) (D₂ : IntegralClosedSubstack ν₂.source)
    (hSpec : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (s : ν₂.source.X.toSchPseudofunctor.obj T),
      D₂.W.objects.prop T s ↔ D₁.W.objects.prop T ((Ψ.left.app T).toFunctor.obj s)) :
    let p₁ : ν₁.source.toOver ⟶ X.toOver := ν₁.nu ≫ ClosedSubstack.inclusionOver X W.W
    let p₂ : ν₂.source.toOver ⟶ X.toOver := ν₂.nu ≫ ClosedSubstack.inclusionOver X W.W
    finitePointFiberDegree
      ((ClosedSubstack.inclusionOver ν₁.source D₁.W).left.vcomp p₁.left) r =
    finitePointFiberDegree
      ((ClosedSubstack.inclusionOver ν₂.source D₂.W).left.vcomp p₂.left) r := by
  classical
  dsimp only
  let hΦ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : D₁.W.toStack.toSchPseudofunctor.obj T),
      D₂.W.objects.prop T ((Φ.left.app T).toFunctor.obj x.obj) := fun T x =>
    (hSpec T ((Φ.left.app T).toFunctor.obj x.obj)).2 (by
      let P₁ : ν₁.source.X.toSchPseudofunctor.ObjectProperty := D₁.W.objects
      have hIso : (P₁.prop T).IsClosedUnderIsomorphisms :=
        D₁.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
      exact @ObjectProperty.prop_of_iso _ _ (P₁.prop T) hIso _ _
        (@grpdIso _ _ ((ν₁.source.X).isGroupoid (T.as).unop) _ _ ((ηΦΨ.app T).toNatTrans.app x.obj)).symm
        x.property)
  let hΨ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : D₂.W.toStack.toSchPseudofunctor.obj T),
      D₁.W.objects.prop T ((Ψ.left.app T).toFunctor.obj y.obj) := fun T y =>
    (hSpec T y.obj).1 y.property
  let Φ_D := restrictClosedSubstackHom Φ.left D₁.W D₂.W hΦ
  let Ψ_D := restrictClosedSubstackHom Ψ.left D₂.W D₁.W hΨ
  let ηΦΨ_D := restrictClosedSubstackModId Φ.left Ψ.left ηΦΨ D₁.W D₂.W hΦ hΨ
  let ηΨΦ_D := restrictClosedSubstackModId Ψ.left Φ.left ηΨΦ D₂.W D₁.W hΨ hΦ
  let ηComm_12 := restrictClosedSubstackComm X W.W ν₁.nu ν₂.nu Φ ηΦν D₁.W D₂.W hΦ
  let ηComm_21 := restrictClosedSubstackComm X W.W ν₂.nu ν₁.nu Ψ ηΨν D₂.W D₁.W hΨ
  let q₁ := (ClosedSubstack.inclusionOver ν₁.source D₁.W).left.vcomp
    (ν₁.nu.left.vcomp (ClosedSubstack.inclusionOver X W.W).left)
  let q₂ := (ClosedSubstack.inclusionOver ν₂.source D₂.W).left.vcomp
    (ν₂.nu.left.vcomp (ClosedSubstack.inclusionOver X W.W).left)
  change finitePointFiberDegree q₁ r = finitePointFiberDegree q₂ r
  unfold finitePointFiberDegree
  have hIff : (∃ (R : SpaceRep q₁ r) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) ↔
    (∃ (R : SpaceRep q₂ r) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) := by
    constructor
    · rintro ⟨R₁, T, eT, hfin⟩
      obtain ⟨R', e, he⟩ := SpaceRep.exists_of_sourceEquiv Φ_D Ψ_D ηΦΨ_D ηΨΦ_D ηComm_12 R₁
      refine ⟨R', T, eT ≪≫ e.symm, ?_⟩
      have hq : (eT ≪≫ e.symm).hom ≫ R'.toBase = eT.hom ≫ R₁.toBase := by
        rw [he]
        erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, e.inv_hom_id_assoc]
        rfl
      exact (congrArg (fun q => IsFinite (yoneda.preimage q)) hq).mpr hfin
    · rintro ⟨R₂, T, eT, hfin⟩
      obtain ⟨R', e, he⟩ := SpaceRep.exists_of_sourceEquiv Ψ_D Φ_D ηΨΦ_D ηΦΨ_D ηComm_21 R₂
      refine ⟨R', T, eT ≪≫ e.symm, ?_⟩
      have hq : (eT ≪≫ e.symm).hom ≫ R'.toBase = eT.hom ≫ R₂.toBase := by
        rw [he]
        erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, e.inv_hom_id_assoc]
        rfl
      exact (congrArg (fun q => IsFinite (yoneda.preimage q)) hq).mpr hfin
  split_ifs with h₁ h₂ h₃
  · let R₁ := h₁.choose
    let T₁ := h₁.choose_spec.choose
    let e₁ := h₁.choose_spec.choose_spec.choose
    let R₂ := h₂.choose
    let T₂ := h₂.choose_spec.choose
    let e₂ := h₂.choose_spec.choose_spec.choose
    have hfin₂ : IsFinite (yoneda.preimage (e₂.hom ≫ R₂.toBase)) :=
      h₂.choose_spec.choose_spec.choose_spec
    obtain ⟨R₁', e', he'⟩ := SpaceRep.exists_of_sourceEquiv Φ_D Ψ_D ηΦΨ_D ηΨΦ_D ηComm_12 R₁
    obtain ⟨isoR, hisoR⟩ := space_representation_iso_over_base R₁' R₂
    let isoY : yoneda.obj T₁ ≅ yoneda.obj T₂ :=
      e₁ ≪≫ e'.symm ≪≫ isoR ≪≫ e₂.symm
    let isoT : T₁ ≅ T₂ := yoneda.preimageIso isoY
    let g₁ : T₁ ⟶ Spec (CommRingCat.of F) := yoneda.preimage (e₁.hom ≫ R₁.toBase)
    let g₂ : T₂ ⟶ Spec (CommRingCat.of F) := yoneda.preimage (e₂.hom ≫ R₂.toBase)
    have hcomm : isoT.hom ≫ g₂ = g₁ := by
      apply yoneda.map_injective
      rw [CategoryTheory.Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage]
      have hisoT : yoneda.map isoT.hom = isoY.hom := yoneda.map_preimage isoY.hom
      rw [hisoT]
      dsimp only [isoY]
      erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
        Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hisoR]
      exact congrArg (e₁.hom ≫ ·) (by rw [he', e'.inv_hom_id_assoc]; rfl)
    have hFlat₂ : Flat g₂ := AlgebraicGeometry.flat_of_field g₂
    have hOverIso : Nonempty (Over.mk g₁ ≅ Over.mk g₂) :=
      ⟨Over.isoMk isoT hcomm⟩
    have : IsFinite (Over.mk g₂).hom := hfin₂
    have : Flat (Over.mk g₂).hom := hFlat₂
    exact congrFun (TauCeti.finrank_eq_of_nonempty_iso_over hOverIso) (IsLocalRing.closedPoint F)
  · exact absurd (hIff.1 h₁) h₂
  · exact absurd (hIff.2 h₃) h₁
  · rfl

/-- A stack equivalence `Φ : S₁ ≃ S₂` over `W` induces a bijection between the `k`-dimensional
integral closed substacks of `S₁` and those of `S₂` preserving `finitePointFiberDegree` over
every field-valued point `r : Spec F ⟶ X`. -/
@[blueprint "stack_nfd_independent_normalization.equiv_integral_substacks_and_fiber_degree"]
theorem equiv_integral_substacks_and_fiber_degree {K F : Type u} [Field K] [Field F]
    (X : StackOver (Spec (CommRingCat.of K)))
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack X)
    (ν₁ ν₂ : normalizationDatum X W)
    (Φ : StackOver.Hom ν₁.source ν₂.source)
    (Ψ : StackOver.Hom ν₂.source ν₁.source)
    (hΦΨ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.left.vcomp Ψ.left) (Pseudofunctor.StrongTrans.id _)))
    (hΨΦ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ.left.vcomp Φ.left) (Pseudofunctor.StrongTrans.id _)))
    (hΦν : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Φ.left.vcomp ν₂.nu.left) ν₁.nu.left))
    (hΨν : Nonempty (Pseudofunctor.StrongTrans.Modification
      (Ψ.left.vcomp ν₁.nu.left) ν₂.nu.left))
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X) :
    let p₁ : ν₁.source.toOver ⟶ X.toOver := ν₁.nu ≫ ClosedSubstack.inclusionOver X W.W
    let p₂ : ν₂.source.toOver ⟶ X.toOver := ν₂.nu ≫ ClosedSubstack.inclusionOver X W.W
    let Idx₁ := {D : IntegralClosedSubstack ν₁.source //
      D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k}
    let Idx₂ := {D : IntegralClosedSubstack ν₂.source //
      D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k}
    ∃ e : Idx₁ ≃ Idx₂,
      (∀ (D : Idx₁) (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (s : ν₂.source.X.toSchPseudofunctor.obj T),
        (e D).1.W.objects.prop T s ↔ D.1.W.objects.prop T ((Ψ.left.app T).toFunctor.obj s)) ∧
      (∀ D : Idx₁,
        finitePointFiberDegree
          ((ClosedSubstack.inclusionOver ν₁.source D.1.W).left.vcomp p₁.left) r =
        finitePointFiberDegree
          ((ClosedSubstack.inclusionOver ν₂.source (e D).1.W).left.vcomp p₂.left) r) := by
  classical
  dsimp only
  obtain ⟨ηΦΨ⟩ := hΦΨ
  obtain ⟨ηΨΦ⟩ := hΨΦ
  obtain ⟨ηΦν⟩ := hΦν
  obtain ⟨ηΨν⟩ := hΨν
  let Idx₁ := {D : IntegralClosedSubstack ν₁.source //
    D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k}
  let Idx₂ := {D : IntegralClosedSubstack ν₂.source //
    D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k}
  have hExt : ∀ {S : StackOver (Spec (CommRingCat.of K))}
      {D D' : {D : IntegralClosedSubstack S //
        D.dimension = ((Int.toNat k : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ k}},
      (∀ T s, D.1.W.objects.prop T s ↔ D'.1.W.objects.prop T s) → D = D' := by
    intro S ⟨D, hD⟩ ⟨D', hD'⟩ hiff
    apply Subtype.ext
    cases D with | mk s1 f1 dm1 W1 ir1 ea1 er1 dim1 de1 =>
    cases D' with | mk s2 f2 dm2 W2 ir2 ea2 er2 dim2 de2 =>
    have hW : W1 = W2 := by
      cases W1 with | mk o1 _ _ _ _ =>
      cases W2 with | mk o2 _ _ _ _ =>
      congr 1
      cases o1
      cases o2
      congr 1
      funext T s
      exact propext (hiff T s)
    have hdim : dim1 = dim2 := hD.1.trans hD'.1.symm
    subst hW hdim
    rfl
  let toFun : Idx₁ → Idx₂ := fun D =>
    let h := pullIntegralSubstack ν₂.sourceWhole.isSeparated ν₂.sourceWhole.isFiniteType
      ν₂.sourceWhole.isDeligneMumford Φ Ψ ηΦΨ ηΨΦ D.1
    ⟨h.choose, by rw [h.choose_spec.1]; exact D.2.1, hk⟩
  let invFun : Idx₂ → Idx₁ := fun D =>
    let h := pullIntegralSubstack ν₁.sourceWhole.isSeparated ν₁.sourceWhole.isFiniteType
      ν₁.sourceWhole.isDeligneMumford Ψ Φ ηΨΦ ηΦΨ D.1
    ⟨h.choose, by rw [h.choose_spec.1]; exact D.2.1, hk⟩
  have hToSpec : ∀ (D : Idx₁) (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (s : ν₂.source.X.toSchPseudofunctor.obj T),
      (toFun D).1.W.objects.prop T s ↔ D.1.W.objects.prop T ((Ψ.left.app T).toFunctor.obj s) :=
    fun D T s => (pullIntegralSubstack ν₂.sourceWhole.isSeparated ν₂.sourceWhole.isFiniteType
      ν₂.sourceWhole.isDeligneMumford Φ Ψ ηΦΨ ηΨΦ D.1).choose_spec.2 T s
  have hInvSpec : ∀ (D : Idx₂) (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (s : ν₁.source.X.toSchPseudofunctor.obj T),
      (invFun D).1.W.objects.prop T s ↔ D.1.W.objects.prop T ((Φ.left.app T).toFunctor.obj s) :=
    fun D T s => (pullIntegralSubstack ν₁.sourceWhole.isSeparated ν₁.sourceWhole.isFiniteType
      ν₁.sourceWhole.isDeligneMumford Ψ Φ ηΨΦ ηΦΨ D.1).choose_spec.2 T s
  let e : Idx₁ ≃ Idx₂ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun D => by
        apply hExt
        intro T s
        erw [hInvSpec, hToSpec]
        let P₁ : ν₁.source.X.toSchPseudofunctor.ObjectProperty := D.1.W.objects
        have hIso : (P₁.prop T).IsClosedUnderIsomorphisms :=
          D.1.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
        let iso := @grpdIso _ _ ((ν₁.source.X).isGroupoid (T.as).unop) _ _ ((ηΦΨ.app T).toNatTrans.app s)
        exact ⟨fun h => @ObjectProperty.prop_of_iso _ _ (P₁.prop T) hIso _ _ iso h,
          fun h => @ObjectProperty.prop_of_iso _ _ (P₁.prop T) hIso _ _ iso.symm h⟩
      right_inv := fun D => by
        apply hExt
        intro T s
        erw [hToSpec, hInvSpec]
        let P₂ : ν₂.source.X.toSchPseudofunctor.ObjectProperty := D.1.W.objects
        have hIso : (P₂.prop T).IsClosedUnderIsomorphisms :=
          D.1.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
        let iso := @grpdIso _ _ ((ν₂.source.X).isGroupoid (T.as).unop) _ _ ((ηΨΦ.app T).toNatTrans.app s)
        exact ⟨fun h => @ObjectProperty.prop_of_iso _ _ (P₂.prop T) hIso _ _ iso h,
          fun h => @ObjectProperty.prop_of_iso _ _ (P₂.prop T) hIso _ _ iso.symm h⟩ }
  exact ⟨e, hToSpec, fun D =>
    equiv_fiber_degree_eq X W ν₁ ν₂ Φ Ψ ηΦΨ ηΨΦ ηΦν ηΨν r D.1 (e D).1 (hToSpec D)⟩

end HodgeAtoms.Stack
