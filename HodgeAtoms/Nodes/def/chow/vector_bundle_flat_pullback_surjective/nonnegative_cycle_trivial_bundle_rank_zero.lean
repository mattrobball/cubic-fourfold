module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_flat_pullback_eq_pushforward_inv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.cycle_pushforward_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Rank-zero case of the nonnegative-degree core for a *globally trivial* vector
bundle: the total-space projection is an isomorphism (its inverse is the zero
section), so every integral cycle of dimension `d` with `0 ≤ d` on the total
space is transported from the base, and its class is the flat pullback of the
corresponding class on the base. -/
@[blueprint "vector_bundle_nonnegative_cycle_trivial_bundle_rank_zero"]
theorem vectorBundleNonnegativeCycleTrivialBundleRankZero
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 0 E)
    (htriv : E.carrier ≅
      CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
        (fun _ : ULift.{u} (Fin 0) => _root_.SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))))) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    let π : StackOver.Hom V X := Over.homMk bundle.proj rfl
    ∀ (hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
      (hf : IsFlatMorphismDMStacks π.left) (hr : IsPureRelativeDimensionDMStacks π.left 0)
      (d : ℤ) (hd : 0 ≤ d)
      (W : {W : IntegralSubstack.IntegralClosedSubstack V //
        W.dimension = WithBot.some (Int.toNat (d + ((0 : ℕ) : ℤ)) : ℕ∞) ∧
          0 ≤ d + ((0 : ℕ) : ℤ)}),
        ∃ x : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
            rationalEquivalenceSubspace K X hX d),
          FlatPullback K hV hX π hf 0 hr d x =
            (rationalEquivalenceSubspace K V hV (d + ((0 : ℕ) : ℤ))).mkQ
              (Finsupp.single W (1 : ℚ)) := by
  intro V π hV hf hr d hd W
  classical
  -- Step 1: Every section group of the trivial rank-zero module `E` is a subsingleton.
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid)
  let D : Discrete (ULift.{u} (Fin 0)) ⥤ SheafOfModules.{u} R :=
    Discrete.functor (fun _ : ULift.{u} (Fin 0) => _root_.SheafOfModules.unit R)
  have hsub : ∀ x : (Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor)ᵒᵖ,
      Subsingleton (E.carrier.val.obj x) := by
    intro x
    let ev := SheafOfModules.evaluation R x
    have hlimD : IsLimit (limit.cone D) := limit.isLimit D
    have htermEv : IsTerminal (ev.obj E.carrier) :=
      IsTerminal.ofUniqueHom
        (fun A => (isLimitOfPreserves ev hlimD).lift
          (Cone.mk A ⟨fun j => j.as.down.elim0, fun j => j.as.down.elim0⟩) ≫ ev.map htriv.inv)
        (fun A f => by
          rw [← cancel_mono (ev.map htriv.hom)]
          apply (isLimitOfPreserves ev hlimD).hom_ext
          intro j
          exact j.as.down.elim0)
    have hzero : 𝟙 (ev.obj E.carrier) = 0 := htermEv.hom_ext _ _
    have hzero_apply : ∀ z : ev.obj E.carrier, z = 0 := fun z => by
      have h : ModuleCat.Hom.hom (𝟙 (ev.obj E.carrier)) z =
          ModuleCat.Hom.hom (0 : ev.obj E.carrier ⟶ ev.obj E.carrier) z :=
        congrArg (fun f => ModuleCat.Hom.hom f z) hzero
      simpa using h
    exact ⟨fun a b => (hzero_apply a).trans (hzero_apply b).symm⟩
  -- Step 2: The forgetful functor from elements of `Γₛ[E]` is an equivalence, so `map p` is FF.
  let p : V.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := bundle.proj
  let ΓE : (Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor)ᵒᵖ ⥤ Type u :=
    PresheafOfModules.presheaf (SheafOfModules.val E.carrier) ⋙ CategoryTheory.forget AddCommGrpCat
  have hΓE_sub : ∀ x, Subsingleton (ΓE.obj x) := hsub
  let F : (Pseudofunctor.CoGrothendieck V.X.toSchPseudofunctor)ᵒᵖ ⥤ ΓE.Elements :=
    { obj := fun y => ΓE.elementsMk ((Pseudofunctor.CoGrothendieck.map p).op.obj y)
        (bundle.universal.val y)
      map := fun f => Functor.Elements.homMk ((Pseudofunctor.CoGrothendieck.map p).op.map f)
        (bundle.universal.property f)
      map_id := fun y => Functor.Elements.Hom.ext ((Pseudofunctor.CoGrothendieck.map p).op.map_id y)
      map_comp := fun f g => Functor.Elements.Hom.ext ((Pseudofunctor.CoGrothendieck.map p).op.map_comp f g) }
  have hF_equiv : F.IsEquivalence := by
    have h := bundle.represents
    rwa [sectionElementsPrecomp_def] at h
  have hmap_ff : (Pseudofunctor.CoGrothendieck.map p).FullyFaithful := by
    have hcomp_inj : ∀ {a b : (Pseudofunctor.CoGrothendieck V.X.toSchPseudofunctor)ᵒᵖ}
        {f g : a ⟶ b},
        (Pseudofunctor.CoGrothendieck.map p).op.map f =
          (Pseudofunctor.CoGrothendieck.map p).op.map g → f = g := by
      intro a b f g h
      exact hF_equiv.faithful.map_injective (Functor.Elements.Hom.ext h)
    have hcomp_surj : ∀ {a b : (Pseudofunctor.CoGrothendieck V.X.toSchPseudofunctor)ᵒᵖ}
        (k : (Pseudofunctor.CoGrothendieck.map p).op.obj a ⟶
          (Pseudofunctor.CoGrothendieck.map p).op.obj b),
        ∃ f : a ⟶ b, (Pseudofunctor.CoGrothendieck.map p).op.map f = k := by
      intro a b k
      let k' : F.obj a ⟶ F.obj b :=
        Functor.Elements.homMk k ((hΓE_sub _).elim _ _)
      obtain ⟨f, hf⟩ := hF_equiv.full.map_surjective k'
      exact ⟨f, congrArg Functor.Elements.Hom.hom hf⟩
    exact
      { preimage := fun {a b} k => (hcomp_surj k.op).choose.unop
        map_preimage := fun {a b} k => Quiver.Hom.op_inj (hcomp_surj k.op).choose_spec
        preimage_map := fun {a b} f =>
          Quiver.Hom.op_inj (hcomp_inj (hcomp_surj ((Pseudofunctor.CoGrothendieck.map p).op.map f.op)).choose_spec) }
  -- Step 3: Deduce that `π.left` is a fiberwise equivalence.
  have hmap_ι : ∀ (T : Scheme.{u}) {y₁ y₂ : V.X.toSchPseudofunctor.obj ⟨op T⟩} (f : y₁ ⟶ y₂),
      (Pseudofunctor.CoGrothendieck.map p).map
        ((Pseudofunctor.CoGrothendieck.ι V.X.toSchPseudofunctor T).map f) =
      (Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor T).map
        ((p.app ⟨op T⟩).toFunctor.map f) := by
    intro T y₁ y₂ f
    have hbase : ((Pseudofunctor.CoGrothendieck.map p).map
          ((Pseudofunctor.CoGrothendieck.ι V.X.toSchPseudofunctor T).map f)).base =
        ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor T).map
          ((p.app ⟨op T⟩).toFunctor.map f)).base := by
      simp [Pseudofunctor.CoGrothendieck.map_map_base,
        Pseudofunctor.CoGrothendieck.ι_map_base]
      rfl
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase ?_
    rw [Pseudofunctor.CoGrothendieck.map_map_fiber,
      Pseudofunctor.CoGrothendieck.ι_map_fiber,
      Pseudofunctor.CoGrothendieck.ι_map_fiber]
    dsimp only [Pseudofunctor.CoGrothendieck.ι_obj_base,
      Pseudofunctor.CoGrothendieck.ι_obj_fiber,
      Pseudofunctor.CoGrothendieck.ι_map_base]
    erw [eqToHom_refl, Category.comp_id]
    have hnat : (p.naturality (𝟙 { as := op T })).hom.toNatTrans.app y₂ =
        (p.app { as := op T }).toFunctor.map ((V.X.toSchPseudofunctor.mapId { as := op T }).hom.toNatTrans.app y₂) ≫
          (X.X.toSchPseudofunctor.mapId { as := op T }).inv.toNatTrans.app ((p.app { as := op T }).toFunctor.obj y₂) :=
      Pseudofunctor.StrongTrans.naturality_id_hom_app p { as := op T } y₂
    have hinvV : (V.X.toSchPseudofunctor.mapId { as := op T }).inv.toNatTrans.app y₂ ≫
        (V.X.toSchPseudofunctor.mapId { as := op T }).hom.toNatTrans.app y₂ = 𝟙 _ := by
      change ((V.X.toSchPseudofunctor.mapId { as := op T }).inv ≫
        (V.X.toSchPseudofunctor.mapId { as := op T }).hom).toNatTrans.app y₂ = 𝟙 _
      rw [Iso.inv_hom_id]
      rfl
    erw [hnat, ← Category.assoc, ← Functor.map_comp, Category.assoc, hinvV, Category.comp_id]
    rfl
  have hπApp : ∀ T : Scheme.{u},
      (π.left.app ⟨op T⟩).toFunctor.IsEquivalence := by
    intro T
    have hfaithful : ∀ {y₁ y₂ : V.X.toSchPseudofunctor.obj ⟨op T⟩}
        {f g : y₁ ⟶ y₂},
        (p.app ⟨op T⟩).toFunctor.map f = (p.app ⟨op T⟩).toFunctor.map g → f = g := by
      intro y₁ y₂ f g hfg
      have h1 : (Pseudofunctor.CoGrothendieck.map p).map
          ((Pseudofunctor.CoGrothendieck.ι V.X.toSchPseudofunctor T).map f) =
          (Pseudofunctor.CoGrothendieck.map p).map
          ((Pseudofunctor.CoGrothendieck.ι V.X.toSchPseudofunctor T).map g) := by
        rw [hmap_ι T f, hmap_ι T g, hfg]
      have h2 := hmap_ff.map_injective h1
      have h3 : ((Pseudofunctor.CoGrothendieck.ι V.X.toSchPseudofunctor T).map f).fiber =
          ((Pseudofunctor.CoGrothendieck.ι V.X.toSchPseudofunctor T).map g).fiber :=
        (Pseudofunctor.CoGrothendieck.Hom.congr h2).trans (Category.comp_id _)
      simp only [Pseudofunctor.CoGrothendieck.ι_map_fiber] at h3
      exact (cancel_mono ((V.X.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app y₂)).mp h3
    have hfull : ∀ {y₁ y₂ : V.X.toSchPseudofunctor.obj ⟨op T⟩}
        (k : (p.app ⟨op T⟩).toFunctor.obj y₁ ⟶ (p.app ⟨op T⟩).toFunctor.obj y₂),
        ∃ f : y₁ ⟶ y₂, (p.app ⟨op T⟩).toFunctor.map f = k := by
      intro y₁ y₂ k
      let φ : (Pseudofunctor.CoGrothendieck.ι V.X.toSchPseudofunctor T).obj y₁ ⟶
          (Pseudofunctor.CoGrothendieck.ι V.X.toSchPseudofunctor T).obj y₂ :=
        hmap_ff.preimage ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor T).map k)
      have hφ : (Pseudofunctor.CoGrothendieck.map p).map φ =
          (Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor T).map k :=
        hmap_ff.map_preimage _
      have hbase : φ.base = 𝟙 T := congrArg Pseudofunctor.CoGrothendieck.Hom.base hφ
      let f : y₁ ⟶ y₂ :=
        φ.fiber ≫ eqToHom (by rw [hbase]; rfl) ≫ (V.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app y₂
      have hιf : (Pseudofunctor.CoGrothendieck.ι V.X.toSchPseudofunctor T).map f = φ := by
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase.symm ?_
        rw [Pseudofunctor.CoGrothendieck.ι_map_fiber]
        have hinv : (V.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app y₂ ≫
            (V.X.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app y₂ = 𝟙 _ := by
          change ((V.X.toSchPseudofunctor.mapId ⟨op T⟩).hom ≫
            (V.X.toSchPseudofunctor.mapId ⟨op T⟩).inv).toNatTrans.app y₂ = 𝟙 _
          rw [Iso.hom_inv_id]
          rfl
        change (φ.fiber ≫ eqToHom (by rw [hbase]; rfl) ≫
            (V.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app y₂) ≫
            (V.X.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app y₂ =
          φ.fiber ≫ eqToHom (by rw [hbase]; rfl)
        exact (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans (by
          erw [hinv, Category.comp_id])))
      refine ⟨f, ?_⟩
      have h1 : (Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor T).map
            ((p.app ⟨op T⟩).toFunctor.map f) =
          (Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor T).map k := by
        rw [← hmap_ι T f, hιf, hφ]
      have h2 : ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor T).map
            ((p.app ⟨op T⟩).toFunctor.map f)).fiber =
          ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor T).map k).fiber :=
        (Pseudofunctor.CoGrothendieck.Hom.congr h1).trans (Category.comp_id _)
      simp only [Pseudofunctor.CoGrothendieck.ι_map_fiber] at h2
      exact (cancel_mono ((X.X.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app
        ((p.app ⟨op T⟩).toFunctor.obj y₂))).mp h2
    refine { faithful := ⟨hfaithful⟩, full := ⟨fun {y₁ y₂} k => hfull k⟩, essSurj := ?_ }
    constructor
    intro x
    refine ⟨(bundle.zero.app ⟨op T⟩).toFunctor.obj x, ⟨eqToIso ?_⟩⟩
    change ((Pseudofunctor.StrongTrans.vcomp bundle.zero bundle.proj).app ⟨op T⟩).toFunctor.obj x = x
    rw [bundle.proj_zero]
    rfl
  have hπEquiv : π.left.IsFiberwiseEquiv :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff π.left).mpr hπApp
  -- Step 4: Construct an inverse equivalence `ē : X ⟶ V` over `Spec K`.
  have : ∀ a : CategoryTheory.LocallyDiscrete (Scheme.{u})ᵒᵖ,
      (π.left.app a).toFunctor.IsEquivalence := fun ⟨⟨T⟩⟩ => hπApp T
  obtain ⟨Eqv, hEqvHom⟩ : ∃ Eqv : Bicategory.Equivalence V.X.toSchPseudofunctor
      X.X.toSchPseudofunctor, Eqv.hom = π.left :=
    ⟨π.left.equivalenceOfIsEquivalence,
      CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom (η := π.left)⟩
  let ē : StackOver.Hom X V := StackOver.Hom.mk' Eqv.inv (fun T x => by
    have h1 : X.str ((π.left.app ⟨op T⟩).toFunctor.obj
        ((Eqv.inv.app ⟨op T⟩).toFunctor.obj x)) =
        V.str ((Eqv.inv.app ⟨op T⟩).toFunctor.obj x) :=
      π.str_app T _
    let ηc : (Eqv.inv ≫ Eqv.hom).app ⟨op T⟩ ≅
        (𝟙 X.X.toSchPseudofunctor :
          X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor).app ⟨op T⟩ :=
      Iso.mk (Eqv.counit.hom.as.app ⟨op T⟩)
        (Eqv.counit.inv.as.app ⟨op T⟩)
        (congrArg (fun z => z.as.app ⟨op T⟩) Eqv.counit.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨op T⟩) Eqv.counit.inv_hom_id)
    have i := (Cat.Hom.toNatIso ηc).app x
    rw [hEqvHom] at i
    have h2 : X.str ((π.left.app ⟨op T⟩).toFunctor.obj
        ((Eqv.inv.app ⟨op T⟩).toFunctor.obj x)) = X.str x := by
      unfold StackOver.str
      congr 1
      exact ULift.ext (Discrete.ext (Discrete.eq_of_hom
        (((X.toBase.app ⟨op T⟩).toFunctor.mapIso i).hom)))
    exact h1.symm.trans h2)
  have hēleft : ē.left = Eqv.inv := rfl
  have hēApp : ∀ T : Scheme.{u},
      (ē.left.app ⟨op T⟩).toFunctor.IsEquivalence := by
    intro T
    rw [hēleft]
    let η := Iso.mk (Eqv.unit.hom.as.app ⟨op T⟩)
      (Eqv.unit.inv.as.app ⟨op T⟩)
      (congrArg (fun z => z.as.app ⟨op T⟩) Eqv.unit.hom_inv_id)
      (congrArg (fun z => z.as.app ⟨op T⟩) Eqv.unit.inv_hom_id)
    let ε := Iso.mk (Eqv.counit.hom.as.app ⟨op T⟩)
      (Eqv.counit.inv.as.app ⟨op T⟩)
      (congrArg (fun z => z.as.app ⟨op T⟩) Eqv.counit.hom_inv_id)
      (congrArg (fun z => z.as.app ⟨op T⟩) Eqv.counit.inv_hom_id)
    exact Functor.IsEquivalence.mk' (Eqv.hom.app ⟨op T⟩).toFunctor
      (Cat.Hom.toNatIso ε).symm (Cat.Hom.toNatIso η).symm
  have hēEquiv : ē.left.IsFiberwiseEquiv :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff ē.left).mpr hēApp
  have hcomp_X : Nonempty (((show X.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from ē.left) ≫
        (show V.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from π.left)) ≅
      𝟙 X.X.toSchPseudofunctor) := by
    rw [hēleft, ← hEqvHom]
    exact ⟨Eqv.counit⟩
  have hcomp_V : Nonempty (((show V.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from π.left) ≫
        (show X.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from ē.left)) ≅
      ((show V.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from (𝟙 V.toOver : StackOver.Hom V V).left) ≫
        (show V.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from (𝟙 V.toOver : StackOver.Hom V V).left))) := by
    rw [hēleft, ← hEqvHom]
    exact ⟨Eqv.unit.symm ≪≫ (Bicategory.rightUnitor (𝟙 V.X.toSchPseudofunctor)).symm⟩
  -- Step 5: `π` and `ē` are proper, and `π^* ∘ π_* = ē_* ∘ π_* = id` on cycles.
  have hπProper : IsProperMorphismDMStacks hV hX π :=
    (equiv_isProper_flat_pureDimensionZero hV hX π hπEquiv).1
  have hēProper : IsProperMorphismDMStacks hX hV ē :=
    (equiv_isProper_flat_pureDimensionZero hX hV ē hēEquiv).1
  have hidProper : IsProperMorphismDMStacks hV hV (𝟙 V.toOver) :=
    dmStackProperIdentity V hV
  have hd_eq : d + ((0 : ℕ) : ℤ) = d := by simp
  let W₀ : {W' : IntegralSubstack.IntegralClosedSubstack V //
      W'.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d} :=
    cast (congrArg (fun k : ℤ => {W' : IntegralSubstack.IntegralClosedSubstack V //
      W'.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) hd_eq) W
  let c : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d :=
    cyclePushforward hV hX π hπProper d (Finsupp.single W₀ (1 : ℚ))
  refine ⟨(rationalEquivalenceSubspace K X hX d).mkQ c, ?_⟩
  rw [FlatPullback_mkQ, Submodule.mkQ_apply, Submodule.mapQ_apply, ← Submodule.mkQ_apply]
  congr 1
  have hcast_inj : ∀ {a b : ℤ} (h : a = b)
      {u v : rationalCycleGroupDMStack V hV.1 hV.2.1 hV.2.2 a},
      cast (congrArg (rationalCycleGroupDMStack V hV.1 hV.2.1 hV.2.2) h) u =
      cast (congrArg (rationalCycleGroupDMStack V hV.1 hV.2.1 hV.2.2) h) v →
      u = v := by
    intro a b h u v huv
    cases h
    exact huv
  apply hcast_inj hd_eq
  rw [flatPullbackCycleMap_eq_cyclePushforward_inv_of_isEquivalence
    hV hX π hπEquiv hπProper hf hr ē hēEquiv hcomp_X hēProper d c]
  have hcompEq := cyclePushforward_comp_eq_of_iso hV hX hV hV π ē (𝟙 V.toOver) (𝟙 V.toOver)
    hπProper hēProper hidProper hidProper hcomp_V d
  have hidpush : cyclePushforward hV hV (𝟙 V.toOver) hidProper d = LinearMap.id :=
    (properCyclePushforwardFunctoriality V hV d).1 hidProper
  have hcancel := LinearMap.congr_fun hcompEq (Finsupp.single W₀ (1 : ℚ))
  simp only [LinearMap.comp_apply, hidpush, LinearMap.id_apply] at hcancel
  have hkey : ∀ {a b : ℤ} (h : a = b)
      (i : {W' : IntegralSubstack.IntegralClosedSubstack V //
        W'.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a}) (q : ℚ),
      cast (congrArg (rationalCycleGroupDMStack V hV.1 hV.2.1 hV.2.2) h)
          (Finsupp.single i q) =
        Finsupp.single (cast (congrArg (fun k : ℤ => {W' : IntegralSubstack.IntegralClosedSubstack V //
          W'.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) h) i) q := by
    intro a b h i q
    cases h
    rfl
  exact hcancel.trans (hkey hd_eq W (1 : ℚ)).symm

end HodgeAtoms.Stack
