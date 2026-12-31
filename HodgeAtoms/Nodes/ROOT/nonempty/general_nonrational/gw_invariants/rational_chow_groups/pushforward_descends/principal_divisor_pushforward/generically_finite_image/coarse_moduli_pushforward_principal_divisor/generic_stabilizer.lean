module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder_existsUnique
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.api.genericStabilizerOrder_eq_choose
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.lift_field_point
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_points_dense_preimage
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.represented_mono_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Normalization preserves the generic stabilizer order: for a normalization datum
`ν : W~ ⟶ W` of an integral closed substack `W`, the generic stabilizer orders of `W`
and of `W~` agree. Both are read on dense open loci where the stabilizer order is
constant (`genericStabilizerOrder_existsUnique`); over the birational open of `ν` the
two stacks are equivalent (`ν.birationalProjectionEquivalence`), and the preimage of a
dense open under `ν` is dense (`normalization_points_dense_preimage`), so a common
geometric point has the same stabilizer order on both sides. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_package.generic_stabilizer"]
theorem coarsePackage_genericStabilizer {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W) :
    genericStabilizerOrder X W = genericStabilizerOrder ν.source ν.sourceWhole := by
  obtain ⟨UW, iW, fW, himmW, hcompW, hdenseW, hconstW⟩ :=
    Classical.choose_spec (genericStabilizerOrder_existsUnique X W).exists
  obtain ⟨US, iS, fS, himmS, hcompS, hdenseS, hconstS⟩ :=
    Classical.choose_spec (genericStabilizerOrder_existsUnique ν.source ν.sourceWhole).exists
  let fν := Classical.choose (points_map_continuous ν.nu.left)
  have hfνcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fν :=
    (Classical.choose_spec (points_map_continuous ν.nu.left)).1
  have hfνcomp : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) ν.source.X) (s : T),
      fν (dmFiniteTypeProperStacks.pointOfScheme ν.source.X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t ν.nu.left) s :=
    (Classical.choose_spec (points_map_continuous ν.nu.left)).2
  let fV := Classical.choose (points_map_continuous ν.birationalOpenMap.left)
  have hfVcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology ν.birationalOpen.X)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fV :=
    (Classical.choose_spec (points_map_continuous ν.birationalOpenMap.left)).1
  have hfVcomp : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) ν.birationalOpen.X) (s : T),
      fV (dmFiniteTypeProperStacks.pointOfScheme ν.birationalOpen.X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t ν.birationalOpenMap.left) s :=
    (Classical.choose_spec (points_map_continuous ν.birationalOpenMap.left)).2
  let P : ν.source.X.toSchPseudofunctor.ObjectProperty := ν.sourceWhole.W.objects
  letI : P.IsClosedUnderMapObj := ν.sourceWhole.W.isClosedUnderMapObj
  let φι : StackInGroupoids.Hom ν.sourceWhole.W.toStack ν.source.X := P.ι
  obtain ⟨fι, hfιcont, hfιmk⟩ := stackPoints_map_continuous φι
  -- The three dense open loci, in the point topologies.
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology ν.source.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology ν.sourceWhole.W.toStack
  letI : TopologicalSpace
      (dmFiniteTypeProperStacks.points (W.W.toStackOver X).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology (W.W.toStackOver X).toOver.left
  letI : TopologicalSpace
      (dmFiniteTypeProperStacks.points (ν.sourceWhole.W.toStackOver ν.source).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology (ν.sourceWhole.W.toStackOver ν.source).toOver.left
  haveI : Nonempty (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
    ν.sourceWhole.irreducible.toNonempty
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology ν.source.toOver.left
  have hWopen : IsOpen (Set.range fW) :=
    representableOpenImmersion_points_range_isOpen iW.left himmW.2.2.2.2.2.2 fW hcompW
  have hVopen : IsOpen (Set.range fV) :=
    representableOpenImmersion_points_range_isOpen ν.birationalOpenMap.left
      ν.birationalOpenImmersion.2.2.2.2.2.2 fV hfVcomp
  have hSopen : IsOpen (Set.range fS) :=
    representableOpenImmersion_points_range_isOpen iS.left himmS.2.2.2.2.2.2 fS hcompS
  have hWdense : Dense (Set.range fW) := hdenseW
  have hVdense : Dense (Set.range fV) := ν.birationalDense
  have hSdense : Dense (Set.range fS) := hdenseS
  have hWne : (Set.range fW).Nonempty :=
    @Dense.nonempty _ _ _ W.irreducible.toNonempty hWdense
  have hVne : (Set.range fV).Nonempty :=
    @Dense.nonempty _ _ _ W.irreducible.toNonempty hVdense
  have hSne : (Set.range fS).Nonempty :=
    @Dense.nonempty _ _ _ ν.sourceWhole.irreducible.toNonempty hSdense
  haveI : PreirreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    W.irreducible.toPreirreducibleSpace
  have hAne : (Set.range fW ∩ Set.range fV).Nonempty := by
    obtain ⟨p, hpV, hpW⟩ := (hWopen.dense hWne).inter_open_nonempty _ hVopen hVne
    exact ⟨p, hpW, hpV⟩
  have hAopen : IsOpen (Set.range fW ∩ Set.range fV) := hWopen.inter hVopen
  have hAdense : Dense (Set.range fW ∩ Set.range fV) := hAopen.dense hAne
  have hpre : Dense (fν ⁻¹' (Set.range fW ∩ Set.range fV)) :=
    normalization_points_dense_preimage X W ν fν hfνcont hfνcomp _ hAopen hAdense
  have hfιsurj : Function.Surjective fι := by
    intro y
    obtain ⟨⟨S, hS, x⟩, rfl⟩ := Quot.exists_rep y
    have hmem : P.prop (.mk (op S)) x := by
      have h1 : ν.sourceWhole.W.objects.prop = ⊤ := ν.source_is_whole
      simp [P, h1]
    let x' : ν.sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op S)) := ⟨x, hmem⟩
    refine ⟨Quot.mk _ ⟨S, hS, x'⟩, ?_⟩
    exact hfιmk { S := S, isSpecOfField := hS, x := x' }
  haveI : Nonempty (dmFiniteTypeProperStacks.points ν.source.X) := by
    obtain ⟨p⟩ := ν.sourceWhole.irreducible.toNonempty
    exact ⟨fι p⟩
  haveI : Nonempty (dmFiniteTypeProperStacks.points ν.source.toOver.left) := by
    obtain ⟨p⟩ := ν.sourceWhole.irreducible.toNonempty
    exact ⟨fι p⟩
  have hBopen : IsOpen (fι ⁻¹' (fν ⁻¹' (Set.range fW ∩ Set.range fV))) :=
    hfιcont.isOpen_preimage _
      (hfνcont.isOpen_preimage _ hAopen)
  have hBne : (fι ⁻¹' (fν ⁻¹' (Set.range fW ∩ Set.range fV))).Nonempty := by
    obtain ⟨s, hs⟩ := @Dense.nonempty _ _ _ inferInstance hpre
    obtain ⟨p, hp⟩ := hfιsurj s
    exact ⟨p, by
      show fν (fι p) ∈ Set.range fW ∩ Set.range fV
      rw [hp]
      exact hs⟩
  obtain ⟨pSW, hpSW⟩ :=
    ν.sourceWhole.irreducible.toPreirreducibleSpace.isPreirreducible_univ _
      (Set.range fS) hBopen hSopen (by simpa using hBne) (by simpa using hSne)
  obtain ⟨hpSWB, hpSWS⟩ := by simpa using hpSW
  obtain ⟨hpWmem, hpVmem⟩ := hpSWB
  -- Geometrise the common point over an algebraic closure.
  obtain ⟨⟨S0, hS0, yS⟩, rfl⟩ := Quot.exists_rep pSW
  obtain ⟨k0, hk0, ⟨e0⟩⟩ := id hS0
  let : Field k0 := hk0.toField
  let K' : Type u := AlgebraicClosure k0
  let g : Spec (CommRingCat.of K') ⟶ S0 :=
    Spec.map (CommRingCat.ofHom (algebraMap k0 K')) ≫ e0.inv
  let ySW' : ν.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K'))⟩ :=
    (ν.sourceWhole.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj yS
  let s' : ν.source.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K'))⟩ :=
    (ν.source.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
      ((φι.app ⟨op S0⟩).toFunctor.obj yS)
  let w' : W.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K'))⟩ :=
    (W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
      ((ν.nu.left.app ⟨op S0⟩).toFunctor.obj ((φι.app ⟨op S0⟩).toFunctor.obj yS))
  have hclassSW : (show dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack from
        Quot.mk _ ⟨Spec (CommRingCat.of K'),
          ⟨CommRingCat.of K', Field.toIsField K', ⟨Iso.refl _⟩⟩, ySW'⟩) =
      Quot.mk _ ⟨S0, hS0, yS⟩ :=
    Quot.sound ⟨Spec (CommRingCat.of K'),
      ⟨CommRingCat.of K', Field.toIsField K', ⟨Iso.refl _⟩⟩, 𝟙 _, g,
      ⟨(Cat.Hom.toNatIso (ν.sourceWhole.W.toStack.toSchPseudofunctor.mapId
        (.mk (op (Spec (CommRingCat.of K')))))).app ySW'⟩⟩
  have hclassW : (show dmFiniteTypeProperStacks.points W.W.toStack from
        Quot.mk _ ⟨Spec (CommRingCat.of K'),
          ⟨CommRingCat.of K', Field.toIsField K', ⟨Iso.refl _⟩⟩, w'⟩) =
      fν (fι (Quot.mk _ ⟨S0, hS0, yS⟩ :
        dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack)) := by
    have h1 : (show dmFiniteTypeProperStacks.points W.W.toStack from
          Quot.mk _ ⟨Spec (CommRingCat.of K'),
            ⟨CommRingCat.of K', Field.toIsField K', ⟨Iso.refl _⟩⟩, w'⟩) =
        Quot.mk _ ⟨S0, hS0,
          (ν.nu.left.app ⟨op S0⟩).toFunctor.obj ((φι.app ⟨op S0⟩).toFunctor.obj yS)⟩ :=
      Quot.sound ⟨Spec (CommRingCat.of K'),
        ⟨CommRingCat.of K', Field.toIsField K', ⟨Iso.refl _⟩⟩, 𝟙 _, g,
        ⟨(Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId
          (.mk (op (Spec (CommRingCat.of K')))))).app w'⟩⟩
    rw [h1, hfιmk { S := S0, isSpecOfField := hS0, x := yS }]
    exact (pointsMap_mk ν.nu.left S0 hS0 ((φι.app ⟨op S0⟩).toFunctor.obj yS)).symm
  obtain ⟨xS, ⟨exS⟩⟩ := representableOpenImmersion_lift_field_point iS.left
    himmS.2.2.2.2.2.2 fS hcompS K' ySW' (Set.mem_of_eq_of_mem hclassSW hpSWS)
  obtain ⟨xW, ⟨exW⟩⟩ := representableOpenImmersion_lift_field_point iW.left
    himmW.2.2.2.2.2.2 fW hcompW K' w' (Set.mem_of_eq_of_mem hclassW hpWmem)
  obtain ⟨v0, ⟨ev0⟩⟩ := representableOpenImmersion_lift_field_point ν.birationalOpenMap.left
    ν.birationalOpenImmersion.2.2.2.2.2.2 fV hfVcomp K' w' (Set.mem_of_eq_of_mem hclassW hpVmem)
  -- Naturality isomorphisms moving the transported objects across `ι` and `ν`.
  let eι : (φι.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj ySW' ≅ s' :=
    (Cat.Hom.toNatIso (φι.naturality g.op.toLoc)).app yS
  let eν : (ν.nu.left.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj s' ≅ w' :=
    (Cat.Hom.toNatIso (ν.nu.left.naturality g.op.toLoc)).app
      ((φι.app ⟨op S0⟩).toFunctor.obj yS)
  -- The point of the 2-fibre product over `Spec K'`.
  let qobj : CategoryTheory.Limits.CategoricalPullback
      (ν.nu.left.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor
      (ν.birationalOpenMap.left.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor :=
    ⟨s', v0, eν ≪≫ ev0.symm⟩
  -- The birational open immersion is fibrewise fully faithful.
  have hjrep : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (W.W.toStackOver X).X),
      ∃ R : SpaceRep ν.birationalOpenMap.left t, Mono R.toBase := by
    intro T t
    obtain ⟨R, U, eU, hopen⟩ :=
      ν.birationalOpenImmersion.2.2.2.2.2.2.2.2 T t
    refine ⟨R, ?_⟩
    let gT : U ⟶ T := yoneda.preimage (eU.inv ≫ R.toBase)
    haveI : IsOpenImmersion gT := hopen
    have hg_eq : yoneda.map gT = eU.inv ≫ R.toBase := yoneda.map_preimage _
    have hbase : R.toBase = eU.hom ≫ yoneda.map gT := by
      rw [hg_eq, ← CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.id_comp]
    have hmono : Mono (eU.hom ≫ yoneda.map gT) := inferInstance
    exact hbase.symm ▸ hmono
  have hjFF := representedMono_fibrewise_fullyFaithful ν.birationalOpenMap.left hjrep
    (Spec (CommRingCat.of K'))
  haveI : (ν.birationalOpenMap.left.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.Faithful :=
    hjFF.1
  haveI : (ν.birationalOpenMap.left.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.Full :=
    hjFF.2
  haveI : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.nu.left
      ν.birationalOpenMap.left).app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp ν.birationalProjectionEquivalence _
  let eAutι : Aut ySW' ≃*
      Aut ((φι.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj ySW') :=
    (closedSubstack_inclusionOver_fullyFaithful ν.source ν.sourceWhole.W
      (op (Spec (CommRingCat.of K')))).autMulEquivOfFullyFaithful ySW'
  let eAutπ₁ : Aut qobj ≃* Aut s' :=
    (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left ν.birationalOpenMap.left).app
        ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor).autMulEquivOfFullyFaithful qobj
  let eAutπ₂ : Aut qobj ≃* Aut v0 :=
    (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.nu.left ν.birationalOpenMap.left).app
        ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor).autMulEquivOfFullyFaithful qobj
  let eAutj : Aut v0 ≃*
      Aut ((ν.birationalOpenMap.left.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj v0) :=
    (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _).autMulEquivOfFullyFaithful v0
  let autEquivOfIso' : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y : C} (h : X ≅ Y),
      Aut X ≃ Aut Y := by
    intro C _ X Y h
    exact Equiv.trans Aut.isoEquiv
      (Equiv.trans
        ({ toFun := fun e => h.symm ≪≫ e ≪≫ h
           invFun := fun e => h ≪≫ e ≪≫ h.symm
           left_inv := fun e => by ext <;> simp
           right_inv := fun e => by ext <;> simp } : (X ≅ X) ≃ (Y ≅ Y))
        Aut.isoEquiv.symm)
  have key : Nat.card
        (Aut ((iW.left.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj xW)) =
      Nat.card (Aut ((iS.left.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj xS)) :=
    calc Nat.card (Aut ((iW.left.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj xW))
        = Nat.card (Aut w') :=
          Nat.card_congr (autEquivOfIso' exW)
      _ = Nat.card
          (Aut ((ν.birationalOpenMap.left.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj
            v0)) :=
          Nat.card_congr (autEquivOfIso' ev0.symm)
      _ = Nat.card (Aut v0) := Nat.card_congr eAutj.symm.toEquiv
      _ = Nat.card (Aut qobj) := Nat.card_congr eAutπ₂.symm.toEquiv
      _ = Nat.card (Aut s') := Nat.card_congr eAutπ₁.toEquiv
      _ = Nat.card
          (Aut ((φι.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj ySW')) :=
          Nat.card_congr (CategoryTheory.Aut.autMulEquivOfIso eι.symm).toEquiv
      _ = Nat.card (Aut ySW') := Nat.card_congr eAutι.symm.toEquiv
      _ = Nat.card (Aut ((iS.left.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj xS)) :=
          Nat.card_congr (autEquivOfIso' exS.symm)
  rw [genericStabilizerOrder_eq_choose, genericStabilizerOrder_eq_choose,
    ← (hconstW K' xW).2, ← (hconstS K' xS).2]
  exact key

end HodgeAtoms.Stack
