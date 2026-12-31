module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.alg_space_separated_of_diagonal_closed_map
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_iso_of_point_relation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.isom_pointwise_comp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.def.stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
public import HodgeAtoms.Nodes.def.stack_layer.proper_space_hom.api
public import HodgeAtoms.Nodes.def.stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.def.stack_layer.universally_closed_space_hom.api.isClosedMap_of_uc
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

universe u

attribute [local instance] CategoryTheory.uliftCategory

theorem points_topology_eq_coinduced_schemePoint (T : Scheme.{u}) :
    (inferInstance : TopologicalSpace (Points (yoneda.obj T))) =
      TopologicalSpace.coinduced (schemePoint T) inferInstance := by
  have hform : ∀ (W : Scheme.{u}) (u : yoneda.obj W ⟶ yoneda.obj T) (y : W),
      Points.map u (schemePoint W y) = schemePoint T ((yoneda.preimage u) y) := by
    intro W u y
    have hu : u.app (Opposite.op (Spec (W.residueField y))) (W.fromSpecResidueField y) =
        W.fromSpecResidueField y ≫ yoneda.preimage u := by
      have h1 : (yoneda.map (yoneda.preimage u)).app
            (Opposite.op (Spec (W.residueField y))) (W.fromSpecResidueField y) =
          W.fromSpecResidueField y ≫ yoneda.preimage u := rfl
      rwa [yoneda.map_preimage] at h1
    show Points.map u (Points.mk ⟨Spec (W.residueField y),
        ⟨W.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, W.fromSpecResidueField y⟩) = _
    rw [Points.map_mk, hu]
    apply Eq.symm
    apply Points.sound
    refine ⟨Spec (W.residueField y), ⟨W.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map ((yoneda.preimage u).residueFieldMap y), 𝟙 _, ?_⟩
    show Spec.map ((yoneda.preimage u).residueFieldMap y) ≫
        T.fromSpecResidueField ((yoneda.preimage u) y) =
      𝟙 _ ≫ W.fromSpecResidueField y ≫ yoneda.preimage u
    rw [Category.id_comp]
    exact AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (yoneda.preimage u) y
  show (⨆ (W : Scheme.{u}) (u : yoneda.obj W ⟶ yoneda.obj T),
      TopologicalSpace.coinduced (fun y : W => Points.map u (schemePoint W y))
        inferInstance) = _
  apply le_antisymm
  · apply iSup_le
    intro W
    apply iSup_le
    intro u
    have hfun : (fun y : W => Points.map u (schemePoint W y)) =
        schemePoint T ∘ (yoneda.preimage u) := funext fun y => hform W u y
    rw [hfun]
    exact (coinduced_compose).symm.le.trans
        (coinduced_mono
          (continuous_iff_coinduced_le.mp (yoneda.preimage u).continuous))
  · calc TopologicalSpace.coinduced (schemePoint T) inferInstance
        = TopologicalSpace.coinduced (fun y : T => Points.map (𝟙 _) (schemePoint T y))
            inferInstance := by
          congr 1
          exact (funext fun y => pointsMap_id _ _).symm
      _ ≤ ⨆ u : yoneda.obj T ⟶ yoneda.obj T,
            TopologicalSpace.coinduced (fun y : T => Points.map u (schemePoint T y))
              inferInstance :=
          le_iSup (fun u : yoneda.obj T ⟶ yoneda.obj T =>
            TopologicalSpace.coinduced (fun y : T => Points.map u (schemePoint T y))
              inferInstance) (𝟙 (yoneda.obj T))
      _ ≤ _ := le_iSup (fun W : Scheme.{u} => ⨆ u : yoneda.obj W ⟶ yoneda.obj T,
            TopologicalSpace.coinduced (fun y : W => Points.map u (schemePoint W y))
              inferInstance) T

theorem isClosedMap_of_pointsMap_yoneda_map {P V : Scheme.{u}} (f : P ⟶ V)
    (h : IsClosedMap (Points.map (yoneda.map f))) : IsClosedMap f := by
  have hclosed_coinduced (T : Scheme.{u}) (S : Set (Points (yoneda.obj T))) :
      IsClosed S ↔ IsClosed (schemePoint T ⁻¹' S) := by
    have htop := points_topology_eq_coinduced_schemePoint T
    rw [← isOpen_compl_iff, ← isOpen_compl_iff]
    have h1 : @IsOpen _ (inferInstance : TopologicalSpace (Points (yoneda.obj T))) Sᶜ ↔
        @IsOpen _ (TopologicalSpace.coinduced (schemePoint T) inferInstance) Sᶜ := by
      rw [htop]
    rw [h1, isOpen_coinduced, Set.preimage_compl]
  intro C hC
  have hpreP : schemePoint P ⁻¹' (schemePoint P '' C) = C := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      rw [schemePoint_injective P hxy] at hy
      exact hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have himg_closed : IsClosed (schemePoint P '' C) :=
    (hclosed_coinduced P _).mpr (by rwa [hpreP])
  have hmap_closed : IsClosed (Points.map (yoneda.map f) '' (schemePoint P '' C)) :=
    h _ himg_closed
  have hset : Points.map (yoneda.map f) '' (schemePoint P '' C) =
      schemePoint V '' (f '' C) := by
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨f p, ⟨p, hp, rfl⟩, (schemePoint_map f p).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨schemePoint P p, ⟨p, hp, rfl⟩, schemePoint_map f p⟩
  rw [hset] at hmap_closed
  have hpreV : schemePoint V ⁻¹' (schemePoint V '' (f '' C)) = f '' C := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      rw [schemePoint_injective V hxy] at hy
      exact hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hpre_closed : IsClosed (schemePoint V ⁻¹' (schemePoint V '' (f '' C))) :=
    (hclosed_coinduced V _).mp hmap_closed
  rwa [hpreV] at hpre_closed

theorem strongTransIsoCompAt_trans {P H : SchPseudofunctor.{u}}
    {r₁ r₂ r₃ : P ⟶ H} (e₁ : r₁ ≅ r₂) (e₂ : r₂ ≅ r₃)
    (X : Scheme.{u}) (x : P.obj ⟨op X⟩) :
    strongTransIsoCompAt (e₁ ≪≫ e₂) x =
      strongTransIsoCompAt e₁ x ≪≫ strongTransIsoCompAt e₂ x := by
  apply Iso.ext
  simp [strongTransIsoCompAt_hom]

theorem strongTransIsoCompAt_whiskerLeft {A P H : SchPseudofunctor.{u}}
    (a : A ⟶ P) {r₁ r₂ : P ⟶ H} (e : r₁ ≅ r₂)
    (X : Scheme.{u}) (x : A.obj ⟨op X⟩) :
    strongTransIsoCompAt (Bicategory.whiskerLeftIso a e) x =
      strongTransIsoCompAt e ((a.app ⟨op X⟩).toFunctor.obj x) := by
  apply Iso.ext
  simp [strongTransIsoCompAt_hom]

theorem strongTransIsoCompAt_whiskerRight {P H K : SchPseudofunctor.{u}}
    {r₁ r₂ : P ⟶ H} (e : r₁ ≅ r₂) (b : H ⟶ K)
    (X : Scheme.{u}) (x : P.obj ⟨op X⟩) :
    strongTransIsoCompAt (Bicategory.whiskerRightIso e b) x =
      (b.app ⟨op X⟩).toFunctor.mapIso (strongTransIsoCompAt e x) := by
  apply Iso.ext
  simp [strongTransIsoCompAt_hom]

theorem strongTransIsoCompAt_associator {A B C D : SchPseudofunctor.{u}}
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D)
    (X : Scheme.{u}) (x : A.obj ⟨op X⟩) :
    strongTransIsoCompAt (Bicategory.associator a b c) x = Iso.refl _ := by
  apply Iso.ext
  simp [strongTransIsoCompAt_hom]

/-- If `δ : F ≥ X ×_Y X` is a relative diagonal of `f` with proper base changes, then any
algebraic-space representation of `F ×_Y T` is separated over `T`. -/
theorem isSeparatedHom_toBase_of_isProperStack_relativeDiagonal {B : Scheme.{0}}
    {X Y : StackOver B} (f : StackOver.Hom X Y)
    (δ : X.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{1, 0} f.left f.left)
    (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} f.left f.left ≅
      𝟙 X.X.toSchPseudofunctor)
    (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} f.left f.left ≅
      𝟙 X.X.toSchPseudofunctor)
    (hcompat : eA.hom ▷ f.left =
      (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f.left f.left) f.left).hom ≫
        δ ◁ (twoFibreProductComm.{0, 1} f.left f.left).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f.left f.left) f.left).inv ≫
            eB.hom ▷ f.left)
    (hδ : IsProperStack δ)
    {T : Scheme.{0}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans Y.X.toSchPseudofunctor}
    (R : SpaceRep f.left t) : IsSeparatedHom R.toBase := by
  let M : AlgSpace.{0} := ⟨R.space, R.isAlgebraicSpace⟩
  let q : M ⟶ AlgSpace.ofScheme.obj T := ⟨R.toBase⟩
  have hmain := algSpace_isSeparatedHom_of_diagonal_isClosedMap M q ?_
  · simpa using hmain
  · intro V P g fst snd hpb
    let g1 : yoneda.obj V ⟶ R.space := g ≫ pullback.fst q.hom q.hom
    let g2 : yoneda.obj V ⟶ R.space := g ≫ pullback.snd q.hom q.hom
    have hfst1 : fst = yoneda.map snd ≫ g1 := by
      have h := congrArg (· ≫ pullback.fst q.hom q.hom) hpb.w
      simpa [g1, Category.assoc, pullback.diagonal_fst] using h
    have hfst2 : fst = yoneda.map snd ≫ g2 := by
      have h := congrArg (· ≫ pullback.snd q.hom q.hom) hpb.w
      simpa [g2, Category.assoc, pullback.diagonal_snd] using h
    have hg12 : g1 ≫ q.hom = g2 ≫ q.hom := by
      calc g1 ≫ q.hom = g ≫ (pullback.fst q.hom q.hom ≫ q.hom) :=
            (Category.assoc _ _ _)
        _ = g ≫ (pullback.snd q.hom q.hom ≫ q.hom) := by
            rw [pullback.condition]
        _ = g2 ≫ q.hom := (Category.assoc _ _ _).symm
    let s : V ⟶ T := yoneda.preimage (g1 ≫ R.toBase)
    have hs : yoneda.map s = g1 ≫ R.toBase := yoneda.map_preimage _
    have hs2 : yoneda.map s = g2 ≫ R.toBase := by rw [hs, hg12]
    let Λ1 : (schemeStack V).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct f.left t :=
      ofPresheafHom g1 ≫ R.bicategoricalEquivalence.hom
    let Λ2 : (schemeStack V).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct f.left t :=
      ofPresheafHom g2 ≫ R.bicategoricalEquivalence.hom
    let a1 := Λ1 ≫ TauCeti.Stack.twoFiberProduct.fst f.left t
    let a2 := Λ2 ≫ TauCeti.Stack.twoFiberProduct.fst f.left t
    let e1 : Λ1 ≫ TauCeti.Stack.twoFiberProduct.snd f.left t ≅ schemeStackMap s :=
      (α_ (ofPresheafHom g1) R.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.snd f.left t)) ≪≫
        Bicategory.whiskerLeftIso (ofPresheafHom g1) (R.bicategoricalEquivalenceToBase) ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp g1 R.toBase).symm ≪≫
        eqToIso (show ofPresheafHom (g1 ≫ R.toBase) = schemeStackMap s from by
          rw [← hs]; rfl)
    let e2 : Λ2 ≫ TauCeti.Stack.twoFiberProduct.snd f.left t ≅ schemeStackMap s :=
      (α_ (ofPresheafHom g2) R.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.snd f.left t)) ≪≫
        Bicategory.whiskerLeftIso (ofPresheafHom g2) (R.bicategoricalEquivalenceToBase) ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp g2 R.toBase).symm ≪≫
        eqToIso (show ofPresheafHom (g2 ≫ R.toBase) = schemeStackMap s from by
          rw [← hs2]; rfl)
    let Θ : a1 ≫ f.left ≅ a2 ≫ f.left :=
      (α_ Λ1 (TauCeti.Stack.twoFiberProduct.fst f.left t) f.left) ≪≫
        Bicategory.whiskerLeftIso Λ1 (TauCeti.Stack.twoFiberProduct.iso f.left t) ≪≫
        (α_ Λ1 (TauCeti.Stack.twoFiberProduct.snd f.left t) t).symm ≪≫
        Bicategory.whiskerRightIso (e1 ≪≫ e2.symm) t ≪≫
        (α_ Λ2 (TauCeti.Stack.twoFiberProduct.snd f.left t) t) ≪≫
        Bicategory.whiskerLeftIso Λ2 (TauCeti.Stack.twoFiberProduct.iso f.left t).symm ≪≫
        (α_ Λ2 (TauCeti.Stack.twoFiberProduct.fst f.left t) f.left).symm
    let t' : (schemeStack V).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct f.left f.left :=
      TauCeti.Stack.twoFiberProduct.lift f.left f.left a1 a2 Θ
    obtain ⟨Rδ, hRδ⟩ := hδ.2.2 V t'
    -- Evaluate the diagonal isomorphism at a point and compare with the square `hpb`.
    let eA_iso : ∀ (W : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op W⟩),
        ((δ.app ⟨op W⟩).toFunctor.obj x).fst ≅ x := fun W x =>
      ⟨(eA.hom.as.app ⟨op W⟩).toNatTrans.app x,
        (eA.inv.as.app ⟨op W⟩).toNatTrans.app x,
        congrArg (fun m => (m.as.app ⟨op W⟩).toNatTrans.app x) eA.hom_inv_id,
        congrArg (fun m => (m.as.app ⟨op W⟩).toNatTrans.app x) eA.inv_hom_id⟩
    let eB_iso : ∀ (W : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op W⟩),
        ((δ.app ⟨op W⟩).toFunctor.obj x).snd ≅ x := fun W x =>
      ⟨(eB.hom.as.app ⟨op W⟩).toNatTrans.app x,
        (eB.inv.as.app ⟨op W⟩).toNatTrans.app x,
        congrArg (fun m => (m.as.app ⟨op W⟩).toNatTrans.app x) eB.hom_inv_id,
        congrArg (fun m => (m.as.app ⟨op W⟩).toNatTrans.app x) eB.inv_hom_id⟩
    have hcompat_app : ∀ (W : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op W⟩),
        (f.left.app ⟨op W⟩).toFunctor.map ((eA.hom.as.app ⟨op W⟩).toNatTrans.app x) =
          ((δ.app ⟨op W⟩).toFunctor.obj x).iso.hom ≫
            (f.left.app ⟨op W⟩).toFunctor.map
              ((eB.hom.as.app ⟨op W⟩).toNatTrans.app x) := by
      intro W x
      have h := congrArg (fun m => (m.as.app ⟨op W⟩).toNatTrans.app x) hcompat
      simpa [twoFibreProductComm, TauCeti.Stack.twoFiberProduct.fst,
        TauCeti.Stack.twoFiberProduct.snd] using h
    let α₁ : ∀ (W : Scheme.{0})
        (z : CategoricalPullback (δ.app ⟨op W⟩).toFunctor (t'.app ⟨op W⟩).toFunctor),
        z.fst ≅ ((t'.app ⟨op W⟩).toFunctor.obj z.snd).fst := fun W z =>
      (eA_iso W z.fst).symm ≪≫
        ⟨z.iso.hom.fst, z.iso.inv.fst,
          congrArg CategoricalPullback.Hom.fst z.iso.hom_inv_id,
          congrArg CategoricalPullback.Hom.fst z.iso.inv_hom_id⟩
    let α₂ : ∀ (W : Scheme.{0})
        (z : CategoricalPullback (δ.app ⟨op W⟩).toFunctor (t'.app ⟨op W⟩).toFunctor),
        z.fst ≅ ((t'.app ⟨op W⟩).toFunctor.obj z.snd).snd := fun W z =>
      (eB_iso W z.fst).symm ≪≫
        ⟨z.iso.hom.snd, z.iso.inv.snd,
          congrArg CategoricalPullback.Hom.snd z.iso.hom_inv_id,
          congrArg CategoricalPullback.Hom.snd z.iso.inv_hom_id⟩
    let α : ∀ (W : Scheme.{0})
        (z : CategoricalPullback (δ.app ⟨op W⟩).toFunctor (t'.app ⟨op W⟩).toFunctor),
        ((t'.app ⟨op W⟩).toFunctor.obj z.snd).fst ≅
          ((t'.app ⟨op W⟩).toFunctor.obj z.snd).snd := fun W z =>
      (α₁ W z).symm ≪≫ α₂ W z
    have hqα : ∀ (W : Scheme.{0})
        (z : CategoricalPullback (δ.app ⟨op W⟩).toFunctor (t'.app ⟨op W⟩).toFunctor),
        (f.left.app ⟨op W⟩).toFunctor.map (α W z).hom =
          ((t'.app ⟨op W⟩).toFunctor.obj z.snd).iso.hom := by
      intro W z
      dsimp only [α, α₁, α₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        eA_iso, eB_iso]
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rw [hcompat_app W z.fst, Category.assoc,
        ← Category.assoc ((f.left.app ⟨op W⟩).toFunctor.map
          ((eB.hom.as.app ⟨op W⟩).toNatTrans.app z.fst)),
        ← CategoryTheory.Functor.map_comp,
        show (eB.hom.as.app ⟨op W⟩).toNatTrans.app z.fst ≫
            (eB.inv.as.app ⟨op W⟩).toNatTrans.app z.fst = 𝟙 _ from
          congrArg (fun m => (m.as.app ⟨op W⟩).toNatTrans.app z.fst) eB.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
      have hw := z.iso.hom.w
      rw [← hw, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
        show z.iso.inv.fst ≫ z.iso.hom.fst = 𝟙 _ from
          congrArg CategoricalPullback.Hom.fst z.iso.inv_hom_id]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
    have ht'iso : ∀ (W : Scheme.{0}) (b : W ⟶ V),
        ((t'.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).iso =
          strongTransIsoCompAt Θ (⟨⟨b⟩⟩) := by
      intro W b
      apply Iso.ext
      rw [strongTransIsoCompAt_hom]
      rfl
    have hΛ1_obj : ∀ (W : Scheme.{0}) (b : W ⟶ V),
        (Λ1.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩) =
          R.objOf (g1.app (op W) b) := by
      intro W b
      dsimp only [Λ1]
      rfl
    have hΛ2_obj : ∀ (W : Scheme.{0}) (b : W ⟶ V),
        (Λ2.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩) =
          R.objOf (g2.app (op W) b) := by
      intro W b
      dsimp only [Λ2]
      rfl
    have hΛ1_snd : ∀ (W : Scheme.{0}) (b : W ⟶ V),
        ((Λ1 ≫ TauCeti.Stack.twoFiberProduct.snd f.left t).app ⟨op W⟩).toFunctor.obj
            (⟨⟨b⟩⟩) = (R.objOf (g1.app (op W) b)).snd := by
      intro W b
      change ((Λ1.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).snd = _
      exact congrArg CategoricalPullback.snd (hΛ1_obj W b)
    have hΛ2_snd : ∀ (W : Scheme.{0}) (b : W ⟶ V),
        ((Λ2 ≫ TauCeti.Stack.twoFiberProduct.snd f.left t).app ⟨op W⟩).toFunctor.obj
            (⟨⟨b⟩⟩) = (R.objOf (g2.app (op W) b)).snd := by
      intro W b
      change ((Λ2.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).snd = _
      exact congrArg CategoricalPullback.snd (hΛ2_obj W b)
    have hA1 : ∀ (W : Scheme.{0}) (b : W ⟶ V),
        ((t'.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).fst =
          (R.objOf (g1.app (op W) b)).fst := by
      intro W b
      change ((Λ1.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).fst = _
      exact congrArg CategoricalPullback.fst (hΛ1_obj W b)
    have hA2 : ∀ (W : Scheme.{0}) (b : W ⟶ V),
        ((t'.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).snd =
          (R.objOf (g2.app (op W) b)).fst := by
      intro W b
      change ((Λ2.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).fst = _
      exact congrArg CategoricalPullback.fst (hΛ2_obj W b)
    have hbase1 : ∀ (W : Scheme.{0}) (b : W ⟶ V),
        R.toBase.app (op W) (g1.app (op W) b) = b ≫ s := by
      intro W b
      have h := congrArg (fun η : yoneda.obj V ⟶ yoneda.obj T => η.app (op W) b) hs
      simpa using h.symm
    have hbase2 : ∀ (W : Scheme.{0}) (b : W ⟶ V),
        R.toBase.app (op W) (g2.app (op W) b) = b ≫ s := by
      intro W b
      have h := congrArg (fun η : yoneda.obj V ⟶ yoneda.obj T => η.app (op W) b) hs2
      simpa using h.symm
    have hS : ∀ (W : Scheme.{0}) (b : W ⟶ V),
        (R.objOf (g1.app (op W) b)).snd =
          (R.objOf (g2.app (op W) b)).snd := by
      intro W b
      rw [SpaceRep.objOf_snd, SpaceRep.objOf_snd, hbase1 W b, hbase2 W b]
    have schemeStack_isDiscrete : ∀ (S : Scheme.{0}) (W : Scheme.{0}),
        IsDiscrete ((schemeStack S).toSchPseudofunctor.obj ⟨op W⟩) := by
      intro S W
      change IsDiscrete
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).obj ⟨op W⟩)
      infer_instance
    have hiso_comp : ∀ (W : Scheme.{0})
        (x : (TauCeti.Stack.twoFiberProduct f.left t).obj ⟨op W⟩),
        strongTransIsoCompAt (TauCeti.Stack.twoFiberProduct.iso f.left t) x = x.iso := by
      intro W x
      apply Iso.ext
      rw [strongTransIsoCompAt_hom,
        TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    have hIsoTransport : ∀ (W : Scheme.{0})
        (x y : CategoricalPullback (f.left.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
        (h : x = y),
        x.iso = (f.left.app ⟨op W⟩).toFunctor.mapIso
            (eqToIso (congrArg CategoricalPullback.fst h)) ≪≫
          y.iso ≪≫
            eqToIso (congrArg (fun q => (t.app ⟨op W⟩).toFunctor.obj q)
              (congrArg CategoricalPullback.snd h)).symm := by
      intro W x y h
      cases h
      simp
    have hΘ_eval : ∀ (W : Scheme.{0}) (b : W ⟶ V),
        strongTransIsoCompAt Θ (⟨⟨b⟩⟩) =
          (R.objOf (g1.app (op W) b)).iso ≪≫
            eqToIso (congrArg (fun q => (t.app ⟨op W⟩).toFunctor.obj q) (hS W b)) ≪≫
            (R.objOf (g2.app (op W) b)).iso.symm := by
      intro W b
      dsimp only [Θ]
      simp only [strongTransIsoCompAt_trans, strongTransIsoCompAt_associator,
        strongTransIsoCompAt_whiskerLeft, strongTransIsoCompAt_whiskerRight,
        strongTransIsoCompAt_symm]
      rw [hiso_comp W ((Λ1.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)),
        hiso_comp W ((Λ2.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩))]
      have hmid : strongTransIsoCompAt e1 (⟨⟨b⟩⟩) ≪≫
          (strongTransIsoCompAt e2 (⟨⟨b⟩⟩)).symm =
          eqToIso (hΛ1_snd W b) ≪≫ eqToIso (hS W b) ≪≫
            eqToIso (hΛ2_snd W b).symm := by
        apply Iso.ext
        haveI := schemeStack_isDiscrete T W
        exact (IsDiscrete.subsingleton _ _).elim _ _
      rw [hmid]
      simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl, Iso.refl_symm]
      apply Iso.ext
      simp [CategoryTheory.eqToIso.hom, CategoryTheory.eqToHom_map,
        CategoryTheory.Iso.symm_hom, CategoryTheory.Iso.refl_hom]
      erw [Category.id_comp]
      change ((Λ1.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).iso.hom ≫
          eqToHom (congrArg (fun q => (t.app ⟨op W⟩).toFunctor.obj q) (hS W b)) ≫
          ((Λ2.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).iso.inv =
        (R.objOf (g1.app (op W) b)).iso.hom ≫
          eqToHom (congrArg (fun q => (t.app ⟨op W⟩).toFunctor.obj q) (hS W b)) ≫
          (R.objOf (g2.app (op W) b)).iso.inv
      have hthis1 : ((Λ1.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).iso =
            (R.objOf (g1.app (op W) b)).iso := by
        dsimp only [Λ1]
        rfl
      have hthis2 : ((Λ2.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).iso =
            (R.objOf (g2.app (op W) b)).iso := by
        dsimp only [Λ2]
        rfl
      rw [hthis1, hthis2]
    have hcomp_target : ∀ (W : Scheme.{0}) (b : W ⟶ V),
        ((t'.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).iso.hom =
          (R.objOf (g1.app (op W) b)).iso.hom ≫
            eqToHom (congrArg (fun q => (t.app ⟨op W⟩).toFunctor.obj q) (hS W b)) ≫
            (R.objOf (g2.app (op W) b)).iso.inv := by
      intro W b
      rw [ht'iso W b, hΘ_eval W b]
      simp [CategoryTheory.eqToIso.hom, CategoryTheory.Iso.symm_hom]
    -- The pullback square gives a lift once the two points of `R.space` agree.
    have lift_of_eq : ∀ (W : Scheme.{0}) (b : W ⟶ V),
        g1.app (op W) b = g2.app (op W) b → ∃ l : W ⟶ P, l ≫ snd = b := by
      intro W b hb
      let x : R.space.obj (op W) := g1.app (op W) b
      let u : yoneda.obj W ⟶ R.space := yonedaEquiv.symm x
      let k : yoneda.obj W ⟶ yoneda.obj V := yoneda.map b
      have hsquare : u ≫ pullback.diagonal q.hom = k ≫ g := by
        apply pullback.hom_ext
        · calc (u ≫ pullback.diagonal q.hom) ≫ pullback.fst q.hom q.hom
              = u ≫ (pullback.diagonal q.hom ≫ pullback.fst q.hom q.hom) :=
                Category.assoc _ _ _
            _ = u := by rw [pullback.diagonal_fst, Category.comp_id]
            _ = k ≫ g1 := by
                apply yonedaEquiv.injective
                rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
                simp [u, x]
            _ = (k ≫ g) ≫ pullback.fst q.hom q.hom := by
                rw [Category.assoc]
        · calc (u ≫ pullback.diagonal q.hom) ≫ pullback.snd q.hom q.hom
              = u ≫ (pullback.diagonal q.hom ≫ pullback.snd q.hom q.hom) :=
                Category.assoc _ _ _
            _ = u := by rw [pullback.diagonal_snd, Category.comp_id]
            _ = k ≫ g2 := by
                apply yonedaEquiv.injective
                rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
                simpa [u] using hb
            _ = (k ≫ g) ≫ pullback.snd q.hom q.hom := by
                rw [Category.assoc]
      obtain ⟨l_y, -, hl_snd⟩ := hpb.exists_lift u k hsquare
      refine ⟨yoneda.preimage l_y, ?_⟩
      have hmap : yoneda.map (yoneda.preimage l_y ≫ snd) = yoneda.map b := by
        rw [Functor.map_comp, yoneda.map_preimage, hl_snd]
      exact yoneda.map_injective hmap
    -- Faithfulness of `f.left` on morphisms between objects appearing over a point of `R`.
    have aut_eq_id : ∀ (W : Scheme.{0}) (p : R.space.obj (op W))
        (c : (R.objOf p).fst ⟶ (R.objOf p).fst),
        (f.left.app ⟨op W⟩).toFunctor.map c = 𝟙 _ → c = 𝟙 _ := by
      intro W p c hc
      let o := R.objOf p
      let φ : o ⟶ o :=
        { fst := c
          snd := 𝟙 o.snd
          w := by
            calc (f.left.app ⟨op W⟩).toFunctor.map c ≫ o.iso.hom
                = 𝟙 _ ≫ o.iso.hom := by rw [hc]
              _ = o.iso.hom := Category.id_comp _
              _ = o.iso.hom ≫ 𝟙 _ := (Category.comp_id _).symm
              _ = o.iso.hom ≫ (t.app ⟨op W⟩).toFunctor.map (𝟙 o.snd) := by
                  rw [CategoryTheory.Functor.map_id] }
      haveI : Subsingleton (o ⟶ o) := SpaceRep.subsingleton_hom R (op W) o o
      have hφ : φ = 𝟙 o := Subsingleton.elim _ _
      simpa [φ] using congrArg CategoricalPullback.Hom.fst hφ
    have fl_faithful : ∀ (W : Scheme.{0}) (p : R.space.obj (op W))
        (x y : X.X.toSchPseudofunctor.obj ⟨op W⟩)
        (ux : x ≅ (R.objOf p).fst) (uy : y ≅ (R.objOf p).fst)
        (a a' : x ⟶ y),
        (f.left.app ⟨op W⟩).toFunctor.map a =
          (f.left.app ⟨op W⟩).toFunctor.map a' → a = a' := by
      intro W p x y ux uy a a' hmap
      haveI : IsGroupoid (X.X.toSchPseudofunctor.obj ⟨op W⟩) := inferInstance
      haveI : IsIso a' := CategoryTheory.IsGroupoid.all_isIso a'
      let d : (R.objOf p).fst ⟶ (R.objOf p).fst := ux.inv ≫ a ≫ uy.hom
      let d' : (R.objOf p).fst ⟶ (R.objOf p).fst := ux.inv ≫ a' ≫ uy.hom
      have hdmap : (f.left.app ⟨op W⟩).toFunctor.map d =
          (f.left.app ⟨op W⟩).toFunctor.map d' := by
        simp only [d, d', CategoryTheory.Functor.map_comp, hmap]
      have hcomp : (f.left.app ⟨op W⟩).toFunctor.map (d ≫ inv d') = 𝟙 _ := by
        rw [CategoryTheory.Functor.map_comp, hdmap, CategoryTheory.Functor.map_inv]
        exact IsIso.hom_inv_id (f := (f.left.app ⟨op W⟩).toFunctor.map d')
      have hcid := aut_eq_id W p (d ≫ inv d') hcomp
      have hdd : d = d' := by
        calc d = d ≫ 𝟙 _ := (Category.comp_id d).symm
          _ = d ≫ (inv d' ≫ d') := by rw [IsIso.inv_hom_id]
          _ = (d ≫ inv d') ≫ d' := (Category.assoc _ _ _).symm
          _ = 𝟙 _ ≫ d' := by rw [hcid]
          _ = d' := Category.id_comp _
      have hcancel := congrArg (fun m => ux.hom ≫ m ≫ uy.inv) hdd
      simpa [d, d', Category.assoc] using hcancel
    let Rel : ∀ (W : Scheme.{0}),
        CategoricalPullback (δ.app ⟨op W⟩).toFunctor (t'.app ⟨op W⟩).toFunctor →
        (W ⟶ P) → Prop :=
      fun W z l => l ≫ snd = z.snd.down.as
    have rel_ex : ∀ (W : Scheme.{0})
        (z : CategoricalPullback (δ.app ⟨op W⟩).toFunctor (t'.app ⟨op W⟩).toFunctor),
        ∃ l : W ⟶ P, Rel W z l := by
      intro W z
      rcases z with ⟨zf, zs, zi⟩
      rcases zs with ⟨⟨b⟩⟩
      let p1 : R.space.obj (op W) := g1.app (op W) b
      let p2 : R.space.obj (op W) := g2.app (op W) b
      let e_fst : (R.objOf p1).fst ≅ (R.objOf p2).fst :=
        α W ⟨zf, ⟨⟨b⟩⟩, zi⟩
      let e : R.objOf p1 ≅ R.objOf p2 :=
        CategoricalPullback.mkIso e_fst (eqToIso (hS W b)) (by
          change (f.left.app ⟨op W⟩).toFunctor.map (e_fst).hom ≫
              (R.objOf p2).iso.hom =
            (R.objOf p1).iso.hom ≫
              (t.app ⟨op W⟩).toFunctor.map (eqToIso (hS W b)).hom
          rw [hqα W ⟨zf, ⟨⟨b⟩⟩, zi⟩, hcomp_target W b]
          change ((R.objOf (g1.app (op W) b)).iso.hom ≫
              eqToHom (congrArg (fun q => (t.app ⟨op W⟩).toFunctor.obj q) (hS W b)) ≫
              (R.objOf (g2.app (op W) b)).iso.inv) ≫
              (R.objOf (g2.app (op W) b)).iso.hom =
            (R.objOf (g1.app (op W) b)).iso.hom ≫
              (t.app ⟨op W⟩).toFunctor.map (eqToHom (hS W b))
          rw [CategoryTheory.eqToHom_map]
          simp only [Category.assoc]
          rw [show (R.objOf (g2.app (op W) b)).iso.inv ≫
              (R.objOf (g2.app (op W) b)).iso.hom = 𝟙 _ from
            (R.objOf (g2.app (op W) b)).iso.inv_hom_id, Category.comp_id])
      have hpoints : R.pointOf (R.objOf p1) = R.pointOf (R.objOf p2) :=
        (R.pointOf_eq_iff).mpr ⟨e⟩
      rw [R.pointOf_objOf, R.pointOf_objOf] at hpoints
      have hb : g1.app (op W) b = g2.app (op W) b := hpoints
      obtain ⟨l, hl⟩ := lift_of_eq W b hb
      refine ⟨l, ?_⟩
      dsimp only [Rel]
      exact hl
    have rel_surj : ∀ (W : Scheme.{0}) (l : W ⟶ P), ∃ z, Rel W z l := by
      intro W l
      let b : W ⟶ V := l ≫ snd
      have hb1 : fst.app (op W) l = g1.app (op W) b := by
        have h := congrArg (fun η : yoneda.obj P ⟶ R.space => η.app (op W) l) hfst1
        simpa [b] using h
      have hb2 : fst.app (op W) l = g2.app (op W) b := by
        have h := congrArg (fun η : yoneda.obj P ⟶ R.space => η.app (op W) l) hfst2
        simpa [b] using h
      have hgb : g1.app (op W) b = g2.app (op W) b := hb1.symm.trans hb2
      let p : R.space.obj (op W) := g1.app (op W) b
      let p2 : R.space.obj (op W) := g2.app (op W) b
      let x : X.X.toSchPseudofunctor.obj ⟨op W⟩ := (R.objOf p).fst
      have hA1x : ((t'.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).fst = x := hA1 W b
      have hA2x : ((t'.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).snd = x := by
        rw [hA2 W b]
        exact (congrArg (fun q => (R.objOf q).fst) hgb).symm
      have hObj' : R.objOf p = R.objOf p2 := congrArg R.objOf hgb
      let Eiso : (t.app ⟨op W⟩).toFunctor.obj (R.objOf p).snd ≅
          (t.app ⟨op W⟩).toFunctor.obj (R.objOf p2).snd :=
        eqToIso (congrArg (fun q => (t.app ⟨op W⟩).toFunctor.obj q)
          (congrArg CategoricalPullback.snd hObj'))
      have hEeq : hS W b = congrArg CategoricalPullback.snd hObj' :=
        Subsingleton.elim _ _
      let A : ((f.left.app ⟨op W⟩).toFunctor.obj (R.objOf p).fst) ≅
          ((f.left.app ⟨op W⟩).toFunctor.obj (R.objOf p2).fst) :=
        (f.left.app ⟨op W⟩).toFunctor.mapIso
          (eqToIso (congrArg CategoricalPullback.fst hObj'))
      have htarget : ((t'.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).iso = A := by
        rw [ht'iso W b, hΘ_eval W b]
        rw [show hS W b = congrArg CategoricalPullback.snd hObj' from hEeq]
        have htrans := hIsoTransport W (R.objOf p) (R.objOf p2) hObj'
        have h1 : (R.objOf p).iso ≪≫ Eiso ≪≫ (R.objOf p2).iso.symm =
            (A ≪≫ (R.objOf p2).iso ≪≫ Eiso.symm) ≪≫ Eiso ≪≫
              (R.objOf p2).iso.symm :=
          congrArg (fun e => e ≪≫ Eiso ≪≫ (R.objOf p2).iso.symm) htrans
        rw [h1]
        simp only [Iso.trans_assoc]
        rw [Iso.symm_self_id_assoc]
        rw [Iso.self_symm_id, Iso.trans_refl]
      let isoD : (δ.app ⟨op W⟩).toFunctor.obj x ≅
          (t'.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩) :=
        CategoricalPullback.mkIso
          (eA_iso W x ≪≫ eqToIso hA1x.symm)
          (eB_iso W x ≪≫ eqToIso hA2x.symm)
          (by
            change (f.left.app ⟨op W⟩).toFunctor.map
                ((eA_iso W x ≪≫ eqToIso hA1x.symm).hom) ≫
                ((t'.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).iso.hom =
              ((δ.app ⟨op W⟩).toFunctor.obj x).iso.hom ≫
                (f.left.app ⟨op W⟩).toFunctor.map
                  ((eB_iso W x ≪≫ eqToIso hA2x.symm).hom)
            simp only [Iso.trans_hom, CategoryTheory.Functor.map_comp,
              CategoryTheory.eqToIso.hom, CategoryTheory.eqToHom_map]
            dsimp only [eA_iso, eB_iso]
            rw [hcompat_app W x]
            simp only [Category.assoc]
            haveI : IsIso (((δ.app ⟨op W⟩).toFunctor.obj x).iso.hom) := inferInstance
            haveI : IsIso ((f.left.app ⟨op W⟩).toFunctor.map
                ((eB.hom.as.app ⟨op W⟩).toNatTrans.app x)) := by
              change IsIso (((f.left.app ⟨op W⟩).toFunctor.mapIso (eB_iso W x)).hom)
              infer_instance
            rw [cancel_epi (((δ.app ⟨op W⟩).toFunctor.obj x).iso.hom)]
            rw [cancel_epi ((f.left.app ⟨op W⟩).toFunctor.map
              ((eB.hom.as.app ⟨op W⟩).toNatTrans.app x))]
            change eqToHom (congrArg (f.left.app ⟨op W⟩).toFunctor.obj hA1x.symm) ≫
                ((t'.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).iso.hom =
              eqToHom (congrArg (f.left.app ⟨op W⟩).toFunctor.obj hA2x.symm)
            rw [htarget]
            have hA_hom : A.hom = eqToHom (congrArg (f.left.app ⟨op W⟩).toFunctor.obj
                (congrArg CategoricalPullback.fst hObj')) := by
              dsimp only [A]
              rw [CategoryTheory.Functor.mapIso_hom, CategoryTheory.eqToIso.hom,
                CategoryTheory.eqToHom_map]
            rw [hA_hom]
            have hfstproof : congrArg CategoricalPullback.fst hObj' =
                hA1x.trans hA2x.symm := Subsingleton.elim _ _
            rw [hfstproof]
            rw [show congrArg (f.left.app ⟨op W⟩).toFunctor.obj (hA1x.trans hA2x.symm) =
                (congrArg (f.left.app ⟨op W⟩).toFunctor.obj hA1x).trans
                  (congrArg (f.left.app ⟨op W⟩).toFunctor.obj (hA2x.symm)) from rfl]
            rw [eqToHom_trans])
      refine ⟨⟨x, ⟨⟨b⟩⟩, isoD⟩, ?_⟩
      dsimp only [Rel]
    have rel_congr : ∀ (W : Scheme.{0})
        (z z' : CategoricalPullback (δ.app ⟨op W⟩).toFunctor (t'.app ⟨op W⟩).toFunctor)
        (l : W ⟶ P), (z ⟶ z') → Rel W z l → Rel W z' l := by
      intro W z z' l φ h
      haveI := schemeStack_isDiscrete V W
      have hobj : z.snd = z'.snd := IsDiscrete.eq_of_hom φ.snd
      dsimp only [Rel]
      rw [h]
      exact congrArg (fun x => x.down.as) hobj
    have rel_uniq : ∀ (W : Scheme.{0})
        (z : CategoricalPullback (δ.app ⟨op W⟩).toFunctor (t'.app ⟨op W⟩).toFunctor)
        (l l' : W ⟶ P), Rel W z l → Rel W z l' → l = l' := by
      intro W z l l' hl hl'
      dsimp only [Rel] at hl hl'
      have hcomp : l ≫ snd = l' ≫ snd := hl.trans hl'.symm
      apply yoneda.map_injective
      apply hpb.hom_ext
      · calc yoneda.map l ≫ fst
            = yoneda.map l ≫ (yoneda.map snd ≫ g1) := by rw [hfst1]
          _ = (yoneda.map l ≫ yoneda.map snd) ≫ g1 := (Category.assoc _ _ _).symm
          _ = yoneda.map (l ≫ snd) ≫ g1 := by rw [Functor.map_comp]
          _ = yoneda.map (l' ≫ snd) ≫ g1 := by rw [hcomp]
          _ = yoneda.map l' ≫ (yoneda.map snd ≫ g1) := by rw [Functor.map_comp, Category.assoc]
          _ = yoneda.map l' ≫ fst := by rw [← hfst1]
      · rw [← Functor.map_comp, ← Functor.map_comp, hcomp]
    have rel_over : ∀ (W : Scheme.{0})
        (z : CategoricalPullback (δ.app ⟨op W⟩).toFunctor (t'.app ⟨op W⟩).toFunctor)
        (l : W ⟶ P), Rel W z l → l ≫ snd = z.snd.down.as := by
      intro W z l h
      dsimp only [Rel] at h
      exact h
    have rel_inj : ∀ (W : Scheme.{0})
        (z z' : CategoricalPullback (δ.app ⟨op W⟩).toFunctor (t'.app ⟨op W⟩).toFunctor)
        (l : W ⟶ P), Rel W z l → Rel W z' l → Nonempty (z ≅ z') := by
      intro W z z' l hz hz'
      rcases z with ⟨zf, zs, zi⟩
      rcases z' with ⟨zf', zs', zi'⟩
      rcases zs with ⟨⟨b⟩⟩
      rcases zs' with ⟨⟨b'⟩⟩
      dsimp only [Rel] at hz hz'
      have hb : b = b' := hz.symm.trans hz'
      cases hb
      let p1 : R.space.obj (op W) := g1.app (op W) b
      let x1 : X.X.toSchPseudofunctor.obj ⟨op W⟩ := (R.objOf p1).fst
      have hA1' : ((t'.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).fst = x1 := hA1 W b
      let fstIso : ∀ {W : Scheme.{0}}
          (w : CategoricalPullback (δ.app ⟨op W⟩).toFunctor (t'.app ⟨op W⟩).toFunctor),
          ((δ.app ⟨op W⟩).toFunctor.obj w.fst).fst ≅
            ((t'.app ⟨op W⟩).toFunctor.obj w.snd).fst := fun w =>
        ⟨w.iso.hom.fst, w.iso.inv.fst,
          congrArg CategoricalPullback.Hom.fst w.iso.hom_inv_id,
          congrArg CategoricalPullback.Hom.fst w.iso.inv_hom_id⟩
      let sndIso : ∀ {W : Scheme.{0}}
          (w : CategoricalPullback (δ.app ⟨op W⟩).toFunctor (t'.app ⟨op W⟩).toFunctor),
          ((δ.app ⟨op W⟩).toFunctor.obj w.fst).snd ≅
            ((t'.app ⟨op W⟩).toFunctor.obj w.snd).snd := fun w =>
        ⟨w.iso.hom.snd, w.iso.inv.snd,
          congrArg CategoricalPullback.Hom.snd w.iso.hom_inv_id,
          congrArg CategoricalPullback.Hom.snd w.iso.inv_hom_id⟩
      have hx : zf ≅ x1 :=
        (eA_iso W zf).symm ≪≫ fstIso (W := W) (w := ⟨zf, ⟨⟨b⟩⟩, zi⟩) ≪≫
          eqToIso hA1'
      have hA1'' : ((t'.app ⟨op W⟩).toFunctor.obj (⟨⟨b⟩⟩)).fst = x1 := hA1 W b
      have hx' : zf' ≅ x1 :=
        (eA_iso W zf').symm ≪≫ fstIso (W := W) (w := ⟨zf', ⟨⟨b⟩⟩, zi'⟩) ≪≫
          eqToIso hA1''
      let w : (δ.app ⟨op W⟩).toFunctor.obj zf ≅ (δ.app ⟨op W⟩).toFunctor.obj zf' :=
        zi ≪≫ zi'.symm
      let a : zf ⟶ zf' :=
        (eA_iso W zf).inv ≫ w.hom.fst ≫ (eA_iso W zf').hom
      have hA_nat : ((δ.app ⟨op W⟩).toFunctor.map a).fst ≫
            (eA.hom.as.app ⟨op W⟩).toNatTrans.app zf' =
          (eA.hom.as.app ⟨op W⟩).toNatTrans.app zf ≫ a :=
        (eA.hom.as.app ⟨op W⟩).toNatTrans.naturality a
      have hfst_eq : ((δ.app ⟨op W⟩).toFunctor.map a).fst = w.hom.fst := by
        have h' : ((δ.app ⟨op W⟩).toFunctor.map a).fst ≫
            (eA_iso W zf').hom = (eA_iso W zf).hom ≫ a := hA_nat
        have h2 := congrArg (fun m => m ≫ (eA_iso W zf').inv) h'
        simpa [a, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id] using h2
      have hB_nat : ((δ.app ⟨op W⟩).toFunctor.map a).snd ≫
            (eB.hom.as.app ⟨op W⟩).toNatTrans.app zf' =
          (eB.hom.as.app ⟨op W⟩).toNatTrans.app zf ≫ a :=
        (eB.hom.as.app ⟨op W⟩).toNatTrans.naturality a
      have hsnd_formula : ((δ.app ⟨op W⟩).toFunctor.map a).snd =
          (eB_iso W zf).hom ≫ a ≫ (eB_iso W zf').inv := by
        have h' : ((δ.app ⟨op W⟩).toFunctor.map a).snd ≫
            (eB_iso W zf').hom = (eB_iso W zf).hom ≫ a := hB_nat
        have h2 := congrArg (fun m => m ≫ (eB_iso W zf').inv) h'
        simpa [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id] using h2
      have hfl_snd : (f.left.app ⟨op W⟩).toFunctor.map
            ((δ.app ⟨op W⟩).toFunctor.map a).snd =
          (f.left.app ⟨op W⟩).toFunctor.map w.hom.snd := by
        let δzf : CategoricalPullback (f.left.app ⟨op W⟩).toFunctor
            (f.left.app ⟨op W⟩).toFunctor := (δ.app ⟨op W⟩).toFunctor.obj zf
        have hwA := ((δ.app ⟨op W⟩).toFunctor.map a).w
        have hww := w.hom.w
        rw [hfst_eq] at hwA
        have hcancel := congrArg (fun m => δzf.iso.inv ≫ m) (hwA.symm.trans hww)
        simpa [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] using hcancel
      have hsnd_eq : ((δ.app ⟨op W⟩).toFunctor.map a).snd = w.hom.snd := by
        have ux : ((δ.app ⟨op W⟩).toFunctor.obj zf).snd ≅ x1 :=
          (eB_iso W zf) ≪≫ hx
        have uy : ((δ.app ⟨op W⟩).toFunctor.obj zf').snd ≅ x1 :=
          (eB_iso W zf') ≪≫ hx'
        exact fl_faithful W p1 _ _ ux uy _ _ hfl_snd
      have hδa : (δ.app ⟨op W⟩).toFunctor.map a = w.hom := by
        apply CategoricalPullback.hom_ext
        · exact hfst_eq
        · exact hsnd_eq
      let φ : (⟨zf, ⟨⟨b⟩⟩, zi⟩ :
          CategoricalPullback (δ.app ⟨op W⟩).toFunctor (t'.app ⟨op W⟩).toFunctor) ⟶
          ⟨zf', ⟨⟨b⟩⟩, zi'⟩ :=
        { fst := a
          snd := 𝟙 ((⟨⟨b⟩⟩ : (schemeStack V).toSchPseudofunctor.obj ⟨op W⟩))
          w := by
            rw [hδa]
            change w.hom ≫ zi'.hom = zi.hom ≫
              (t'.app ⟨op W⟩).toFunctor.map
                (𝟙 ((⟨⟨b⟩⟩ : (schemeStack V).toSchPseudofunctor.obj ⟨op W⟩)))
            rw [Iso.trans_hom, Iso.symm_hom]
            rw [Category.assoc, show zi'.inv ≫ zi'.hom = 𝟙 _ from zi'.inv_hom_id,
              Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id] }
      haveI : IsGroupoid (X.X.toSchPseudofunctor.obj ⟨op W⟩) := inferInstance
      haveI : IsIso φ := by
        rw [CategoricalPullback.isIso_iff]
        constructor
        · exact CategoryTheory.IsGroupoid.all_isIso a
        · infer_instance
      exact ⟨asIso φ⟩
    have rel_res : ∀ (W V' : Scheme.{0}) (v : V' ⟶ W)
        (z : CategoricalPullback (δ.app ⟨op W⟩).toFunctor (t'.app ⟨op W⟩).toFunctor)
        (l : W ⟶ P), Rel W z l →
        Rel V' ((TauCeti.Stack.twoFiberProduct.map δ t' v.op).obj z) (v ≫ l) := by
      intro W V' v z l h
      dsimp only [Rel] at h ⊢
      rw [show (v ≫ l) ≫ snd = v ≫ (l ≫ snd) by exact Category.assoc _ _ _]
      rw [h]
      change v ≫ z.snd.down.as =
        (((((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj V))).map
          v.op.toLoc).toFunctor).obj z.snd).down.as
      rw [CategoryTheory.Pseudofunctor.ofPresheaf_map_obj]
      rfl
    have hrel := SpaceRep.exists_iso_yoneda_of_pointRelation Rδ snd Rel
      rel_ex rel_uniq rel_congr rel_inj rel_res rel_surj rel_over
    obtain ⟨e, he, hRel⟩ := hrel
    have hprop : IsProperHom (yoneda.map snd) := (isProperHom_iff_of_iso e he).mp hRδ
    have hclosedPts : IsClosedMap (Points.map (yoneda.map snd)) :=
      isClosedMap_of_isUniversallyClosedHom (yoneda.map snd) ((isProperHom_iff _).mp hprop).2.2
    exact isClosedMap_of_pointsMap_yoneda_map snd hclosedPts

end HodgeAtoms.Stack

end

