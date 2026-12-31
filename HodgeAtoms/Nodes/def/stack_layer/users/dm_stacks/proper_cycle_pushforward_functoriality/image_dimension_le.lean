module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.Topology.KrullDimension.ClosedCover
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# A morphism with dense image does not raise dimension
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
open scoped TensorProduct

/-- Let `k` be a field, `W`, `V` integral closed substacks of stacks `X`, `Y` over `Spec k`, and
`q : W ⟶ V` a proper morphism over `k` whose image on point spaces is dense in `|V|`. Then
`dim V ≤ dim W`. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.image_dimension_le"]
theorem image_dimension_le {k : Type u} [Field k]
    {X Y : StackOver (Spec (CommRingCat.of k))}
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (_hproper : IsProperMorphismDMStacks
      (closedSubstack_inherits_stack_properties X W)
      (closedSubstack_inherits_stack_properties Y V) q)
    (_hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology _)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints V.W.toStack))}) :
    V.dimension ≤ W.dimension := by
  classical
  -- Step 1: Étale surjective atlas of `V` and its finite-type structure map over `Spec k`.
  have hW_props := closedSubstack_inherits_stack_properties X W
  have hV_props := closedSubstack_inherits_stack_properties Y V
  obtain ⟨U_V, p_V, hpVE, hpVS⟩ := V.etaleAtlas_exists
  have hdimV : topologicalKrullDim U_V = V.dimension := V.dimension_eq_atlas U_V p_V hpVE hpVS
  have hEtaleToSmooth : ∀ {F : SchPseudofunctor.{u}} {U' : Scheme.{u}}
      (p : (schemeStack U').toSchPseudofunctor.StrongTrans F),
      IsRepresentableWith (HoldsViaSome @Etale) p →
      IsRepresentableWith (HoldsViaSome @Smooth) p := by
    intro F U' p ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := h3 T t
    exact ⟨R, π, by have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ; infer_instance⟩
  let A_V : SmoothAtlas V.W.toStack.toSchPseudofunctor :=
    { U := U_V
      map := p_V
      isSmooth := hEtaleToSmooth p_V hpVE
      isSurjective := hpVS }
  let sV : U_V ⟶ Spec (CommRingCat.of k) :=
    (V.W.toStackOver Y).str ((p_V.app (.mk (op U_V))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U_V ⟶ U_V)) from ⟨⟨𝟙 U_V⟩⟩))
  have hsV_lft : LocallyOfFiniteType sV := by
    have hV_lft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack (V.W.toStackOver Y) := by
      rcases hV_props.2.2 with ⟨hAlg, A, -, hLFT⟩
      exact ⟨hAlg, A, hLFT⟩
    exact ((finite_type_atlas_criterion (V.W.toStackOver Y) hV_props.1.isAlgebraicStack).1.mpr
      hV_lft) A_V
  -- Step 2: 2-fibre product `P = W ×_V h_{U_V}` and its étale surjective atlas `a : h_U ⟶ P`.
  let P : StackInGroupoids.{u} := twoFibreProductStack q.left p_V
  let pr₁ : StackInGroupoids.Hom P W.W.toStack := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left p_V
  let pr₂ : StackInGroupoids.Hom P (schemeStack U_V) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left p_V
  have hpr₁_baseChange : ∀ (PropB : BaseHomProperty.{u}),
      IsRepresentableWith PropB p_V → IsRepresentableWith PropB pr₁ := by
    intro PropB hpV
    refine ⟨P.isGroupoid, W.W.toStack.isGroupoid, fun T t => ?_⟩
    let qL : StackInGroupoids.Hom W.W.toStack V.W.toStack := q.left
    let tq : (schemeStack T).toSchPseudofunctor.StrongTrans V.W.toStack.toSchPseudofunctor :=
      t.vcomp qL
    obtain ⟨R, hR⟩ := hpV.2.2 T tq
    -- Equivalence `CategoricalPullback p_V (t ≫ q) ≃ CategoricalPullback pr₁ t` preserving `snd`.
    let E (b : Scheme.{u}ᵒᵖ) :
        Limits.CategoricalPullback (p_V.app ⟨b⟩).toFunctor (tq.app ⟨b⟩).toFunctor ⥤
          Limits.CategoricalPullback (pr₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun z =>
          { fst := ⟨(t.app ⟨b⟩).toFunctor.obj z.snd, z.fst, z.iso.symm⟩
            snd := z.snd
            iso := Iso.refl _ }
        map := fun {z z'} k =>
          { fst := ⟨(t.app ⟨b⟩).toFunctor.map k.snd, k.fst, k.w'⟩
            snd := k.snd
            w := by
              change (t.app ⟨b⟩).toFunctor.map k.snd ≫ 𝟙 _ = 𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map k.snd
              rw [Category.comp_id, Category.id_comp] }
        map_id := fun z => by
          apply Limits.CategoricalPullback.hom_ext
          · apply Limits.CategoricalPullback.hom_ext
            · exact CategoryTheory.Functor.map_id _ _
            · rfl
          · rfl
        map_comp := fun k₁ k₂ => by
          apply Limits.CategoricalPullback.hom_ext
          · apply Limits.CategoricalPullback.hom_ext
            · exact CategoryTheory.Functor.map_comp _ _ _
            · rfl
          · rfl }
    let I (b : Scheme.{u}ᵒᵖ) :
        Limits.CategoricalPullback (pr₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          Limits.CategoricalPullback (p_V.app ⟨b⟩).toFunctor (tq.app ⟨b⟩).toFunctor :=
      { obj := fun w =>
          { fst := w.fst.snd
            snd := w.snd
            iso := w.fst.iso.symm ≪≫ (qL.app ⟨b⟩).toFunctor.mapIso w.iso }
        map := fun {w w'} k =>
          { fst := k.fst.snd
            snd := k.snd
            w := by
              change (p_V.app ⟨b⟩).toFunctor.map k.fst.snd ≫
                  (w'.fst.iso.inv ≫ (qL.app ⟨b⟩).toFunctor.map w'.iso.hom) =
                (w.fst.iso.inv ≫ (qL.app ⟨b⟩).toFunctor.map w.iso.hom) ≫
                  (qL.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)
              erw [← Category.assoc, k.fst.w', Category.assoc, Category.assoc,
                ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
              congr 2
              exact k.w }
        map_id := fun w => by
          apply Limits.CategoricalPullback.hom_ext <;> rfl
        map_comp := fun k₁ k₂ => by
          apply Limits.CategoricalPullback.hom_ext <;> rfl }
    have hE_eq : ∀ b : Scheme.{u}ᵒᵖ, (E b).IsEquivalence := fun b => by
      let eqv : Equivalence
          (Limits.CategoricalPullback (p_V.app ⟨b⟩).toFunctor (tq.app ⟨b⟩).toFunctor)
          (Limits.CategoricalPullback (pr₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :=
        CategoryTheory.Equivalence.mk (E b) (I b)
          (NatIso.ofComponents
            (fun z => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
              change (p_V.app ⟨b⟩).toFunctor.map (𝟙 _) ≫
                  (z.iso.hom ≫ (qL.app ⟨b⟩).toFunctor.map (𝟙 _)) =
                z.iso.hom ≫ (tq.app ⟨b⟩).toFunctor.map (𝟙 _)
              erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]))
            (fun k => by
              apply Limits.CategoricalPullback.hom_ext
              · change k.fst ≫ 𝟙 _ = 𝟙 _ ≫ k.fst; rw [Category.comp_id, Category.id_comp]
              · change k.snd ≫ 𝟙 _ = 𝟙 _ ≫ k.snd; rw [Category.comp_id, Category.id_comp]))
          (NatIso.ofComponents
            (fun w => Limits.CategoricalPullback.mkIso
              (Limits.CategoricalPullback.mkIso w.iso.symm (Iso.refl _) (by
                change (qL.app ⟨b⟩).toFunctor.map w.iso.inv ≫ w.fst.iso.hom =
                  ((qL.app ⟨b⟩).toFunctor.map w.iso.inv ≫ w.fst.iso.hom) ≫
                    (p_V.app ⟨b⟩).toFunctor.map (𝟙 _)
                erw [CategoryTheory.Functor.map_id, Category.comp_id]))
              (Iso.refl _) (by
                change w.iso.inv ≫ w.iso.hom = 𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 _)
                erw [Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]))
            (fun {w w'} k => by
              apply Limits.CategoricalPullback.hom_ext
              · apply Limits.CategoricalPullback.hom_ext
                · exact k.w'
                · change k.fst.snd ≫ 𝟙 _ = 𝟙 _ ≫ k.fst.snd; rw [Category.comp_id, Category.id_comp]
              · change k.snd ≫ 𝟙 _ = 𝟙 _ ≫ k.snd; rw [Category.comp_id, Category.id_comp]))
      exact eqv.isEquivalence_functor
    have h2fp_iso : ∀ {F G H : SchPseudofunctor.{u}} (f₁ : F.StrongTrans G) (g₁ : H.StrongTrans G)
        {a b : Scheme.{u}ᵒᵖ} (u : a ⟶ b)
        (x : Limits.CategoricalPullback (f₁.app ⟨a⟩).toFunctor (g₁.app ⟨a⟩).toFunctor),
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₁ g₁ u).obj x).iso.hom =
          (f₁.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            (G.map u.toLoc).toFunctor.map x.iso.hom ≫
            (g₁.naturality u.toLoc).inv.toNatTrans.app x.snd := by
      intro F G H f₁ g₁ a b u x
      rfl
    have hE_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_V tq u ⋙ E b' ≅ E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pr₁ t u := by
      intro b b' u
      let natT := Cat.Hom.toNatIso (t.naturality u.toLoc)
      let natQ := Cat.Hom.toNatIso (qL.naturality u.toLoc)
      let natP := Cat.Hom.toNatIso (p_V.naturality u.toLoc)
      let natTQ := Cat.Hom.toNatIso (tq.naturality u.toLoc)
      refine NatIso.ofComponents (fun z => Limits.CategoricalPullback.mkIso
        (Limits.CategoricalPullback.mkIso (natT.app z.snd) (Iso.refl _) ?_)
        (Iso.refl _) ?_) ?_
      · -- Inner square compatibility in `V(b')`
        have hTQ : natTQ.hom.app z.snd =
            (qL.app ⟨b'⟩).toFunctor.map (natT.hom.app z.snd) ≫
              natQ.hom.app ((t.app ⟨b⟩).toFunctor.obj z.snd) :=
          Pseudofunctor.StrongTrans.comp_naturality_hom_app t qL u.toLoc z.snd
        have h1 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_V tq u).obj z).iso.hom =
            natP.hom.app z.fst ≫
              (V.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom ≫
              natTQ.inv.app z.snd := h2fp_iso p_V tq u z
        have h2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qL p_V u).obj ((E b).obj z).fst).iso.hom =
            natQ.hom.app ((t.app ⟨b⟩).toFunctor.obj z.snd) ≫
              (V.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.inv ≫
              natP.inv.app z.fst := h2fp_iso qL p_V u ((E b).obj z).fst
        change (qL.app ⟨b'⟩).toFunctor.map (natT.hom.app z.snd) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qL p_V u).obj ((E b).obj z).fst).iso.hom =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_V tq u).obj z).iso.inv ≫
            (p_V.app ⟨b'⟩).toFunctor.map (𝟙 _)
        erw [CategoryTheory.Functor.map_id, Category.comp_id]
        apply (cancel_epi ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_V tq u).obj z).iso.hom).mp
        erw [Iso.hom_inv_id]
        erw [h1, h2]
        have hmid : natTQ.inv.app z.snd ≫
            ((qL.app ⟨b'⟩).toFunctor.map (natT.hom.app z.snd) ≫
              natQ.hom.app ((t.app ⟨b⟩).toFunctor.obj z.snd)) = 𝟙 _ := by
          erw [← hTQ]
          exact natTQ.inv_hom_id_app z.snd
        have hmid' : (V.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom ≫
            (V.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.inv = 𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp, z.iso.hom_inv_id, CategoryTheory.Functor.map_id]
        have h12 : natTQ.inv.app z.snd ≫
            (qL.app ⟨b'⟩).toFunctor.map (natT.hom.app z.snd) ≫
            natQ.hom.app ((t.app ⟨b⟩).toFunctor.obj z.snd) ≫
            (V.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.inv ≫
            natP.inv.app z.fst =
            (V.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.inv ≫
            natP.inv.app z.fst := by
          erw [← Category.assoc ((qL.app ⟨b'⟩).toFunctor.map (natT.hom.app z.snd))
            (natQ.hom.app ((t.app ⟨b⟩).toFunctor.obj z.snd))]
          erw [← Category.assoc (natTQ.inv.app z.snd)]
          erw [hmid, Category.id_comp]
          rfl
        have h13 : (V.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom ≫
            (V.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.inv ≫
            natP.inv.app z.fst = natP.inv.app z.fst := by
          erw [← Category.assoc, hmid', Category.id_comp]
        erw [Category.assoc, Category.assoc, h12, h13]
        exact natP.hom_inv_id_app z.fst
      · -- Outer square compatibility in `W(b')`
        have h3 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pr₁ t u).obj ((E b).obj z)).iso.hom =
            (pr₁.naturality u.toLoc).hom.toNatTrans.app ((E b).obj z).fst ≫
              (W.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫
              natT.inv.app z.snd := h2fp_iso pr₁ t u ((E b).obj z)
        have hpr1_id : (pr₁.naturality u.toLoc).hom.toNatTrans.app ((E b).obj z).fst = 𝟙 _ := rfl
        change natT.hom.app z.snd ≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pr₁ t u).obj ((E b).obj z)).iso.hom =
          𝟙 _ ≫ (t.app ⟨b'⟩).toFunctor.map (𝟙 _)
        erw [h3, hpr1_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.id_comp, Category.id_comp]
        exact natT.hom_inv_id_app z.snd
      · -- Naturality
        intro z₁ z₂ k
        apply Limits.CategoricalPullback.hom_ext
        · apply Limits.CategoricalPullback.hom_ext
          · exact natT.hom.naturality k.snd
          · change ((schemeStack U_V).toSchPseudofunctor.map u.toLoc).toFunctor.map k.fst ≫ 𝟙 _ =
              𝟙 _ ≫ ((schemeStack U_V).toSchPseudofunctor.map u.toLoc).toFunctor.map k.fst
            rw [Category.comp_id, Category.id_comp]
        · change ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map k.snd ≫ 𝟙 _ =
            𝟙 _ ≫ ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map k.snd
          rw [Category.comp_id, Category.id_comp]
    let R' : SpaceRep pr₁ t :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ E b
        isEquivalence := fun b => by
          have := R.isEquivalence b
          have := hE_eq b
          infer_instance
        naturality := fun u =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R.naturality u) (E _) ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv _) (hE_nat u) ≪≫
            (Functor.associator _ _ _).symm }
    exact ⟨R', hR⟩
  have hP_dm : IsDeligneMumford P :=
    dmStackFibreProduct_isDeligneMumford q.left p_V hW_props.1 hV_props.1
      (schemeStack_isDeligneMumford U_V)
  obtain ⟨U, a, haE, haS⟩ := hP_dm.exists_etale_atlas
  have hdimW : topologicalKrullDim U = W.dimension := by
    refine W.dimension_eq_atlas U (a.vcomp pr₁) ?_ ?_
    · exact compositionRepresentableEtale a pr₁ haE (hpr₁_baseChange _ hpVE)
    · exact compositionRepresentableSurjective a pr₁ haE haS (hpr₁_baseChange _ hpVS)
  let A_P : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} q.left p_V) :=
    { U := U
      map := a
      isSmooth := hEtaleToSmooth a haE
      isSurjective := haS }
  let f : U ⟶ U_V :=
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj U_V) (a.vcomp pr₂))
  have hf_lft : LocallyOfFiniteType f := _hproper.2.1 U_V p_V A_P
  -- Step 3: Point-space maps `pT : |P| → |h_{U_V}|` and `e_UV : U_V ≃ₜ |h_{U_V}|`.
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points P) :=
    dmFiniteTypeProperStacks.pointsTopology P
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack U_V)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack U_V)
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  let pT : dmFiniteTypeProperStacks.points P →
      dmFiniteTypeProperStacks.points (schemeStack U_V) :=
    Classical.choose (points_map_continuous (X := P) (Y := schemeStack U_V) pr₂)
  have hpT_spec := Classical.choose_spec (points_map_continuous (X := P) (Y := schemeStack U_V) pr₂)
  let e_UV : U_V → dmFiniteTypeProperStacks.points (schemeStack U_V) :=
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U_V).toSchPseudofunctor)
  have he_UV : IsHomeomorph e_UV := isHomeomorph_stackPointsOfScheme_id U_V
  have hpT_comp : ∀ u : U, pT (StackPoints.ofScheme a u) = e_UV (f.base u) := by
    intro u
    have hpt : pT (StackPoints.ofScheme a u) = StackPoints.ofScheme (a.vcomp pr₂) u :=
      hpT_spec.2 U a u
    rw [hpt]
    have hf_eq : yoneda.map f = homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj U_V)
        (a.vcomp pr₂) := yoneda.map_preimage _
    have hf_app : pt (yoneda.obj U_V)
        (((a.vcomp pr₂).app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) = f := by
      have h := congrArg (fun τ : yoneda.obj U ⟶ yoneda.obj U_V => (τ.app (op U)) (𝟙 U)) hf_eq
      change 𝟙 U ≫ f = pt (yoneda.obj U_V)
          (((a.vcomp pr₂).app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩) at h
      rw [Category.id_comp] at h
      exact h.symm
    refine Quot.sound ⟨Spec (U.residueField u),
      ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (f.residueFieldMap u), ⟨?_⟩⟩
    have hcomm : Spec.map (f.residueFieldMap u) ≫ U_V.fromSpecResidueField (f.base u) =
        U.fromSpecResidueField u ≫ f := by
      simp
    refine eqToIso ?_
    apply ULift.ext
    apply Discrete.ext
    change 𝟙 _ ≫ U.fromSpecResidueField u ≫
        pt (yoneda.obj U_V) (((a.vcomp pr₂).app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩) =
      Spec.map (f.residueFieldMap u) ≫ U_V.fromSpecResidueField (f.base u) ≫ 𝟙 U_V
    rw [hf_app, Category.id_comp, Category.comp_id, hcomm]
  have hpT_dense : DenseRange pT := by
    -- First show `pT` agrees with the canonical field-point map `g` from `stackPoints_map_continuous`.
    obtain ⟨g, -, hg_field⟩ := stackPoints_map_continuous (X := P) (Y := schemeStack U_V) pr₂
    have ha_props := points_atlas_and_space_agreement.2 (X := P) A_P
    have hpT_eq_g : ∀ w : dmFiniteTypeProperStacks.points P, pT w = g w := by
      intro w
      obtain ⟨u, rfl⟩ := ha_props.2.2 w
      change pT (StackPoints.ofScheme a u) = g (StackPoints.ofScheme a u)
      have h1 : pT (StackPoints.ofScheme a u) = StackPoints.ofScheme (a.vcomp pr₂) u :=
        hpT_spec.2 U a u
      have h2 : g (StackPoints.ofScheme a u) =
          (Quot.mk _ ⟨Spec (U.residueField u),
            ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (pr₂.app ⟨op (Spec (U.residueField u))⟩).toFunctor.obj
              ((P.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj
                ((a.app ⟨op U⟩).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))⟩ :
            StackPoints (schemeStack U_V)) :=
        hg_field ⟨Spec (U.residueField u), ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (P.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj
            ((a.app ⟨op U⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))⟩
      rw [h1, h2]
      refine Quot.sound ⟨Spec (U.residueField u),
        ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso ((schemeStack U_V).toSchPseudofunctor.mapId
          (.mk (op (Spec (U.residueField u)))))).app _ ≪≫
        (Cat.Hom.toNatIso (pr₂.naturality (U.fromSpecResidueField u).op.toLoc)).symm.app _ ≪≫
        (Cat.Hom.toNatIso ((schemeStack U_V).toSchPseudofunctor.mapId
          (.mk (op (Spec (U.residueField u)))))).symm.app _
    -- Prove that the defining relation of `StackPoints V.W.toStack` is an equivalence relation.
    let RV := fun a b : StackFieldPoint V.W.toStack.toSchPseudofunctor =>
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty ((V.W.toStack.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
          (V.W.toStack.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)
    have hRV_exact : ∀ a b, (Quot.mk RV a : StackPoints V.W.toStack) = Quot.mk RV b → RV a b := by
      intro a b hab
      have hrefl : ∀ x, RV x x := fun x => ⟨x.S, x.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
      have hsymm : ∀ x y, RV x y → RV y x := fun _ _ ⟨L, hL, i, j, ⟨e⟩⟩ => ⟨L, hL, j, i, ⟨e.symm⟩⟩
      have htrans : ∀ x y z, RV x y → RV y z → RV x z := by
        rintro x y z ⟨L₁, hL₁, i₁, j₁, ⟨e₁⟩⟩ ⟨L₂, hL₂, i₂, j₂, ⟨e₂⟩⟩
        rcases hL₁ with ⟨K₁, hK₁, ⟨eK₁⟩⟩
        rcases y.isSpecOfField with ⟨K₂, hK₂, ⟨eK₂⟩⟩
        rcases hL₂ with ⟨K₃, hK₃, ⟨eK₃⟩⟩
        let _ : Field K₁ := hK₁.toField
        let _ : Field K₂ := hK₂.toField
        let _ : Field K₃ := hK₃.toField
        let φ₁ : K₂ ⟶ K₁ := Spec.preimage (eK₁.inv ≫ j₁ ≫ eK₂.hom)
        let φ₂ : K₂ ⟶ K₃ := Spec.preimage (eK₃.inv ≫ i₂ ≫ eK₂.hom)
        let _ : Algebra K₂ K₁ := φ₁.hom.toAlgebra
        let _ : Algebra K₂ K₃ := φ₂.hom.toAlgebra
        have hNT : Nontrivial (TensorProduct K₂ K₁ K₃) := by
          obtain ⟨ℓ₁, hℓ₁⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K₂ K₁)
            (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K₂ K₁)))
          obtain ⟨ℓ₃, hℓ₃⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K₂ K₃)
            (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K₂ K₃)))
          let bil : K₁ →ₗ[K₂] K₃ →ₗ[K₂] K₂ :=
            LinearMap.mk₂ K₂ (fun a c => ℓ₁ a * ℓ₃ c)
              (fun a₁ a₂ c => by simp [add_mul])
              (fun r a c => by simp [mul_assoc])
              (fun a c₁ c₂ => by simp [mul_add])
              (fun r a c => by simp [mul_left_comm])
          refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
          have hev := congrArg (TensorProduct.lift bil) h10
          have h1_1 : ℓ₁ 1 = 1 := by simpa using LinearMap.congr_fun hℓ₁ 1
          have h3_1 : ℓ₃ 1 = 1 := by simpa using LinearMap.congr_fun hℓ₃ 1
          change ℓ₁ 1 * ℓ₃ 1 = 0 at hev
          rw [h1_1, h3_1, mul_one] at hev
          exact one_ne_zero hev
        obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct K₂ K₁ K₃)
        let K₄ : CommRingCat.{u} := CommRingCat.of (TensorProduct K₂ K₁ K₃ ⧸ m)
        let qm : CommRingCat.of (TensorProduct K₂ K₁ K₃) ⟶ K₄ :=
          CommRingCat.ofHom (Ideal.Quotient.mk m)
        let ψ₁ : K₁ ⟶ K₄ :=
          CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := K₂) (S := K₂) (A := K₁) (B := K₃)).toRingHom ≫ qm
        let ψ₂ : K₃ ⟶ K₄ :=
          CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K₂) (A := K₁) (B := K₃)).toRingHom ≫ qm
        have hψ : φ₁ ≫ ψ₁ = φ₂ ≫ ψ₂ := by
          ext r
          change Ideal.Quotient.mk m (algebraMap K₂ K₁ r ⊗ₜ[K₂] (1 : K₃)) =
            Ideal.Quotient.mk m ((1 : K₁) ⊗ₜ[K₂] algebraMap K₂ K₃ r)
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            TensorProduct.smul_tmul]
        let p₁ : Spec K₄ ⟶ L₁ := Spec.map ψ₁ ≫ eK₁.inv
        let p₂ : Spec K₄ ⟶ L₂ := Spec.map ψ₂ ≫ eK₃.inv
        have hp_comm : p₁ ≫ j₁ = p₂ ≫ i₂ := by
          apply (cancel_mono eK₂.hom).mp
          simp only [Category.assoc]
          calc p₁ ≫ j₁ ≫ eK₂.hom
              = Spec.map ψ₁ ≫ (eK₁.inv ≫ j₁ ≫ eK₂.hom) := by
                  simp [p₁, Category.assoc]
            _ = Spec.map ψ₁ ≫ Spec.map φ₁ := by rw [Spec.map_preimage]
            _ = Spec.map (φ₁ ≫ ψ₁) := (Spec.map_comp φ₁ ψ₁).symm
            _ = Spec.map (φ₂ ≫ ψ₂) := by rw [hψ]
            _ = Spec.map ψ₂ ≫ Spec.map φ₂ := Spec.map_comp φ₂ ψ₂
            _ = p₂ ≫ i₂ ≫ eK₂.hom := by
                  rw [Spec.map_preimage]; simp [p₂, Category.assoc]
        refine ⟨Spec K₄, ⟨K₄, (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mp hm,
          ⟨Iso.refl _⟩⟩, p₁ ≫ i₁, p₂ ≫ j₂, ⟨?_⟩⟩
        let FV := V.W.toStack.toSchPseudofunctor
        have hcomp1 := Cat.Hom.toNatIso (FV.mapComp i₁.op.toLoc p₁.op.toLoc)
        have hcomp2 := Cat.Hom.toNatIso (FV.mapComp j₁.op.toLoc p₁.op.toLoc)
        have hcomp3 := Cat.Hom.toNatIso (FV.mapComp i₂.op.toLoc p₂.op.toLoc)
        have hcomp4 := Cat.Hom.toNatIso (FV.mapComp j₂.op.toLoc p₂.op.toLoc)
        have hmid : (FV.map (p₁ ≫ j₁).op.toLoc).toFunctor.obj y.x ≅
            (FV.map (p₂ ≫ i₂).op.toLoc).toFunctor.obj y.x :=
          eqToIso (by rw [hp_comm])
        exact hcomp1.app x.x ≪≫ (FV.map p₁.op.toLoc).toFunctor.mapIso e₁ ≪≫
          (hcomp2.app y.x).symm ≪≫ hmid ≪≫ hcomp3.app y.x ≪≫
          (FV.map p₂.op.toLoc).toFunctor.mapIso e₂ ≪≫ (hcomp4.app z.x).symm
      let S_RV : Setoid _ :=
        ⟨RV, hrefl, fun h => hsymm _ _ h, fun h1 h2 => htrans _ _ _ h1 h2⟩
      have hq : Quotient.mk S_RV a = Quotient.mk S_RV b :=
        congrArg (Quot.lift (Quotient.mk S_RV) (fun _ _ h => Quotient.sound h)) hab
      exact Quotient.exact hq
    -- Show every nonempty open `O'` in `|h_{U_V}|` meets `Set.range pT`.
    rw [DenseRange, dense_iff_inter_open]
    intro O' hO'_open hO'_ne
    have hO_open : IsOpen (e_UV ⁻¹' O') := hO'_open.preimage he_UV.continuous
    have hO_ne : (e_UV ⁻¹' O').Nonempty := by
      obtain ⟨z', hz'⟩ := hO'_ne
      obtain ⟨y, rfl⟩ := he_UV.surjective z'
      exact ⟨y, hz'⟩
    have hpV_open : IsOpenMap (StackPoints.ofScheme p_V) :=
      (points_atlas_and_space_agreement.2 (X := V.W.toStack) A_V).2.1
    have hVO_open : IsOpen (StackPoints.ofScheme p_V '' (e_UV ⁻¹' O')) :=
      hpV_open _ hO_open
    have hVO_ne : (StackPoints.ofScheme p_V '' (e_UV ⁻¹' O')).Nonempty := hO_ne.image _
    obtain ⟨_, ⟨y, hyO, rfl⟩, fp, hfp_eq⟩ := dense_iff_inter_open.mp _hdense _ hVO_open hVO_ne
    obtain ⟨L, hL, i, j, ⟨e⟩⟩ := hRV_exact _ _ hfp_eq.symm
    -- Build the field point `objP` of `P = W ×_V h_{U_V}` over `L`.
    let FV := V.W.toStack.toSchPseudofunctor
    let FW := W.W.toStack.toSchPseudofunctor
    let g_UV : L ⟶ U_V := j ≫ U_V.fromSpecResidueField y
    have hnatQ := Cat.Hom.toNatIso (q.left.naturality i.op.toLoc)
    have hcompV := Cat.Hom.toNatIso (FV.mapComp (U_V.fromSpecResidueField y).op.toLoc j.op.toLoc)
    have hnatPV := Cat.Hom.toNatIso (p_V.naturality g_UV.op.toLoc)
    have hobj_eq : ((schemeStack U_V).toSchPseudofunctor.map g_UV.op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U_V ⟶ U_V)) from ⟨⟨𝟙 U_V⟩⟩) =
        (show ULift.{u + 1} (Discrete (L ⟶ U_V)) from ⟨⟨g_UV⟩⟩) := by
      apply ULift.ext; apply Discrete.ext; exact Category.comp_id g_UV
    let isoP : (q.left.app ⟨op L⟩).toFunctor.obj ((FW.map i.op.toLoc).toFunctor.obj fp.x) ≅
        (p_V.app ⟨op L⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (L ⟶ U_V)) from ⟨⟨g_UV⟩⟩) :=
      hnatQ.app fp.x ≪≫ e ≪≫ (hcompV.app _).symm ≪≫
        (hnatPV.app _).symm ≪≫ (p_V.app ⟨op L⟩).toFunctor.mapIso (eqToIso hobj_eq)
    let objP : P.toSchPseudofunctor.obj (.mk (op L)) :=
      ⟨(FW.map i.op.toLoc).toFunctor.obj fp.x, ⟨⟨g_UV⟩⟩, isoP⟩
    let zP : dmFiniteTypeProperStacks.points P := (Quot.mk _ ⟨L, hL, objP⟩ : StackPoints P)
    refine ⟨pT zP, ?_, zP, rfl⟩
    have hpTz : pT zP = e_UV y := by
      rw [hpT_eq_g zP]
      have hgz : g zP = (Quot.mk _ ⟨L, hL, (pr₂.app ⟨op L⟩).toFunctor.obj objP⟩ :
          StackPoints (schemeStack U_V)) := hg_field ⟨L, hL, objP⟩
      rw [hgz]
      refine Quot.sound ⟨L, hL, 𝟙 L, j, ⟨?_⟩⟩
      refine eqToIso ?_
      apply ULift.ext; apply Discrete.ext
      change 𝟙 L ≫ (j ≫ U_V.fromSpecResidueField y) = j ≫ U_V.fromSpecResidueField y ≫ 𝟙 U_V
      simp
    rw [hpTz]
    exact hyO
  have hpT_surj : Function.Surjective pT := by
    have hclosed : IsClosedMap pT := _hproper.2.2.2 U_V p_V
    intro z
    have hcl : IsClosed (Set.range pT) := hclosed.isClosed_range
    have heq : Set.range pT = Set.univ := by
      rw [← hcl.closure_eq]
      exact hpT_dense.closure_eq
    have hz : z ∈ Set.range pT := heq.symm ▸ Set.mem_univ z
    exact hz
  -- Step 4: For every affine open `V₀` of `U_V`, cover `V₀` by finitely many affine opens of `U`.
  have hcover_affine : ∀ V₀ : U_V.affineOpens,
      ∃ S : Finset U.affineOpens,
        (∀ W₀ ∈ S, (W₀ : Set U) ⊆ f.base ⁻¹' (V₀ : Set U_V)) ∧
        (V₀ : Set U_V) ⊆ ⋃ W₀ ∈ S, f.base '' (W₀ : Set U) := by
    intro V₀
    have hV₀_open : IsOpen (e_UV '' (V₀ : Set U_V)) := he_UV.isOpenMap _ V₀.1.isOpen
    have hV₀_comp : IsCompact (e_UV '' (V₀ : Set U_V)) := by
      have hcomp_val : IsCompact (V₀ : Set U_V) := by
        have : IsAffine V₀.1.toScheme := V₀.2
        exact isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace V₀.1.toScheme)
      exact hcomp_val.image he_UV.continuous
    have hK_comp : IsCompact (pT ⁻¹' (e_UV '' (V₀ : Set U_V))) :=
      _hproper.1 U_V p_V (e_UV '' (V₀ : Set U_V)) hV₀_open hV₀_comp
    have ha_props := points_atlas_and_space_agreement.2 (X := P) A_P
    let ι := { W₀ : U.affineOpens // (W₀ : Set U) ⊆ f.base ⁻¹' (V₀ : Set U_V) }
    have hopen_i : ∀ i : ι, IsOpen (StackPoints.ofScheme a '' (i.1 : Set U)) :=
      fun i => ha_props.2.1 _ i.1.1.isOpen
    have hcov_K : pT ⁻¹' (e_UV '' (V₀ : Set U_V)) ⊆
        ⋃ i : ι, StackPoints.ofScheme a '' (i.1 : Set U) := by
      intro z hz
      obtain ⟨u, rfl⟩ := ha_props.2.2 z
      have hfu : f.base u ∈ (V₀ : Set U_V) := by
        rcases hz with ⟨y, hy, hyeq⟩
        change e_UV y = pT (StackPoints.ofScheme a u) at hyeq
        rw [hpT_comp u] at hyeq
        exact he_UV.injective hyeq.symm ▸ hy
      have hfV₀_open : IsOpen (f.base ⁻¹' (V₀ : Set U_V)) := V₀.1.isOpen.preimage f.continuous
      obtain ⟨_, ⟨W₀, hW₀, rfl⟩, huW, hWsub⟩ :=
        U.isBasis_affineOpens.exists_subset_of_mem_open hfu hfV₀_open
      exact Set.mem_iUnion.mpr ⟨⟨⟨W₀, hW₀⟩, hWsub⟩, u, huW, rfl⟩
    obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover
      (fun i : ι => StackPoints.ofScheme a '' (i.1 : Set U)) hopen_i hcov_K
    refine ⟨t.image Subtype.val, ?_, ?_⟩
    · intro W₀ hW₀
      rcases Finset.mem_image.mp hW₀ with ⟨i, -, rfl⟩
      exact i.2
    · intro y hy
      obtain ⟨z, hz⟩ := hpT_surj (e_UV y)
      have hzK : z ∈ pT ⁻¹' (e_UV '' (V₀ : Set U_V)) := ⟨y, hy, hz.symm⟩
      have hzt := ht hzK
      simp only [Set.mem_iUnion, exists_prop] at hzt ⊢
      rcases hzt with ⟨i, hi, u, hu, rfl⟩
      refine ⟨i.1, Finset.mem_image_of_mem _ hi, u, hu, ?_⟩
      apply he_UV.injective
      rw [← hpT_comp u, hz]
  -- Step 5: Affine finite-type Krull dimension inequality.
  have hdim_affine_le : ∀ V₀ : U_V.affineOpens,
      topologicalKrullDim ↥(V₀ : Set U_V) ≤ topologicalKrullDim U := by
    intro V₀
    obtain ⟨S, hS_sub, hS_cov⟩ := hcover_affine V₀
    let B : Type u := Γ(U_V, V₀.1)
    have hV₀_top : V₀.1 ≤ sV ⁻¹ᵁ ⊤ := by intro _ _; trivial
    have hsV_ft : (sV.appLE ⊤ V₀.1 hV₀_top).hom.FiniteType :=
      hsV_lft.finiteType_appLE (isAffineOpen_top _) V₀.2 hV₀_top
    let kToB : k →+* B :=
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ sV.appLE ⊤ V₀.1 hV₀_top).hom
    let _ : Algebra k B := kToB.toAlgebra
    have hB_ft : Algebra.FiniteType k B := by
      rw [← RingHom.finiteType_algebraMap]
      change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ sV.appLE ⊤ V₀.1 hV₀_top).hom.FiniteType
      exact RingHom.FiniteType.comp hsV_ft
        (RingHom.FiniteType.of_surjective _
          (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective)
    -- Reduce `topologicalKrullDim V₀` to its irreducible components.
    rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents ↥(V₀ : Set U_V)]
    refine iSup_le fun Z => ?_
    -- Each `W₀ ∈ S` is Noetherian, so has finitely many irreducible components.
    have hW_noeth : ∀ W₀ ∈ S, TopologicalSpace.NoetherianSpace ↥(W₀ : Set U) := by
      intro W₀ hW₀
      have eW : W₀.1 ≤ f ⁻¹ᵁ V₀.1 := hS_sub W₀ hW₀
      let A : Type u := Γ(U, W₀.1)
      have hφ_ft : (f.appLE V₀.1 W₀.1 eW).hom.FiniteType :=
        hf_lft.finiteType_appLE V₀.2 W₀.2 eW
      let _ : Algebra B A := (f.appLE V₀.1 W₀.1 eW).hom.toAlgebra
      let _ : Algebra k A := ((f.appLE V₀.1 W₀.1 eW).hom.comp kToB).toAlgebra
      have : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hA_ftB : Algebra.FiniteType B A := (RingHom.finiteType_algebraMap).mp hφ_ft
      have : Algebra.FiniteType k A := Algebra.FiniteType.trans hB_ft hA_ftB
      have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
      exact (TopologicalSpace.noetherianSpace_iff_of_homeomorph
        W₀.2.isoSpec.schemeIsoToHomeo).mpr inferInstance
    -- Cover `Z` by finitely many closed sets `closure (f_res '' Y)` for `W₀ ∈ S`, `Y ∈ irredComp W₀`.
    let f_res (W₀ : U.affineOpens) (hW₀ : W₀ ∈ S) : ↥(W₀ : Set U) → ↥(V₀ : Set U_V) :=
      fun x => ⟨f.base x.1, hS_sub W₀ hW₀ x.2⟩
    let ιS := { W₀ : U.affineOpens // W₀ ∈ S }
    have : Finite ιS := S.finite_toSet.to_subtype
    have : ∀ i : ιS, Finite (irreducibleComponents ↥(i.1 : Set U)) := fun i => by
      have : TopologicalSpace.NoetherianSpace ↥(i.1 : Set U) := hW_noeth i.1 i.2
      exact (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
        (α := ↥(i.1 : Set U))).to_subtype
    let idx := Σ i : ιS, irreducibleComponents ↥(i.1 : Set U)
    have : Finite idx := inferInstance
    let F : idx → Set ↥(V₀ : Set U_V) := fun ⟨i, Y⟩ => closure (f_res i.1 i.2 '' Y.1)
    have hF_closed : ∀ j : idx, IsClosed (F j) := fun _ => isClosed_closure
    have hZ_sub : Z.1 ⊆ ⋃ j : idx, F j := by
      intro y _
      have hy_cov := hS_cov y.2
      simp only [Set.mem_iUnion, exists_prop] at hy_cov
      rcases hy_cov with ⟨W₀, hW₀, u, hu, hfu⟩
      let x₀ : ↥(W₀ : Set U) := ⟨u, hu⟩
      refine Set.mem_iUnion.mpr ⟨⟨⟨W₀, hW₀⟩,
        ⟨irreducibleComponent x₀, irreducibleComponent_mem_irreducibleComponents x₀⟩⟩,
        subset_closure ⟨x₀, mem_irreducibleComponent, Subtype.ext hfu⟩⟩
    have hex : ∃ j : idx, Z.1 ⊆ F j := by
      let _ : Fintype idx := Fintype.ofFinite idx
      have hcov_fin : Z.1 ⊆ ⋃ j ∈ (Finset.univ : Finset idx), F j := by
        intro y hy
        simpa using hZ_sub hy
      have hstep : ∀ (t : Finset idx), Z.1 ⊆ ⋃ j ∈ t, F j → ∃ j ∈ t, Z.1 ⊆ F j := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro h
          obtain ⟨z, hz⟩ := Z.2.1.nonempty
          simpa using h hz
        | insert a s ha ih =>
          intro h
          have h' : Z.1 ⊆ F a ∪ ⋃ j ∈ s, F j := by
            simpa [Finset.set_biUnion_insert] using h
          have hcl_s : IsClosed (⋃ j ∈ s, F j) :=
            s.finite_toSet.isClosed_biUnion fun j _ => hF_closed j
          rcases (isPreirreducible_iff_isClosed_union_isClosed.mp Z.2.1.isPreirreducible)
              (F a) (⋃ j ∈ s, F j) (hF_closed a) hcl_s h' with h1 | h2
          · exact ⟨a, Finset.mem_insert_self _ _, h1⟩
          · obtain ⟨j, hj, hZj⟩ := ih h2
            exact ⟨j, Finset.mem_insert_of_mem hj, hZj⟩
      obtain ⟨j, -, hZj⟩ := hstep Finset.univ hcov_fin
      exact ⟨j, hZj⟩
    rcases hex with ⟨⟨⟨W₀, hW₀⟩, ⟨Y, hY⟩⟩, hZY⟩
    have eW : W₀.1 ≤ f ⁻¹ᵁ V₀.1 := hS_sub W₀ hW₀
    let A : Type u := Γ(U, W₀.1)
    let φ : B →+* A := (f.appLE V₀.1 W₀.1 eW).hom
    have hφ_ft : φ.FiniteType := hf_lft.finiteType_appLE V₀.2 W₀.2 eW
    let _ : Algebra B A := φ.toAlgebra
    let _ : Algebra k A := (φ.comp kToB).toAlgebra
    have : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hA_ftB : Algebra.FiniteType B A := (RingHom.finiteType_algebraMap).mp hφ_ft
    have : Algebra.FiniteType k A := Algebra.FiniteType.trans hB_ft hA_ftB
    let eV : ↥(V₀ : Set U_V) ≃ₜ PrimeSpectrum B := V₀.2.isoSpec.schemeIsoToHomeo
    let eW_homeo : ↥(W₀ : Set U) ≃ₜ PrimeSpectrum A := W₀.2.isoSpec.schemeIsoToHomeo
    have hcomm_spec : ∀ x : ↥(W₀ : Set U),
        eV (f_res W₀ hW₀ x) = PrimeSpectrum.comap φ (eW_homeo x) := by
      have hnat : f.resLE V₀.1 W₀.1 eW ≫ V₀.2.isoSpec.hom =
          W₀.2.isoSpec.hom ≫ Spec.map (f.appLE V₀.1 W₀.1 eW) := by
        dsimp [IsAffineOpen.isoSpec]
        simp only [Scheme.isoSpec, asIso_hom]
        rw [Scheme.toSpecΓ_naturality_assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
        have happ : V₀.1.topIso.inv ≫ (f.resLE V₀.1 W₀.1 eW).appTop =
            f.appLE V₀.1 W₀.1 eW ≫ W₀.1.topIso.inv := by
          change V₀.1.topIso.inv ≫ (f.resLE V₀.1 W₀.1 eW).app ⊤ = _
          rw [f.resLE_app_top]
          erw [Iso.inv_hom_id_assoc]
        have hspec : Spec.map (V₀.1.topIso.inv ≫ (f.resLE V₀.1 W₀.1 eW).appTop) =
            Spec.map (f.appLE V₀.1 W₀.1 eW ≫ W₀.1.topIso.inv) :=
          congrArg Spec.map happ
        exact congrArg (W₀.1.toScheme.toSpecΓ ≫ ·) hspec
      intro x
      have hx_res : f.resLE V₀.1 W₀.1 eW x = f_res W₀ hW₀ x :=
        Subtype.ext (f.coe_resLE_apply (U := V₀.1) (V := W₀.1) eW x)
      have hbase := congrArg (fun m : W₀.1.toScheme ⟶ Spec (CommRingCat.of B) => m.base x) hnat
      change V₀.2.isoSpec.hom.base (f.resLE V₀.1 W₀.1 eW x) =
        (Spec.map (f.appLE V₀.1 W₀.1 eW)).base (W₀.2.isoSpec.hom.base x) at hbase
      rw [hx_res] at hbase
      exact hbase
    -- Extract prime ideals `p` (for `Z`) and `q` (for `Y`) with `Ideal.comap φ q ≤ p`.
    have hZ_irred : IsIrreducible (eV '' Z.1) := Z.2.1.image eV eV.continuous.continuousOn
    have hZ_closed : IsClosed (eV '' Z.1) :=
      (eV.isClosed_image).mpr (isClosed_of_mem_irreducibleComponents _ Z.2)
    have hY_irred : IsIrreducible (eW_homeo '' Y) :=
      hY.1.image eW_homeo eW_homeo.continuous.continuousOn
    have hY_closed : IsClosed (eW_homeo '' Y) :=
      (eW_homeo.isClosed_image).mpr (isClosed_of_mem_irreducibleComponents _ hY)
    obtain ⟨p, hp⟩ := QuasiSober.sober hZ_irred hZ_closed
    obtain ⟨qP, hqP⟩ := QuasiSober.sober hY_irred hY_closed
    have hZB : eV '' Z.1 = PrimeSpectrum.zeroLocus (p.asIdeal : Set B) :=
      hp.symm.trans (PrimeSpectrum.closure_singleton p)
    have hYA : eW_homeo '' Y = PrimeSpectrum.zeroLocus (qP.asIdeal : Set A) :=
      hqP.symm.trans (PrimeSpectrum.closure_singleton qP)
    have hle : Ideal.comap φ qP.asIdeal ≤ p.asIdeal := by
      have hp_mem : p ∈ eV '' Z.1 := by
        rw [hZB]
        exact show (p.asIdeal : Set B) ⊆ p.asIdeal from le_rfl
      rcases hp_mem with ⟨z, hzZ, rfl⟩
      have hz_cl : f_res W₀ hW₀ '' Y ⊆
          eV ⁻¹' (PrimeSpectrum.zeroLocus (Ideal.comap φ qP.asIdeal : Set B)) := by
        rintro _ ⟨y, hyY, rfl⟩
        rw [Set.mem_preimage, hcomm_spec y]
        change Ideal.comap φ qP.asIdeal ≤ Ideal.comap φ (eW_homeo y).asIdeal
        have hy_mem : eW_homeo y ∈ PrimeSpectrum.zeroLocus (qP.asIdeal : Set A) := by
          rw [← hYA]; exact ⟨y, hyY, rfl⟩
        exact Ideal.comap_mono hy_mem
      have hcl_sub : closure (f_res W₀ hW₀ '' Y) ⊆
          eV ⁻¹' (PrimeSpectrum.zeroLocus (Ideal.comap φ qP.asIdeal : Set B)) :=
        closure_minimal hz_cl ((PrimeSpectrum.isClosed_zeroLocus _).preimage eV.continuous)
      exact hcl_sub (hZY hzZ)
    -- Ring Krull dimension chain via transcendence degree.
    let p' : Ideal B := Ideal.comap φ qP.asIdeal
    have : p'.IsPrime := qP.isPrime.comap φ
    have : p.asIdeal.IsPrime := p.isPrime
    have : qP.asIdeal.IsPrime := qP.isPrime
    let ψ : (B ⧸ p') →ₐ[k] (A ⧸ qP.asIdeal) :=
      Ideal.Quotient.liftₐ p' ((Ideal.Quotient.mkₐ k qP.asIdeal).comp (IsScalarTower.toAlgHom k B A))
        (fun b hb => (Ideal.Quotient.eq_zero_iff_mem).mpr hb)
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk qP.asIdeal (φ b) = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem] at hx
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx
    have htrdeg : (Algebra.trdeg k (B ⧸ p')).toNat ≤ (Algebra.trdeg k (A ⧸ qP.asIdeal)).toNat := by
      have h1 : Algebra.trdeg k (B ⧸ p') ≤ Algebra.trdeg k (A ⧸ qP.asIdeal) :=
        trdeg_le_of_injective ψ hψ_inj
      have h2 : Algebra.trdeg k (A ⧸ qP.asIdeal) < Cardinal.aleph0 :=
        trdeg_lt_aleph0_of_finiteType
      exact Cardinal.toNat_le_toNat h1 h2
    have hdim_ring : ringKrullDim (B ⧸ p.asIdeal) ≤ ringKrullDim (A ⧸ qP.asIdeal) := by
      calc ringKrullDim (B ⧸ p.asIdeal)
          ≤ ringKrullDim (B ⧸ p') :=
            ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle)
              (Ideal.Quotient.factor_surjective hle)
        _ = ((Algebra.trdeg k (B ⧸ p')).toNat : WithBot ℕ∞) :=
            TauCeti.ringKrullDim_eq_toNat_trdeg (k := k) (B ⧸ p')
        _ ≤ ((Algebra.trdeg k (A ⧸ qP.asIdeal)).toNat : WithBot ℕ∞) := by
            exact_mod_cast htrdeg
        _ = ringKrullDim (A ⧸ qP.asIdeal) :=
            (TauCeti.ringKrullDim_eq_toNat_trdeg (k := k) (A ⧸ qP.asIdeal)).symm
    have hZ_eq : topologicalKrullDim Z.1 = ringKrullDim (B ⧸ p.asIdeal) := by
      rw [← Ideal.topologicalKrullDim_zeroLocus p.asIdeal, ← hZB]
      exact (eV.image Z.1).isHomeomorph.topologicalKrullDim_eq
    have hY_eq : topologicalKrullDim Y = ringKrullDim (A ⧸ qP.asIdeal) := by
      rw [← Ideal.topologicalKrullDim_zeroLocus qP.asIdeal, ← hYA]
      exact (eW_homeo.image Y).isHomeomorph.topologicalKrullDim_eq
    calc topologicalKrullDim Z.1
        = ringKrullDim (B ⧸ p.asIdeal) := hZ_eq
      _ ≤ ringKrullDim (A ⧸ qP.asIdeal) := hdim_ring
      _ = topologicalKrullDim Y := hY_eq.symm
      _ ≤ topologicalKrullDim ↥(W₀ : Set U) := topologicalKrullDim_subspace_le _ Y
      _ ≤ topologicalKrullDim U := topologicalKrullDim_subspace_le _ _
  -- Conclusion: `topologicalKrullDim U_V` is the sup over affine opens.
  rw [← hdimV, ← hdimW]
  have hcov : ∀ y : U_V, ∃ V₀ : U_V.affineOpens,
      y ∈ Set.range (Subtype.val : ↥(V₀ : Set U_V) → U_V) := by
    intro y
    obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hy, -⟩ :=
      U_V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    exact ⟨⟨V₀, hV₀⟩, ⟨y, hy⟩, rfl⟩
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding
    (fun V₀ : U_V.affineOpens => (Subtype.val : ↥(V₀ : Set U_V) → U_V))
    (fun V₀ => V₀.1.isOpen.isOpenEmbedding_subtypeVal) hcov]
  exact iSup_le hdim_affine_le

end HodgeAtoms.Stack
