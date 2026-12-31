module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import TauCeti.LinearAlgebra.Basis.Semilinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends_public.cyclePushforward_preservesRationalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry_public.representedCommonOpen_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Scheme.FunctionField

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Proper Chow pushforward along two proper morphisms of separated finite-type Deligne–Mumford
stacks over a field that agree on all objects is equal in every degree. -/
@[blueprint "relabel_equivariance_virtual_class.pushforward_eq_of_obj_eq"]
theorem chowProperPushforward_eq_of_obj_eq {K : Type u} [Field K] (k : ℤ)
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p₁ p₂ : StackOver.Hom X Y)
    (hp₁ : IsProperMorphismDMStacks hX hY p₁) (hp₂ : IsProperMorphismDMStacks hX hY p₂)
    (hObj : ∀ (S : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op S⟩),
      (p₁.left.app ⟨op S⟩).toFunctor.obj x = (p₂.left.app ⟨op S⟩).toFunctor.obj x) :
    chowProperPushforward K k hX hY p₁ hp₁ = chowProperPushforward K k hX hY p₂ hp₂ := by
  classical
  have hcycle : cyclePushforward hX hY p₁ hp₁ k = cyclePushforward hX hY p₂ hp₂ k := by
    refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
    change cyclePushforward hX hY p₁ hp₁ k (Finsupp.single w 1) =
      cyclePushforward hX hY p₂ hp₂ k (Finsupp.single w 1)
    obtain ⟨V₁, q₁, d₁, -, ⟨e₁⟩, hd₁, hdeg₁, hpos₁, hneg₁⟩ :=
      cyclePushforward_single_spec hX hY p₁ hp₁ k w
    obtain ⟨V₂, q₂, d₂, -, ⟨e₂⟩, hd₂, hdeg₂, hpos₂, hneg₂⟩ :=
      cyclePushforward_single_spec hX hY p₂ hp₂ k w
    have hObjIso : ∀ (T : Scheme.{u}) (x : w.1.W.toStack.toSchPseudofunctor.obj ⟨op T⟩),
        ((q₁.left.app ⟨op T⟩).toFunctor.obj x).obj ≅ ((q₂.left.app ⟨op T⟩).toFunctor.obj x).obj := by
      intro T x
      let m₁ : ((q₁.left.app ⟨op T⟩).toFunctor.obj x).obj ⟶
          (p₁.left.app ⟨op T⟩).toFunctor.obj x.obj :=
        (e₁.hom.as.app ⟨op T⟩).toNatTrans.app x
      let m₂ : (p₂.left.app ⟨op T⟩).toFunctor.obj x.obj ⟶
          ((q₂.left.app ⟨op T⟩).toFunctor.obj x).obj :=
        (e₂.inv.as.app ⟨op T⟩).toNatTrans.app x
      let m : ((q₁.left.app ⟨op T⟩).toFunctor.obj x).obj ⟶
          ((q₂.left.app ⟨op T⟩).toFunctor.obj x).obj :=
        m₁ ≫ eqToHom (hObj T x.obj) ≫ m₂
      have hm := (Y.X.isGroupoid T).all_isIso m
      exact @asIso _ _ _ _ m hm
    have hV : V₁ = V₂ := by
      let tY : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
        dmFiniteTypeProperStacks.pointsTopology _
      let tV₁ : TopologicalSpace (dmFiniteTypeProperStacks.points V₁.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology _
      let tV₂ : TopologicalSpace (dmFiniteTypeProperStacks.points V₂.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology _
      obtain ⟨i₁, hi₁, hi₁'⟩ := V₁.W.exists_isClosedEmbedding_points
      obtain ⟨i₂, hi₂, hi₂'⟩ := V₂.W.exists_isClosedEmbedding_points
      let D : Set (dmFiniteTypeProperStacks.points Y.X) :=
        {y | ∃ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points Y.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, ((q₁.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩)}
      have hD₁ : i₁ '' {y | ∃ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V₁.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (q₁.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} = D := by
        ext y
        constructor
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
          exact ⟨a, hi₁' ⟨a.S, a.isSpecOfField, _⟩⟩
        · rintro ⟨a, rfl⟩
          exact ⟨_, ⟨a, rfl⟩, hi₁' ⟨a.S, a.isSpecOfField, _⟩⟩
      have hD₂ : i₂ '' {y | ∃ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V₂.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (q₂.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} = D := by
        have hpt : ∀ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
            (show dmFiniteTypeProperStacks.points Y.X from
              Quot.mk _ ⟨a.S, a.isSpecOfField, ((q₂.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩) =
            (show dmFiniteTypeProperStacks.points Y.X from
              Quot.mk _ ⟨a.S, a.isSpecOfField, ((q₁.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩) := by
          intro a
          refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
          exact (Y.X.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso
            (hObjIso a.S a.x).symm
        ext y
        constructor
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
          exact ⟨a, (hi₂' ⟨a.S, a.isSpecOfField, _⟩).trans (hpt a)⟩
        · rintro ⟨a, rfl⟩
          exact ⟨_, ⟨a, rfl⟩, (hi₂' ⟨a.S, a.isSpecOfField, _⟩).trans (hpt a)⟩
      have hrange₁ : Set.range i₁ = closure D := by
        apply le_antisymm
        · rw [← hD₁, ← Set.image_univ, ← hd₁.closure_eq]
          exact image_closure_subset_closure_image hi₁.continuous
        · exact closure_minimal (hD₁ ▸ Set.image_subset_range _ _) hi₁.isClosed_range
      have hrange₂ : Set.range i₂ = closure D := by
        apply le_antisymm
        · rw [← hD₂, ← Set.image_univ, ← hd₂.closure_eq]
          exact image_closure_subset_closure_image hi₂.continuous
        · exact closure_minimal (hD₂ ▸ Set.image_subset_range _ _) hi₂.isClosed_range
      have hle : ∀ (U₁ U₂ : IntegralClosedSubstack Y)
          (j₁ : dmFiniteTypeProperStacks.points U₁.W.toStack → dmFiniteTypeProperStacks.points Y.X)
          (j₂ : dmFiniteTypeProperStacks.points U₂.W.toStack → dmFiniteTypeProperStacks.points Y.X),
          (∀ a : StackFieldPoint U₁.W.toStack.toSchPseudofunctor,
            j₁ (show dmFiniteTypeProperStacks.points U₁.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
              (show dmFiniteTypeProperStacks.points Y.X from
                Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩)) →
          (∀ a : StackFieldPoint U₂.W.toStack.toSchPseudofunctor,
            j₂ (show dmFiniteTypeProperStacks.points U₂.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
              (show dmFiniteTypeProperStacks.points Y.X from
                Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩)) →
          Set.range j₁ = Set.range j₂ → U₁.W ≤ U₂.W := by
        intro U₁ U₂ j₁ j₂ h₁ h₂ hr T z hz
        refine IntegralClosedSubstack.map_mem_of_fieldPoints U₁ (U₁.W.inclusionOver Y).left U₂.W
          (fun a => ?_) T ⟨z, hz⟩
        obtain ⟨q, hq⟩ : j₁ (show dmFiniteTypeProperStacks.points U₁.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ Set.range j₂ := hr ▸ ⟨_, rfl⟩
        induction q using Quot.ind with
        | mk b =>
          exact ClosedSubstack.mem_of_points_eq U₂.W ⟨a.S, a.isSpecOfField, a.x.obj⟩
            ⟨b.S, b.isSpecOfField, b.x.obj⟩ (by rw [← h₁ a, ← hq]; exact h₂ ⟨b.S, b.isSpecOfField, b.x⟩) b.x.property
      have hW : V₁.W = V₂.W :=
        le_antisymm (hle V₁ V₂ i₁ i₂ hi₁' hi₂' (hrange₁.trans hrange₂.symm))
          (hle V₂ V₁ i₂ i₁ hi₂' hi₁' (hrange₂.trans hrange₁.symm))
      clear hle hrange₁ hrange₂ hD₁ hD₂ hd₁ hd₂ e₁ e₂ hi₁' hi₂' hi₁ hi₂ hObjIso hdeg₁ hdeg₂
        hpos₁ hneg₁ hpos₂ hneg₂
      obtain ⟨s₁, f₁, dm₁, W₁, irr₁, ex₁, red₁, dim₁, hdim₁⟩ := V₁
      obtain ⟨s₂, f₂, dm₂, W₂, irr₂, ex₂, red₂, dim₂, hdim₂⟩ := V₂
      simp only at hW
      subst hW
      obtain ⟨U, p, he, hs⟩ := ex₁
      obtain rfl : dim₁ = dim₂ := (hdim₁ U p he hs).symm.trans (hdim₂ U p he hs)
      rfl
    subst hV
    have hd : d₁ = d₂ := by
      let mW := selectedCoarseDenseAffineOpen X w.1
      let mV := selectedCoarseDenseAffineOpen Y V₁
      obtain ⟨A, B, g, hAInt, hBInt, hgDom, f, jA, jB, hfDense, ⟨modq⟩,
        hAAff, hANe, hBAff, hBNe, hjAOpen, hjADense, hjBOpen, hjBDense, hsq, hdeg⟩ := hdeg₁
      obtain ⟨A', B', g', hA'Int, hB'Int, hg'Dom, f', jA', jB', hf'Dense, ⟨modq'⟩,
        hA'Aff, hA'Ne, hB'Aff, hB'Ne, hjA'Open, hjA'Dense, hjB'Open, hjB'Dense, hsq', hdeg'⟩ := hdeg₂
      have hff_eq : f.left = f'.left := by
        have equalHom (T : Scheme.{u})
            (p q_ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} mV.1.left.obj).obj ⟨op T⟩) (u v : p ⟶ q_) :
            u = v := Subsingleton.elim u v
        have hmod_comp : Nonempty (Pseudofunctor.StrongTrans.Modification
            (mW.2.1.left.vcomp
              (HodgeAtoms.Stack.ofPresheafHom f'.left.hom))
            (q₁.left.vcomp mV.2.1.left)) := by
          refine ⟨{ app := fun ⟨⟨T⟩⟩ => Cat.Hom₂.ofNatTrans
                      { app := fun x => homOfEq mV.1.left.obj ?_
                        naturality := fun _ _ _ => equalHom T _ _ _ _ }
                    naturality := fun {a b} f_ => by
                      rcases b with ⟨⟨T⟩⟩
                      ext x
                      exact equalHom T _ _ _ _ }⟩
          have hq'_pt : f'.left.hom.app (op T)
                (pt mW.1.left.obj ((mW.2.1.left.app ⟨op T⟩).toFunctor.obj x)) =
              pt mV.1.left.obj ((mV.2.1.left.app ⟨op T⟩).toFunctor.obj
                ((q₂.left.app ⟨op T⟩).toFunctor.obj x)) :=
            hom_eq mV.1.left.obj ((modq'.app ⟨op T⟩).toNatTrans.app x)
          have hq_q' : (q₁.left.app ⟨op T⟩).toFunctor.obj x ⟶
              (q₂.left.app ⟨op T⟩).toFunctor.obj x :=
            CategoryTheory.ObjectProperty.homMk (hObjIso T x).hom
          have hcomm_pt : pt mV.1.left.obj
                ((mV.2.1.left.app ⟨op T⟩).toFunctor.obj
                  ((q₁.left.app ⟨op T⟩).toFunctor.obj x)) =
              pt mV.1.left.obj ((mV.2.1.left.app ⟨op T⟩).toFunctor.obj
                ((q₂.left.app ⟨op T⟩).toFunctor.obj x)) :=
            hom_eq mV.1.left.obj ((mV.2.1.left.app ⟨op T⟩).toFunctor.map hq_q')
          change f'.left.hom.app (op T)
              (pt mW.1.left.obj ((mW.2.1.left.app ⟨op T⟩).toFunctor.obj x)) =
            pt mV.1.left.obj ((mV.2.1.left.app ⟨op T⟩).toFunctor.obj
              ((q₁.left.app ⟨op T⟩).toFunctor.obj x))
          rw [hq'_pt, ← hcomm_pt]
        rcases mW.2.2.2.2.2.2.2.1.1 mV.1.left (q₁.left.vcomp mV.2.1.left) with ⟨f0, -, huniq⟩
        exact (huniq f.left ⟨modq⟩).trans (huniq f'.left hmod_comp).symm
      have hCW_geo := representedCommonOpen_geometry mW.1.left.obj mW.1.left.obj (Iso.refl _)
        A A' jA jA' hjAOpen hjA'Open hjADense hjA'Dense
      have hCU_geo := representedCommonOpen_geometry mV.1.left.obj mV.1.left.obj (Iso.refl _)
        B B' jB jB' hjBOpen hjB'Open hjBDense hjB'Dense
      let CW : Scheme.{u} := hjA'Open.rep.pullback (jA ≫ (Iso.refl _).hom)
      let wr : CW ⟶ A := hjA'Open.rep.snd (jA ≫ (Iso.refl _).hom)
      let wt : CW ⟶ A' := hjA'Open.rep.fst' (jA ≫ (Iso.refl _).hom)
      let CU : Scheme.{u} := hjB'Open.rep.pullback (jB ≫ (Iso.refl _).hom)
      let us : CU ⟶ B := hjB'Open.rep.snd (jB ≫ (Iso.refl _).hom)
      let ut : CU ⟶ B' := hjB'Open.rep.fst' (jB ≫ (Iso.refl _).hom)
      have : IsOpenImmersion wr := hjA'Open.property_snd (jA ≫ (Iso.refl _).hom)
      have : IsOpenImmersion wt := hCW_geo.1
      have : Nonempty CW := hCW_geo.2.1.nonempty
      have : AlgebraicGeometry.IsIntegral CW := isIntegral_of_isOpenImmersion wr
      have : IsDominant wr := ⟨hCW_geo.2.1⟩
      have : IsDominant wt := ⟨hCW_geo.2.2⟩
      have : IsOpenImmersion us := hjB'Open.property_snd (jB ≫ (Iso.refl _).hom)
      have : IsOpenImmersion ut := hCU_geo.1
      have : Nonempty CU := hCU_geo.2.1.nonempty
      have : AlgebraicGeometry.IsIntegral CU := isIntegral_of_isOpenImmersion us
      have : IsDominant us := ⟨hCU_geo.2.1⟩
      have : IsDominant ut := ⟨hCU_geo.2.2⟩
      have hCW_w : yoneda.map wt ≫ jA' = yoneda.map wr ≫ jA := by
        simpa [wt, wr, hjA'Open.rep.map_fst'] using hjA'Open.rep.w (jA ≫ (Iso.refl _).hom)
      have hCU_w : yoneda.map ut ≫ jB' = yoneda.map us ≫ jB := by
        simpa [ut, us, hjB'Open.rep.map_fst'] using hjB'Open.rep.w (jB ≫ (Iso.refl _).hom)
      have pullback_open_dom : ∀ {P Q R : Scheme.{u}} [AlgebraicGeometry.IsIntegral P] [AlgebraicGeometry.IsIntegral Q] [AlgebraicGeometry.IsIntegral R]
          (f_ : P ⟶ Q) (j : R ⟶ Q) [IsDominant f_] [IsOpenImmersion j] [IsDominant j],
          ∃ (S : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral S) (p_1 : S ⟶ P) (p_2 : S ⟶ R),
            IsOpenImmersion p_1 ∧ IsDominant p_1 ∧ IsDominant p_2 ∧ p_2 ≫ j = p_1 ≫ f_ := by
        intro P Q R _ _ _ f_ j _ _ _
        let S := Limits.pullback f_ j
        let p_1 : S ⟶ P := Limits.pullback.fst f_ j
        let p_2 : S ⟶ R := Limits.pullback.snd f_ j
        have : IsOpenImmersion p_1 := inferInstance
        have hpt : f_ (genericPoint P) = j (genericPoint R) :=
          f_.genericPoint_eq_of_isDominant.trans j.genericPoint_eq_of_isDominant.symm
        obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f_) (g := j)
          (genericPoint P) (genericPoint R) hpt
        have : Nonempty S := ⟨z⟩
        have : AlgebraicGeometry.IsIntegral S := isIntegral_of_isOpenImmersion p_1
        have hp1_dom : IsDominant p_1 :=
          ⟨p_1.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty p_1)⟩
        have hp2_gp : p_2 (genericPoint S) = genericPoint R := by
          apply j.isOpenEmbedding.injective
          rw [← Scheme.Hom.comp_apply p_2 j, ← Limits.pullback.condition,
            Scheme.Hom.comp_apply p_1 f_, p_1.genericPoint_eq_of_isDominant,
            f_.genericPoint_eq_of_isDominant, j.genericPoint_eq_of_isDominant]
        have hp2_dom : IsDominant p_2 := by
          refine ⟨?_⟩
          rw [DenseRange, dense_iff_closure_eq]
          have hsub : ({genericPoint R} : Set R) ⊆ Set.range p_2 := by
            rintro _ rfl
            exact ⟨genericPoint S, hp2_gp⟩
          have hcl : closure ({genericPoint R} : Set R) = Set.univ := genericPoint_spec R
          exact Set.eq_univ_of_univ_subset (hcl ▸ closure_mono hsub)
        exact ⟨S, inferInstance, p_1, p_2, inferInstance, hp1_dom, hp2_dom,
          Limits.pullback.condition.symm⟩
      obtain ⟨D, hDInt, hD, iD, hiD_open, hiD_dom, hiD_dom₂, hDcond⟩ :=
        pullback_open_dom (wr ≫ g) us
      have hD_comm : iD ≫ ut = (hD ≫ wt) ≫ g' := by
        have : Mono jB' := by
          apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hjB'Open
          intro _ _ _ _
          infer_instance
        apply yoneda.map_injective
        apply (cancel_mono jB').mp
        have hff_hom : f.left.hom = f'.left.hom := congrArg (·.hom) hff_eq
        calc yoneda.map (iD ≫ ut) ≫ jB'
            = yoneda.map iD ≫ (yoneda.map ut ≫ jB') := by
                simp only [Functor.map_comp, Category.assoc]
          _ = yoneda.map iD ≫ (yoneda.map us ≫ jB) := by rw [hCU_w]
          _ = (yoneda.map iD ≫ yoneda.map us) ≫ jB := by simp only [Category.assoc]
          _ = (yoneda.map hD ≫ yoneda.map (wr ≫ g)) ≫ jB := by
                rw [← Functor.map_comp, hDcond, Functor.map_comp]
          _ = yoneda.map hD ≫ (yoneda.map wr ≫ (yoneda.map g ≫ jB)) := by
                simp only [Functor.map_comp, Category.assoc]
          _ = yoneda.map hD ≫ (yoneda.map wr ≫ (jA ≫ f.left.hom)) := by rw [hsq]
          _ = yoneda.map hD ≫ ((yoneda.map wr ≫ jA) ≫ f.left.hom) := by
                simp only [Category.assoc]
          _ = yoneda.map hD ≫ ((yoneda.map wt ≫ jA') ≫ f.left.hom) := by
                rw [← hCW_w]
          _ = yoneda.map hD ≫ ((yoneda.map wt ≫ jA') ≫ f'.left.hom) := by rw [hff_hom]
          _ = yoneda.map hD ≫ (yoneda.map wt ≫ (jA' ≫ f'.left.hom)) := by
                simp only [Category.assoc]
          _ = yoneda.map hD ≫ (yoneda.map wt ≫ (yoneda.map g' ≫ jB')) := by rw [← hsq']
          _ = yoneda.map ((hD ≫ wt) ≫ g') ≫ jB' := by
                simp only [Functor.map_comp, Category.assoc]
      have finrank_eq_of_square : ∀ {P₁ Q₁ P₂ Q₂ : Scheme.{u}}
          [AlgebraicGeometry.IsIntegral P₁] [AlgebraicGeometry.IsIntegral Q₁] [AlgebraicGeometry.IsIntegral P₂] [AlgebraicGeometry.IsIntegral Q₂]
          (f₁ : P₁ ⟶ Q₁) (f₂ : P₂ ⟶ Q₂) (eP : P₂ ⟶ P₁) (eQ : Q₂ ⟶ Q₁)
          [IsDominant f₁] [IsDominant f₂] [IsOpenImmersion eP] [IsDominant eP]
          [IsOpenImmersion eQ] [IsDominant eQ]
          (hsq_ : f₂ ≫ eQ = eP ≫ f₁),
          (letI : Algebra Q₁.functionField P₁.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁).hom.toAlgebra;
            Module.finrank Q₁.functionField P₁.functionField) =
          (letI : Algebra Q₂.functionField P₂.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₂).hom.toAlgebra;
            Module.finrank Q₂.functionField P₂.functionField) := by
        intro P₁ Q₁ P₂ Q₂ _ _ _ _ f₁ f₂ eP eQ _ _ _ _ _ _ hsq_
        let : Algebra Q₁.functionField P₁.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁).hom.toAlgebra
        let : Algebra Q₂.functionField P₂.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₂).hom.toAlgebra
        let σQ : Q₁.functionField ≃+* Q₂.functionField :=
          (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap eQ)).commRingCatIsoToRingEquiv
        let σP : P₁.functionField ≃+* P₂.functionField :=
          (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap eP)).commRingCatIsoToRingEquiv
        have hcomm_ff : ∀ x : Q₁.functionField,
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₂) (σQ x) = σP (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁ x) := by
          intro x
          have hff : AlgebraicGeometry.Scheme.Hom.functionFieldMap (f₂ ≫ eQ) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap (eP ≫ f₁)) := by
            simp only [hsq_]
          rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp] at hff
          exact congrArg (fun φ : Q₁.functionField ⟶ P₂.functionField => φ x) hff
        have : RingHomInvPair σQ.toRingHom σQ.symm.toRingHom :=
          ⟨RingHom.ext fun x => σQ.symm_apply_apply x, RingHom.ext fun x => σQ.apply_symm_apply x⟩
        have : RingHomInvPair σQ.symm.toRingHom σQ.toRingHom :=
          ⟨RingHom.ext fun x => σQ.apply_symm_apply x, RingHom.ext fun x => σQ.symm_apply_apply x⟩
        let eLin : P₁.functionField ≃ₛₗ[σQ.toRingHom] P₂.functionField :=
          { toFun := σP
            invFun := σP.symm
            left_inv := σP.left_inv
            right_inv := σP.right_inv
            map_add' := σP.map_add
            map_smul' := fun r x => by
              change σP (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁ r * x) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₂) (σQ r) * σP x
              rw [map_mul, hcomm_ff] }
        exact eLin.finrank_eqₛₗ
      have hd1 : d₁ = (letI : Algebra CU.functionField D.functionField :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap iD).hom.toAlgebra;
          Module.finrank CU.functionField D.functionField) :=
        hdeg.symm.trans (finrank_eq_of_square g iD (hD ≫ wr) us
          (by simpa [Category.assoc] using hDcond))
      have hd2 : d₂ = (letI : Algebra CU.functionField D.functionField :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap iD).hom.toAlgebra;
          Module.finrank CU.functionField D.functionField) :=
        hdeg'.symm.trans (finrank_eq_of_square g' iD (hD ≫ wt) ut hD_comm)
      exact hd1.trans hd2.symm
    by_cases hdim : V₁.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
    · rw [hpos₁ hdim, hpos₂ hdim, hd]
    · rw [hneg₁ hdim, hneg₂ hdim]
  have hquotEq : (rationalEquivalenceSubspace K X hX k).mapQ (rationalEquivalenceSubspace K Y hY k)
        (cyclePushforward hX hY p₁ hp₁ k)
        (Submodule.map_le_iff_le_comap.mp (cyclePushforward_preservesRationalEquivalence K k hX hY p₁ hp₁)) =
      (rationalEquivalenceSubspace K X hX k).mapQ (rationalEquivalenceSubspace K Y hY k)
        (cyclePushforward hX hY p₂ hp₂ k)
        (Submodule.map_le_iff_le_comap.mp (cyclePushforward_preservesRationalEquivalence K k hX hY p₂ hp₂)) := by
    apply (rationalEquivalenceSubspace K X hX k).quot_hom_ext
    intro α
    change (rationalEquivalenceSubspace K Y hY k).mkQ (cyclePushforward hX hY p₁ hp₁ k α) =
      (rationalEquivalenceSubspace K Y hY k).mkQ (cyclePushforward hX hY p₂ hp₂ k α)
    rw [hcycle]
  apply LinearMap.ext
  intro x
  simp [chowProperPushforward, hquotEq, LinearMap.comp_apply]

end HodgeAtoms.Stack
