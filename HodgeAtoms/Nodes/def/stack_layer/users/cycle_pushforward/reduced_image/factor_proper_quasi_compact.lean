module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `isProperMorphismDMStacks_of_closedSubstacks`: intrinsic relative quasi-compactness
of `factor : W ⟶ V`, from the same for `p : X ⟶ Y` and the closed immersion `W ⟶ X`. -/
@[blueprint "reduced_image.factor_proper_quasi_compact"]
theorem isProperMorphismDMStacks_of_closedSubstacks_qc {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (W : ClosedSubstack X.X) (V : ClosedSubstack Y.X)
    (hW : IsDeligneMumford (W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.toStackOver X))
    (hV : IsDeligneMumford (V.toStackOver Y).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.toStackOver Y) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.toStackOver Y))
    (factor : StackOver.Hom (W.toStackOver X) (V.toStackOver Y))
    (e : Nonempty (((show W.toStack.toSchPseudofunctor ⟶ V.toStack.toSchPseudofunctor from
          factor.left) ≫
          (show V.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.inclusionOver Y).left)) ≅
        (show W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left))) :
    let pT : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (V.toStackOver Y).X),
        dmFiniteTypeProperStacks.points (twoFibreProductStack factor.left t) →
          dmFiniteTypeProperStacks.points (schemeStack T) := fun T t =>
      Classical.choose (points_map_continuous (X := twoFibreProductStack factor.left t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t))
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (V.toStackOver Y).X)
        (V : Set (dmFiniteTypeProperStacks.points (schemeStack T))),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V →
        @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V →
        @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) (pT T t ⁻¹' V)) := by
  intro pT T t U hU_open hU_compact
  have hE : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      (M : ((schemeStack S).toSchPseudofunctor.obj ⟨b⟩)),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b M = pt (yoneda.obj S) M := by
    intro S b M
    rfl
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack T)
  let tY : StackInGroupoids.Hom (schemeStack T) Y.X :=
    Pseudofunctor.StrongTrans.vcomp t (V.inclusionOver Y).left
  let W_T : StackInGroupoids.{u} := twoFibreProductStack factor.left t
  let X_T : StackInGroupoids.{u} := twoFibreProductStack p.left tY
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W_T) :=
    dmFiniteTypeProperStacks.pointsTopology W_T
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X_T) :=
    dmFiniteTypeProperStacks.pointsTopology X_T
  let pT_X : dmFiniteTypeProperStacks.points X_T →
      dmFiniteTypeProperStacks.points (schemeStack T) :=
    Classical.choose (points_map_continuous (X := X_T) (Y := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY))
  have hX_compact : IsCompact (pT_X ⁻¹' U) := hp.1 T tY U hU_open hU_compact
  have hφ : ∃ f : dmFiniteTypeProperStacks.points W_T → dmFiniteTypeProperStacks.points X_T,
      Topology.IsClosedEmbedding f ∧ ∀ x, pT_X (f x) = pT T t x := by
    let η : ((show W.toStack.toSchPseudofunctor ⟶ V.toStack.toSchPseudofunctor from
          factor.left) ≫
          (show V.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.inclusionOver Y).left)) ≅
        (show W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left) :=
      Classical.choice e
    let pr₁W : W_T.toSchPseudofunctor ⟶ W.toStack.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} factor.left t
    let pr₂W : W_T.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t
    let pr₁X : X_T.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left tY
    let pr₂X : X_T.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY
    let ιW : W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := (W.inclusionOver X).left
    let ιV : V.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := (V.inclusionOver Y).left
    let θ : (pr₁W ≫ ιW) ≫ p.left ≅ pr₂W ≫ tY :=
      (α_ pr₁W ιW p.left) ≪≫
      Bicategory.whiskerLeftIso pr₁W η.symm ≪≫
      (α_ pr₁W factor.left ιV).symm ≪≫
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} factor.left t) ιV ≪≫
      (α_ pr₂W t ιV)
    obtain ⟨φ, eA, eB, hcoh⟩ :=
      (twoFibreProduct_universal.{u, u + 1} (f := p.left) (g := tY) W_T.toSchPseudofunctor).1
        (pr₁W ≫ ιW) pr₂W θ
    let f : StackPoints W_T → StackPoints X_T :=
      Quot.map (fun a => ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩) (by
        rintro a b ⟨L, hL, i, j, ⟨iso⟩⟩
        refine ⟨L, hL, i, j, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (φ.naturality i.op.toLoc)).symm.app a.x ≪≫
          (φ.app ⟨op L⟩).toFunctor.mapIso iso ≪≫
          (Cat.Hom.toNatIso (φ.naturality j.op.toLoc)).app b.x)
    have hf_scheme : ∀ (S : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack S) W_T) (s : S),
        f (StackPoints.ofScheme q s) =
          StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp q φ) s := by
      intro S q s
      simp only [StackPoints.ofScheme_eq_ofObj]
      refine Quot.sound ⟨Spec (S.residueField s),
        ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (X_T.toSchPseudofunctor.mapId
          (.mk (op (Spec (S.residueField s)))))).app _ ≪≫
        (Cat.Hom.toNatIso (φ.naturality (S.fromSpecResidueField s).op.toLoc)).app _ ≪≫
        (Cat.Hom.toNatIso (X_T.toSchPseudofunctor.mapId
          (.mk (op (Spec (S.residueField s)))))).symm.app _
    have hf_cont : Continuous f := by
      refine continuous_iSup_dom.2 fun S => continuous_iSup_dom.2 fun q => ?_
      rw [continuous_coinduced_dom]
      have hfun : f ∘ StackPoints.ofScheme q =
          StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp q φ) :=
        funext (hf_scheme S q)
      rw [hfun]
      exact continuous_iSup_rng (i := S)
        (continuous_iSup_rng (i := Pseudofunctor.StrongTrans.vcomp q φ) continuous_coinduced_rng)
    -- 2-Yoneda: every object over a scheme S induces a strong transformation `schemeStack S ⟶ G`.
    have hmkStrongTrans : ∀ (G : SchPseudofunctor.{u}) (S : Scheme.{u})
        (b₀ : G.obj ⟨op S⟩), ∃ q : (schemeStack S).toSchPseudofunctor.StrongTrans G,
          Nonempty ((q.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅ b₀) := by
      intro G S b₀
      refine ⟨
      { app := fun V' => Functor.toCatHom
          (C := (schemeStack S).toSchPseudofunctor.obj V') (D := G.obj V')
          { obj := fun v => (G.map (pt (yoneda.obj S) v).op.toLoc).toFunctor.obj b₀
            map := fun {v₁ v₂} k =>
              eqToHom (congrArg (fun x => (G.map x.op.toLoc).toFunctor.obj b₀)
                (hom_eq (yoneda.obj S) k))
            map_id := fun _ => eqToHom_refl _ _
            map_comp := fun _ _ => (eqToHom_trans _ _).symm }
        naturality := fun {V₁ V₂} k => Cat.Hom.isoMk (NatIso.ofComponents
          (fun v =>
            (Cat.Hom.toNatIso (G.mapComp (pt (yoneda.obj S) v).op.toLoc k)).app b₀)
          (fun {v₁ v₂} k' => by
            have hv : pt (yoneda.obj S) v₁ = pt (yoneda.obj S) v₂ := hom_eq (yoneda.obj S) k'
            have heq : v₁ = v₂ := by
              cases v₁ with | up d₁ => cases d₁ with | mk w₁ =>
              cases v₂ with | up d₂ => cases d₂ with | mk w₂ =>
              dsimp [pt] at hv
              subst hv
              rfl
            subst heq
            dsimp only [Functor.comp_map, Functor.toCatHom_toFunctor]
            erw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]))
        naturality_naturality := fun {V₁ V₂} {k₁ k₂} μ => by
          obtain rfl := LocallyDiscrete.eq_of_hom μ
          rw [Subsingleton.elim μ (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
          ext v
          simp
        naturality_id := fun V' => by
          cases V' with | mk V' => cases V' with | op V' =>
          apply Cat.Hom₂.ext
          apply NatTrans.ext
          funext v
          have hmap2 : ∀ {b : LocallyDiscrete Scheme.{u}ᵒᵖ}
              {k₁ k₂ : (⟨op S⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ b} (hk : k₁ = k₂),
              (G.map₂ (eqToHom hk)).toNatTrans.app b₀ =
                eqToHom (congrArg (fun k => (G.map k).toFunctor.obj b₀) hk) := by
            rintro b k₁ _ rfl
            simp
          have h := congrArg (fun t' => t'.toNatTrans.app b₀)
            (G.map₂_right_unitor (pt (yoneda.obj S) v).op.toLoc)
          simp [Bicategory.Strict.rightUnitor_eqToIso] at h
          rw [hmap2] at h
          simp
          exact h.symm
        naturality_comp := fun {V₀ V₁ V₂} k₁ k₂ => by
          cases V₀ with | mk V₀ => cases V₀ with | op V₀ =>
          cases V₁ with | mk V₁ => cases V₁ with | op V₁ =>
          cases V₂ with | mk V₂ => cases V₂ with | op V₂ =>
          apply Cat.Hom₂.ext
          apply NatTrans.ext
          funext v
          have hmap2 : ∀ {b : LocallyDiscrete Scheme.{u}ᵒᵖ}
              {k₁' k₂' : (⟨op S⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ b} (hk : k₁' = k₂'),
              (G.map₂ (eqToHom hk)).toNatTrans.app b₀ =
                eqToHom (congrArg (fun k => (G.map k).toFunctor.obj b₀) hk) := by
            rintro b k₁' _ rfl
            simp
          have h := congrArg (fun t' => t'.toNatTrans.app b₀)
            (G.map₂_associator (pt (yoneda.obj S) v).op.toLoc k₁ k₂)
          simp [Bicategory.Strict.associator_eqToIso] at h
          rw [hmap2] at h
          let I₁ := (Cat.Hom.toNatIso (G.mapComp (pt (yoneda.obj S) v).op.toLoc (k₁ ≫ k₂))).app b₀
          let I₂ := (Cat.Hom.toNatIso (G.mapComp k₁ k₂)).app
            ((G.map (pt (yoneda.obj S) v).op.toLoc).toFunctor.obj b₀)
          have h' : eqToHom (congrArg (fun k => (G.map k).toFunctor.obj b₀)
                (Category.assoc (pt (yoneda.obj S) v).op.toLoc k₁ k₂)) =
              ((G.mapComp ((pt (yoneda.obj S) v).op.toLoc ≫ k₁) k₂).hom.toNatTrans.app b₀ ≫
                (G.map k₂).toFunctor.map
                  ((G.mapComp (pt (yoneda.obj S) v).op.toLoc k₁).hom.toNatTrans.app b₀)) ≫
                (I₁ ≪≫ I₂).inv := by
            simpa [I₁, I₂, Category.assoc] using h
          have h'' := (Iso.comp_inv_eq (I₁ ≪≫ I₂)).1 h'.symm
          have h''' := congrArg (fun ψ =>
            eqToHom (congrArg (fun k => (G.map k).toFunctor.obj b₀)
              (Category.assoc (pt (yoneda.obj S) v).op.toLoc k₁ k₂).symm) ≫ ψ) h''
          simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at h'''
          simp only [I₁, I₂, Iso.trans_hom, Category.assoc] at h'''
          simp
          exact h'''.symm },
        ⟨(Cat.Hom.toNatIso (G.mapId (.mk (op S)))).app b₀⟩⟩
    have hf_comm : ∀ x : dmFiniteTypeProperStacks.points W_T, pT_X (f x) = pT T t x := by
      intro x
      induction x using Quot.ind with
      | _ a =>
        rcases a with ⟨S, hS, c⟩
        have hS_ne : Nonempty S := by
          rcases hS with ⟨K, hK, ⟨eK⟩⟩
          let _ : Field K := hK.toField
          exact ⟨eK.inv.base (⊥ : PrimeSpectrum K)⟩
        obtain ⟨s₀⟩ := hS_ne
        obtain ⟨q, ⟨hq_iso⟩⟩ := hmkStrongTrans W_T.toSchPseudofunctor S c
        have hq_pt : StackPoints.ofScheme q s₀ = Quot.mk _ ⟨S, hS, c⟩ := by
          simp only [StackPoints.ofScheme_eq_ofObj]
          refine Quot.sound ⟨Spec (S.residueField s₀),
            ⟨S.residueField s₀, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            𝟙 _, S.fromSpecResidueField s₀, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso (W_T.toSchPseudofunctor.mapId
              (.mk (op (Spec (S.residueField s₀)))))).app _ ≪≫
            (W_T.toSchPseudofunctor.map (S.fromSpecResidueField s₀).op.toLoc).toFunctor.mapIso
              hq_iso
        rw [← hq_pt]
        have hpTW_spec := Classical.choose_spec (points_map_continuous (X := W_T)
          (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t))
        have hpTX_spec := Classical.choose_spec (points_map_continuous (X := X_T)
          (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY))
        have h1 : pT_X (StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp q φ) s₀) =
            StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp q φ) pr₂X) s₀ :=
          hpTX_spec.2 S (Pseudofunctor.StrongTrans.vcomp q φ) s₀
        have h2 : pT T t (StackPoints.ofScheme q s₀) =
            StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp q pr₂W) s₀ :=
          hpTW_spec.2 S q s₀
        have hmid : StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp q φ) pr₂X) s₀ =
            StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp q pr₂W) s₀ := by
          simp only [StackPoints.ofScheme_eq_ofObj]
          refine Quot.sound ⟨Spec (S.residueField s₀),
            ⟨S.residueField s₀, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso ((schemeStack T).toSchPseudofunctor.mapId
              (.mk (op (Spec (S.residueField s₀)))))).app _ ≪≫
            ((schemeStack T).toSchPseudofunctor.map
              (S.fromSpecResidueField s₀).op.toLoc).toFunctor.mapIso
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB ⟨op S⟩)).app
                ((q.app ⟨op S⟩).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))) ≪≫
            (Cat.Hom.toNatIso ((schemeStack T).toSchPseudofunctor.mapId
              (.mk (op (Spec (S.residueField s₀)))))).symm.app _
        exact (congrArg pT_X (hf_scheme S q s₀)).trans
          (h1.trans (hmid.trans h2.symm))
    -- Componentwise coherence of `φ`, `eA`, `eB`, `η`.
    let eA_app : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (c : W_T.toSchPseudofunctor.obj b),
        ((φ.app b).toFunctor.obj c).fst ≅ c.fst.obj := fun b c =>
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eA b)).app c
    let eB_app : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (c : W_T.toSchPseudofunctor.obj b),
        ((φ.app b).toFunctor.obj c).snd ≅ c.snd := fun b c =>
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB b)).app c
    let η_app : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : W.toStack.toSchPseudofunctor.obj b),
        (ιV.app b).toFunctor.obj ((factor.left.app b).toFunctor.obj w) ≅
          (p.left.app b).toFunctor.obj w.obj := fun b w =>
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η b)).app w
    have hcoh_app : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (c : W_T.toSchPseudofunctor.obj b),
        (p.left.app b).toFunctor.map (eA_app b c).hom ≫ (η_app b c.fst).inv ≫
            (ιV.app b).toFunctor.map c.iso.hom =
          ((φ.app b).toFunctor.obj c).iso.hom ≫ (tY.app b).toFunctor.map (eB_app b c).hom := by
      intro b c
      have h := congrArg (fun (μ : (φ ≫ pr₁X) ≫ p.left ⟶ pr₂W ≫ tY) =>
        (μ.as.app b).toNatTrans.app c) hcoh
      change (p.left.app b).toFunctor.map ((eA.hom.as.app b).toNatTrans.app c) ≫
          (𝟙 _ ≫ ((η.inv.as.app b).toNatTrans.app c.fst ≫
            (𝟙 _ ≫ ((ιV.app b).toFunctor.map c.iso.hom ≫ 𝟙 _)))) =
        𝟙 _ ≫ (((φ.app b).toFunctor.obj c).iso.hom ≫
          (𝟙 _ ≫ (tY.app b).toFunctor.map ((eB.hom.as.app b).toNatTrans.app c))) at h
      erw [Category.id_comp, Category.id_comp, Category.comp_id,
        Category.id_comp, Category.id_comp] at h
      have heA : (eA_app b c).hom = (eA.hom.as.app b).toNatTrans.app c := by
        change (Pseudofunctor.StrongTrans.isoApp eA b).hom.toNatTrans.app c = _
        rw [Pseudofunctor.StrongTrans.isoApp_hom]
      have heB : (eB_app b c).hom = (eB.hom.as.app b).toNatTrans.app c := by
        change (Pseudofunctor.StrongTrans.isoApp eB b).hom.toNatTrans.app c = _
        rw [Pseudofunctor.StrongTrans.isoApp_hom]
      have hη : (η_app b c.fst).inv = (η.inv.as.app b).toNatTrans.app c.fst := by
        change (Pseudofunctor.StrongTrans.isoApp η b).inv.toNatTrans.app c.fst = _
        rw [Pseudofunctor.StrongTrans.isoApp_inv]
      rw [heA, heB, hη]
      exact h
    -- The defining relation of `StackPoints X_T` is an equivalence relation.
    let RX := fun a b : StackFieldPoint X_T.toSchPseudofunctor =>
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty ((X_T.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
          (X_T.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)
    have hRX_exact : ∀ a b, (Quot.mk RX a : StackPoints X_T) = Quot.mk RX b → RX a b := by
      intro a b hab
      have hrefl : ∀ x, RX x x := fun x => ⟨x.S, x.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
      have hsymm : ∀ x y, RX x y → RX y x := fun _ _ ⟨L, hL, i, j, ⟨iso⟩⟩ =>
        ⟨L, hL, j, i, ⟨iso.symm⟩⟩
      have htrans : ∀ x y z, RX x y → RX y z → RX x z := by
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
          CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := K₂) (S := K₂)
            (A := K₁) (B := K₃)).toRingHom ≫ qm
        let ψ₂ : K₃ ⟶ K₄ :=
          CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K₂)
            (A := K₁) (B := K₃)).toRingHom ≫ qm
        have hψ : φ₁ ≫ ψ₁ = φ₂ ≫ ψ₂ := by
          ext r
          change Ideal.Quotient.mk m (TensorProduct.tmul K₂ (algebraMap K₂ K₁ r) (1 : K₃)) =
            Ideal.Quotient.mk m (TensorProduct.tmul K₂ (1 : K₁) (algebraMap K₂ K₃ r))
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            TensorProduct.smul_tmul]
        let p₁ : Spec K₄ ⟶ L₁ := Spec.map ψ₁ ≫ eK₁.inv
        let p₂ : Spec K₄ ⟶ L₂ := Spec.map ψ₂ ≫ eK₃.inv
        have hp_comm : p₁ ≫ j₁ = p₂ ≫ i₂ := by
          apply (cancel_mono eK₂.hom).mp
          simp only [Category.assoc]
          calc p₁ ≫ j₁ ≫ eK₂.hom
              = Spec.map ψ₁ ≫ (eK₁.inv ≫ j₁ ≫ eK₂.hom) := by simp [p₁, Category.assoc]
            _ = Spec.map ψ₁ ≫ Spec.map φ₁ := by rw [Spec.map_preimage]
            _ = Spec.map (φ₁ ≫ ψ₁) := (Spec.map_comp φ₁ ψ₁).symm
            _ = Spec.map (φ₂ ≫ ψ₂) := by rw [hψ]
            _ = Spec.map ψ₂ ≫ Spec.map φ₂ := Spec.map_comp φ₂ ψ₂
            _ = p₂ ≫ i₂ ≫ eK₂.hom := by rw [Spec.map_preimage]; simp [p₂, Category.assoc]
        refine ⟨Spec K₄, ⟨K₄, (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mp hm,
          ⟨Iso.refl _⟩⟩, p₁ ≫ i₁, p₂ ≫ j₂, ⟨?_⟩⟩
        let FX := X_T.toSchPseudofunctor
        have hcomp1 := Cat.Hom.toNatIso (FX.mapComp i₁.op.toLoc p₁.op.toLoc)
        have hcomp2 := Cat.Hom.toNatIso (FX.mapComp j₁.op.toLoc p₁.op.toLoc)
        have hcomp3 := Cat.Hom.toNatIso (FX.mapComp i₂.op.toLoc p₂.op.toLoc)
        have hcomp4 := Cat.Hom.toNatIso (FX.mapComp j₂.op.toLoc p₂.op.toLoc)
        have hmid : (FX.map (p₁ ≫ j₁).op.toLoc).toFunctor.obj y.x ≅
            (FX.map (p₂ ≫ i₂).op.toLoc).toFunctor.obj y.x :=
          eqToIso (by rw [hp_comm])
        exact hcomp1.app x.x ≪≫ (FX.map p₁.op.toLoc).toFunctor.mapIso e₁ ≪≫
          (hcomp2.app y.x).symm ≪≫ hmid ≪≫ hcomp3.app y.x ≪≫
          (FX.map p₂.op.toLoc).toFunctor.mapIso e₂ ≪≫ (hcomp4.app z.x).symm
      let S_RX : Setoid _ :=
        ⟨RX, hrefl, fun h => hsymm _ _ h, fun h1 h2 => htrans _ _ _ h1 h2⟩
      have hq : Quotient.mk S_RX a = Quotient.mk S_RX b :=
        congrArg (Quot.lift (Quotient.mk S_RX) (fun _ _ h => Quotient.sound h)) hab
      exact Quotient.exact hq
    have hf_inj : Function.Injective f := by
      intro x y hxy
      induction x using Quot.ind with
      | _ a =>
        induction y using Quot.ind with
        | _ b =>
          obtain ⟨L, hL, i, j, ⟨γ⟩⟩ := hRX_exact
            ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩
            ⟨b.S, b.isSpecOfField, (φ.app ⟨op b.S⟩).toFunctor.obj b.x⟩ hxy
          let a' : W_T.toSchPseudofunctor.obj ⟨op L⟩ :=
            (W_T.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x
          let b' : W_T.toSchPseudofunctor.obj ⟨op L⟩ :=
            (W_T.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x
          let γ' : (φ.app ⟨op L⟩).toFunctor.obj a' ≅ (φ.app ⟨op L⟩).toFunctor.obj b' :=
            (Cat.Hom.toNatIso (φ.naturality i.op.toLoc)).app a.x ≪≫ γ ≪≫
              (Cat.Hom.toNatIso (φ.naturality j.op.toLoc)).symm.app b.x
          let β₁X : a'.fst.obj ≅ b'.fst.obj :=
            (eA_app ⟨op L⟩ a').symm ≪≫
              (Limits.CategoricalPullback.π₁ _ _).mapIso γ' ≪≫ eA_app ⟨op L⟩ b'
          let β₁ : a'.fst ≅ b'.fst :=
            { hom := InducedCategory.Hom.mk β₁X.hom
              inv := InducedCategory.Hom.mk β₁X.inv
              hom_inv_id := by
                apply InducedCategory.hom_ext
                exact β₁X.hom_inv_id
              inv_hom_id := by
                apply InducedCategory.hom_ext
                exact β₁X.inv_hom_id }
          let β₂ : a'.snd ≅ b'.snd :=
            (eB_app ⟨op L⟩ a').symm ≪≫
              (Limits.CategoricalPullback.π₂ _ _).mapIso γ' ≪≫ eB_app ⟨op L⟩ b'
          have hw : (factor.left.app ⟨op L⟩).toFunctor.map β₁.hom ≫ b'.iso.hom =
              a'.iso.hom ≫ (t.app ⟨op L⟩).toFunctor.map β₂.hom := by
            apply InducedCategory.hom_ext
            change (ιV.app ⟨op L⟩).toFunctor.map
                ((factor.left.app ⟨op L⟩).toFunctor.map β₁.hom ≫ b'.iso.hom) =
              (ιV.app ⟨op L⟩).toFunctor.map
                (a'.iso.hom ≫ (t.app ⟨op L⟩).toFunctor.map β₂.hom)
            erw [Functor.map_comp, Functor.map_comp]
            rw [← Iso.cancel_iso_inv_left (η_app ⟨op L⟩ a'.fst)]
            have hnat := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op L⟩)).inv.naturality β₁.hom
            have hnat' : (p.left.app ⟨op L⟩).toFunctor.map β₁X.hom ≫ (η_app ⟨op L⟩ b'.fst).inv =
                (η_app ⟨op L⟩ a'.fst).inv ≫
                  (ιV.app ⟨op L⟩).toFunctor.map ((factor.left.app ⟨op L⟩).toFunctor.map β₁.hom) :=
              hnat
            have hγw : (p.left.app ⟨op L⟩).toFunctor.map γ'.hom.fst ≫
                ((φ.app ⟨op L⟩).toFunctor.obj b').iso.hom =
                ((φ.app ⟨op L⟩).toFunctor.obj a').iso.hom ≫
                  (tY.app ⟨op L⟩).toFunctor.map γ'.hom.snd := γ'.hom.w
            have ha := hcoh_app ⟨op L⟩ a'
            have hb := hcoh_app ⟨op L⟩ b'
            have ha' : (p.left.app ⟨op L⟩).toFunctor.map (eA_app ⟨op L⟩ a').inv ≫
                ((φ.app ⟨op L⟩).toFunctor.obj a').iso.hom =
                (η_app ⟨op L⟩ a'.fst).inv ≫ (ιV.app ⟨op L⟩).toFunctor.map a'.iso.hom ≫
                  (tY.app ⟨op L⟩).toFunctor.map (eB_app ⟨op L⟩ a').inv := by
              have h1 : (p.left.app ⟨op L⟩).toFunctor.map (eA_app ⟨op L⟩ a').inv ≫
                  (((φ.app ⟨op L⟩).toFunctor.obj a').iso.hom ≫
                    (tY.app ⟨op L⟩).toFunctor.map (eB_app ⟨op L⟩ a').hom) ≫
                  (tY.app ⟨op L⟩).toFunctor.map (eB_app ⟨op L⟩ a').inv =
                  (p.left.app ⟨op L⟩).toFunctor.map (eA_app ⟨op L⟩ a').inv ≫
                    ((φ.app ⟨op L⟩).toFunctor.obj a').iso.hom := by
                erw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
                  CategoryTheory.Functor.map_id, Category.comp_id]
              have h2 : (p.left.app ⟨op L⟩).toFunctor.map (eA_app ⟨op L⟩ a').inv ≫
                  ((p.left.app ⟨op L⟩).toFunctor.map (eA_app ⟨op L⟩ a').hom ≫
                    (η_app ⟨op L⟩ a'.fst).inv ≫ (ιV.app ⟨op L⟩).toFunctor.map a'.iso.hom) ≫
                  (tY.app ⟨op L⟩).toFunctor.map (eB_app ⟨op L⟩ a').inv =
                  (η_app ⟨op L⟩ a'.fst).inv ≫ (ιV.app ⟨op L⟩).toFunctor.map a'.iso.hom ≫
                    (tY.app ⟨op L⟩).toFunctor.map (eB_app ⟨op L⟩ a').inv := by
                erw [Category.assoc,
                  ← Category.assoc ((p.left.app ⟨op L⟩).toFunctor.map (eA_app ⟨op L⟩ a').inv),
                  ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
                  Category.id_comp, Category.assoc]
                rfl
              have h3 := congrArg (fun ψ =>
                (p.left.app ⟨op L⟩).toFunctor.map (eA_app ⟨op L⟩ a').inv ≫ ψ ≫
                  (tY.app ⟨op L⟩).toFunctor.map (eB_app ⟨op L⟩ a').inv) ha.symm
              exact h1.symm.trans (h3.trans h2)
            have hβ₁ : (p.left.app ⟨op L⟩).toFunctor.map β₁X.hom =
                (p.left.app ⟨op L⟩).toFunctor.map (eA_app ⟨op L⟩ a').inv ≫
                  (p.left.app ⟨op L⟩).toFunctor.map γ'.hom.fst ≫
                  (p.left.app ⟨op L⟩).toFunctor.map (eA_app ⟨op L⟩ b').hom := by
              erw [Functor.map_comp, Functor.map_comp]
              rfl
            have hβ₂ : (tY.app ⟨op L⟩).toFunctor.map (eB_app ⟨op L⟩ a').inv ≫
                (tY.app ⟨op L⟩).toFunctor.map γ'.hom.snd ≫
                (tY.app ⟨op L⟩).toFunctor.map (eB_app ⟨op L⟩ b').hom =
                (ιV.app ⟨op L⟩).toFunctor.map ((t.app ⟨op L⟩).toFunctor.map β₂.hom) := by
              erw [← Functor.map_comp, ← Functor.map_comp]
              rfl
            erw [← Category.assoc, ← hnat', hβ₁, Category.assoc, Category.assoc, Category.assoc,
              hb, ← Category.assoc ((p.left.app ⟨op L⟩).toFunctor.map γ'.hom.fst), hγw,
              Category.assoc, ← Category.assoc ((p.left.app ⟨op L⟩).toFunctor.map (eA_app ⟨op L⟩ a').inv),
              ha', Category.assoc, Category.assoc, hβ₂, ← Functor.map_comp]
            rfl
          exact Quot.sound ⟨L, hL, i, j, ⟨Limits.CategoricalPullback.mkIso β₁ β₂ hw⟩⟩
    have hf_closed : IsClosedMap f := by
      intro Z hZ
      rw [← isOpen_compl_iff]
      rw [StackPoints.instTopologicalSpace, isOpen_iSup_iff]
      intro U
      rw [isOpen_iSup_iff]
      intro q
      rw [isOpen_coinduced, Set.preimage_compl, isOpen_compl_iff]
      let q₁ : StackInGroupoids.Hom (schemeStack U) X.X :=
        Pseudofunctor.StrongTrans.vcomp q pr₁X
      let PW : X.X.toSchPseudofunctor.ObjectProperty := W.objects
      let _ : PW.IsClosedUnderMapObj := W.isClosedUnderMapObj
      have hWclosed : IsClosedImmersion (X := W.toStack) (Y := X.X) PW.ι :=
        W.isClosedImmersion
      obtain ⟨R, hR⟩ := hWclosed.2.2 U q₁
      let U_W : Scheme.{u} := hR.rep.pullback (𝟙 (yoneda.obj U))
      let fstU : yoneda.obj U_W ⟶ R.space := hR.rep.fst (𝟙 (yoneda.obj U))
      let i : U_W ⟶ U := hR.rep.snd (𝟙 (yoneda.obj U))
      have hpb : IsPullback fstU (yoneda.map i) R.toBase (𝟙 (yoneda.obj U)) :=
        hR.rep.isPullback (𝟙 (yoneda.obj U))
      have hi_closed : AlgebraicGeometry.IsClosedImmersion i :=
        hR.property_snd (𝟙 (yoneda.obj U))
      have hfstU_iso : IsIso fstU := hpb.isIso_fst_of_isIso
      let x₀ : R.space.obj (op U_W) := fstU.app (op U_W) (𝟙 U_W)
      let E₀ : Limits.CategoricalPullback (PW.ι.app ⟨op U_W⟩).toFunctor
          (q₁.app ⟨op U_W⟩).toFunctor :=
        (R.equiv (op U_W)).obj
          (show ULift.{u + 1} (Discrete (R.space.obj (op U_W))) from ⟨⟨x₀⟩⟩)
      have hE₀_snd : pt (yoneda.obj U) E₀.snd = i := by
        have hw := congrArg (fun τ : yoneda.obj U_W ⟶ yoneda.obj U =>
          τ.app (op U_W) (𝟙 U_W)) hpb.w
        change (R.toBase.app (op U_W)) x₀ = (yoneda.map i).app (op U_W) (𝟙 U_W) at hw
        simpa [SpaceRep.toBase, hE, E₀, Category.id_comp] using hw
      let q_i : X_T.toSchPseudofunctor.obj ⟨op U_W⟩ := (q.app ⟨op U_W⟩).toFunctor.obj E₀.snd
      let γ_V : ((V.inclusionOver Y).left.app ⟨op U_W⟩).toFunctor.obj
          ((factor.left.app ⟨op U_W⟩).toFunctor.obj E₀.fst) ≅
          ((V.inclusionOver Y).left.app ⟨op U_W⟩).toFunctor.obj
            ((t.app ⟨op U_W⟩).toFunctor.obj q_i.snd) :=
        η_app ⟨op U_W⟩ E₀.fst ≪≫ (p.left.app ⟨op U_W⟩).toFunctor.mapIso E₀.iso ≪≫ q_i.iso
      let α_V : (factor.left.app ⟨op U_W⟩).toFunctor.obj E₀.fst ≅
          (t.app ⟨op U_W⟩).toFunctor.obj q_i.snd :=
        { hom := InducedCategory.Hom.mk γ_V.hom
          inv := InducedCategory.Hom.mk γ_V.inv
          hom_inv_id := by
            apply InducedCategory.hom_ext
            exact γ_V.hom_inv_id
          inv_hom_id := by
            apply InducedCategory.hom_ext
            exact γ_V.inv_hom_id }
      let w_obj : W_T.toSchPseudofunctor.obj ⟨op U_W⟩ :=
        { fst := E₀.fst
          snd := q_i.snd
          iso := α_V }
      obtain ⟨q_W, ⟨hqW_iso⟩⟩ := hmkStrongTrans W_T.toSchPseudofunctor U_W w_obj
      have hφ_wobj : (φ.app ⟨op U_W⟩).toFunctor.obj w_obj ≅ q_i := by
        refine Limits.CategoricalPullback.mkIso
          (eA_app ⟨op U_W⟩ w_obj ≪≫ E₀.iso) (eB_app ⟨op U_W⟩ w_obj) ?_
        have h1 := hcoh_app ⟨op U_W⟩ w_obj
        have h2 : (ιV.app ⟨op U_W⟩).toFunctor.map w_obj.iso.hom =
            (η_app ⟨op U_W⟩ w_obj.fst).hom ≫ (p.left.app ⟨op U_W⟩).toFunctor.map E₀.iso.hom ≫
              q_i.iso.hom := rfl
        rw [← h1, h2]
        erw [Iso.inv_hom_id_assoc, Iso.trans_hom, Functor.map_comp, Category.assoc]
        rfl
      have hqW_eq : ∀ u' : U_W, f (StackPoints.ofScheme q_W u') =
          StackPoints.ofScheme q (i.base u') := by
        intro u'
        have hE₀_eq : E₀.snd = (show ULift.{u + 1} (Discrete (U_W ⟶ U)) from ⟨⟨i⟩⟩) := by
          cases hE : E₀.snd with | up d => cases d with | mk m =>
          dsimp [pt] at hE₀_snd
          rw [hE] at hE₀_snd
          subst hE₀_snd
          rfl
        have hqi_iso : q_i ≅ (X_T.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
            ((q.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) := by
          have h1 : q_i ≅ (q.app ⟨op U_W⟩).toFunctor.obj
              (((schemeStack U).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj ⟨⟨𝟙 U⟩⟩) :=
            eqToIso (congrArg (q.app ⟨op U_W⟩).toFunctor.obj
              (hE₀_eq.trans (congrArg ULift.up (congrArg Discrete.mk (Category.comp_id i).symm))))
          exact h1 ≪≫ (Cat.Hom.toNatIso (q.naturality i.op.toLoc)).app ⟨⟨𝟙 U⟩⟩
        have hcomm_res : U_W.fromSpecResidueField u' ≫ i =
            Spec.map (i.residueFieldMap u') ≫ U.fromSpecResidueField (i.base u') := by
          simp
        simp only [StackPoints.ofScheme_eq_ofObj]
        refine Quot.sound ⟨Spec (U_W.residueField u'),
          ⟨U_W.residueField u', Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, Spec.map (i.residueFieldMap u'), ⟨?_⟩⟩
        let FX := X_T.toSchPseudofunctor
        have hcompL := (Cat.Hom.toNatIso (FX.mapComp i.op.toLoc
          (U_W.fromSpecResidueField u').op.toLoc)).app ((q.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩)
        have hcompR := (Cat.Hom.toNatIso (FX.mapComp (U.fromSpecResidueField (i.base u')).op.toLoc
          (Spec.map (i.residueFieldMap u')).op.toLoc)).app ((q.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩)
        have hmid : (FX.map (U_W.fromSpecResidueField u' ≫ i).op.toLoc).toFunctor.obj
            ((q.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) ≅
            (FX.map (Spec.map (i.residueFieldMap u') ≫
              U.fromSpecResidueField (i.base u')).op.toLoc).toFunctor.obj
              ((q.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) :=
          eqToIso (by rw [hcomm_res])
        exact (Cat.Hom.toNatIso (FX.mapId ⟨op (Spec (U_W.residueField u'))⟩)).app _ ≪≫
          (Cat.Hom.toNatIso (φ.naturality (U_W.fromSpecResidueField u').op.toLoc)).app _ ≪≫
          (FX.map (U_W.fromSpecResidueField u').op.toLoc).toFunctor.mapIso
            ((φ.app ⟨op U_W⟩).toFunctor.mapIso hqW_iso ≪≫ hφ_wobj ≪≫ hqi_iso) ≪≫
          hcompL.symm ≪≫ hmid ≪≫ hcompR
      have hset : StackPoints.ofScheme q ⁻¹' (f '' Z) =
          i.base '' (StackPoints.ofScheme q_W ⁻¹' Z) := by
        ext u
        constructor
        · rintro ⟨z, hzZ, hzu⟩
          induction z using Quot.ind with
          | _ a =>
            obtain ⟨L, hL, g₁, g₂, ⟨δ⟩⟩ := hRX_exact
              ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩
              ⟨Spec (U.residueField u), ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
                (X_T.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj
                  ((q.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩)⟩
              (hzu.trans (StackPoints.ofScheme_eq_ofObj q u))
            let g : L ⟶ U := g₂ ≫ U.fromSpecResidueField u
            let w_L : W.toStack.toSchPseudofunctor.obj ⟨op L⟩ :=
              ((W_T.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj a.x).fst
            let iso_w_q1 : (PW.ι.app ⟨op L⟩).toFunctor.obj w_L ≅
                (q₁.app ⟨op L⟩).toFunctor.obj ⟨⟨g⟩⟩ := by
              have h1 : (PW.ι.app ⟨op L⟩).toFunctor.obj w_L ≅
                  ((φ.app ⟨op L⟩).toFunctor.obj
                    ((W_T.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj a.x)).fst :=
                (eA_app ⟨op L⟩ _).symm
              have h2 : ((φ.app ⟨op L⟩).toFunctor.obj
                    ((W_T.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj a.x)).fst ≅
                  ((X_T.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj
                    ((φ.app ⟨op a.S⟩).toFunctor.obj a.x)).fst :=
                (Limits.CategoricalPullback.π₁ _ _).mapIso
                  ((Cat.Hom.toNatIso (φ.naturality g₁.op.toLoc)).app a.x)
              have h3 : ((X_T.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj
                    ((φ.app ⟨op a.S⟩).toFunctor.obj a.x)).fst ≅
                  ((X_T.toSchPseudofunctor.map g₂.op.toLoc).toFunctor.obj
                    ((X_T.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj
                      ((q.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩))).fst :=
                (Limits.CategoricalPullback.π₁ _ _).mapIso δ
              have h4 : ((X_T.toSchPseudofunctor.map g₂.op.toLoc).toFunctor.obj
                    ((X_T.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj
                      ((q.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩))).fst ≅
                  ((X_T.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                    ((q.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩)).fst :=
                (Limits.CategoricalPullback.π₁ _ _).mapIso
                  ((Cat.Hom.toNatIso (X_T.toSchPseudofunctor.mapComp
                    (U.fromSpecResidueField u).op.toLoc g₂.op.toLoc)).symm.app _)
              have h5 : ((X_T.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                    ((q.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩)).fst ≅
                  ((q.app ⟨op L⟩).toFunctor.obj
                    (((schemeStack U).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj ⟨⟨𝟙 U⟩⟩)).fst :=
                (Limits.CategoricalPullback.π₁ _ _).mapIso
                  ((Cat.Hom.toNatIso (q.naturality g.op.toLoc)).symm.app ⟨⟨𝟙 U⟩⟩)
              have h6 : ((q.app ⟨op L⟩).toFunctor.obj
                    (((schemeStack U).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj ⟨⟨𝟙 U⟩⟩)).fst ≅
                  (q₁.app ⟨op L⟩).toFunctor.obj ⟨⟨g⟩⟩ :=
                eqToIso (congrArg (fun x => ((q.app ⟨op L⟩).toFunctor.obj x).fst)
                  (congrArg ULift.up (congrArg Discrete.mk (Category.comp_id g))))
              exact h1 ≪≫ h2 ≪≫ h3 ≪≫ h4 ≪≫ h5 ≪≫ h6
            let obj_L : Limits.CategoricalPullback (PW.ι.app ⟨op L⟩).toFunctor
                (q₁.app ⟨op L⟩).toFunctor :=
              { fst := w_L
                snd := ⟨⟨g⟩⟩
                iso := iso_w_q1 }
            have : (R.equiv (op L)).IsEquivalence := R.isEquivalence (op L)
            let r_L_obj : ULift.{u + 1} (Discrete (R.space.obj (op L))) :=
              (R.equiv (op L)).objPreimage obj_L
            let r_L : R.space.obj (op L) := r_L_obj.down.as
            have hr_L_snd : (R.toBase.app (op L)) r_L = g := by
              have hiso := (R.equiv (op L)).objObjPreimageIso obj_L
              have hpt := hom_eq (yoneda.obj U) hiso.hom.snd
              exact hpt
            let h_L : L ⟶ U_W := (inv fstU).app (op L) r_L
            have hh_L : h_L ≫ i = g := by
              have hw := congrArg (fun τ : yoneda.obj U_W ⟶ yoneda.obj U =>
                τ.app (op L) h_L) hpb.w
              change (R.toBase.app (op L)) ((fstU.app (op L)) ((inv fstU).app (op L) r_L)) =
                h_L ≫ i at hw
              have hinv : (fstU.app (op L)) ((inv fstU).app (op L) r_L) = r_L := by
                simp
              rw [hinv, hr_L_snd] at hw
              exact hw.symm
            have hL_ne : Nonempty L := by
              rcases hL with ⟨K, hK, ⟨eK⟩⟩
              let _ : Field K := hK.toField
              exact ⟨eK.inv.base (⊥ : PrimeSpectrum K)⟩
            obtain ⟨l₀⟩ := hL_ne
            let u' : U_W := h_L.base l₀
            have hu' : i.base u' = u := by
              calc i.base u' = (h_L ≫ i).base l₀ := rfl
                _ = g.base l₀ := by rw [hh_L]
                _ = (U.fromSpecResidueField u).base (g₂.base l₀) := rfl
                _ = u := U.fromSpecResidueField_apply u (g₂.base l₀)
            refine ⟨u', ?_, hu'⟩
            have hfq : f (StackPoints.ofScheme q_W u') = f (Quot.mk _ a) := by
              rw [hqW_eq u', hu', hzu]
            have heq : StackPoints.ofScheme q_W u' = Quot.mk _ a := hf_inj hfq
            change StackPoints.ofScheme q_W u' ∈ Z
            rw [heq]
            exact hzZ
        · rintro ⟨u', hu'Z, rfl⟩
          exact ⟨StackPoints.ofScheme q_W u', hu'Z, hqW_eq u'⟩
      rw [hset]
      have hqW_cont : @Continuous _ _ inferInstance (StackPoints.instTopologicalSpace W_T)
          (StackPoints.ofScheme q_W) :=
        continuous_iSup_rng (i := U_W) (continuous_iSup_rng (i := q_W) continuous_coinduced_rng)
      have hpre_closed : IsClosed (StackPoints.ofScheme q_W ⁻¹' Z) :=
        hZ.preimage hqW_cont
      exact hi_closed.isClosedEmbedding.isClosedMap _ hpre_closed
    exact ⟨f, Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hf_cont hf_inj hf_closed,
      hf_comm⟩
  obtain ⟨f, hf_emb, hf_comm⟩ := hφ
  have hpre : pT T t ⁻¹' U = f ⁻¹' (pT_X ⁻¹' U) := by
    ext x
    simp [Set.mem_preimage, hf_comm x]
  rw [hpre]
  exact hf_emb.isCompact_preimage hX_compact

end HodgeAtoms.Stack
