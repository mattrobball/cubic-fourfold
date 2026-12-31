module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.chart_fiberwise_transport
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

@[expose] public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- After an arbitrary scheme base change, a target-local algebraic-space representation becomes
an algebraic-space representation on a jointly surjective étale scheme cover. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.representable_local_representations"]
theorem representable_local_etale_representations
    {F G : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F G) {I : Type u}
    (V : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) G)
    (hv_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hv_joint : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) G) (x : T),
      ∃ (i : I) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (hlocal : ∀ i, IsRepresentableWith (fun _ _ _ => True)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (v i)))
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) G) :
    ∃ (J : Type u) (W : J → Scheme.{u})
      (q : ∀ j, StackInGroupoids.Hom (schemeStack (W j)) (schemeStack T))
      (hq_etale : ∀ j, IsRepresentableWith (HoldsViaSome @Etale) (q j))
      (hq_joint : ∀ (x : T), ∃ (j : J)
        (R : SpaceRep (q j) (Pseudofunctor.StrongTrans.id _))
        (y : Points R.space), Points.map R.toBase y = schemePoint T x),
      ∀ j, Nonempty (SpaceRep f ((q j).vcomp t)) := by
  obtain ⟨J, W, q, i, r, hq_etale, hq_joint, hfactor⟩ :=
    diagonal_local_chart_cover V v hv_etale hv_joint
      (Pseudofunctor.StrongTrans.id _) T t
  refine ⟨J, W, q, hq_etale, hq_joint, ?_⟩
  intro j
  obtain ⟨κ⟩ := hfactor j
  let κ' : (((q j) ≫ t) ≫ (𝟙 G.toSchPseudofunctor)) ≅ ((r j) ≫ (v (i j))) := κ
  -- The representation of `(F ×_G h_{V_i}) ×_{h_{V_i}} h_{W_j}` from `hlocal`.
  obtain ⟨R, -⟩ := (hlocal (i j)).2.2 (W j) (r j)
  -- Projections of `P = F ×_G h_{V_i}` and of `D = P ×_{h_{V_i}} h_{W_j}`.
  let fstP := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (v (i j))
  let sndP := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (v (i j))
  let fstD := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} sndP (r j)
  let sndD := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} sndP (r j)
  -- The pasting `2`-cell `(fstD ≫ fstP) ≫ f ≅ sndD ≫ (q ≫ t)`.
  let emod : ((fstD ≫ fstP) ≫ f) ≅ (sndD ≫ ((q j) ≫ t)) :=
    (α_ fstD fstP _) ≪≫
      Bicategory.whiskerLeftIso fstD (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (v (i j))) ≪≫
      (α_ fstD sndP _).symm ≪≫
      Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} sndP (r j)) (v (i j)) ≪≫
      (α_ sndD (r j) _) ≪≫
      Bicategory.whiskerLeftIso sndD κ'.symm ≪≫
      Bicategory.whiskerLeftIso sndD
        (ρ_ ((q j) ≫ t : (schemeStack (W j)).toSchPseudofunctor ⟶ G.toSchPseudofunctor))
  let e : (TauCeti.Stack.twoFiberProduct.{u + 1, u} sndP (r j)) ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f ((q j) ≫ t) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f ((q j) ≫ t)
      (fstD ≫ fstP) sndD emod
  have he : ∀ b : Scheme.{u}ᵒᵖ, (e.app ⟨b⟩).toFunctor.IsEquivalence := by
    intro b
    -- Components of `κ'` at `b`, as isomorphisms.
    let κiso : ∀ w : (schemeStack (W j)).toSchPseudofunctor.obj ⟨b⟩,
        ((((q j) ≫ t : (schemeStack (W j)).toSchPseudofunctor ⟶ G.toSchPseudofunctor).app ⟨b⟩)).toFunctor.obj w ≅
          ((v (i j)).app ⟨b⟩).toFunctor.obj (((r j).app ⟨b⟩).toFunctor.obj w) :=
      fun w => ⟨(κ'.hom.as.app ⟨b⟩).toNatTrans.app w,
        (κ'.inv.as.app ⟨b⟩).toNatTrans.app w,
        congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app w) κ'.hom_inv_id,
        congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app w) κ'.inv_hom_id⟩
    have hκnat : ∀ {w w' : (schemeStack (W j)).toSchPseudofunctor.obj ⟨b⟩}
        (ψ : w ⟶ w'),
        ((((q j) ≫ t : (schemeStack (W j)).toSchPseudofunctor ⟶ G.toSchPseudofunctor).app ⟨b⟩)).toFunctor.map ψ ≫ (κiso w').hom =
          (κiso w).hom ≫
            ((v (i j)).app ⟨b⟩).toFunctor.map (((r j).app ⟨b⟩).toFunctor.map ψ) := by
      intro w w' ψ
      exact (κ'.hom.as.app ⟨b⟩).toNatTrans.naturality ψ
    -- Components of `e` at `b`.
    have hEfst : ∀ k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} sndP (r j)).obj ⟨b⟩, (((e.app ⟨b⟩).toFunctor.obj k).fst) = k.fst.fst :=
      fun k => rfl
    have hEsnd : ∀ k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} sndP (r j)).obj ⟨b⟩, (((e.app ⟨b⟩).toFunctor.obj k).snd) = k.snd :=
      fun k => rfl
    have hEmapfst : ∀ {k k' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} sndP (r j)).obj ⟨b⟩} (φ : k ⟶ k'),
        (((e.app ⟨b⟩).toFunctor.map φ).fst) = φ.fst.fst := fun φ => rfl
    have hEmapsnd : ∀ {k k' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} sndP (r j)).obj ⟨b⟩} (φ : k ⟶ k'),
        (((e.app ⟨b⟩).toFunctor.map φ).snd) = φ.snd := fun φ => rfl
    have hEiso : ∀ k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} sndP (r j)).obj ⟨b⟩,
        (((e.app ⟨b⟩).toFunctor.obj k).iso).hom =
          k.fst.iso.hom ≫
            ((v (i j)).app ⟨b⟩).toFunctor.map k.iso.hom ≫ (κiso k.snd).inv := by
      intro k
      have hf1 : (fstD.app ⟨b⟩ ◁
            (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f
              (v (i j))).hom.as.app ⟨b⟩).toNatTrans.app k =
          k.fst.iso.hom := rfl
      have hf2 : (((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} sndP
              (r j)).hom.as.app ⟨b⟩) ▷ ((v (i j)).app ⟨b⟩)).toNatTrans.app k =
          ((v (i j)).app ⟨b⟩).toFunctor.map k.iso.hom := rfl
      have hf3 : (sndD.app ⟨b⟩ ◁ κ'.inv.as.app ⟨b⟩).toNatTrans.app k =
          (κiso k.snd).inv := rfl
      have hf4 : (sndD.app ⟨b⟩ ◁
            (ρ_ ((q j) ≫ t : (schemeStack (W j)).toSchPseudofunctor ⟶
              G.toSchPseudofunctor)).hom.as.app ⟨b⟩).toNatTrans.app k =
          𝟙 _ := rfl
      have step1 : (emod.hom.as.app ⟨b⟩).toNatTrans.app k =
          (fstD.app ⟨b⟩ ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f
              (v (i j))).hom.as.app ⟨b⟩).toNatTrans.app k ≫
            (((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} sndP
                (r j)).hom.as.app ⟨b⟩) ▷ ((v (i j)).app ⟨b⟩)).toNatTrans.app k ≫
              (sndD.app ⟨b⟩ ◁ κ'.inv.as.app ⟨b⟩).toNatTrans.app k ≫
                (sndD.app ⟨b⟩ ◁ (ρ_ ((q j) ≫ t :
                    (schemeStack (W j)).toSchPseudofunctor ⟶
                      G.toSchPseudofunctor)).hom.as.app ⟨b⟩).toNatTrans.app k := by
        simp [emod, fstD, sndP, sndD, fstP]
        congr 1
        congr 1
        congr 1
        change (𝟙 _ ≫ 𝟙 _) = 𝟙 _
        exact Category.id_comp _
      change (emod.hom.as.app ⟨b⟩).toNatTrans.app k = _
      rw [step1, hf1, hf2, hf3, hf4]
      exact congrArg (fun m => k.fst.iso.hom ≫ (((v (i j)).app ⟨b⟩).toFunctor.map k.iso.hom ≫ m)) (Category.comp_id _)
    refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
    · -- Faithful: the `h_{V_i}`-component of a morphism is forced, being in a discrete category.
      intro X Y φ ψ h
      have h1 : φ.fst.fst = ψ.fst.fst := by
        have hh := congrArg Limits.CategoricalPullback.Hom.fst h
        rwa [hEmapfst, hEmapfst] at hh
      have h2 : φ.snd = ψ.snd := by
        have hh := congrArg Limits.CategoricalPullback.Hom.snd h
        rwa [hEmapsnd, hEmapsnd] at hh
      have h3 : φ.fst.snd = ψ.fst.snd := Discrete.hom_eq
      apply Limits.CategoricalPullback.hom_ext
      · apply Limits.CategoricalPullback.hom_ext
        · exact h1
        · exact h3
      · exact h2
    · -- Full: the preimage morphism, with `h_{V_i}`-component forced by compatibility.
      intro X Y ψ
      have hψw : ((f.app ⟨b⟩).toFunctor.map ψ.fst) ≫
            (Y.fst.iso.hom ≫ ((v (i j)).app ⟨b⟩).toFunctor.map Y.iso.hom ≫
              (κiso Y.snd).inv) =
          (X.fst.iso.hom ≫ ((v (i j)).app ⟨b⟩).toFunctor.map X.iso.hom ≫
              (κiso X.snd).inv) ≫
            ((((q j) ≫ t : (schemeStack (W j)).toSchPseudofunctor ⟶ G.toSchPseudofunctor).app ⟨b⟩)).toFunctor.map ψ.snd := by
        have hw := ψ.w
        rwa [hEiso, hEiso] at hw
      have hκinv : (κiso X.snd).inv ≫ ((((q j) ≫ t : (schemeStack (W j)).toSchPseudofunctor ⟶ G.toSchPseudofunctor).app ⟨b⟩)).toFunctor.map ψ.snd =
          ((v (i j)).app ⟨b⟩).toFunctor.map (((r j).app ⟨b⟩).toFunctor.map ψ.snd) ≫
            (κiso Y.snd).inv := by
        have h : (((q j) ≫ t : (schemeStack (W j)).toSchPseudofunctor ⟶ G.toSchPseudofunctor).app ⟨b⟩).toFunctor.map ψ.snd ≫ (κiso Y.snd).hom =
            (κiso X.snd).hom ≫
              ((v (i j)).app ⟨b⟩).toFunctor.map (((r j).app ⟨b⟩).toFunctor.map ψ.snd) :=
          hκnat ψ.snd
        apply (cancel_mono (κiso Y.snd).hom).mp
        exact (Category.assoc _ _ _).trans
          ((congrArg (fun m => (κiso X.snd).inv ≫ m) h).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (fun m => m ≫ ((v (i j)).app ⟨b⟩).toFunctor.map (((r j).app ⟨b⟩).toFunctor.map ψ.snd)) (κiso X.snd).inv_hom_id).trans
                ((Category.id_comp _).trans
                  ((Category.comp_id _).symm.trans
                    ((congrArg (fun m => ((v (i j)).app ⟨b⟩).toFunctor.map (((r j).app ⟨b⟩).toFunctor.map ψ.snd) ≫ m) (κiso Y.snd).inv_hom_id).symm.trans
                      (Category.assoc _ _ _).symm))))))
      let φv : X.fst.snd ⟶ Y.fst.snd :=
        X.iso.hom ≫ ((r j).app ⟨b⟩).toFunctor.map ψ.snd ≫ Y.iso.inv
      have hφv : φv ≫ Y.iso.hom =
          X.iso.hom ≫ ((r j).app ⟨b⟩).toFunctor.map ψ.snd :=
        (Category.assoc _ _ _).trans
          ((congrArg (fun m => X.iso.hom ≫ m) (Category.assoc _ _ _)).trans
            ((congrArg (fun m => X.iso.hom ≫ m)
              (congrArg (fun m => ((r j).app ⟨b⟩).toFunctor.map ψ.snd ≫ m)
                Y.iso.inv_hom_id)).trans
              (congrArg (fun m => X.iso.hom ≫ m) (Category.comp_id _))))
      have hinner : ((f.app ⟨b⟩).toFunctor.map ψ.fst) ≫ Y.fst.iso.hom =
          X.fst.iso.hom ≫ ((v (i j)).app ⟨b⟩).toFunctor.map φv := by
        haveI : Mono (((v (i j)).app ⟨b⟩).toFunctor.map Y.iso.hom ≫ (κiso Y.snd).inv) :=
          inferInstanceAs (Mono
            ((((v (i j)).app ⟨b⟩).toFunctor.mapIso Y.iso) ≪≫ (κiso Y.snd).symm).hom)
        have stepL : (((f.app ⟨b⟩).toFunctor.map ψ.fst) ≫ Y.fst.iso.hom) ≫
              (((v (i j)).app ⟨b⟩).toFunctor.map Y.iso.hom ≫ (κiso Y.snd).inv) =
            X.fst.iso.hom ≫ ((v (i j)).app ⟨b⟩).toFunctor.map X.iso.hom ≫
              ((v (i j)).app ⟨b⟩).toFunctor.map (((r j).app ⟨b⟩).toFunctor.map ψ.snd) ≫
                (κiso Y.snd).inv := by
          exact (Category.assoc _ _ _).trans
            (hψw.trans
              ((Category.assoc _ _ _).trans
                ((congrArg (fun m => X.fst.iso.hom ≫ m) (Category.assoc _ _ _)).trans
                  (congrArg (fun m => X.fst.iso.hom ≫ m)
                    (congrArg (fun m => ((v (i j)).app ⟨b⟩).toFunctor.map X.iso.hom ≫ m)
                      hκinv)))))
        have stepR : (X.fst.iso.hom ≫ ((v (i j)).app ⟨b⟩).toFunctor.map φv) ≫
              (((v (i j)).app ⟨b⟩).toFunctor.map Y.iso.hom ≫ (κiso Y.snd).inv) =
            X.fst.iso.hom ≫ ((v (i j)).app ⟨b⟩).toFunctor.map X.iso.hom ≫
              ((v (i j)).app ⟨b⟩).toFunctor.map (((r j).app ⟨b⟩).toFunctor.map ψ.snd) ≫
                (κiso Y.snd).inv := by
          exact (Category.assoc _ _ _).trans
            ((congrArg (fun m => X.fst.iso.hom ≫ m) (Category.assoc _ _ _).symm).trans
              ((congrArg (fun m => X.fst.iso.hom ≫ m)
                (congrArg (fun m => m ≫ (κiso Y.snd).inv)
                  (((v (i j)).app ⟨b⟩).toFunctor.map_comp φv Y.iso.hom).symm)).trans
                ((congrArg (fun m => X.fst.iso.hom ≫ m)
                  (congrArg (fun m => m ≫ (κiso Y.snd).inv)
                    (congrArg (((v (i j)).app ⟨b⟩).toFunctor.map) hφv))).trans
                  ((congrArg (fun m => X.fst.iso.hom ≫ m)
                    (congrArg (fun m => m ≫ (κiso Y.snd).inv)
                      (((v (i j)).app ⟨b⟩).toFunctor.map_comp X.iso.hom
                        (((r j).app ⟨b⟩).toFunctor.map ψ.snd)))).trans
                    (congrArg (fun m => X.fst.iso.hom ≫ m) (Category.assoc _ _ _))))))
        apply (cancel_mono (((v (i j)).app ⟨b⟩).toFunctor.map Y.iso.hom ≫
          (κiso Y.snd).inv)).mp
        exact stepL.trans stepR.symm
      have houter : (sndP.app ⟨b⟩).toFunctor.map
            (⟨ψ.fst, φv, hinner⟩ : X.fst ⟶ Y.fst) ≫ Y.iso.hom =
          X.iso.hom ≫ ((r j).app ⟨b⟩).toFunctor.map ψ.snd := by
        have hmap : (sndP.app ⟨b⟩).toFunctor.map
            (⟨ψ.fst, φv, hinner⟩ : X.fst ⟶ Y.fst) = φv := rfl
        rw [hmap]
        exact hφv
      refine ⟨⟨⟨ψ.fst, φv, hinner⟩, ψ.snd, houter⟩, ?_⟩
      apply Limits.CategoricalPullback.hom_ext
      · exact hEmapfst _
      · exact hEmapsnd _
    · -- Essentially surjective: the preimage object, with `h_{V_i}`-component `r(z.snd)`.
      intro z
      let k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} sndP
          (r j)).obj ⟨b⟩ :=
        ⟨⟨z.fst, ((r j).app ⟨b⟩).toFunctor.obj z.snd, z.iso ≪≫ κiso z.snd⟩,
          z.snd, Iso.refl _⟩
      refine ⟨k, ⟨?_⟩⟩
      refine Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
      rw [hEiso k]
      simp only [k, Iso.trans_hom, Iso.refl_hom, Category.assoc]
      exact ((congrArg (fun m => m ≫ z.iso.hom)
          ((f.app ⟨b⟩).toFunctor.map_id _)).trans
        (Category.id_comp _)).trans
        ((congrArg
            (fun m => m ≫ ((((q j) ≫ t :
                (schemeStack (W j)).toSchPseudofunctor ⟶
                  G.toSchPseudofunctor).app ⟨b⟩).toFunctor.map
                (Iso.refl _).hom))
            ((congrArg
                (fun m => z.iso.hom ≫ (κiso z.snd).hom ≫ m ≫ (κiso z.snd).inv)
                (((v (i j)).app ⟨b⟩).toFunctor.map_id _)).trans
              ((congrArg (fun m => z.iso.hom ≫ ((κiso z.snd).hom ≫ m))
                  (Category.id_comp _)).trans
                ((congrArg (fun m => z.iso.hom ≫ m)
                    (κiso z.snd).hom_inv_id).trans
                  (Category.comp_id _))))).trans
          ((congrArg (fun m => z.iso.hom ≫ m)
              ((((q j) ≫ t : (schemeStack (W j)).toSchPseudofunctor ⟶
                  G.toSchPseudofunctor).app ⟨b⟩).toFunctor.map_id _)).trans
            (Category.comp_id _))).symm
  obtain ⟨S, -, -⟩ := chart_fiberwise_transport R e he
  exact ⟨S⟩

end HodgeAtoms.Stack
