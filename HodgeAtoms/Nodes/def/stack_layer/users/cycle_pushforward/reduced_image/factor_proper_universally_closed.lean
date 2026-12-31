module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `isProperMorphismDMStacks_of_closedSubstacks`: universal closedness of
`factor : W ⟶ V`, from universal closedness of `p : X ⟶ Y` (for `t : h_T ⟶ V`, `W ×_V T` is a
closed substack of `X ×_Y T`, so its point space is a closed subset on which `|p_T|` is
closed). -/
@[blueprint "reduced_image.factor_proper_universally_closed"]
theorem isProperMorphismDMStacks_of_closedSubstacks_closed {B : Scheme.{u}} {X Y : StackOver B}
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
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (V.toStackOver Y).X),
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _) (pT T t)) := by
  intro pT T t
  let ιW : StackInGroupoids.Hom W.toStack X.X := (W.inclusionOver X).left
  let ιV : StackInGroupoids.Hom V.toStack Y.X := (V.inclusionOver Y).left
  have hιW : IsClosedImmersion ιW := W.isClosedImmersion
  have hιV : IsClosedImmersion ιV := V.isClosedImmersion
  let tY : StackInGroupoids.Hom (schemeStack T) Y.X := Pseudofunctor.StrongTrans.vcomp t ιV
  let W_T : StackInGroupoids.{u} := twoFibreProductStack factor.left t
  let X_T : StackInGroupoids.{u} := twoFibreProductStack p.left tY
  obtain ⟨L, ⟨eL⟩, hL⟩ := exists_isClosedImmersion_twoFibreProduct_comparison ιW hιW ιV hιV
    factor.left p.left e T t
  let pT_Y : dmFiniteTypeProperStacks.points X_T → dmFiniteTypeProperStacks.points (schemeStack T) :=
    Classical.choose (points_map_continuous (X := X_T) (Y := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY))
  have hpT_Y_closed : @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology X_T)
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack T)) pT_Y :=
    hp.2.2.2 T tY
  let LPts : dmFiniteTypeProperStacks.points W_T → dmFiniteTypeProperStacks.points X_T :=
    Classical.choose (points_map_continuous L)
  have hLPts := (Classical.choose_spec (points_map_continuous L)).2
  have hL_closed : @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology W_T)
      (dmFiniteTypeProperStacks.pointsTopology X_T) LPts :=
    IsClosedImmersion.isClosedMap_points L hL LPts hLPts
  have hcomp_pts : pT_Y ∘ LPts = pT T t := by
    -- 2-Yoneda: an object of `W_T(S)` comes from a morphism `h_S ⟶ W_T`
    have mkHom : ∀ {S : Scheme.{u}} (x : W_T.toSchPseudofunctor.obj (.mk (op S))),
        ∃ φ : StackInGroupoids.Hom (schemeStack S) W_T,
          Nonempty ((φ.app (.mk (op S))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) ≅ x) := by
      intro S x
      have eqOfHom : ∀ {T : LocallyDiscrete Scheme.{u}ᵒᵖ}
          {u v : (schemeStack S).toSchPseudofunctor.obj T}, (u ⟶ v) → u = v := by
        intro T u v h
        cases u with | up u =>
        cases v with | up v =>
        congr 1
        exact Discrete.ext (Discrete.eq_of_hom h)
      have homEqId : ∀ {T : LocallyDiscrete Scheme.{u}ᵒᵖ}
          {u : (schemeStack S).toSchPseudofunctor.obj T} (h : u ⟶ u), h = 𝟙 u := by
        intro T u h
        cases h with | mk h =>
        cases h with | refl =>
        rfl
      have map₂_eqToHom : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} {p q : a ⟶ b} (hpq : p = q),
          W_T.toSchPseudofunctor.map₂ (eqToHom hpq) =
            eqToHom (congrArg W_T.toSchPseudofunctor.map hpq) := by
        rintro a b p _ rfl
        simp
      have eqToHom_app : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ}
          {F G : W_T.toSchPseudofunctor.obj a ⟶ W_T.toSchPseudofunctor.obj b}
          (hFG : F = G) (y : W_T.toSchPseudofunctor.obj a),
          (eqToHom hFG).toNatTrans.app y = eqToHom (congrArg (fun H => H.toFunctor.obj y) hFG) := by
        rintro a b F _ rfl y
        simp
      let appF (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
          (schemeStack S).toSchPseudofunctor.obj T ⟶ W_T.toSchPseudofunctor.obj T :=
        Cat.Hom.ofFunctor
          { obj := fun u => (W_T.toSchPseudofunctor.map u.down.as.op.toLoc).toFunctor.obj x
            map := fun {u v} h => eqToHom (by rw [eqOfHom h])
            map_id := fun u => by simp
            map_comp := fun {u v w} f g => by simp }
      refine ⟨
        { app := appF
          naturality := fun {T₁ T₂} f =>
            { hom := Cat.Hom₂.ofNatTrans
                { app := fun u =>
                    ((W_T.toSchPseudofunctor.mapComp u.down.as.op.toLoc f).hom.toNatTrans).app x
                  naturality := fun {u v} h => by
                    obtain rfl := eqOfHom h
                    rw [homEqId h]
                    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
                    exact (Category.id_comp _).trans (Category.comp_id _).symm }
              inv := Cat.Hom₂.ofNatTrans
                { app := fun u =>
                    ((W_T.toSchPseudofunctor.mapComp u.down.as.op.toLoc f).inv.toNatTrans).app x
                  naturality := fun {u v} h => by
                    obtain rfl := eqOfHom h
                    rw [homEqId h]
                    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
                    exact (Category.id_comp _).trans (Category.comp_id _).symm }
              hom_inv_id := by
                ext u
                exact congrArg (fun t => t.toNatTrans.app x)
                  (W_T.toSchPseudofunctor.mapComp u.down.as.op.toLoc f).hom_inv_id
              inv_hom_id := by
                ext u
                exact congrArg (fun t => t.toNatTrans.app x)
                  (W_T.toSchPseudofunctor.mapComp u.down.as.op.toLoc f).inv_hom_id }
          naturality_naturality := fun {T₁ T₂ f g} θ => by
            have hfg : f = g := LocallyDiscrete.eq_of_hom θ
            subst hfg
            have hθ : θ = 𝟙 f := Subsingleton.elim _ _
            subst hθ
            ext u
            simp
            rfl
          naturality_id := fun T => by
            ext u
            have hru := W_T.toSchPseudofunctor.map₂_right_unitor u.down.as.op.toLoc
            have h2 : (ρ_ u.down.as.op.toLoc).hom = eqToHom (Category.comp_id _) :=
              Subsingleton.elim _ _
            rw [h2, map₂_eqToHom] at hru
            have h1 := congrArg (fun t => t.toNatTrans.app x) hru
            rw [eqToHom_app] at h1
            dsimp [appF] at h1 ⊢
            simp only [Category.comp_id] at h1 ⊢
            exact h1.symm
          naturality_comp := fun {T₁ T₂ T₃} f g => by
            ext u
            have hassoc := W_T.toSchPseudofunctor.map₂_associator u.down.as.op.toLoc f g
            have h2 : (α_ u.down.as.op.toLoc f g).hom = eqToHom (Category.assoc _ _ _) :=
              Subsingleton.elim _ _
            rw [h2, map₂_eqToHom] at hassoc
            have hassoc' :
                (W_T.toSchPseudofunctor.mapComp u.down.as.op.toLoc (f ≫ g)).hom ≫
                W_T.toSchPseudofunctor.map u.down.as.op.toLoc ◁ (W_T.toSchPseudofunctor.mapComp f g).hom =
                eqToHom (congrArg W_T.toSchPseudofunctor.map
                  (Category.assoc u.down.as.op.toLoc f g).symm) ≫
                (W_T.toSchPseudofunctor.mapComp (u.down.as.op.toLoc ≫ f) g).hom ≫
                (W_T.toSchPseudofunctor.mapComp u.down.as.op.toLoc f).hom ▷ W_T.toSchPseudofunctor.map g ≫
                (α_ (W_T.toSchPseudofunctor.map u.down.as.op.toLoc) (W_T.toSchPseudofunctor.map f)
                  (W_T.toSchPseudofunctor.map g)).hom := by
              have hstep :
                  eqToHom (congrArg W_T.toSchPseudofunctor.map
                    (Category.assoc u.down.as.op.toLoc f g)) ≫
                  (W_T.toSchPseudofunctor.mapComp u.down.as.op.toLoc (f ≫ g)).hom ≫
                  W_T.toSchPseudofunctor.map u.down.as.op.toLoc ◁
                    (W_T.toSchPseudofunctor.mapComp f g).hom =
                  (W_T.toSchPseudofunctor.mapComp (u.down.as.op.toLoc ≫ f) g).hom ≫
                  (W_T.toSchPseudofunctor.mapComp u.down.as.op.toLoc f).hom ▷
                    W_T.toSchPseudofunctor.map g ≫
                  (α_ (W_T.toSchPseudofunctor.map u.down.as.op.toLoc) (W_T.toSchPseudofunctor.map f)
                    (W_T.toSchPseudofunctor.map g)).hom := by
                rw [hassoc]
                simp only [Category.assoc, Iso.inv_hom_id_assoc]
                rw [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
                  Bicategory.whiskerLeft_id, Category.comp_id]
              calc
                _ = eqToHom (congrArg W_T.toSchPseudofunctor.map
                      (Category.assoc u.down.as.op.toLoc f g).symm) ≫
                    (eqToHom (congrArg W_T.toSchPseudofunctor.map
                      (Category.assoc u.down.as.op.toLoc f g)) ≫
                    (W_T.toSchPseudofunctor.mapComp u.down.as.op.toLoc (f ≫ g)).hom ≫
                    W_T.toSchPseudofunctor.map u.down.as.op.toLoc ◁
                      (W_T.toSchPseudofunctor.mapComp f g).hom) := by
                      simp [← Category.assoc]
                _ = _ := by rw [hstep]
            have h1 := congrArg (fun t => t.toNatTrans.app x) hassoc'
            dsimp [appF] at h1 ⊢
            rw [eqToHom_app] at h1
            simp only [Category.comp_id, Category.id_comp] at h1 ⊢
            exact h1 }, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (W_T.toSchPseudofunctor.mapId _)).app x
    -- every point of `W_T` is the point of a scheme point
    have hsurj : ∀ x : dmFiniteTypeProperStacks.points W_T,
        ∃ (S : Scheme.{u}) (φ : StackInGroupoids.Hom (schemeStack S) W_T) (s : S),
          x = dmFiniteTypeProperStacks.pointOfScheme W_T S φ s := by
      intro x
      induction x using Quot.ind with
      | _ a =>
        obtain ⟨K, hK, ⟨eS⟩⟩ := a.isSpecOfField
        let _ : Field K := hK.toField
        obtain ⟨m, hm⟩ := Ideal.exists_maximal K
        obtain ⟨φ, ⟨eφ⟩⟩ := mkHom a.x
        let s : a.S := eS.inv.base ⟨m, hm.isPrime⟩
        refine ⟨a.S, φ, s, ?_⟩
        refine Quot.sound ⟨Spec (a.S.residueField s),
          ⟨a.S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          a.S.fromSpecResidueField s, 𝟙 _, ⟨?_⟩⟩
        exact (W_T.toSchPseudofunctor.map (a.S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
            eφ.symm ≪≫
          (Cat.Hom.toNatIso (W_T.toSchPseudofunctor.mapId _)).symm.app _
    have hofScheme_iso : ∀ {S : Scheme.{u}} {Z : StackInGroupoids.{u}}
        {φ ψ : (schemeStack S).toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
        (η : φ ≅ ψ) (s : S),
        StackPoints.ofScheme (X := Z) φ s = StackPoints.ofScheme (X := Z) ψ s := by
      intro S Z φ ψ η s
      refine Quot.sound ⟨Spec (S.residueField s),
        ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Z.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
        ((Z.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η (.mk (op S)))).app _))
    funext x
    obtain ⟨S, φ, s, rfl⟩ := hsurj x
    have hpT : pT T t (StackPoints.ofScheme φ s) =
        StackPoints.ofScheme (X := schemeStack T)
          (Pseudofunctor.StrongTrans.vcomp φ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t)) s :=
      (Classical.choose_spec (points_map_continuous (X := W_T) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t))).2 S φ s
    have hpTY : pT_Y (StackPoints.ofScheme (X := X_T) (Pseudofunctor.StrongTrans.vcomp φ L) s) =
        StackPoints.ofScheme (X := schemeStack T)
          (Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp φ L)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY)) s :=
      (Classical.choose_spec (points_map_continuous (X := X_T) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY))).2 S (Pseudofunctor.StrongTrans.vcomp φ L) s
    let φ' : (schemeStack S).toSchPseudofunctor ⟶ W_T.toSchPseudofunctor := φ
    let L' : W_T.toSchPseudofunctor ⟶ X_T.toSchPseudofunctor := L
    let η : (φ' ≫ L') ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY ≅
        φ' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t :=
      (α_ φ' L' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY)) ≪≫
        Bicategory.whiskerLeftIso φ' eL
    have hEq : StackPoints.ofScheme (X := schemeStack T)
          ((φ' ≫ L') ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY) s =
        StackPoints.ofScheme (X := schemeStack T)
          (φ' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t) s :=
      hofScheme_iso η s
    change pT_Y (LPts (StackPoints.ofScheme φ s)) = pT T t (StackPoints.ofScheme φ s)
    have h1 : LPts (StackPoints.ofScheme φ s) =
        StackPoints.ofScheme (X := X_T) (Pseudofunctor.StrongTrans.vcomp φ L) s :=
      hLPts S φ s
    rw [h1, hpT]
    exact hpTY.trans hEq
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W_T) :=
    dmFiniteTypeProperStacks.pointsTopology W_T
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X_T) :=
    dmFiniteTypeProperStacks.pointsTopology X_T
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack T)
  rw [← hcomp_pts]
  exact hpT_Y_closed.comp hL_closed

end HodgeAtoms.Stack
