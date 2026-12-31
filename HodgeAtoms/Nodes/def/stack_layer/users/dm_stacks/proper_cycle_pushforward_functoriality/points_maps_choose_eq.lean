module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

@[expose] public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The two chosen continuous maps on points agree: the one from `points_map_continuous`
(used by `IsProperMorphismDMStacks`) and the one from `stackPoints_map_continuous`
(used by the coarse-map universal closedness lemma). Both are the map `|X| ⟶ |Y|`
induced by `φ` on field points, showed by `funext` on points: every point of `X`
is `pointOfScheme X S ψ s` for its fibre object, and there both chosen maps read
off the same field-point map. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq"]
theorem pointsMaps_choose_eq {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y) :
    Classical.choose (points_map_continuous φ) =
      Classical.choose (stackPoints_map_continuous φ) := by
  have h1 := (Classical.choose_spec (points_map_continuous φ)).2
  have h2 := (Classical.choose_spec (stackPoints_map_continuous φ)).2
  -- 2-Yoneda: an object of `X(S)` comes from a morphism `h_S ⟶ X`
  have mkHom : ∀ {S : Scheme.{u}} (x : X.toSchPseudofunctor.obj (.mk (op S))),
      ∃ ψ : StackInGroupoids.Hom (schemeStack S) X,
        Nonempty ((ψ.app (.mk (op S))).toFunctor.obj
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
        X.toSchPseudofunctor.map₂ (eqToHom hpq) =
          eqToHom (congrArg X.toSchPseudofunctor.map hpq) := by
      rintro a b p _ rfl
      simp
    have eqToHom_app : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ}
        {F G : X.toSchPseudofunctor.obj a ⟶ X.toSchPseudofunctor.obj b}
        (hFG : F = G) (y : X.toSchPseudofunctor.obj a),
        (eqToHom hFG).toNatTrans.app y = eqToHom (congrArg (fun H => H.toFunctor.obj y) hFG) := by
      rintro a b F _ rfl y
      simp
    let appF (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
        (schemeStack S).toSchPseudofunctor.obj T ⟶ X.toSchPseudofunctor.obj T :=
      Cat.Hom.ofFunctor
        { obj := fun u => (X.toSchPseudofunctor.map u.down.as.op.toLoc).toFunctor.obj x
          map := fun {u v} h => eqToHom (by rw [eqOfHom h])
          map_id := fun u => by simp
          map_comp := fun {u v w} f g => by simp }
    refine ⟨
      { app := appF
        naturality := fun {T₁ T₂} f =>
          { hom := Cat.Hom₂.ofNatTrans
              { app := fun u =>
                  ((X.toSchPseudofunctor.mapComp u.down.as.op.toLoc f).hom.toNatTrans).app x
                naturality := fun {u v} h => by
                  obtain rfl := eqOfHom h
                  rw [homEqId h]
                  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
                  exact (Category.id_comp _).trans (Category.comp_id _).symm }
            inv := Cat.Hom₂.ofNatTrans
              { app := fun u =>
                  ((X.toSchPseudofunctor.mapComp u.down.as.op.toLoc f).inv.toNatTrans).app x
                naturality := fun {u v} h => by
                  obtain rfl := eqOfHom h
                  rw [homEqId h]
                  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
                  exact (Category.id_comp _).trans (Category.comp_id _).symm }
            hom_inv_id := by
              ext u
              exact congrArg (fun t => t.toNatTrans.app x)
                (X.toSchPseudofunctor.mapComp u.down.as.op.toLoc f).hom_inv_id
            inv_hom_id := by
              ext u
              exact congrArg (fun t => t.toNatTrans.app x)
                (X.toSchPseudofunctor.mapComp u.down.as.op.toLoc f).inv_hom_id }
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
          have hru := X.toSchPseudofunctor.map₂_right_unitor u.down.as.op.toLoc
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
          have hassoc := X.toSchPseudofunctor.map₂_associator u.down.as.op.toLoc f g
          have h2 : (α_ u.down.as.op.toLoc f g).hom = eqToHom (Category.assoc _ _ _) :=
            Subsingleton.elim _ _
          rw [h2, map₂_eqToHom] at hassoc
          have hassoc' :
              (X.toSchPseudofunctor.mapComp u.down.as.op.toLoc (f ≫ g)).hom ≫
              X.toSchPseudofunctor.map u.down.as.op.toLoc ◁ (X.toSchPseudofunctor.mapComp f g).hom =
              eqToHom (congrArg X.toSchPseudofunctor.map
                (Category.assoc u.down.as.op.toLoc f g).symm) ≫
              (X.toSchPseudofunctor.mapComp (u.down.as.op.toLoc ≫ f) g).hom ≫
              (X.toSchPseudofunctor.mapComp u.down.as.op.toLoc f).hom ▷ X.toSchPseudofunctor.map g ≫
              (α_ (X.toSchPseudofunctor.map u.down.as.op.toLoc) (X.toSchPseudofunctor.map f)
                (X.toSchPseudofunctor.map g)).hom := by
            have hstep :
                eqToHom (congrArg X.toSchPseudofunctor.map
                  (Category.assoc u.down.as.op.toLoc f g)) ≫
                (X.toSchPseudofunctor.mapComp u.down.as.op.toLoc (f ≫ g)).hom ≫
                X.toSchPseudofunctor.map u.down.as.op.toLoc ◁
                  (X.toSchPseudofunctor.mapComp f g).hom =
                (X.toSchPseudofunctor.mapComp (u.down.as.op.toLoc ≫ f) g).hom ≫
                (X.toSchPseudofunctor.mapComp u.down.as.op.toLoc f).hom ▷
                  X.toSchPseudofunctor.map g ≫
                (α_ (X.toSchPseudofunctor.map u.down.as.op.toLoc) (X.toSchPseudofunctor.map f)
                  (X.toSchPseudofunctor.map g)).hom := by
              rw [hassoc]
              simp only [Category.assoc, Iso.inv_hom_id_assoc]
              rw [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
                Bicategory.whiskerLeft_id, Category.comp_id]
            calc
              _ = eqToHom (congrArg X.toSchPseudofunctor.map
                    (Category.assoc u.down.as.op.toLoc f g).symm) ≫
                  (eqToHom (congrArg X.toSchPseudofunctor.map
                    (Category.assoc u.down.as.op.toLoc f g)) ≫
                  (X.toSchPseudofunctor.mapComp u.down.as.op.toLoc (f ≫ g)).hom ≫
                  X.toSchPseudofunctor.map u.down.as.op.toLoc ◁
                    (X.toSchPseudofunctor.mapComp f g).hom) := by
                    simp [← Category.assoc]
              _ = _ := by rw [hstep]
          have h1 := congrArg (fun t => t.toNatTrans.app x) hassoc'
          dsimp [appF] at h1 ⊢
          rw [eqToHom_app] at h1
          simp only [Category.comp_id, Category.id_comp] at h1 ⊢
          exact h1 }, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId _)).app x
  -- every point of `X` is the point of a scheme point
  have hsurj : ∀ x : dmFiniteTypeProperStacks.points X,
      ∃ (S : Scheme.{u}) (ψ : StackInGroupoids.Hom (schemeStack S) X) (s : S),
        x = dmFiniteTypeProperStacks.pointOfScheme X S ψ s := by
    intro x
    induction x using Quot.ind with
    | _ a =>
      obtain ⟨K, hK, ⟨eS⟩⟩ := a.isSpecOfField
      let _ : Field K := hK.toField
      obtain ⟨m, hm⟩ := Ideal.exists_maximal K
      obtain ⟨ψ, ⟨eψ⟩⟩ := mkHom a.x
      let s : a.S := eS.inv.base ⟨m, hm.isPrime⟩
      refine ⟨a.S, ψ, s, ?_⟩
      refine Quot.sound ⟨Spec (a.S.residueField s),
        ⟨a.S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        a.S.fromSpecResidueField s, 𝟙 _, ⟨?_⟩⟩
      exact (X.toSchPseudofunctor.map (a.S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
          eψ.symm ≪≫
        (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId _)).symm.app _
  funext p
  obtain ⟨S, ψ, s, rfl⟩ := hsurj p
  rw [h1 S ψ s]
  have hpX : dmFiniteTypeProperStacks.pointOfScheme X S ψ s =
      Quot.mk _ ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (X.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
          ((ψ.app (.mk (op S))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))⟩ := rfl
  have hpY : dmFiniteTypeProperStacks.pointOfScheme Y S
        (Pseudofunctor.StrongTrans.vcomp ψ φ) s =
      Quot.mk _ ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (Y.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
          (((Pseudofunctor.StrongTrans.vcomp ψ φ).app (.mk (op S))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))⟩ := rfl
  rw [hpX, hpY]
  rw [h2 ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    (X.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
      ((ψ.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))⟩]
  refine Quot.sound ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
  exact (Y.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
    ((Cat.Hom.toNatIso (φ.naturality (S.fromSpecResidueField s).op.toLoc)).app
      ((ψ.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))).symm

end HodgeAtoms.Stack
