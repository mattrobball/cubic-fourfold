module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Any two maps on stack point spaces induced by a morphism `φ : X ⟶ Y` (agreeing on every
scheme point representative `pointOfScheme X T t s`) are equal. In particular, the continuous
point map witnessed by `points_map_continuous φ` is unique. -/
@[blueprint "def.stack_layer.users.dm_stacks.normalization_datum.points_map_unique"]
theorem points_map_unique {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y)
    {f g : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y}
    (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (t.vcomp φ) s)
    (hg : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      g (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (t.vcomp φ) s) :
    f = g := by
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
  funext p
  induction p using Quot.ind with
  | _ a =>
    obtain ⟨K, hK, ⟨eS⟩⟩ := a.isSpecOfField
    let _ : Field K := hK.toField
    obtain ⟨m, hm⟩ := Ideal.exists_maximal K
    obtain ⟨ψ, ⟨eψ⟩⟩ := mkHom a.x
    let s : a.S := eS.inv.base ⟨m, hm.isPrime⟩
    have hp : (Quot.mk _ a : dmFiniteTypeProperStacks.points X) =
        dmFiniteTypeProperStacks.pointOfScheme X a.S ψ s := by
      refine Quot.sound ⟨Spec (a.S.residueField s),
        ⟨a.S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        a.S.fromSpecResidueField s, 𝟙 _, ⟨?_⟩⟩
      exact (X.toSchPseudofunctor.map (a.S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
          eψ.symm ≪≫
        (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId _)).symm.app _
    rw [hp, hf a.S ψ s, hg a.S ψ s]

end HodgeAtoms.Stack
