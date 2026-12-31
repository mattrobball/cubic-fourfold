module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_points
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A stack in groupoids with no geometric points has an empty set of stack points `|X|`. -/
@[blueprint "stack_points_empty_of_no_geometric_point"]
theorem stackPoints_isEmpty_of_not_nonempty_geometricPoint
    (X : StackInGroupoids.{u}) (hNo : ¬ Nonempty (GeometricPoint X)) :
    IsEmpty (StackPoints X) := by
  have mkHom : ∀ {S : Scheme.{u}},
      X.toSchPseudofunctor.obj (.mk (op S)) → StackInGroupoids.Hom (schemeStack S) X := by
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
    refine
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
          exact h1 }
  refine ⟨fun pt => ?_⟩
  refine Quot.inductionOn pt (fun ⟨T, ⟨K, hK, ⟨eT⟩⟩, obj⟩ => ?_)
  let _ : Field K := hK.toField
  let Kbar : Type u := AlgebraicClosure K
  let fRing : CommRingCat.of K ⟶ CommRingCat.of Kbar :=
    CommRingCat.ofHom (algebraMap K Kbar)
  let fSch : Spec (CommRingCat.of Kbar) ⟶ T := Spec.map fRing ≫ eT.inv
  let xbar := (X.toSchPseudofunctor.map fSch.op.toLoc).toFunctor.obj obj
  exact hNo ⟨⟨Kbar, mkHom xbar⟩⟩

end HodgeAtoms.Stack
