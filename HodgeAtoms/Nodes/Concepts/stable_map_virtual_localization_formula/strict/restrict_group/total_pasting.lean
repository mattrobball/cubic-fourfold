module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.pasted_cells
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api

/-!
# Pasted square cells compared in a total category
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {S : Scheme.{u}}

/-- An equality of composites, read before the isomorphism `t`. -/
private theorem comp_eq_of_comp_eq {T : Type*} [Category* T] {a b b' c c' d f : T} {A₁ : a ⟶ b}
    {t₁ : b ⟶ c} {C₁ C₂ : a ⟶ d} {E₁ : d ⟶ c} {W : b ⟶ f} {t : f ⟶ c} {A₂ : a ⟶ b'}
    {t₂ : b' ⟶ c'} {E₂ : d ⟶ c'} {K : b' ⟶ f} {K' : c' ⟶ c} [Mono t] (hA : A₁ ≫ t₁ = C₁ ≫ E₁)
    (hW : W ≫ t = t₁) (hA' : A₂ ≫ t₂ = C₂ ≫ E₂) (hK : K ≫ t = t₂ ≫ K') (hE : E₁ = E₂ ≫ K')
    (hC : C₁ = C₂) : A₁ ≫ W = A₂ ≫ K := by
  refine (cancel_mono t).1 ?_
  calc (A₁ ≫ W) ≫ t = A₁ ≫ t₁ := by rw [Category.assoc, hW]
    _ = C₁ ≫ E₁ := hA
    _ = (C₂ ≫ E₂) ≫ K' := by rw [hC, hE, Category.assoc]
    _ = (A₂ ≫ t₂) ≫ K' := by rw [hA']
    _ = (A₂ ≫ K) ≫ t := by rw [Category.assoc, Category.assoc, hK]

section Total

variable {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {E : Type*} [Category* E]
  (I : Pseudofunctor.CoGrothendieck Z ⥤ E)

/-- A cell followed by a trivial cell has the same components. -/
theorem cellTotal_trans_whiskerLeft_refl {W U : SchPseudofunctor.{u}} {j : W ⟶ U}
    {b : W ⟶ sliceExtension Z} {f : U ⟶ sliceExtension Z} (H : b ≅ j ≫ f) (d : f ≅ f)
    (hd : d = Iso.refl f) (V : Scheme.{u}) (z : W.obj ⟨op V⟩) :
    cellTotal I (H ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j d) V z =
      cellTotal I H V z := by
  subst hd
  exact (cellTotal_trans I _ _ V z).trans ((congrArg (fun k => _ ≫ k)
    ((cellTotal_whiskerLeft I j _ V z).trans (I.map_id _))).trans (Category.comp_id _))

/-- The components of a restricted cell followed by a comparison of the maps along which it is
restricted. -/
theorem cellTotal_restrictCell_whiskerRight {F W₁ W₂ U₁ U₂ : SchPseudofunctor.{u}}
    {i : F ⟶ sliceExtension Z} {g : W₂ ⟶ F} {p : W₁ ⟶ W₂} {j₁ : W₁ ⟶ U₁} {j₂ : W₂ ⟶ U₂}
    {q : U₁ ⟶ U₂} {f : U₂ ⟶ sliceExtension Z} (H : g ≫ i ≅ j₂ ≫ f)
    (ε : (p ≫ g) ≫ i ≅ (p ≫ g) ≫ i) (hε : ε = Iso.refl _) (c : p ≫ j₂ ≅ j₁ ≫ q)
    (V : Scheme.{u}) (z : W₁.obj ⟨op V⟩) :
    cellTotal I ((ε ≪≫ restrictCell (𝔇 := SchPseudofunctor.{u}) p j₂ H) ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c f ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) j₁ q f) V z =
      cellTotal I H V ((p.app ⟨op V⟩).toFunctor.obj z) ≫
        cellTotal I (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c f) V z := by
  subst hε
  refine (cellTotal_trans I _ _ V z).trans (congrArg₂ (fun k l => k ≫ l) ?_ ?_)
  · exact (cellTotal_trans I _ _ V z).trans ((congrArg₂ (fun k l => k ≫ l) (I.map_id _)
      (cellTotal_restrictCell I p j₂ H V z)).trans (Category.id_comp _))
  · exact (cellTotal_trans I _ _ V z).trans ((congrArg (fun k => _ ≫ k) (I.map_id _)).trans
      (Category.comp_id _))


/-- Two square cells with the same twist agree along the maps `p` and `q` when their targets are
compared by cells `w` and `c` which carry the arrows `t₁` and `t₂` into each other. -/
theorem cell_eq_restrictCell_of_total [I.Faithful] {F W₁ W₂ U₁ U₂ : SchPseudofunctor.{u}}
    {i : F ⟶ sliceExtension Z} {g : W₂ ⟶ F} {p : W₁ ⟶ W₂} {j₁ : W₁ ⟶ U₁} {j₂ : W₂ ⟶ U₂}
    {q : U₁ ⟶ U₂} {f a : U₂ ⟶ sliceExtension Z} {b : U₁ ⟶ sliceExtension Z}
    (H₁ : (p ≫ g) ≫ i ≅ j₁ ≫ q ≫ f) (H₂ : g ≫ i ≅ j₂ ≫ f)
    (t₁ : totalAfter I b ⟶ totalAfter I (q ≫ f)) (t₂ : totalAfter I a ≅ totalAfter I f)
    (K₁ : (p ≫ g) ≫ i ≅ j₁ ≫ b) (K₂ : g ≫ i ≅ j₂ ≫ a)
    (C₁ : ∀ (V : Scheme.{u}) (z : W₁.obj ⟨op V⟩),
      (totalAfter I ((p ≫ g) ≫ i)).obj ⟨V, z⟩ ⟶ (totalAfter I ((p ≫ g) ≫ i)).obj ⟨V, z⟩)
    (C₂ : ∀ (V : Scheme.{u}) (z : W₂.obj ⟨op V⟩),
      (totalAfter I (g ≫ i)).obj ⟨V, z⟩ ⟶ (totalAfter I (g ≫ i)).obj ⟨V, z⟩)
    (h₁ : ∀ V z, cellTotal I K₁ V z ≫ t₁.app ⟨V, (j₁.app ⟨op V⟩).toFunctor.obj z⟩ =
      C₁ V z ≫ cellTotal I H₁ V z)
    (h₂ : ∀ V z, cellTotal I K₂ V z ≫ t₂.hom.app ⟨V, (j₂.app ⟨op V⟩).toFunctor.obj z⟩ =
      C₂ V z ≫ cellTotal I H₂ V z)
    (hC : ∀ V z, C₁ V z = C₂ V ((p.app ⟨op V⟩).toFunctor.obj z)) (w : b ≅ q ≫ a)
    (hw : ∀ (V : Scheme.{u}) (z : U₁.obj ⟨op V⟩),
      cellTotal I w V z ≫ t₂.hom.app ⟨V, (q.app ⟨op V⟩).toFunctor.obj z⟩ = t₁.app ⟨V, z⟩)
    (c : p ≫ j₂ ≅ j₁ ≫ q) (d : q ≫ f ≅ q ≫ f) (hd : d = Iso.refl _)
    (ε : (p ≫ g) ≫ i ≅ (p ≫ g) ≫ i) (hε : ε = Iso.refl _)
    (hc : H₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j₁ d =
      (ε ≪≫ restrictCell (𝔇 := SchPseudofunctor.{u}) p j₂ H₂) ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c f ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) j₁ q f) :
    K₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j₁ w =
      (ε ≪≫ restrictCell (𝔇 := SchPseudofunctor.{u}) p j₂ K₂) ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c a ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) j₁ q a := by
  refine cellTotal_ext I _ _ fun V z => ?_
  have hW : cellTotal I (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j₁ w) V z ≫
      t₂.hom.app ⟨V, (q.app ⟨op V⟩).toFunctor.obj ((j₁.app ⟨op V⟩).toFunctor.obj z)⟩ =
        t₁.app ⟨V, (j₁.app ⟨op V⟩).toFunctor.obj z⟩ :=
    (congrArg (fun k => k ≫ _) (cellTotal_whiskerLeft I j₁ w V z)).trans (hw V _)
  have hE : cellTotal I H₁ V z = cellTotal I H₂ V ((p.app ⟨op V⟩).toFunctor.obj z) ≫
      cellTotal I (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c f) V z :=
    (cellTotal_trans_whiskerLeft_refl I H₁ d hd V z).symm.trans
      ((congrArg (fun k => cellTotal I k V z) hc).trans
        (cellTotal_restrictCell_whiskerRight I H₂ ε hε c V z))
  have hK := cellTotal_whiskerRight_comp I t₂.hom c V z
  refine (cellTotal_trans I _ _ V z).trans ((comp_eq_of_comp_eq (h₁ V z) hW (h₂ V _) hK hE
    (hC V z)).trans ?_)
  exact (cellTotal_restrictCell_whiskerRight I K₂ ε hε c V z).symm

end Total

end HodgeAtoms
