module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api

/-! # Pasting two squares of ringed topoi -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf

universe u

/-- A transformation into a composite, after pasting two squares, is the image of the
corresponding transformation on the other side. -/
theorem pasted_square_whisker {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {b : A ⥤ B} {m rB : B ⥤ D} {d : D ⥤ B} {n rA : A ⥤ C} {b' : C ⥤ D} {v : C ⥤ A}
    (ηB : m ⟶ rB) (ηA : n ⟶ rA) (c : b ⋙ rB ⟶ rA ⋙ b') (q : b ⋙ m ⟶ n ⋙ b')
    (g : b' ⋙ d ⟶ v ⋙ b)
    (hsq : ∀ X, ηB.app (b.obj X) ≫ c.app X = q.app X ≫ b'.map (ηA.app X))
    {X : A} {Z : B} (e : Z ⟶ d.obj (m.obj (b.obj X))) (w : Z ⟶ b.obj (v.obj (n.obj X)))
    (h : e ≫ d.map (q.app X) ≫ g.app (n.obj X) = w) :
    (e ≫ d.map (ηB.app (b.obj X))) ≫ d.map (c.app X) ≫ g.app (rA.obj X) =
      w ≫ b.map (v.map (ηA.app X)) := by
  have hg := g.naturality (ηA.app X)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hg
  have hs : d.map (ηB.app (b.obj X)) ≫ d.map (c.app X) =
      d.map (q.app X) ≫ d.map (b'.map (ηA.app X)) := by
    refine (d.map_comp _ _).symm.trans ((congrArg d.map (hsq X)).trans (d.map_comp _ _))
  rw [← h, Category.assoc, reassoc_of% hs, hg]
  simp only [Category.assoc]

/-- Solve the first pasting identity for the map from the identity. -/
theorem retraction_inv_eq {A B : Type*} [Category A] [Category B] {b : A ⥤ B} {P : B ⥤ B}
    {Q : A ⥤ A} (e' : P ≅ 𝟭 B) (e : Q ≅ 𝟭 A) {X : A} {Z : B} (x : P.obj (b.obj X) ⟶ Z)
    (y : Z ⟶ b.obj (Q.obj X)) (h : x ≫ y ≫ b.map (e.hom.app X) = e'.hom.app (b.obj X)) :
    e'.inv.app (b.obj X) ≫ x ≫ y = b.map (e.inv.app X) := by
  have h₁ : b.map (e.hom.app X) ≫ b.map (e.inv.app X) = 𝟙 _ := by
    rw [← b.map_comp, e.hom_inv_id_app, b.map_id]
  have h₂ : x ≫ y = e'.hom.app (b.obj X) ≫ b.map (e.inv.app X) := by
    rw [← h, Category.assoc, Category.assoc, h₁, Category.comp_id]
  rw [h₂, Iso.inv_hom_id_app_assoc]

/-- Solve the second pasting identity for the map from the identity. -/
theorem idempotent_inv_eq {A B : Type*} [Category A] [Category B] {b : A ⥤ B} {k : B ⥤ A}
    {P : B ⥤ B} {Q : A ⥤ A} (e' : P ≅ 𝟭 B) (s : k ⋙ b ≅ 𝟭 B) (f : Q ≅ b ⋙ k) {X : A} {Z : B}
    (x : P.obj (b.obj X) ⟶ Z) (y : Z ⟶ b.obj (Q.obj X))
    (h : x ≫ y ≫ b.map (f.hom.app X) ≫ s.hom.app (b.obj X) = e'.hom.app (b.obj X)) :
    e'.inv.app (b.obj X) ≫ x ≫ y = s.inv.app (b.obj X) ≫ b.map (f.inv.app X) := by
  have h₁ : b.map (f.hom.app X) ≫ b.map (f.inv.app X) = 𝟙 _ := by
    rw [← b.map_comp, f.hom_inv_id_app, b.map_id]
  have h₃ : s.hom.app (b.obj X) ≫ s.inv.app (b.obj X) = 𝟙 (b.obj ((b ⋙ k).obj X)) :=
    s.hom_inv_id_app _
  have h₂ : x ≫ y = e'.hom.app (b.obj X) ≫ s.inv.app (b.obj X) ≫ b.map (f.inv.app X) := by
    rw [← h]
    simp only [Category.assoc]
    rw [reassoc_of% h₃, h₁, Category.comp_id]
  rw [h₂, Iso.inv_hom_id_app_assoc]

variable {C₁ C₂ C₃ C₄ C₅ C₆ : Type (u+1)} [SmallCategory C₁] [SmallCategory C₂] [SmallCategory C₃]
  [SmallCategory C₄] [SmallCategory C₅] [SmallCategory C₆]
  {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
  {J₄ : GrothendieckTopology C₄} {J₅ : GrothendieckTopology C₅} {J₆ : GrothendieckTopology C₆}
  [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [J₄.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [J₅.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [J₆.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasWeakSheafify J₂ AddCommGrpCat.{u+1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasWeakSheafify J₃ AddCommGrpCat.{u+1}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasWeakSheafify J₄ AddCommGrpCat.{u+1}] [J₄.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasWeakSheafify J₅ AddCommGrpCat.{u+1}] [J₅.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  {A : Sheaf J₁ CommRingCat.{u+1}} {B : Sheaf J₂ CommRingCat.{u+1}}
  {C : Sheaf J₃ CommRingCat.{u+1}} {D : Sheaf J₄ CommRingCat.{u+1}}
  {E : Sheaf J₅ CommRingCat.{u+1}} {F : Sheaf J₆ CommRingCat.{u+1}}

omit [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [J₄.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasWeakSheafify J₂ AddCommGrpCat.{u+1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasWeakSheafify J₃ AddCommGrpCat.{u+1}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasWeakSheafify J₄ AddCommGrpCat.{u+1}] [J₄.WEqualsLocallyBijective AddCommGrpCat.{u+1}] in
/-- On inverse images the associativity isomorphism of morphisms of ringed topoi is the
identity. -/
theorem associator_hom_app (f : RingedToposMorphism A B) (g : RingedToposMorphism B C)
    (h : RingedToposMorphism C D) (X : Sheaf J₁ (Type (u+1))) :
    (RingedToposMorphism.associator f g h).toGeometricIso.alpha.hom.app X =
      𝟙 (h.geometric.L.obj (g.geometric.L.obj (f.geometric.L.obj X))) :=
  congrArg (fun z => z.hom.app X)
    (RingedToposMorphism.geometricIsoFromInverseImage_projections
      (f := ((f.comp g).comp h).geometric) (g := (f.comp (g.comp h)).geometric)
      (Functor.associator f.geometric.L g.geometric.L h.geometric.L)).1

omit [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [J₄.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasWeakSheafify J₂ AddCommGrpCat.{u+1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasWeakSheafify J₃ AddCommGrpCat.{u+1}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasWeakSheafify J₄ AddCommGrpCat.{u+1}] [J₄.WEqualsLocallyBijective AddCommGrpCat.{u+1}] in
/-- The associativity isomorphism of morphisms of ringed topoi has an inverse, which on inverse
images is the identity. -/
theorem exists_associator_symm (f : RingedToposMorphism A B) (g : RingedToposMorphism B C)
    (h : RingedToposMorphism C D) :
    ∃ a : RingedToposMorphism.Iso (f.comp (g.comp h)) ((f.comp g).comp h),
      ∀ X, a.toGeometricIso.alpha.hom.app X =
        𝟙 (h.geometric.L.obj (g.geometric.L.obj (f.geometric.L.obj X))) :=
  ⟨ringedToposIsoSymm (RingedToposMorphism.associator f g h), fun X => by
    rw [ringedToposIsoSymm_alpha]
    exact congrArg (fun z => z.inv.app X)
      (RingedToposMorphism.geometricIsoFromInverseImage_projections
        (f := ((f.comp g).comp h).geometric) (g := (f.comp (g.comp h)).geometric)
        (Functor.associator f.geometric.L g.geometric.L h.geometric.L)).1⟩

omit [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [J₆.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasWeakSheafify J₂ AddCommGrpCat.{u+1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u+1}] in
/-- Two adjacent squares of ringed topoi, each commuting up to isomorphism, paste to one, and the
comparison of inverse images is the pasting of the two comparisons. -/
theorem exists_pasted_ringedIso {b : RingedToposMorphism A B} {r : RingedToposMorphism B D}
    {r' : RingedToposMorphism A C} {b' : RingedToposMorphism C D} {d : RingedToposMorphism D E}
    {v : RingedToposMorphism C F} {b'' : RingedToposMorphism F E}
    (c : RingedToposMorphism.Iso (b.comp r) (r'.comp b'))
    (g : RingedToposMorphism.Iso (b'.comp d) (v.comp b'')) :
    ∃ e : RingedToposMorphism.Iso (b.comp (r.comp d)) ((r'.comp v).comp b''),
      ∀ X, e.toGeometricIso.alpha.hom.app X =
        d.geometric.L.map (c.toGeometricIso.alpha.hom.app X) ≫
          g.toGeometricIso.alpha.hom.app (r'.geometric.L.obj X) := by
  obtain ⟨c', hc', -⟩ := (modulePullback_coherence.2.2.2.2 (b.comp r) (r'.comp b') d d).1 c
  obtain ⟨g', hg', -⟩ :=
    (modulePullback_coherence.2.2.2.2 r' r' (b'.comp d) (v.comp b'')).2 g
  obtain ⟨a₁, h₁⟩ := exists_associator_symm b r d
  let a₂ := RingedToposMorphism.associator r' b' d
  have h₂ : ∀ X, a₂.toGeometricIso.alpha.hom.app X = 𝟙 _ := associator_hom_app r' b' d
  obtain ⟨a₃, h₃⟩ := exists_associator_symm r' v b''
  refine ⟨(((a₁.trans c').trans a₂).trans g').trans a₃, fun X => ?_⟩
  simp only [RingedToposMorphism.Iso.trans_alpha, Iso.trans_hom, NatTrans.comp_app]
  rw [h₁, h₂, h₃, hc', hg']
  refine (Category.comp_id _).trans (congrArg (· ≫ _) ?_)
  exact (Category.comp_id _).trans (Category.id_comp _)

end HodgeAtoms.Stack
