module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_triangle
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
public import Mathlib.CategoryTheory.Triangulated.Functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Restriction of an equivariant arrow to any point of the action groupoid with identified endpoints intertwines the induced automorphisms. -/
theorem bigJFixed_translateSquare {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {P A : C ⥤ D} (G : D ⥤ E) {F : C ⥤ E} (e : P ⋙ G ≅ F) (d : A ⋙ G ≅ F)
    {U V : C} (p : P.obj U ≅ A.obj U) (q : P.obj V ≅ A.obj V) (a : U ⟶ V)
    (h : P.map a ≫ q.hom = p.hom ≫ A.map a) :
    (e.symm.app U ≪≫ G.mapIso p ≪≫ d.app U).hom ≫ F.map a =
      F.map a ≫ (e.symm.app V ≪≫ G.mapIso q ≪≫ d.app V).hom := by
  have he : F.map a ≫ e.inv.app V = e.inv.app U ≫ G.map (P.map a) := e.inv.naturality a
  have hd : G.map (A.map a) ≫ d.hom.app V = d.hom.app U ≫ F.map a := d.hom.naturality a
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← hd, ← Category.assoc (G.map p.hom), ← G.map_comp, ← h, G.map_comp,
    ← Category.assoc (F.map a), he, Category.assoc, Category.assoc]

/-- Extend two compatible translations to an automorphism of a distinguished triangle and subtract the identity on all three vertices. -/
theorem bigJFixed_translateTriangle {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {U V S : C} {a : U ⟶ V} {b : V ⟶ S} {c : S ⟶ U⟦(1 : ℤ)⟧}
    (tri : Triangle.mk a b c ∈ distTriang C)
    (u : U ≅ U) (v : V ≅ V) (h : u.hom ≫ a = a ≫ v.hom) :
    ∃ s : S ≅ S, v.hom ≫ b = b ≫ s.hom ∧ s.hom ≫ c = c ≫ u.hom⟦(1 : ℤ)⟧' ∧
      (u.hom - 𝟙 _) ≫ a = a ≫ (v.hom - 𝟙 _) ∧
      (v.hom - 𝟙 _) ≫ b = b ≫ (s.hom - 𝟙 _) ∧
      (s.hom - 𝟙 _) ≫ c = c ≫ (u.hom - 𝟙 _)⟦(1 : ℤ)⟧' := by
  obtain ⟨s,hb,hc⟩ := complete_distinguished_triangle_morphism _ _ tri tri u.hom v.hom h.symm
  change S ⟶ S at s
  change b ≫ s = v.hom ≫ b at hb
  change c ≫ u.hom⟦(1 : ℤ)⟧' = s ≫ c at hc
  have : IsIso s := isIso₃_of_isIso₁₂
    (Triangle.homMk (Triangle.mk a b c) (Triangle.mk a b c) u.hom v.hom s h.symm hb hc) tri tri
    (inferInstanceAs (IsIso u.hom)) (inferInstanceAs (IsIso v.hom))
  refine ⟨asIso s,hb.symm,hc.symm,?_,?_,?_⟩ <;>
    simp only [asIso_hom, Functor.map_sub, (shiftFunctor C (1 : ℤ)).map_id, Preadditive.sub_comp,
      Preadditive.comp_sub, Category.id_comp, Category.comp_id, h, hb, hc]

/-- On the ordered fixed stack, the two action descent isomorphisms of an equivariant projection extend to translation on the source triangle and its boundary. -/
theorem bigJFixed_translation_arrows {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{0}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    {hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase)}
    {K₁ K₂ : DerivedCategory.{1} (DifferentialStackModules X)}
    (desc₁ : EquivariantActionGroupoidDescent S G hX action K₁ hProd (smallEtaleHasDerivedCategory _)
      hTriple (smallEtaleHasDerivedCategory _))
    (desc₂ : EquivariantActionGroupoidDescent S G hX action K₂ hProd (smallEtaleHasDerivedCategory _)
      hTriple (smallEtaleHasDerivedCategory _))
    (f : K₁ ⟶ K₂)
    (hi : IsEquivariantDerivedHom hX action desc₁ desc₂ f)
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (i : StackInGroupoids.Hom Q X)
    (τ : StackInGroupoids.Hom Q (groupSchemeActionProduct G ⟨X,toBase⟩).X)
    (ep : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Q.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (τ.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨X,toBase⟩)) i)
    (ea : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Q.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (τ.vcomp action.smul) i) :
    let F := dmStackDerivedPullback i hX hQ
    let L := dmStackDerivedPullback τ hProd hQ
    let p : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X,toBase⟩).X X := groupSchemeActionProjectionPseudofunctor G ⟨X,toBase⟩
    let e := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G ⟨X,toBase⟩).X) (S := X) (T := Q) p τ i ep hProd hX hQ
    let d := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G ⟨X,toBase⟩).X) (S := X) (T := Q) action.smul τ i ea hProd hX hQ
    let u := e.symm.app K₁ ≪≫ L.mapIso desc₁.descentIso ≪≫ d.app K₁
    let v := e.symm.app K₂ ≪≫ L.mapIso desc₂.descentIso ≪≫ d.app K₂
    ∀ {W : D[Q]} {b : F.obj K₂ ⟶ W} {c : W ⟶ (F.obj K₁)⟦(1 : ℤ)⟧},
      Triangle.mk (F.map f) b c ∈ distTriang _ →
      ∃ s : W ≅ W, v.hom ≫ b = b ≫ s.hom ∧ s.hom ≫ c = c ≫ u.hom⟦(1 : ℤ)⟧' ∧
        (u.hom - 𝟙 _) ≫ F.map f = F.map f ≫ (v.hom - 𝟙 _) ∧
        (v.hom - 𝟙 _) ≫ b = b ≫ (s.hom - 𝟙 _) ∧
        (s.hom - 𝟙 _) ≫ c = c ≫ (u.hom - 𝟙 _)⟦(1 : ℤ)⟧' := by
  intro F L p e d u v W b c tri
  exact bigJFixed_translateTriangle tri u v (bigJFixed_translateSquare (P := dmStackDerivedPullback p hX hProd) (A := dmStackDerivedPullback action.smul hX hProd) L e d
    desc₁.descentIso desc₂.descentIso f ((isEquivariantDerivedHom_iff _ _ _ _ _).mp hi))

end HodgeAtoms.Stack
