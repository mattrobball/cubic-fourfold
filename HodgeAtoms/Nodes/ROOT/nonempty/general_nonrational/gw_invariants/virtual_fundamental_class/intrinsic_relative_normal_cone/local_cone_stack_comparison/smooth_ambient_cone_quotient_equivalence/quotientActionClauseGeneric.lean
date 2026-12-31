module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionChain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

universe u

/-- The restriction computation on arbitrary categories: a comparison isomorphism that ends
the pulled-back action cancels against its inverse, and so does the object transport. -/
lemma restrict_generic {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {a b c d : D} (A : a ⟶ b) (B : b ⟶ c) (R : c ⟶ d) {p q : C} (h : G.obj p = d) (i : q ≅ p) :
    (A ≫ B ≫ R ≫ eqToHom h.symm ≫ G.map i.inv) ≫ G.map i.hom ≫ eqToHom h = A ≫ B ≫ R := by
  simp only [Category.assoc]
  rw [← G.map_comp_assoc, i.inv_hom_id, G.map_id, Category.id_comp, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

/-- The multiplication computation on arbitrary categories: the comparisons for the two
single scalars cancel against their inverses. -/
lemma assoc_generic {C E : Type*} [Category C] [Category E] (F : C ⥤ E) (Mr Mt : E ⥤ E)
    {P Qt Qr : C ⥤ C} (β : P ⟶ Qt ⋙ Qr) (x : C)
    (It : Mt.obj (F.obj x) ≅ F.obj (Qt.obj x))
    (Ir : Mr.obj (F.obj (Qt.obj x)) ≅ F.obj (Qr.obj (Qt.obj x)))
    {a : E} (A : a ⟶ F.obj (P.obj x)) :
    (A ≫ F.map (β.app x) ≫ Ir.inv ≫ Mr.map It.inv ≫ (compObjIso Mt Mr (F.obj x)).hom) ≫
        Mr.map It.hom ≫ Ir.hom =
      A ≫ F.map (β.app x) := by
  simp only [Category.assoc]
  rw [compObjIso_hom_comp, ← Mr.map_comp_assoc, It.inv_hom_id, Mr.map_id]
  erw [Category.id_comp, Ir.inv_hom_id, Category.comp_id]

/-- The multiplication clause on arbitrary categories, from the shape of the multiplication
comparison on one object. -/
lemma assoc_clause {C E : Type*} [Category C] [Category E] (F : C ⥤ E)
    (Mr Mt Mrt : E ⥤ E) {P Qt Qr : C ⥤ C} (β : P ≅ Qt ⋙ Qr) (x : C)
    (α : Mrt ≅ Mt ⋙ Mr)
    (I₃ : Mrt.obj (F.obj x) ≅ F.obj (P.obj x))
    (It : Mt.obj (F.obj x) ≅ F.obj (Qt.obj x))
    (Ir : Mr.obj (F.obj (Qt.obj x)) ≅ F.obj (Qr.obj (Qt.obj x)))
    (h : α.hom.app (F.obj x) = I₃.hom ≫ F.map (nestedApp β x).hom ≫ Ir.inv ≫ Mr.map It.inv ≫
      (compObjIso Mt Mr (F.obj x)).hom) :
    α.hom.app (F.obj x) ≫ Mr.map It.hom ≫ Ir.hom = I₃.hom ≫ F.map (β.hom.app x) := by
  rw [h, nestedApp_hom]
  exact assoc_generic F Mr Mt β.hom x It Ir I₃.hom


/-- The multiplication clause moved to another spelling of its data. The hypothesis `h` is
taken in whatever form it is proved in, and each piece of the conclusion is related to it by
one equality. Every category and functor is a variable here, so that each identification is
checked where nothing can be unfolded. The source category of the conclusion is separate from
that of `h`. -/
lemma mul_move.{u₁, v₁, u₂, v₂} {C : Type u₁} [iC : Category.{v₁} C] {E : Type u₂}
    [Category.{v₂} E]
    {F : C ⥤ E} {Mr Mt Mrt : E ⥤ E} {P Qt Qr : C ⥤ C} {β : P ≅ Qt ⋙ Qr} {x : C}
    {α : Mrt ≅ Mt ⋙ Mr}
    {I₃ : Mrt.obj (F.obj x) ≅ F.obj (P.obj x)}
    {It : Mt.obj (F.obj x) ≅ F.obj (Qt.obj x)}
    {Ir : Mr.obj (F.obj (Qt.obj x)) ≅ F.obj (Qr.obj (Qt.obj x))}
    (h : α.hom.app (F.obj x) = I₃.hom ≫ F.map (nestedApp β x).hom ≫ Ir.inv ≫ Mr.map It.inv ≫
      (compObjIso Mt Mr (F.obj x)).hom)
    {C' : Type u₁} [iC' : Category.{v₁} C'] (hC : C = C') (hiC : HEq iC iC')
    {F' : C' ⥤ E} (hF : HEq F F') {Mr' Mt' Mrt' : E ⥤ E} (hMr : Mr = Mr') (hMt : Mt = Mt')
    (hMrt : Mrt = Mrt') {P' Qt' Qr' : C' ⥤ C'} (hP : HEq P P') (hQt : HEq Qt Qt')
    (hQr : HEq Qr Qr')
    {β' : P' ≅ Qt' ⋙ Qr'} (hβ : HEq β β') {α' : Mrt' ≅ Mt' ⋙ Mr'} (hα : HEq α α')
    {x' : C'} (hx : HEq x x')
    {C₃ : F' ⋙ Mrt' ≅ P' ⋙ F'} (h₃ : HEq I₃.hom (C₃.hom.app x'))
    {Ct : F' ⋙ Mt' ≅ Qt' ⋙ F'} (ht : HEq It.hom (Ct.hom.app x'))
    {Cr : F' ⋙ Mr' ≅ Qr' ⋙ F'} (hr : HEq Ir.hom (Cr.hom.app (Qt'.obj x'))) :
    α'.hom.app (F'.obj x') ≫ Mr'.map (Ct.hom.app x') ≫ Cr.hom.app (Qt'.obj x') =
      C₃.hom.app x' ≫ F'.map (β'.hom.app x') := by
  have key := assoc_clause F Mr Mt Mrt β x α I₃ It Ir h
  subst hC
  cases hiC
  cases hF
  subst hMr hMt hMrt
  cases hP
  cases hQt
  cases hQr
  cases hβ
  cases hα
  cases hx
  rw [← eq_of_heq h₃, ← eq_of_heq ht, ← eq_of_heq hr]
  exact key

/-- The restriction clause moved to another spelling of its data, in the same way as
`mul_move`. -/
lemma restrict_move.{u₁, v₁, u₂, v₂, u₃, v₃, u₄, v₄} {C : Type u₁} [iC : Category.{v₁} C]
    {D : Type u₂} [iD : Category.{v₂} D] {E : Type u₃} [Category.{v₃} E] {E' : Type u₄}
    [Category.{v₄} E']
    {G : E ⥤ E'} {F : C ⥤ E} {F₂ : D ⥤ E'} {u : C ⥤ D} {Q : C ⥤ C} {Q₂ : D ⥤ D}
    {N : E ⥤ E} {M : E' ⥤ E'} {x : C} {ρ : Q₂.obj (u.obj x) ⟶ u.obj (Q.obj x)}
    {e₂ : G.obj (F.obj x) = F₂.obj (u.obj x)}
    {e₁ : G.obj (F.obj (Q.obj x)) = F₂.obj (u.obj (Q.obj x))}
    {p : M.obj (G.obj (F.obj x)) ⟶ G.obj (N.obj (F.obj x))}
    {c : N.obj (F.obj x) ≅ F.obj (Q.obj x)}
    {cT : M.obj (F₂.obj (u.obj x)) ≅ F₂.obj (Q₂.obj (u.obj x))}
    (h : p = M.map (eqToHom e₂) ≫ cT.hom ≫ F₂.map ρ ≫ eqToHom e₁.symm ≫
      G.map c.inv)
    {C' : Type u₁} [iC' : Category.{v₁} C'] {D' : Type u₂} [iD' : Category.{v₂} D']
    (hC : C = C') (hiC : HEq iC iC') (hD : D = D') (hiD : HEq iD iD')
    {F' : C' ⥤ E} (hF : HEq F F') {F₂' : D' ⥤ E'} (hF₂ : HEq F₂ F₂') {u' : C' ⥤ D'}
    (hu : HEq u u') {Q' : C' ⥤ C'} (hQ : HEq Q Q') {Q₂' : D' ⥤ D'} (hQ₂ : HEq Q₂ Q₂')
    {R' : u' ⋙ Q₂' ≅ Q' ⋙ u'} {x' : C'} (hρ : HEq ρ (R'.hom.app x')) (hx : HEq x x')
    {N' : E ⥤ E} (hN : N = N') {M' : E' ⥤ E'} (hM : M = M')
    {e₂' : G.obj (F'.obj x') = F₂'.obj (u'.obj x')}
    {e₁' : G.obj (F'.obj (Q'.obj x')) = F₂'.obj (u'.obj (Q'.obj x'))}
    {p' : M'.obj (G.obj (F'.obj x')) ⟶ G.obj (N'.obj (F'.obj x'))} (hp : HEq p p')
    {K : F' ⋙ N' ≅ Q' ⋙ F'} (hK : HEq c.hom (K.hom.app x'))
    {K₂ : F₂' ⋙ M' ≅ Q₂' ⋙ F₂'} (hK₂ : HEq cT.hom (K₂.hom.app (u'.obj x'))) :
    p' ≫ G.map (K.hom.app x') ≫ eqToHom e₁' =
      M'.map (eqToHom e₂') ≫ K₂.hom.app (u'.obj x') ≫ F₂'.map (R'.hom.app x') := by
  have key : p ≫ G.map c.hom ≫ eqToHom e₁ =
      M.map (eqToHom e₂) ≫ cT.hom ≫ F₂.map ρ := by
    rw [h]
    exact restrict_generic G _ _ _ e₁ c
  subst hC
  cases hiC
  subst hD
  cases hiD
  cases hF
  cases hF₂
  cases hu
  cases hQ
  cases hQ₂
  cases hx
  subst hN hM
  cases hp
  rw [← eq_of_heq hK, ← eq_of_heq hK₂, ← eq_of_heq hρ]
  exact key

/-- The restriction of the scalar action depends only on the action and on the comparison of
scalar sections. -/
lemma pullAt_congr {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Z X) (p : StackInGroupoids.Hom X (schemeStack S))
    (γ γ' : actionDomain X Z q p ⟶ Z.toSchPseudofunctor) (hγ : γ = γ')
    {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (ρ ρ' : (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
        scalarSectionOnTest q p T' (f.appTop s) ≅
      scalarSectionOnTest q p T s ⋙ ((actionDomain X Z q p).map f.op.toLoc).toFunctor)
    (hρ : ρ = ρ') {z z' : Z.toSchPseudofunctor.obj ⟨op T⟩} (hz : z = z') :
    HEq (scalarActionPullbackAt q p γ f s ρ z) (scalarActionPullbackAt q p γ' f s ρ' z') := by
  subst hγ hρ hz
  exact HEq.rfl

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
