module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_sheaf

/-!
# Postcomposition of section pairs

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`sectionPairPostcomposition` (stated there over `Spec ℂ` at universe 0; nothing in it uses the
complex numbers).

For Deligne–Mumford stacks `X`, `X′`, a morphism `g : X′ → X` and a morphism
`h = (f, α) : V → V′` of `X_et`, postcomposition with `h` is a morphism of sheaves
`P_{g,V} ⟶ P_{g,V′}` on `X′_et`. At `W = (W, w)` it sends a section `(ψ, η)` to
`(f ∘ ψ, (α whiskered by h_ψ)⁻¹ ≫ η)`, i.e. at `(T, x)` the component is
`α_{T,ψ(x)}⁻¹ ≫ η_{T,x}`. The fibre and modification laws of the new pair and the
compatibility with restriction are proved inside the definition.
-/

@[expose] public section
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
  {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (h : V ⟶ V')
  (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')

/-- Postcomposition with a morphism `h = (f, α) : V → V′` of `X_et` is a morphism of sheaves
`P_{g,V} ⟶ P_{g,V′}` on `X′_et`, sending `(ψ, η)` to `(f ∘ ψ, (α h_ψ)⁻¹ ≫ η)`. -/
@[blueprint "def.stack_layer.users.relative_duality.postcomposition_map"]
def sectionPairPostcomposition :
    (⟨sectionPairPresheaf g V hX hX', sectionPairPresheaf_isSheaf g V hX hX'⟩ :
        Sheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1))) ⟶
      ⟨sectionPairPresheaf g V' hX hX', sectionPairPresheaf_isSheaf g V' hX hX'⟩ :=
  ObjectProperty.homMk
    { app W := TypeCat.ofHom fun s =>
        ⟨s.1 ≫ h.φ,
          Pseudofunctor.StrongTrans.isoMk
            (fun T => Cat.Hom.isoMk (NatIso.ofComponents
              (fun x : (ofAlgSpace W.unop.V).toSchPseudofunctor.obj T =>
                (h.α T.as (s.1.hom.app T.as x.down.as)).symm ≪≫ (Cat.Hom.toNatIso
                  { hom := s.2.hom.as.app ⟨T.as⟩
                    inv := s.2.inv.as.app ⟨T.as⟩
                    hom_inv_id := congrArg (fun m => m.as.app ⟨T.as⟩) s.2.hom_inv_id
                    inv_hom_id := congrArg (fun m => m.as.app ⟨T.as⟩) s.2.inv_hom_id }).app x)
              (by
                rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨k⟩
                dsimp at k
                subst k
                erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
                exact (Category.id_comp _).trans (Category.comp_id _).symm)))
            (by
              intro a b u
              have vcompNat :
                  ∀ {F G H : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}}
                    (η : F.StrongTrans G) (θ : G.StrongTrans H)
                    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ}
                    (f : a ⟶ b) (x : F.obj a),
                  ((Pseudofunctor.StrongTrans.vcomp η θ).naturality f).hom.toNatTrans.app x =
                    (θ.app b).toFunctor.map ((η.naturality f).hom.toNatTrans.app x) ≫
                      (θ.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj x) := by
                intro F G H η θ a b f x
                simp only [Pseudofunctor.StrongTrans.vcomp,
                  Pseudofunctor.StrongTrans.mkOfOplax_naturality,
                  Oplax.StrongTrans.vcomp_naturality_hom]
                erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
                  Cat.Hom₂.comp_app,
                  Cat.associator_inv_app, Cat.associator_hom_app, Cat.associator_inv_app,
                  Cat.whiskerLeft_app, Cat.whiskerRight_app, Category.id_comp, Category.comp_id,
                  eqToHom_refl, Category.id_comp]
                rfl
              have postcompSquare :
                  ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (M : C ⥤ D)
                  {q p r t m n : D} {c c' c'' : C} (Ab : q ≅ p) (E : q ⟶ r) (G₁ : r ⟶ t)
                  (G₂ : t ⟶ M.obj c'') (N₁ : q ⟶ m) (N₂ : m ⟶ M.obj c) (H : c ⟶ c'')
                  (Aa : c ≅ c')
                  (N₁' : p ⟶ n) (N₂' : n ⟶ M.obj c')
                  (hη : E ≫ G₁ ≫ G₂ = (N₁ ≫ N₂) ≫ M.map H)
                  (hα : N₁ ≫ N₂ ≫ M.map Aa.hom = Ab.hom ≫ N₁' ≫ N₂'),
                  (Ab.inv ≫ E) ≫ G₁ ≫ G₂ =
                    (N₁' ≫ N₂') ≫ M.map (Aa.inv ≫ H) := by
                intro C D _ _ M q p r t m n c c' c'' Ab E G₁ G₂ N₁ N₂ H Aa N₁' N₂'
                  hη hα
                have hα' : N₁ ≫ N₂ = Ab.hom ≫ N₁' ≫ N₂' ≫ M.map Aa.inv := by
                  rw [← reassoc_of% hα, ← M.map_comp, Iso.hom_inv_id, M.map_id,
                    Category.comp_id]
                rw [Category.assoc, hη, Category.assoc, reassoc_of% hα']
                simp
              ext x
              have hEta : (s.2.hom.as.app b).toNatTrans.app
                    (((ofAlgSpace W.unop.V).toSchPseudofunctor.map u).toFunctor.obj x) ≫
                  ((Pseudofunctor.StrongTrans.vcomp W.unop.v g).naturality u).hom.toNatTrans.app x =
                  ((Pseudofunctor.StrongTrans.vcomp
                      (HodgeAtoms.Stack.ofPresheafHom s.1.hom) V.v).naturality
                      u).hom.toNatTrans.app x ≫
                    (X.toSchPseudofunctor.map u).toFunctor.map ((s.2.hom.as.app a).toNatTrans.app x) :=
                congrArg (fun m => m.toNatTrans.app x) (s.2.hom.as.naturality u)
              have hα := h.α_naturality u.as (s.1.hom.app a.as x.down.as)
              change ((h.α b.as (s.1.hom.app b.as
                      (((ofAlgSpace W.unop.V).toSchPseudofunctor.map u).toFunctor.obj
                        x).down.as)).inv ≫
                    (s.2.hom.as.app b).toNatTrans.app
                      (((ofAlgSpace W.unop.V).toSchPseudofunctor.map u).toFunctor.obj x)) ≫
                  ((Pseudofunctor.StrongTrans.vcomp W.unop.v g).naturality u).hom.toNatTrans.app x =
                  ((Pseudofunctor.StrongTrans.vcomp
                      (HodgeAtoms.Stack.ofPresheafHom (s.1 ≫ h.φ).hom)
                      V'.v).naturality u).hom.toNatTrans.app x ≫
                    (X.toSchPseudofunctor.map u).toFunctor.map
                      ((h.α a.as (s.1.hom.app a.as x.down.as)).inv ≫
                        (s.2.hom.as.app a).toNatTrans.app x)
              rw [vcompNat] at hEta
              erw [vcompNat _ _ u x] at hEta
              rw [vcompNat]
              erw [vcompNat _ _ u x]
              have hT : ∀ (y y' : (ofAlgSpace V.V).toSchPseudofunctor.obj b) (p : y ⟶ y'),
                  (V.v.app b).toFunctor.map p ≫ (h.α b.as y'.down.as).hom =
                    (h.α b.as y.down.as).hom ≫
                      (V'.v.app b).toFunctor.map
                        (((HodgeAtoms.Stack.ofPresheafHom
                          h.φ.hom).app b).toFunctor.map p) := by
                rintro ⟨⟨y⟩⟩ ⟨⟨y'⟩⟩ ⟨p⟩
                change y = y' at p
                subst p
                erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
                exact (Category.id_comp _).trans (Category.comp_id _).symm
              have key3 :
                  (V.v.app b).toFunctor.map
                      (((HodgeAtoms.Stack.ofPresheafHom
                        s.1.hom).naturality u).hom.toNatTrans.app x) ≫
                    (V.v.naturality u).hom.toNatTrans.app
                        (((HodgeAtoms.Stack.ofPresheafHom
                          s.1.hom).app a).toFunctor.obj x) ≫
                      (X.toSchPseudofunctor.map u).toFunctor.map
                        (h.α a.as (s.1.hom.app a.as x.down.as)).hom =
                  (h.α b.as (s.1.hom.app b.as (W.unop.V.obj.map u.as x.down.as))).hom ≫
                    (V'.v.app b).toFunctor.map
                        (((HodgeAtoms.Stack.ofPresheafHom
                          (s.1 ≫ h.φ).hom).naturality u).hom.toNatTrans.app x) ≫
                      (V'.v.naturality u).hom.toNatTrans.app
                        (((HodgeAtoms.Stack.ofPresheafHom
                          (s.1 ≫ h.φ).hom).app a).toFunctor.obj x) := by
                erw [hα]
                have h1 := hT ⟨⟨s.1.hom.app b.as (W.unop.V.obj.map u.as x.down.as)⟩⟩
                  ⟨⟨V.V.obj.map u.as (s.1.hom.app a.as x.down.as)⟩⟩
                  (((HodgeAtoms.Stack.ofPresheafHom
                    s.1.hom).naturality u).hom.toNatTrans.app x)
                dsimp only at h1
                refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
                  ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
                refine (Functor.map_comp_assoc (V'.v.app b).toFunctor _ _ _).symm.trans ?_
                congr 2
                exact Discrete.hom_eq
              exact postcompSquare (X.toSchPseudofunctor.map u).toFunctor (h.α b.as _) _ _ _ _ _ _
                (h.α a.as _) _ _ hEta key3)⟩
      naturality W W' k := by
        ext ⟨ψ, η⟩
        refine Sigma.ext (Category.assoc k.unop.φ ψ h.φ) (heq_of_eq ?_)
        ext T x
        exact (Category.assoc (h.α T.as (ψ.hom.app T.as (k.unop.φ.hom.app T.as x.down.as))).inv
          ((η.hom.as.app T).toNatTrans.app
            (⟨⟨k.unop.φ.hom.app T.as x.down.as⟩⟩ :
              (ofAlgSpace (unop W).V).toSchPseudofunctor.obj T))
          ((g.app T).toFunctor.map (k.unop.α T.as x.down.as).inv)).symm }

end HodgeAtoms.Stack
