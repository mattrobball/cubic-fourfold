module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.shear_pasting

/-!
# The shear functor of an action is an equivalence, from cells

The shear functor sends `(g, x)` to `(g, g x)`. It is an equivalence on every fibre as soon as there
are maps `(g, x) ↦ (g⁻¹, x)` and `(g, x) ↦ (g, g⁻¹ x)` and a cell `g (g⁻¹ x) ≅ x`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v₁ u₁
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- If `N` is a right inverse of `s`, and `s` is conjugate to `N` by an involution `I`, then `s` is
an equivalence. -/
private theorem isEquivalence_of_conjugate {D : Type u₁} [Category.{v₁} D] {s N I : D ⥤ D}
    (hI : Nonempty (I ⋙ I ≅ 𝟭 D)) (h₁ : Nonempty (s ≅ (I ⋙ N) ⋙ I))
    (h₂ : Nonempty (N ⋙ s ≅ 𝟭 D)) : s.IsEquivalence := by
  obtain ⟨hI⟩ := hI
  obtain ⟨h₁⟩ := h₁
  obtain ⟨h₂⟩ := h₂
  let hT : (N ⋙ I) ⋙ (N ⋙ I) ≅ 𝟭 D := (Functor.isoWhiskerLeft N h₁).symm ≪≫ h₂
  haveI : I.IsEquivalence := (CategoryTheory.Equivalence.mk I I hI.symm hI).isEquivalence_functor
  haveI : (N ⋙ I).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (N ⋙ I) (N ⋙ I) hT.symm hT).isEquivalence_functor
  haveI : (I ⋙ (N ⋙ I)).IsEquivalence := inferInstance
  exact Functor.isEquivalence_of_iso (F := I ⋙ (N ⋙ I)) h₁.symm

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : StackOver S}

/-- Two functors into a fibre of the action product are isomorphic if their second components are
isomorphic and their group components are equal. -/
private theorem nonempty_iso_of_snd {C : Type u₁} [Category.{v₁} C] (b : Scheme.{u}ᵒᵖ)
    {F F' : C ⥤ (groupSchemeActionProduct G.X X).X.toSchPseudofunctor.obj ⟨b⟩}
    (e : F ⋙ ((groupSchemeActionProjectionPseudofunctor G.X X).app ⟨b⟩).toFunctor ≅
      F' ⋙ ((groupSchemeActionProjectionPseudofunctor G.X X).app ⟨b⟩).toFunctor)
    (h : ∀ c, (F.obj c).fst.down.as = (F'.obj c).fst.down.as) : Nonempty (F ≅ F') := by
  have hS_sub : ∀ {u v : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun p q => by
    rcases p with ⟨p⟩; rcases q with ⟨q⟩; exact congrArg _ (Subsingleton.elim p q)
  have hG_sub : ∀ {u v : (schemeStack G.X.left).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun p q => by
    rcases p with ⟨p⟩; rcases q with ⟨q⟩; exact congrArg _ (Subsingleton.elim p q)
  have hfst : ∀ c, (F.obj c).fst = (F'.obj c).fst := fun c =>
    congrArg (fun k => ULift.up (Discrete.mk k)) (h c)
  exact ⟨NatIso.ofComponents
    (fun c => Limits.CategoricalPullback.mkIso (eqToIso (hfst c)) (e.app c) (hS_sub _ _))
    (fun φ => Limits.CategoricalPullback.hom_ext (hG_sub _ _) (e.hom.naturality φ))⟩

/-- The shear functor is an equivalence on every fibre, given the maps `(g, x) ↦ (g⁻¹, x)` and
`(g, x) ↦ (g, g⁻¹ x)` and a cell from `(g, x) ↦ g (g⁻¹ x)` to the projection. -/
theorem actionShear_isEquivalence_of_cells
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X X).X X.X)
    (hOver : Pseudofunctor.StrongTrans.vcomp act X.toBase =
      (groupSchemeActionProduct G.X X).toBase)
    (inv N : StackInGroupoids.Hom (groupSchemeActionProduct G.X X).X
      (groupSchemeActionProduct G.X X).X)
    (ηi : Cell((groupSchemeActionProduct G.X X).X, X.X;
      inv.vcomp (groupSchemeActionProjectionPseudofunctor G.X X),
      groupSchemeActionProjectionPseudofunctor G.X X))
    (hi : ∀ (V : Scheme.{u})
      (z : (groupSchemeActionProduct G.X X).X.toSchPseudofunctor.obj ⟨op V⟩),
      ((inv.app ⟨op V⟩).toFunctor.obj z).fst.down.as = z.fst.down.as ≫ (ι[G.X]).left)
    (ηN : Cell((groupSchemeActionProduct G.X X).X, X.X;
      N.vcomp (groupSchemeActionProjectionPseudofunctor G.X X), inv.vcomp act))
    (hN : ∀ (V : Scheme.{u})
      (z : (groupSchemeActionProduct G.X X).X.toSchPseudofunctor.obj ⟨op V⟩),
      ((N.app ⟨op V⟩).toFunctor.obj z).fst.down.as = z.fst.down.as)
    (ηc : Cell((groupSchemeActionProduct G.X X).X, X.X;
      N.vcomp act, groupSchemeActionProjectionPseudofunctor G.X X))
    (b : Scheme.{u}ᵒᵖ) : (actionShearFunctor act hOver b).IsEquivalence := by
  obtain ⟨V⟩ := b
  let p := ((groupSchemeActionProjectionPseudofunctor G.X X).app ⟨op V⟩).toFunctor
  let a := (act.app ⟨op V⟩).toFunctor
  let I := (inv.app ⟨op V⟩).toFunctor
  let M := (N.app ⟨op V⟩).toFunctor
  let eI : I ⋙ p ≅ p := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηi ⟨op V⟩)
  let eN : M ⋙ p ≅ I ⋙ a := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηN ⟨op V⟩)
  let eC : M ⋙ a ≅ p := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηc ⟨op V⟩)
  let eS : actionShearFunctor act hOver (op V) ⋙ p ≅ a :=
    eqToIso (actionShearFunctor_comp_projection act hOver (op V))
  have hS : ∀ z, ((actionShearFunctor act hOver (op V)).obj z).fst.down.as = z.fst.down.as :=
    fun z => congrArg (fun k => k.down.as) (actionShearFunctor_obj_fst act hOver (op V) z)
  have hιι : (ι[G.X]).left ≫ (ι[G.X]).left = 𝟙 G.X.left :=
    congrArg CommaMorphism.left (GrpObj.inv_comp_inv G.X)
  have hII : ∀ k : V ⟶ G.X.left, (k ≫ (ι[G.X]).left) ≫ (ι[G.X]).left = k := fun k =>
    (Category.assoc _ _ _).trans ((congrArg (fun l => k ≫ l) hιι).trans (Category.comp_id k))
  have hI : Nonempty (I ⋙ I ≅ 𝟭 _) :=
    nonempty_iso_of_snd (op V) (Functor.isoWhiskerLeft I eI ≪≫ eI)
      (fun z => (hi V _).trans ((congrArg (fun k => k ≫ (ι[G.X]).left) (hi V z)).trans (hII _)))
  obtain ⟨eII⟩ := hI
  have h₁ : Nonempty (actionShearFunctor act hOver (op V) ≅ (I ⋙ M) ⋙ I) := by
    let e₁ : ((I ⋙ M) ⋙ I) ⋙ p ≅ a :=
      Functor.isoWhiskerLeft (I ⋙ M) eI ≪≫ Functor.isoWhiskerLeft I eN ≪≫
        Functor.isoWhiskerRight eII a
    refine nonempty_iso_of_snd (op V) (eS ≪≫ e₁.symm) (fun z => ?_)
    exact (hS z).trans ((hi V _).trans ((congrArg (fun k => k ≫ (ι[G.X]).left)
      ((hN V _).trans (hi V z))).trans (hII _))).symm
  have h₂ : Nonempty (M ⋙ actionShearFunctor act hOver (op V) ≅ 𝟭 _) :=
    nonempty_iso_of_snd (op V) (Functor.isoWhiskerLeft M eS ≪≫ eC) 
      (fun z => (hS _).trans (hN V z))
  exact isEquivalence_of_conjugate ⟨eII⟩ h₁ h₂

end HodgeAtoms
