module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

universe u

local notation "Small" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X)
local notation "Lisse" X:max =>
  AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Smooth

private theorem etaleSiteHom_id_α {X : SchPseudofunctor.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    (U : AlgebraicSpaceEtaleObject X P) (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    (EtaleSiteHom.α (𝟙 U) T x).hom = 𝟙 _ := by
  simp [EtaleSiteHom.α]
  rfl

private theorem etaleSiteHom_comp_α {X : SchPseudofunctor.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {U V W : AlgebraicSpaceEtaleObject X P} (f : U ⟶ V) (g : V ⟶ W) (T : Scheme.{u}ᵒᵖ)
    (x : U.V.obj.obj T) :
    (EtaleSiteHom.α (f ≫ g) T x).hom =
      (EtaleSiteHom.α f T x).hom ≫ (EtaleSiteHom.α g T (f.φ.hom.app T x)).hom := by
  change (Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp (f ≫ g).iso ⟨T⟩)).hom.app (ULift.up (Discrete.mk x)) = _
  rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  rfl

/-- Postcomposition with `p : X → Q` from étale algebraic-space charts of `X` to smooth
algebraic-space charts of `Q`: a chart `(V, v)` goes to `(V, p ∘ v)`, and a chart morphism
`(φ, α)` goes to `(φ, (α ▷ p) ≫ associator)`. The hypothesis `h` says that each composite is a
smooth chart. -/
@[blueprint "smooth_atlas_chart_postcomposition"]
def smoothAtlasChartPostcomp {X Q : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X Q)
    (h : ∀ U : Small X, IsRepresentableWith (HoldsViaSome @Smooth) (U.v.vcomp p)) :
    Small X ⥤ Lisse Q where
  obj U := ⟨U.V, U.v.vcomp p, h U⟩
  map {U V} f :=
    let m := HodgeAtoms.Stack.ofPresheafHom f.φ.hom
    (⟨f.φ, Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) f.iso p ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) m V.v p⟩ :
      EtaleSiteHom (⟨U.V, U.v.vcomp p, h U⟩ : Lisse Q) ⟨V.V, V.v.vcomp p, h V⟩)
  map_id U := EtaleSiteHom.ext_α rfl (fun T x => heq_of_eq (by
    refine Eq.trans (b := (p.app ⟨T⟩).toFunctor.map (EtaleSiteHom.α (𝟙 U) T x).hom) ?_ ?_
    · simp [EtaleSiteHom.α]
    · rw [etaleSiteHom_id_α, etaleSiteHom_id_α]
      exact (p.app ⟨T⟩).toFunctor.map_id _))
  map_comp {U V W} f g := EtaleSiteHom.ext_α rfl (fun T x => heq_of_eq (by
    refine Eq.trans (b := (p.app ⟨T⟩).toFunctor.map (EtaleSiteHom.α (f ≫ g) T x).hom) ?_ ?_
    · simp [EtaleSiteHom.α]
    · rw [etaleSiteHom_comp_α, etaleSiteHom_comp_α, (p.app ⟨T⟩).toFunctor.map_comp]
      simp [EtaleSiteHom.α]))

end HodgeAtoms.Stack
