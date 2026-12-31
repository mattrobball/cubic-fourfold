module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cat_cell_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_localizations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_geometric_cocycle
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_localizations
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_geometric_cocycle

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor

set_option quotPrecheck false in
local notation "Quotient" T:arg => LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}

set_option quotPrecheck false in
local notation "sm" =>
  (fun {V W : Scheme.{0}} (f : V ⟶ W) =>
    (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor
      from HodgeAtoms.schemeStackMap f))

lemma eqToHom_app {Γ : Type*} [Category Γ]
    {F G : LocallyDiscrete Γ ⥤ᵖ Cat.{1,1}} (h : F = G) (U : LocallyDiscrete Γ) :
    ∃ h' : F.obj U = G.obj U, (eqToHom h : F ⟶ G).app U = eqToHom h' := by
  subst h
  exact ⟨rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
lemma restriction_app {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (Q : (c : RelativeConeEmbeddingChart p) → Quotient c.U)
    {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b : RelativeConeChartLift (p := p) w) (r : W' ⟶ W) (hr : Etale r)
    (U : LocallyDiscrete (Over W')ᵒᵖ) :
    ∃ h : (coneQuotientOn Q (restrictConeChartLift b r hr)).obj U =
        ((OverMap r).comp (coneQuotientOn Q b)).obj U,
      (coneQuotientRestriction Q b r hr).app U = eqToHom h := by
  have hcomp : ((Over.map (r ≫ b.map)).op.toPseudofunctor.comp (Q b.chart)) =
      ((Over.map r ⋙ Over.map b.map).op.toPseudofunctor.comp (Q b.chart)) :=
    congrArg (fun f : Over W' ⥤ Over b.chart.U =>
      f.op.toPseudofunctor.comp (Q b.chart)) (Over.mapComp_eq r b.map)
  obtain ⟨h0, e0⟩ := eqToHom_app hcomp U
  refine ⟨h0, ?_⟩
  dsimp only [coneQuotientOn, restrictConeChartLift] at h0 ⊢
  have h1 : (coneQuotientRestriction Q b r hr).app U =
      (eqToHom hcomp).app U ≫
        ((Q b.chart).pullbackCompHom (Over.map r).op (Over.map b.map).op).app U :=
    Pseudofunctor.StrongTrans.comp_app (eqToHom hcomp)
      ((Q b.chart).pullbackCompHom (Over.map r).op (Over.map b.map).op) U
  have hpull : ((Q b.chart).pullbackCompHom (Over.map r).op (Over.map b.map).op).app U =
      𝟙 ((Q b.chart).obj { as := (Over.map b.map).op.obj ((Over.map r).op.obj U.as) }) :=
    Pseudofunctor.pullbackCompHom_app (Over.map r).op (Over.map b.map).op (Q b.chart) U
  have h2 : (eqToHom hcomp).app U ≫
        ((Q b.chart).pullbackCompHom (Over.map r).op (Over.map b.map).op).app U =
      eqToHom h0 ≫
        ((Q b.chart).pullbackCompHom (Over.map r).op (Over.map b.map).op).app U :=
    congrArg (fun z => z ≫ ((Q b.chart).pullbackCompHom (Over.map r).op (Over.map b.map).op).app U) e0
  have h3 : eqToHom h0 ≫
        ((Q b.chart).pullbackCompHom (Over.map r).op (Over.map b.map).op).app U =
      eqToHom h0 ≫
        𝟙 ((Q b.chart).obj { as := (Over.map b.map).op.obj ((Over.map r).op.obj U.as) }) :=
    congrArg (fun z => eqToHom h0 ≫ z) hpull
  have h4 : eqToHom h0 ≫
        𝟙 ((Q b.chart).obj { as := (Over.map b.map).op.obj ((Over.map r).op.obj U.as) }) =
      eqToHom h0 := Category.comp_id (eqToHom h0)
  exact h1.trans (h2.trans (h3.trans h4))

lemma compositor_app
    {A' B' C' : Type*} [Category A'] [Category B'] [Category C']
    (f : A' ⥤ B') (g : B' ⥤ C') (k : A' ⥤ C')
    (hk : k = f ⋙ g)
    {F G : LocallyDiscrete C' ⥤ᵖ Cat.{1,1}} (η : F ⟶ G) (U : LocallyDiscrete A') :
    let χ : Pseudofunctor.precomp Cat.{1,1} k.toPseudofunctor ⟶
        (Pseudofunctor.precomp Cat.{1,1} g.toPseudofunctor).comp
          (Pseudofunctor.precomp Cat.{1,1} f.toPseudofunctor) :=
      eqToHom (congrArg (fun v : A' ⥤ C' =>
        Pseudofunctor.precomp Cat.{1,1} v.toPseudofunctor) hk) ≫
        Pseudofunctor.precompCompHom Cat.{1,1} f g
    (∃ h, (χ.app F).app U = eqToHom h) ∧
    (∃ h, (χ.naturality η).hom.as.app U = eqToHom h) := by
  subst hk
  dsimp only
  simp only [CategoryTheory.eqToHom_refl, Category.id_comp]
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, ?_⟩⟩
  ext x
  let y := (η.app ⟨g.obj (f.obj U.as)⟩).toFunctor.obj x
  change 𝟙 y ≫ (𝟙 y ≫ 𝟙 y) ≫ 𝟙 y ≫ (𝟙 y ≫ 𝟙 y) ≫ 𝟙 y = 𝟙 y
  simp

lemma compositor_app_op
    {A B C : Type*} [Category A] [Category B] [Category C]
    (f : A ⥤ B) (g : B ⥤ C) (k : A ⥤ C)
    (hk : k = f ⋙ g)
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1,1}} (η : F ⟶ G) (U : LocallyDiscrete Aᵒᵖ) :
    let χ : Pseudofunctor.precomp Cat.{1,1} k.op.toPseudofunctor ⟶
        (Pseudofunctor.precomp Cat.{1,1} g.op.toPseudofunctor).comp
          (Pseudofunctor.precomp Cat.{1,1} f.op.toPseudofunctor) :=
      eqToHom (congrArg (fun v : A ⥤ C =>
        Pseudofunctor.precomp Cat.{1,1} v.op.toPseudofunctor) hk) ≫
        Pseudofunctor.precompCompHom Cat.{1,1} f.op g.op
    (∃ h, (χ.app F).app U = eqToHom h) ∧
    (∃ h, (χ.naturality η).hom.as.app U = eqToHom h) := by
  subst hk
  dsimp only
  simp only [CategoryTheory.eqToHom_refl]
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, ?_⟩⟩
  ext x
  let y := (η.app ⟨op (g.obj (f.obj U.as.unop))⟩).toFunctor.obj x
  change 𝟙 y ≫ (𝟙 y ≫ 𝟙 y) ≫ 𝟙 y ≫ (𝟙 y ≫ 𝟙 y) ≫ 𝟙 y = 𝟙 y
  simp

lemma app_eqToHom_of_heq
    {Γ : Type*} [Bicategory Γ]
    {M M' T : Γ ⥤ᵖ Cat.{1,1}} (hM : M' = M)
    {j : M ⟶ T} {j' : M' ⟶ T} (hj : HEq j j')
    (hj' : ∀ U : Γ, ∃ h, j'.app U = eqToHom h) :
    ∀ U : Γ, ∃ h, j.app U = eqToHom h := by
  cases hM
  have e : j = j' := eq_of_heq hj
  subst e
  exact hj'

lemma catCell_of_geometric_refinement
    {Γ : Type*} [Bicategory Γ]
    {M₀ M₀' M₁ M₁' T₀ T₁ Common : Γ ⥤ᵖ Cat.{1,1}}
    (h0 : M₀' = M₀) (h1 : M₁' = M₁)
    {j₀ : M₀ ⟶ T₀} {j₀' : M₀' ⟶ T₀} (hj0 : HEq j₀ j₀')
    {j₁ : M₁ ⟶ T₁} {j₁' : M₁' ⟶ T₁} (hj1 : HEq j₁ j₁')
    {W : T₀ ⟶ T₁}
    {A₀ : Bicategory.Equivalence M₀ Common}
    {D₀ : Bicategory.Equivalence M₀' Common}
    (hE0 : HEq D₀ A₀)
    {A₁ : Bicategory.Equivalence M₁ Common}
    {D₁ : Bicategory.Equivalence M₁' Common}
    (hE1 : HEq D₁ A₁)
    {direct : j₀ ≫ W ≅ (A₀.hom ≫ A₁.inv) ≫ j₁}
    {localizeD : j₀' ≫ W ≅ (D₀.hom ≫ D₁.inv) ≫ j₁'}
    (hdirect : HEq direct localizeD)
    (U : Γ) :
    catCell (direct.hom.as.app U) = catCell (localizeD.hom.as.app U) := by
  cases h0
  cases h1
  have ej0 : j₀ = j₀' := eq_of_heq hj0
  subst ej0
  have ej1 : j₁ = j₁' := eq_of_heq hj1
  subst ej1
  have eE0 : D₀ = A₀ := eq_of_heq hE0
  subst eE0
  have eE1 : D₁ = A₁ := eq_of_heq hE1
  subst eE1
  have ed : direct = localizeD := eq_of_heq hdirect
  rw [ed]

end HodgeAtoms.Stack
