module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.linearization_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.cocycle_faces
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.cocycle_trivial.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

/-! # The composition law of a lifted linearization, for an arbitrary action -/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The product of the group with the stack. -/
local notation "Prod[" G ", " Y "]" => StackOver.X (groupSchemeActionProduct G Y)
/-- The projection of the product of the group with the stack. -/
local notation "pr[" G ", " Y "]" => groupSchemeActionProjectionPseudofunctor G Y

/-- The product of the group with a stack given by its map to the base. -/
local notation "ProdOver[" G ", " X ", " tb "]" =>
  StackOver.X (groupSchemeActionProduct G (StackOver.mk X tb))
/-- The projection of the product of the group with a stack given by its map to the base. -/
local notation "prOver[" G ", " X ", " tb "]" =>
  groupSchemeActionProjectionPseudofunctor G (StackOver.mk X tb)

/-- A product law for arrows of a category holds for arrows which agree with them one by one. Only
the arrows and their ends are compared, never the composites. -/
theorem product_law_congr {C : Type*} [Category* C]
    {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ D₁ D₂ D₃ D₄ A₁' A₂' A₃' A₄' B₁' B₂' B₃' B₄' D₁' D₂' D₃' D₄' : C}
    {a₁ : A₁ ⟶ A₂} {a₂ : A₂ ⟶ A₃} {a₃ : A₃ ⟶ A₄} {b₁ : B₁ ⟶ B₂} {b₂ : B₂ ⟶ B₃} {b₃ : B₃ ⟶ B₄}
    {d₁ : D₁ ⟶ D₂} {d₂ : D₂ ⟶ D₃} {d₃ : D₃ ⟶ D₄}
    {a₁' : A₁' ⟶ A₂'} {a₂' : A₂' ⟶ A₃'} {a₃' : A₃' ⟶ A₄'}
    {b₁' : B₁' ⟶ B₂'} {b₂' : B₂' ⟶ B₃'} {b₃' : B₃' ⟶ B₄'}
    {d₁' : D₁' ⟶ D₂'} {d₂' : D₂' ⟶ D₃'} {d₃' : D₃' ⟶ D₄'}
    {h₁ : A₁ = B₁} {h₂ : B₄ = D₁} {h₃ : A₄ = D₄}
    {h₁' : A₁' = B₁'} {h₂' : B₄' = D₁'} {h₃' : A₄' = D₄'}
    (law : a₁ ≫ a₂ ≫ a₃ ≫ eqToHom h₃ =
      (eqToHom h₁ ≫ b₁ ≫ b₂ ≫ b₃) ≫ eqToHom h₂ ≫ d₁ ≫ d₂ ≫ d₃)
    (eA₁ : A₁ = A₁') (eA₂ : A₂ = A₂') (eA₃ : A₃ = A₃') (eA₄ : A₄ = A₄')
    (eB₁ : B₁ = B₁') (eB₂ : B₂ = B₂') (eB₃ : B₃ = B₃') (eB₄ : B₄ = B₄')
    (eD₁ : D₁ = D₁') (eD₂ : D₂ = D₂') (eD₃ : D₃ = D₃') (eD₄ : D₄ = D₄')
    (ha₁ : HEq a₁ a₁') (ha₂ : HEq a₂ a₂') (ha₃ : HEq a₃ a₃')
    (hb₁ : HEq b₁ b₁') (hb₂ : HEq b₂ b₂') (hb₃ : HEq b₃ b₃')
    (hd₁ : HEq d₁ d₁') (hd₂ : HEq d₂ d₂') (hd₃ : HEq d₃ d₃') :
    a₁' ≫ a₂' ≫ a₃' ≫ eqToHom h₃' =
      (eqToHom h₁' ≫ b₁' ≫ b₂' ≫ b₃') ≫ eqToHom h₂' ≫ d₁' ≫ d₂' ≫ d₃' := by
  subst eA₁ eA₂ eA₃ eA₄ eB₁ eB₂ eB₃ eB₄ eD₁ eD₂ eD₃ eD₄
  cases ha₁
  cases ha₂
  cases ha₃
  cases hb₁
  cases hb₂
  cases hb₃
  cases hd₁
  cases hd₂
  cases hd₃
  exact law

/-- Let a group act on a stack by a map equal to the projection. The lift of the inverse of a
linearization to the big flat site satisfies the composition law at the three faces of a test of
the triple product, read as endomorphisms of the sections over one test. The stack
and its map to the base are separate variables. -/
theorem carrierLinearization_comp_of_actionOver {S : Scheme.{u}} (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} (tb : StackInGroupoids.Hom X (schemeStack S)) (hF : IsDeligneMumford X)
    (hP : IsDeligneMumford ProdOver[G, X, tb])
    (hT : IsDeligneMumford (tripDom (S := S) (G := G) tb))
    (A : DmStackGroupAction (S := S) (G := G) X tb) (hs : A.smul = prOver[G, X, tb])
    (E : StackFiniteLocallyFreeModule X) (M : DifferentialStackModules X)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ M)
    (L : DmStackModuleLinearization S G hF A hP hT M)
    (lin : (dmModulePullback (Y := ProdOver[G, X, tb]) (Z := X) prOver[G, X, tb] hF hP).obj M ≅
      (dmModulePullback (Y := ProdOver[G, X, tb]) (Z := X) prOver[G, X, tb] hF hP).obj M)
    (hlin : HEq lin L.lin)
    (c : (stackFiniteLocallyFree_pullback (Z := ProdOver[G, X, tb]) (Y := X) prOver[G, X, tb] E).carrier ⟶
      (stackFiniteLocallyFree_pullback (Z := ProdOver[G, X, tb]) (Y := X) prOver[G, X, tb] E).carrier)
    (hc : IsLinearizationLift (P := ProdOver[G, X, tb]) (F := X) prOver[G, X, tb] hF hP E M ε lin c)
    (y : (tripDom (S := S) (G := G) tb).toSchPseudofunctor.CoGrothendieck)
    (x : X.toSchPseudofunctor.CoGrothendieck)
    {w₁ w₂ w₃ : (ProdOver[G, X, tb]).toSchPseudofunctor.CoGrothendieck}
    (h₁ : (Pseudofunctor.CoGrothendieck.map A.mulWhisker).obj y = w₁)
    (h₂ : (Pseudofunctor.CoGrothendieck.map
      (Pseudofunctor.StrongTrans.vcomp A.assoc A.actWhisker)).obj y = w₂)
    (h₃ : (Pseudofunctor.CoGrothendieck.map A.faceDrop).obj y = w₃)
    (hx : (Pseudofunctor.CoGrothendieck.map (F := (ProdOver[G, X, tb]).toSchPseudofunctor)
      (G := X.toSchPseudofunctor) prOver[G, X, tb]).obj w₃ = x)
    (e₁ e₂ e₃ : E.carrier.val.obj (op x) ⟶ E.carrier.val.obj (op x))
    (k₁ : HEq (c.val.app (op w₁)) e₁) (k₂ : HEq (c.val.app (op w₂)) e₂)
    (k₃ : HEq (c.val.app (op w₃)) e₃) : e₁ = e₂ ≫ e₃ := by
  have law := face_law_of_cocycle (Y := tripDom (S := S) (G := G) tb)
    (P := ProdOver[G, X, tb]) (F := X) hs hF hP hT A.mulWhisker
    (Pseudofunctor.StrongTrans.vcomp A.assoc A.actWhisker) A.faceDrop A.mul_smul
    (equivariantLinearization_hbq S G A)
    (A.mulWhisker_snd.trans A.faceDrop_snd.symm)
    ((equivariantLinearization_hbq S G A).trans (congrArg (fun k => A.faceDrop.vcomp k) hs)) M L.lin
    (product_law_congr (twoTermCocycleLaw_expanded S G hF A hP hT L.lin L.cocycle)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl) lin hlin
  exact carrierLinearization_comp_at (Y := tripDom (S := S) (G := G) tb)
    (P := ProdOver[G, X, tb]) (F := X) prOver[G, X, tb] hF hP hT E M ε lin c hc A.mulWhisker
    (Pseudofunctor.StrongTrans.vcomp A.assoc A.actWhisker) A.faceDrop
    (A.faceDrop.vcomp prOver[G, X, tb]) (A.mulWhisker_snd.trans A.faceDrop_snd.symm)
    ((equivariantLinearization_hbq S G A).trans (congrArg (fun k => A.faceDrop.vcomp k) hs)) rfl law y x
    ((congrArg (Pseudofunctor.CoGrothendieck.map (F := (ProdOver[G, X, tb]).toSchPseudofunctor)
      (G := X.toSchPseudofunctor) prOver[G, X, tb]).obj h₃).trans hx) h₁ h₂ h₃ e₁ e₂ e₃ k₁ k₂ k₃

/-- Let a group act on a stack by a map equal to the projection. The lift of the inverse of a
linearization to the big flat site satisfies the composition law at the three faces of a test of
the triple product, read as endomorphisms of the sections over one test. -/
theorem carrierLinearization_comp_of_action {S : Scheme.{u}} (G : Over S) [GrpObj G]
    (Y : StackOver S) (hF : IsDeligneMumford Y.X) (hP : IsDeligneMumford Prod[G, Y])
    (hT : IsDeligneMumford (tripDom (S := S) (G := G) Y.toBase))
    (A : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase) (hs : A.smul = pr[G, Y])
    (E : StackFiniteLocallyFreeModule Y.X) (M : DifferentialStackModules Y.X)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ M)
    (L : DmStackModuleLinearization S G hF A hP hT M)
    (lin : (dmModulePullback (Y := Prod[G, Y]) (Z := Y.X) pr[G, Y] hF hP).obj M ≅
      (dmModulePullback (Y := Prod[G, Y]) (Z := Y.X) pr[G, Y] hF hP).obj M)
    (hlin : HEq lin L.lin)
    (c : (stackFiniteLocallyFree_pullback (Z := Prod[G, Y]) (Y := Y.X) pr[G, Y] E).carrier ⟶
      (stackFiniteLocallyFree_pullback (Z := Prod[G, Y]) (Y := Y.X) pr[G, Y] E).carrier)
    (hc : IsLinearizationLift (P := Prod[G, Y]) (F := Y.X) pr[G, Y] hF hP E M ε lin c)
    (y : (tripDom (S := S) (G := G) Y.toBase).toSchPseudofunctor.CoGrothendieck)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck)
    {w₁ w₂ w₃ : (Prod[G, Y]).toSchPseudofunctor.CoGrothendieck}
    (h₁ : (Pseudofunctor.CoGrothendieck.map A.mulWhisker).obj y = w₁)
    (h₂ : (Pseudofunctor.CoGrothendieck.map
      (Pseudofunctor.StrongTrans.vcomp A.assoc A.actWhisker)).obj y = w₂)
    (h₃ : (Pseudofunctor.CoGrothendieck.map A.faceDrop).obj y = w₃)
    (hx : (Pseudofunctor.CoGrothendieck.map (F := (Prod[G, Y]).toSchPseudofunctor)
      (G := Y.X.toSchPseudofunctor) pr[G, Y]).obj w₃ = x)
    (e₁ e₂ e₃ : E.carrier.val.obj (op x) ⟶ E.carrier.val.obj (op x))
    (k₁ : HEq (c.val.app (op w₁)) e₁) (k₂ : HEq (c.val.app (op w₂)) e₂)
    (k₃ : HEq (c.val.app (op w₃)) e₃) : e₁ = e₂ ≫ e₃ :=
  carrierLinearization_comp_of_actionOver G Y.toBase hF hP hT A hs E M ε L lin hlin c hc y x
    h₁ h₂ h₃ hx e₁ e₂ e₃ k₁ k₂ k₃

end HodgeAtoms
