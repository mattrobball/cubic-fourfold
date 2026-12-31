module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_lift_rep_etale
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.Concepts.two_fibre_product_change_of_base_cartesian

/-! # The 2-cells of the cube of charts over a square of stacks

For a 2-commutative square `ρX ≫ f ≅ ρV ≫ v` over `S`, a chart `aS` of `S`, a chart `a₁` of
`V ×_S S₀`, a chart `a₂` of `X ×_S S₀` and a chart `a₃` of `(U ×_V V₀) ×_{X ×_S S₀} X₀`, the
induced maps between the charts are covered by 2-cells whose pasting is the given square.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The square over `α` and `β` induced by a morphism to their 2-fibre product. -/
def chartSquareIso {A B C K : SchPseudofunctor.{u}} (α : A ⟶ C) (β : B ⟶ C)
    (a : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) :
    (a ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β) ≫ α ≅
      (a ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} α β) ≫ β :=
  Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso a (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} α β) ≪≫
    (Bicategory.associator _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The components of `chartSquareIso` are the isomorphisms of the points of the product. -/
theorem chartSquareIso_hom_app {A B C K : SchPseudofunctor.{u}} (α : A ⟶ C) (β : B ⟶ C)
    (a : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} α β)
    (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : K.obj t) :
    ((chartSquareIso α β a).hom.as.app t).toNatTrans.app w =
      ((a.app t).toFunctor.obj w).iso.hom := by
  change 𝟙 _ ≫ ((a.app t).toFunctor.obj w).iso.hom ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

section

variable {X S V U S₀ V₀ : SchPseudofunctor.{u}} (f : X ⟶ S) (v : V ⟶ S) (ρX : U ⟶ X)
  (ρV : U ⟶ V) (σ : ρX ≫ f ≅ ρV ≫ v) (aS : S₀ ⟶ S) (aV : V₀ ⟶ V) (p : V₀ ⟶ S₀)
  (cellV : aV ≫ v ≅ p ≫ aS)

/-- The morphism `U ×_V V₀ ⟶ X ×_S V₀` induced by `U ⟶ X ×_S V`. -/
def chartCubeMap :
    TauCeti.Stack.twoFiberProduct.{u + 1, u} ρV aV ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f (aV ≫ v) :=
  TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (aV ≫ v)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ρV aV ≫
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f v ρX ρV σ ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v))
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ρV aV)
    (liftMCell aV (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f v ρX ρV σ)
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f v ρX ρV σ))

/-- If `U ⟶ X ×_S V` is étale, so is `U ×_V V₀ ⟶ X ×_S V₀`. -/
theorem chartCubeMap_isRepresentableEtale (hX : IsGroupoidValued X) (hV₀ : IsGroupoidValued V₀)
    (hσ : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f v ρX ρV σ)) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (chartCubeMap f v ρX ρV σ aV) := by
  obtain ⟨m, hm, hmE, -⟩ := repEtale_twoFiberProduct_lift aV _ hσ
    (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f v ρX ρV σ) hX hV₀
  have h : m = chartCubeMap f v ρX ρV σ aV := hm.trans (liftM_eq_liftCell aV _ _)
  exact h ▸ hmE

/-- The morphism `X ×_S V₀ ⟶ X ×_S S₀` induced by `V₀ ⟶ S₀`. -/
def chartCubeBase :
    TauCeti.Stack.twoFiberProduct.{u + 1, u} f (aV ≫ v) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f aS :=
  TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f aS
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (aV ≫ v))
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (aV ≫ v) ≫ p)
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (aV ≫ v) ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (aV ≫ v)) cellV ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (aV ≫ v)) p aS).symm)

/-- The second projection of `X ×_S V₀ ⟶ X ×_S S₀` is the second projection followed by `p`. -/
def chartCubeBaseSndIso :
    chartCubeBase f v aS aV p cellV ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f aS ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (aV ≫ v) ≫ p :=
  TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f aS _ _ _

/-- The first projection of `U ×_V V₀ ⟶ X ×_S S₀` is the given morphism `U ⟶ X`. -/
def chartCubeFstIso :
    (chartCubeMap f v ρX ρV σ aV ≫ chartCubeBase f v aS aV p cellV) ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f aS ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ρV aV ≫ ρX :=
  Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f aS _ _ _) ≪≫
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (aV ≫ v) _ _ _ ≪≫
    Bicategory.whiskerLeftIso _
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f v ρX ρV σ)

/-- The second projection of `U ×_V V₀ ⟶ X ×_S V₀` is the second projection. -/
def chartCubeMapSndIso :
    chartCubeMap f v ρX ρV σ aV ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (aV ≫ v) ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ρV aV :=
  TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (aV ≫ v) _ _ _

variable {X₀ U₀ : SchPseudofunctor.{u}} (a₂ : X₀ ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f aS)
  (a₃ : U₀ ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u}
    (chartCubeMap f v ρX ρV σ aV ≫ chartCubeBase f v aS aV p cellV) a₂)

/-- The face of the cube of charts over `ρX`. -/
def chartCubeSourceIso :
    ((a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ a₂) ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ρV aV) ≫ ρX ≅
      (a₃ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} _ a₂) ≫
        (a₂ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f aS) :=
  Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ (chartCubeFstIso f v ρX ρV σ aS aV p cellV).symm ≪≫
    (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (chartSquareIso _ a₂ a₃) _ ≪≫
    Bicategory.associator _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The components of `chartCubeFstIso` are identities. -/
private theorem chartCubeFstIso_inv_app (t : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} ρV aV).obj t) :
    ((chartCubeFstIso f v ρX ρV σ aS aV p cellV).inv.as.app t).toNatTrans.app y =
      𝟙 ((ρX.app t).toFunctor.obj y.fst) := by
  change ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 ((ρX.app t).toFunctor.obj y.fst)
  simp only [Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The components of `chartCubeSourceIso` are the first components of the isomorphisms of the
points of the 2-fibre product. -/
private theorem chartCubeSourceIso_hom_app (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : U₀.obj t) :
    ((chartCubeSourceIso f v ρX ρV σ aS aV p cellV a₂ a₃).hom.as.app t).toNatTrans.app w =
      ((a₃.app t).toFunctor.obj w).iso.hom.fst := by
  have h1 := chartCubeFstIso_inv_app f v ρX ρV σ aS aV p cellV t ((a₃.app t).toFunctor.obj w).fst
  have h2 := chartSquareIso_hom_app _ a₂ a₃ t w
  change 𝟙 _ ≫ ((chartCubeFstIso f v ρX ρV σ aS aV p cellV).inv.as.app t).toNatTrans.app
      ((a₃.app t).toFunctor.obj w).fst ≫ 𝟙 _ ≫
    (((chartSquareIso _ a₂ a₃).hom.as.app t).toNatTrans.app w).fst ≫ 𝟙 _ = _
  rw [h1, h2]
  simp only [Category.id_comp, Category.comp_id]
  exact Category.id_comp _

/-- The computation behind `chartCube_coherence`. -/
private theorem chartCube_aux.{v₁, v₂, u₁, u₂} {C : Type u₁} {D : Type u₂} [Category.{v₁} C]
    [Category.{v₂} D] (G : D ⥤ C) {a b c : C} {q q' : D} (φ : a ⟶ b) (i : b ⟶ G.obj q)
    (m : a ⟶ c) (n : c ⟶ G.obj q') (ψ : q' ⟶ q) (e : q ⟶ q')
    (h : φ ≫ i = (m ≫ n ≫ 𝟙 _) ≫ G.map ψ) (hψ : ψ ≫ e = 𝟙 _) :
    φ ≫ i ≫ G.map e = m ≫ n := by
  rw [← Category.assoc, h, Category.assoc, ← G.map_comp, hψ]
  simp only [CategoryTheory.Functor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The pasting of the faces over `ρX` and `f` of the cube of charts is the pasting of the given
square with the faces over `ρV` and `v`. -/
theorem chartCube_coherence
    (hS₀ : ∀ (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (x y : S₀.obj t) (k l : x ⟶ y), k = l)
    (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : U₀.obj t)
    (e : ((a₂ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f aS).app t).toFunctor.obj
        (((a₃ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} _ a₂).app t).toFunctor.obj w) ⟶
      (p.app t).toFunctor.obj
        ((((a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ a₂) ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ρV aV).app t).toFunctor.obj w)) :
    (f.app t).toFunctor.map
        (((chartCubeSourceIso f v ρX ρV σ aS aV p cellV a₂ a₃).hom.as.app t).toNatTrans.app w) ≫
      ((chartSquareIso f aS a₂).hom.as.app t).toNatTrans.app
        (((a₃ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} _ a₂).app t).toFunctor.obj w) ≫
      (aS.app t).toFunctor.map e =
    (σ.hom.as.app t).toNatTrans.app
        ((((a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ a₂) ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ρV aV).app t).toFunctor.obj w) ≫
      (v.app t).toFunctor.map (((chartSquareIso ρV aV
        (a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ a₂)).hom.as.app t).toNatTrans.app w) ≫
      (cellV.hom.as.app t).toNatTrans.app
        ((((a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ a₂) ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ρV aV).app t).toFunctor.obj w) := by
  let z := (a₃.app t).toFunctor.obj w
  let y := z.fst
  have h1 : (((chartCubeMap f v ρX ρV σ aV ≫ chartCubeBase f v aS aV p cellV).app t).toFunctor.obj
      y).iso.hom =
      (((chartCubeMap f v ρX ρV σ aV).app t).toFunctor.obj y).iso.hom ≫
        (cellV.hom.as.app t).toNatTrans.app y.snd ≫ 𝟙 _ := rfl
  have h2 : (((chartCubeMap f v ρX ρV σ aV).app t).toFunctor.obj y).iso.hom =
      (σ.hom.as.app t).toNatTrans.app y.fst ≫ (v.app t).toFunctor.map (𝟙 _ ≫ y.iso.hom) :=
    liftMCell_hom_app aV (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f v ρX ρV σ)
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f v ρX ρV σ) t y
  have h3 := z.iso.hom.w
  have c1 := chartCubeSourceIso_hom_app f v ρX ρV σ aS aV p cellV a₂ a₃ t w
  have c2 := chartSquareIso_hom_app f aS a₂ t z.snd
  have c3 := chartSquareIso_hom_app ρV aV
    (a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ a₂) t w
  have h4 : (f.app t).toFunctor.map z.iso.hom.fst ≫ ((a₂.app t).toFunctor.obj z.snd).iso.hom =
      ((((chartCubeMap f v ρX ρV σ aV).app t).toFunctor.obj y).iso.hom ≫
        (cellV.hom.as.app t).toNatTrans.app y.snd ≫ 𝟙 _) ≫
        (aS.app t).toFunctor.map z.iso.hom.snd := h3
  have h5 := chartCube_aux (aS.app t).toFunctor _ _ _ _ z.iso.hom.snd e h4 (hS₀ t _ _ _ _)
  rw [h2, Category.id_comp] at h5
  refine Eq.trans ?_ (h5.trans ((Category.assoc _ _ _).trans ?_))
  · exact congrArg₂ (· ≫ ·) (congrArg (f.app t).toFunctor.map c1) (congrArg (· ≫ _) c2)
  · exact congrArg (_ ≫ ·) (congrArg (· ≫ _) (congrArg (v.app t).toFunctor.map c3.symm))

/-- The faces of the cube of charts, for maps between the charts which are equal to the
projections: they exist and paste to the given square. -/
theorem exists_chartCube_cells
    (hS₀ : ∀ (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (x y : S₀.obj t) (k l : x ⟶ y), k = l)
    (d : X₀ ⟶ S₀) (hd : a₂ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f aS = d)
    (k : U₀ ⟶ X₀) (hk : a₃ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} _ a₂ = k)
    (m : U₀ ⟶ V₀) (hm : (a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ a₂) ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ρV aV = m)
    (aX : X₀ ⟶ X) (haX : a₂ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f aS = aX)
    (aU : U₀ ⟶ U) (haU : (a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ a₂) ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ρV aV = aU) :
    ∃ (cellX : aX ≫ f ≅ d ≫ aS) (cellUX : aU ≫ ρX ≅ k ≫ aX) (cellUV : aU ≫ ρV ≅ m ≫ aV),
      ∀ (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : U₀.obj t)
        (e : (d.app t).toFunctor.obj ((k.app t).toFunctor.obj w) ⟶
          (p.app t).toFunctor.obj ((m.app t).toFunctor.obj w)),
        (f.app t).toFunctor.map ((cellUX.hom.as.app t).toNatTrans.app w) ≫
          (cellX.hom.as.app t).toNatTrans.app ((k.app t).toFunctor.obj w) ≫
          (aS.app t).toFunctor.map e =
        (σ.hom.as.app t).toNatTrans.app ((aU.app t).toFunctor.obj w) ≫
          (v.app t).toFunctor.map ((cellUV.hom.as.app t).toNatTrans.app w) ≫
          (cellV.hom.as.app t).toNatTrans.app ((m.app t).toFunctor.obj w) := by
  subst hd hk hm haX haU
  exact ⟨chartSquareIso f aS a₂, chartCubeSourceIso f v ρX ρV σ aS aV p cellV a₂ a₃,
    chartSquareIso ρV aV _, chartCube_coherence f v ρX ρV σ aS aV p cellV a₂ a₃ hS₀⟩

/-- The chart `U₀ ⟶ X ×_S V₀` lies over the chart `X₀ ⟶ X ×_S S₀` and over the map `U₀ ⟶ V₀`, and
the maps between the charts commute up to isomorphism. -/
theorem nonempty_chartCube_isos
    (d : X₀ ⟶ S₀) (hd : a₂ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f aS = d)
    (k : U₀ ⟶ X₀) (hk : a₃ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} _ a₂ = k)
    (m : U₀ ⟶ V₀) (hm : (a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ a₂) ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ρV aV = m) :
    Nonempty (((a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ a₂) ≫
        chartCubeMap f v ρX ρV σ aV) ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (aV ≫ v) ≅ m) ∧
    Nonempty (k ≫ a₂ ≅ ((a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ a₂) ≫
        chartCubeMap f v ρX ρV σ aV) ≫ chartCubeBase f v aS aV p cellV) ∧
    Nonempty (k ≫ d ≅ m ≫ p) := by
  subst hd hk hm
  let r := a₃ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ a₂
  let b := chartCubeMap f v ρX ρV σ aV
  let esB : (r ≫ b) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (aV ≫ v) ≅
      r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ρV aV :=
    Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso r (chartCubeMapSndIso f v ρX ρV σ aV)
  let γ : (a₃ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} _ a₂) ≫ a₂ ≅
      (r ≫ b) ≫ chartCubeBase f v aS aV p cellV :=
    (chartSquareIso _ a₂ a₃).symm ≪≫ (Bicategory.associator _ _ _).symm
  refine ⟨⟨esB⟩, ⟨γ⟩, ⟨?_⟩⟩
  exact (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso γ _ ≪≫
    Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ (chartCubeBaseSndIso f v aS aV p cellV) ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso esB p

end

/-- The base-change square of `chartCubeBase` is 2-Cartesian. -/
theorem chartCubeBase_isTwoCartesian {X S V S₀ V₀ : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (v : StackInGroupoids.Hom V S) (aS : StackInGroupoids.Hom S₀ S)
    (aV : StackInGroupoids.Hom V₀ V) (p : StackInGroupoids.Hom V₀ S₀)
    (cellV : Iso (C := (V₀.toSchPseudofunctor ⟶ S.toSchPseudofunctor)) (aV ≫ v) (p ≫ aS)) :
    @IsTwoCartesian
      (twoFibreProductStack (X := X) (Y := S) (Z := V₀) f
        (CategoryStruct.comp (obj := SchPseudofunctor.{u}) (X := V₀.toSchPseudofunctor)
          (Y := V.toSchPseudofunctor) (Z := S.toSchPseudofunctor) aV v))
      (twoFibreProductStack f aS) V₀ S₀
      (chartCubeBase (X := X.toSchPseudofunctor) (S := S.toSchPseudofunctor)
        (V := V.toSchPseudofunctor) (S₀ := S₀.toSchPseudofunctor) (V₀ := V₀.toSchPseudofunctor)
        f v aS aV p cellV)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (aV ≫ v))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f aS) p :=
  twoFibreProduct_changeOfBase_isTwoCartesian f
    (CategoryStruct.comp (obj := SchPseudofunctor.{u}) (X := V₀.toSchPseudofunctor)
      (Y := V.toSchPseudofunctor) (Z := S.toSchPseudofunctor) aV v) aS p cellV

end HodgeAtoms.Stack
