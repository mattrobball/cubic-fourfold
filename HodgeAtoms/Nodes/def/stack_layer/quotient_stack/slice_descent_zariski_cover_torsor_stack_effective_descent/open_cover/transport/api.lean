module
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.transport
import all HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent.open_cover.transport
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.coherence_associator
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.coherence_left_unitor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.coherence_right_unitor
public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u t

namespace HodgeAtoms.Stack

open QuotientStack

variable {S : Scheme.{u}} {G P : Over S} [GrpObj G] [ModObj G P]
  {T : Over S} {I : Type t} {U : I → Over S} {f : ∀ i, U i ⟶ T}
  (D : (quotientSlice G P).DescentData f)

theorem quotientSliceDescentTransport_def {X : Over S} {i j : I}
    (e : X ⟶ (D.obj i).E) (v : X ⟶ U j) (h : (e ≫ (D.obj i).π) ≫ f i = v ≫ f j) :
    quotientSliceDescentTransport D e v h =
      pullback.lift e (𝟙 X) (Category.id_comp _).symm ≫
        (D.hom (v ≫ f j) (e ≫ (D.obj i).π) v h rfl).u ≫ pullback.fst (D.obj j).π v := by
  rfl

theorem quotientSliceDescentTransport_π {X : Over S} {i j : I}
    (e : X ⟶ (D.obj i).E) (v : X ⟶ U j) (h : (e ≫ (D.obj i).π) ≫ f i = v ≫ f j) :
    quotientSliceDescentTransport D e v h ≫ (D.obj j).π = v := by
  let d : pullback (D.obj i).π (e ≫ (D.obj i).π) ⟶ pullback (D.obj j).π v :=
    (D.hom (v ≫ f j) (e ≫ (D.obj i).π) v h rfl).u
  have h1 : d ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (D.hom (v ≫ f j) (e ≫ (D.obj i).π) v h rfl).overT
  change (pullback.lift e (𝟙 X) _ ≫ d ≫ pullback.fst (D.obj j).π v) ≫ (D.obj j).π = v
  rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h1,
    pullback.lift_snd_assoc, Category.id_comp]

/-- The total space map of a pulled back morphism of `[P/G]`, followed by the projection. -/
theorem quotientSlice_pullHom_u_fst {T₁ T₂ Z Z' : Over S} (x : QuotientStackObj G P T₁)
    (y : QuotientStackObj G P T₂) (k : Z' ⟶ Z) {g₁ : Z ⟶ T₁} {g₂ : Z ⟶ T₂}
    (h : pullbackObj g₁ x ⟶ pullbackObj g₂ y) :
    (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P)
      (f₁ := g₁) (f₂ := g₂) (M₁ := x) (M₂ := y)
      h k (k ≫ g₁) (k ≫ g₂) rfl rfl).u ≫ pullback.fst y.π (k ≫ g₂) =
    pullback.map x.π (k ≫ g₁) x.π g₁ (𝟙 x.E) k (𝟙 T₁) (by simp) (by simp) ≫
      h.u ≫ pullback.fst y.π g₂ := by
  change ((((quotientSlice G P).mapComp' g₁.op.toLoc k.op.toLoc
      (g₁.op.toLoc ≫ k.op.toLoc) rfl).hom.toNatTrans.app x ≫
      ((quotientSlice G P).map k.op.toLoc).toFunctor.map h ≫
      ((quotientSlice G P).mapComp' g₂.op.toLoc k.op.toLoc
        (g₂.op.toLoc ≫ k.op.toLoc) rfl).inv.toNatTrans.app y).u) ≫
      pullback.fst y.π (k ≫ g₂) = _
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  dsimp only [quotientSlice, LocallyDiscrete.mkPseudofunctor_mapComp,
    LocallyDiscrete.mkPseudofunctor_map, Quiver.Hom.toLoc_as, unop_op]
  change (((pullbackCompIso k g₁).hom.app x ≫ (pullbackFunctor k).map h ≫
    (pullbackCompIso k g₂).inv.app y).u) ≫ pullback.fst y.π (k ≫ g₂) = _
  dsimp only [pullbackCompIso, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
    pullbackCompIsoApp, pullbackCompHom, pullbackCompInv, pullbackFunctor, pullbackHom]
  let hu : pullback x.π g₁ ⟶ pullback y.π g₂ := h.u
  have hover : hu ≫ pullback.snd y.π g₂ = pullback.snd x.π g₁ := h.overT
  change (((pullbackLeftPullbackSndIso x.π g₁ k).inv ≫
      pullback.map (pullback.snd x.π g₁) k (pullback.snd y.π g₂) k hu (𝟙 Z') (𝟙 Z)
        (by simpa using hover.symm) (by simp) ≫
      (pullbackLeftPullbackSndIso y.π g₂ k).hom) ≫ pullback.fst y.π (k ≫ g₂)) = _
  rw [Category.assoc (pullbackLeftPullbackSndIso x.π g₁ k).inv,
    Category.assoc (pullback.map _ _ _ _ _ _ _ _ _),
    pullbackLeftPullbackSndIso_hom_fst, pullback.lift_fst_assoc,
    Category.assoc (pullback.fst _ _)]
  have hl : (pullbackLeftPullbackSndIso x.π g₁ k).inv ≫
      pullback.fst (pullback.snd x.π g₁) k =
      pullback.map x.π (k ≫ g₁) x.π g₁ (𝟙 x.E) k (𝟙 T₁) (by simp) (by simp) := by
    apply pullback.hom_ext
    · simp [pullbackLeftPullbackSndIso_inv_fst]
    · simp [pullbackLeftPullbackSndIso_inv_fst_snd]
  rw [← Category.assoc (pullbackLeftPullbackSndIso x.π g₁ k).inv, hl]
  rfl

/-- The descent isomorphism over `Y`, evaluated on a point, is the transport of that point. -/
theorem quotientSliceDescentTransport_of_hom {Y X : Over S} {i j : I}
    (f₁ : Y ⟶ U i) (f₂ : Y ⟶ U j) (hf : f₁ ≫ f i = f₂ ≫ f j)
    (e : X ⟶ (D.obj i).E) (y : X ⟶ Y) (he : e ≫ (D.obj i).π = y ≫ f₁) :
    pullback.lift e y he ≫ (D.hom (f₂ ≫ f j) f₁ f₂ hf rfl).u ≫ pullback.fst (D.obj j).π f₂ =
      quotientSliceDescentTransport D e (y ≫ f₂) (by rw [he, Category.assoc, hf, Category.assoc]) := by
  have hph := congrArg QuotientStackHom.u
    (D.pullHom_hom y (f₂ ≫ f j) ((y ≫ f₂) ≫ f j) (by simp) f₁ f₂ hf rfl
      (y ≫ f₁) (y ≫ f₂) rfl rfl)
  have h := quotientSlice_pullHom_u_fst (D.obj i) (D.obj j) y (D.hom (f₂ ≫ f j) f₁ f₂ hf rfl)
  let d : pullback (D.obj i).π f₁ ⟶ pullback (D.obj j).π f₂ :=
    (D.hom (f₂ ≫ f j) f₁ f₂ hf rfl).u
  have key : ∀ (g : X ⟶ U i) (hg : e ≫ (D.obj i).π = g) (hg' : y ≫ f₁ = g) (hgf),
      pullback.lift e y he ≫ d ≫ pullback.fst (D.obj j).π f₂ =
      pullback.lift e (𝟙 X) (by simpa using hg) ≫
        (D.hom ((y ≫ f₂) ≫ f j) g (y ≫ f₂) hgf rfl).u ≫
          pullback.fst (D.obj j).π (y ≫ f₂) := by
    rintro _ hg rfl hgf
    let d' : pullback (D.obj i).π (y ≫ f₁) ⟶ pullback (D.obj j).π (y ≫ f₂) :=
      (D.hom ((y ≫ f₂) ≫ f j) (y ≫ f₁) (y ≫ f₂) hgf rfl).u
    let m : pullback (D.obj i).π (y ≫ f₁) ⟶ pullback (D.obj i).π f₁ :=
      pullback.map (D.obj i).π (y ≫ f₁) (D.obj i).π f₁ (𝟙 (D.obj i).E) y (𝟙 (U i))
        (by simp) (by simp)
    have h2 : d' ≫ pullback.fst (D.obj j).π (y ≫ f₂) =
        m ≫ d ≫ pullback.fst (D.obj j).π f₂ :=
      (congrArg (fun m : pullback (D.obj i).π (y ≫ f₁) ⟶ pullback (D.obj j).π (y ≫ f₂) =>
        m ≫ pullback.fst (D.obj j).π (y ≫ f₂)) hph).symm.trans h
    let l : X ⟶ pullback (D.obj i).π (y ≫ f₁) := pullback.lift e (𝟙 X) (by simpa using hg)
    have h3 : l ≫ m = pullback.lift e y he := by
      apply pullback.hom_ext <;> simp [l, m]
    change _ = l ≫ d' ≫ _
    rw [h2, ← h3, Category.assoc]
  exact key (e ≫ (D.obj i).π) rfl he.symm _

theorem quotientSliceDescentTransport_comp {X X' : Over S} {i j : I} (x : X' ⟶ X)
    (e : X ⟶ (D.obj i).E) (v : X ⟶ U j) (h : (e ≫ (D.obj i).π) ≫ f i = v ≫ f j) :
    x ≫ quotientSliceDescentTransport D e v h =
      quotientSliceDescentTransport D (x ≫ e) (x ≫ v) (by simpa using x ≫= h) := by
  have h1 := quotientSliceDescentTransport_of_hom D (e ≫ (D.obj i).π) v h (x ≫ e) x (by simp)
  let d : pullback (D.obj i).π (e ≫ (D.obj i).π) ⟶ pullback (D.obj j).π v :=
    (D.hom (v ≫ f j) (e ≫ (D.obj i).π) v h rfl).u
  let l : X ⟶ pullback (D.obj i).π (e ≫ (D.obj i).π) :=
    pullback.lift e (𝟙 X) (Category.id_comp _).symm
  let l' : X' ⟶ pullback (D.obj i).π (e ≫ (D.obj i).π) := pullback.lift (x ≫ e) x (by simp)
  have h2 : x ≫ l = l' := by
    apply pullback.hom_ext <;> simp [l, l']
  refine Eq.trans ?_ h1
  change x ≫ l ≫ d ≫ pullback.fst (D.obj j).π v = l' ≫ d ≫ pullback.fst (D.obj j).π v
  rw [← h2, Category.assoc]

theorem quotientSliceDescentTransport_self {X : Over S} {i : I}
    (e : X ⟶ (D.obj i).E) :
    quotientSliceDescentTransport D e (e ≫ (D.obj i).π) rfl = e := by
  let d : pullback (D.obj i).π (e ≫ (D.obj i).π) ⟶ pullback (D.obj i).π (e ≫ (D.obj i).π) :=
    (D.hom ((e ≫ (D.obj i).π) ≫ f i) (e ≫ (D.obj i).π) (e ≫ (D.obj i).π) rfl rfl).u
  have hd : d = 𝟙 _ := congrArg QuotientStackHom.u (D.hom_self _ (e ≫ (D.obj i).π) rfl)
  change pullback.lift e (𝟙 X) _ ≫ d ≫ pullback.fst _ _ = e
  rw [hd, Category.id_comp, pullback.lift_fst]

theorem quotientSliceDescentTransport_trans {X : Over S} {i j k : I}
    (e : X ⟶ (D.obj i).E) (v : X ⟶ U j) (w : X ⟶ U k)
    (h : (e ≫ (D.obj i).π) ≫ f i = v ≫ f j) (h' : v ≫ f j = w ≫ f k) :
    quotientSliceDescentTransport D (quotientSliceDescentTransport D e v h) w
        (by rw [quotientSliceDescentTransport_π, h']) =
      quotientSliceDescentTransport D e w (h.trans h') := by
  let dij : pullback (D.obj i).π (e ≫ (D.obj i).π) ⟶ pullback (D.obj j).π v :=
    (D.hom (w ≫ f k) (e ≫ (D.obj i).π) v (h.trans h') h').u
  let djk : pullback (D.obj j).π v ⟶ pullback (D.obj k).π w :=
    (D.hom (w ≫ f k) v w h' rfl).u
  let dik : pullback (D.obj i).π (e ≫ (D.obj i).π) ⟶ pullback (D.obj k).π w :=
    (D.hom (w ≫ f k) (e ≫ (D.obj i).π) w (h.trans h') rfl).u
  have hc : dij ≫ djk = dik := congrArg QuotientStackHom.u
    (D.hom_comp (w ≫ f k) (e ≫ (D.obj i).π) v w (h.trans h') h' rfl)
  have hov : dij ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (D.hom (w ≫ f k) (e ≫ (D.obj i).π) v (h.trans h') h').overT
  have h1 : quotientSliceDescentTransport D e v h =
      pullback.lift e (𝟙 X) (Category.id_comp _).symm ≫ dij ≫ pullback.fst (D.obj j).π v := by
    have : ∀ (q : X ⟶ T) (hq : v ≫ f j = q), quotientSliceDescentTransport D e v h =
        pullback.lift e (𝟙 X) (Category.id_comp _).symm ≫
          (D.hom q (e ≫ (D.obj i).π) v (h.trans hq) hq).u ≫ pullback.fst (D.obj j).π v := by
      rintro _ rfl; rfl
    exact this _ h'
  have h2 := quotientSliceDescentTransport_of_hom D v w h' (quotientSliceDescentTransport D e v h)
    (𝟙 X) (by rw [quotientSliceDescentTransport_π, Category.id_comp])
  simp only [Category.id_comp] at h2
  rw [← h2]
  change _ ≫ djk ≫ pullback.fst _ _ = pullback.lift e (𝟙 X) _ ≫ dik ≫ pullback.fst _ _
  rw [← hc]
  have h3 : pullback.lift (quotientSliceDescentTransport D e v h) (𝟙 X)
      (by rw [quotientSliceDescentTransport_π, Category.id_comp]) =
      pullback.lift e (𝟙 X) (Category.id_comp _).symm ≫ dij := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, h1, Category.assoc]
    · rw [pullback.lift_snd, Category.assoc, hov, pullback.lift_snd]
  rw [h3]; simp only [Category.assoc]

end HodgeAtoms.Stack
