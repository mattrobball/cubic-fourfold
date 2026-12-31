module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cartesian_chart

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

set_option quotPrecheck false in
/-- The restriction of the total space of a family of curves to a chart of its base. -/
local notation "Chart(" A "," f ")" =>
  pullback (Over.hom (MarkedCurveFamily.space A)).hom (yoneda.map f)

/-- The map between two fibre products induced by a cartesian square and compatible maps to
the base is an isomorphism. -/
theorem pullback_lift_isIso_of_isPullback {T T' V : Scheme.{u}} (t : T ⟶ T') (v : V ⟶ T)
    (v' : V ⟶ T') (hv : v ≫ t = v') {X X' : SchemePresheaf.{u}} {θ : X ⟶ X'}
    {π : X ⟶ yoneda.obj T} {π' : X' ⟶ yoneda.obj T'}
    (h : IsPullback θ π π' (yoneda.map t)) :
    IsIso (pullback.lift (pullback.fst π (yoneda.map v) ≫ θ) (pullback.snd π (yoneda.map v))
      (calc (pullback.fst π (yoneda.map v) ≫ θ) ≫ π' =
            pullback.fst π (yoneda.map v) ≫ (π ≫ yoneda.map t) := by
              rw [Category.assoc, h.w]
        _ = (pullback.snd π (yoneda.map v) ≫ yoneda.map v) ≫ yoneda.map t := by
              rw [← Category.assoc, pullback.condition]
        _ = pullback.snd π (yoneda.map v) ≫ yoneda.map v' := by
              rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hv]) :
      pullback π (yoneda.map v) ⟶ pullback π' (yoneda.map v')) := by
  have hw : (pullback.fst π (yoneda.map v) ≫ θ) ≫ π' =
      pullback.snd π (yoneda.map v) ≫ yoneda.map v' :=
    calc (pullback.fst π (yoneda.map v) ≫ θ) ≫ π' =
          pullback.fst π (yoneda.map v) ≫ (π ≫ yoneda.map t) := by
            rw [Category.assoc, h.w]
      _ = (pullback.snd π (yoneda.map v) ≫ yoneda.map v) ≫ yoneda.map t := by
            rw [← Category.assoc, pullback.condition]
      _ = pullback.snd π (yoneda.map v) ≫ yoneda.map v' := by
            rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hv]
  show IsIso (pullback.lift (pullback.fst π (yoneda.map v) ≫ θ)
    (pullback.snd π (yoneda.map v)) hw : pullback π (yoneda.map v) ⟶ pullback π' (yoneda.map v'))
  set ψ := pullback.lift (pullback.fst π (yoneda.map v) ≫ θ)
    (pullback.snd π (yoneda.map v)) hw with hψdef
  have hcomp : IsPullback (pullback.fst π (yoneda.map v) ≫ θ)
      (pullback.snd π (yoneda.map v)) π' (yoneda.map v') := by
    have hc := (IsPullback.of_hasPullback π (yoneda.map v)).paste_horiz h
    rw [← CategoryTheory.Functor.map_comp, hv] at hc
    exact hc
  have hψ : IsPullback ψ (pullback.snd π (yoneda.map v))
      (pullback.snd π' (yoneda.map v')) (𝟙 (yoneda.obj V)) := by
    have e : ψ ≫ pullback.snd π' (yoneda.map v') =
        pullback.snd π (yoneda.map v) ≫ 𝟙 (yoneda.obj V) := by
      rw [hψdef, pullback.lift_snd, Category.comp_id]
    have hiff := (IsPullback.of_hasPullback π' (yoneda.map v')).paste_horiz_iff e
    apply hiff.mp
    rw [hψdef, pullback.lift_fst, Category.id_comp]
    exact hcomp
  have h1 := IsPullback.isoIsPullback_inv_fst _ _
    (IsPullback.of_hasPullback (pullback.snd π' (yoneda.map v')) (𝟙 (yoneda.obj V))) hψ
  rw [← h1]
  infer_instance

/-- Over a scheme where two glued families and their two pieces all have scheme charts, a map
cartesian on the two pieces and compatible with the node marks and the piece inclusions is an
isomorphism on the glued total spaces, compatibly with the marks and the piece inclusions. -/
theorem chart_theta_isIso {T T' V : Scheme.{u}} (t : T ⟶ T') (v : V ⟶ T) (v' : V ⟶ T')
    (hv : v ≫ t = v') {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {A₁ : MarkedCurveFamily T n₁} {A₂ : MarkedCurveFamily T n₂} {A : MarkedCurveFamily T k}
    {A₁' : MarkedCurveFamily T' n₁} {A₂' : MarkedCurveFamily T' n₂} {A' : MarkedCurveFamily T' k}
    {ι₁ : A₁.space.left.obj ⟶ A.space.left.obj} {ι₂ : A₂.space.left.obj ⟶ A.space.left.obj}
    {ι₁' : A₁'.space.left.obj ⟶ A'.space.left.obj} {ι₂' : A₂'.space.left.obj ⟶ A'.space.left.obj}
    {θ₁ : A₁.space.left.obj ⟶ A₁'.space.left.obj} {θ₂ : A₂.space.left.obj ⟶ A₂'.space.left.obj}
    {θ : A.space.left.obj ⟶ A'.space.left.obj}
    (h₁ : IsPullback θ₁ A₁.space.hom.hom A₁'.space.hom.hom (yoneda.map t))
    (h₂ : IsPullback θ₂ A₂.space.hom.hom A₂'.space.hom.hom (yoneda.map t))
    (m₁ : (A₁.marking i₁).hom ≫ θ₁ = yoneda.map t ≫ (A₁'.marking i₁).hom)
    (m₂ : (A₂.marking i₂).hom ≫ θ₂ = yoneda.map t ≫ (A₂'.marking i₂).hom)
    (hθ : θ ≫ A'.space.hom.hom = A.space.hom.hom ≫ yoneda.map t)
    (hl : ι₁ ≫ θ = θ₁ ≫ ι₁') (hr : ι₂ ≫ θ = θ₂ ≫ ι₂')
    (P₁ᵥ : PointedPrestableFamily V n₁) (P₂ᵥ : PointedPrestableFamily V n₂)
    (Pᵥ : PointedPrestableFamily V k)
    (P₁'ᵥ : PointedPrestableFamily V n₁) (P₂'ᵥ : PointedPrestableFamily V n₂)
    (P'ᵥ : PointedPrestableFamily V k)
    (c₁ᵥ : Chart(A₁, v) ≅ yoneda.obj P₁ᵥ.total) (c₂ᵥ : Chart(A₂, v) ≅ yoneda.obj P₂ᵥ.total)
    (cᵥ : Chart(A, v) ≅ yoneda.obj Pᵥ.total)
    (c₁'ᵥ : Chart(A₁', v') ≅ yoneda.obj P₁'ᵥ.total)
    (c₂'ᵥ : Chart(A₂', v') ≅ yoneda.obj P₂'ᵥ.total)
    (c'ᵥ : Chart(A', v') ≅ yoneda.obj P'ᵥ.total)
    (hc₁ᵥ : IsCurveChart A₁ v P₁ᵥ c₁ᵥ) (hc₂ᵥ : IsCurveChart A₂ v P₂ᵥ c₂ᵥ)
    (hcᵥ : IsCurveChart A v Pᵥ cᵥ)
    (hc₁'ᵥ : IsCurveChart A₁' v' P₁'ᵥ c₁'ᵥ) (hc₂'ᵥ : IsCurveChart A₂' v' P₂'ᵥ c₂'ᵥ)
    (hc'ᵥ : IsCurveChart A' v' P'ᵥ c'ᵥ)
    (ã₁ : P₁ᵥ.total ⟶ Pᵥ.total) (ã₂ : P₂ᵥ.total ⟶ Pᵥ.total)
    (ã₁' : P₁'ᵥ.total ⟶ P'ᵥ.total) (ã₂' : P₂'ᵥ.total ⟶ P'ᵥ.total)
    (hpoᵥ : IsPushout (P₁ᵥ.marking i₁) (P₂ᵥ.marking i₂) ã₁ ã₂)
    (hpo'ᵥ : IsPushout (P₁'ᵥ.marking i₁) (P₂'ᵥ.marking i₂) ã₁' ã₂')
    (hover₁ : ã₁ ≫ Pᵥ.toBase = P₁ᵥ.toBase) (hover₂ : ã₂ ≫ Pᵥ.toBase = P₂ᵥ.toBase)
    (hover₁' : ã₁' ≫ P'ᵥ.toBase = P₁'ᵥ.toBase) (hover₂' : ã₂' ≫ P'ᵥ.toBase = P₂'ᵥ.toBase)
    (hcompat₁ : c₁ᵥ.hom ≫ yoneda.map ã₁ ≫ cᵥ.inv ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ ι₁)
    (hcompat₂ : c₂ᵥ.hom ≫ yoneda.map ã₂ ≫ cᵥ.inv ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ ι₂)
    (hcompat₁' : c₁'ᵥ.hom ≫ yoneda.map ã₁' ≫ c'ᵥ.inv ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ ι₁')
    (hcompat₂' : c₂'ᵥ.hom ≫ yoneda.map ã₂' ≫ c'ᵥ.inv ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ ι₂') :
    ∃ (eθ₁ : P₁ᵥ.total ≅ P₁'ᵥ.total) (eθ₂ : P₂ᵥ.total ≅ P₂'ᵥ.total) (eθ : Pᵥ.total ≅ P'ᵥ.total)
      (θchart : Chart(A, v) ⟶ Chart(A', v')),
      P₁ᵥ.marking i₁ ≫ eθ₁.hom = P₁'ᵥ.marking i₁ ∧
      P₂ᵥ.marking i₂ ≫ eθ₂.hom = P₂'ᵥ.marking i₂ ∧
      ã₁ ≫ eθ.hom = eθ₁.hom ≫ ã₁' ∧
      ã₂ ≫ eθ.hom = eθ₂.hom ≫ ã₂' ∧
      eθ₁.hom ≫ P₁'ᵥ.toBase = P₁ᵥ.toBase ∧
      eθ₂.hom ≫ P₂'ᵥ.toBase = P₂ᵥ.toBase ∧
      eθ.hom ≫ P'ᵥ.toBase = Pᵥ.toBase ∧
      θchart ≫ pullback.fst _ _ = pullback.fst _ _ ≫ θ ∧
      θchart ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      yoneda.map eθ.hom = cᵥ.inv ≫ θchart ≫ c'ᵥ.hom := by
  have ht₁ᵥ : yoneda.map P₁ᵥ.toBase = c₁ᵥ.inv ≫ pullback.snd _ _ := by
    rw [← hc₁ᵥ.toBase, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have ht₂ᵥ : yoneda.map P₂ᵥ.toBase = c₂ᵥ.inv ≫ pullback.snd _ _ := by
    rw [← hc₂ᵥ.toBase, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have htᵥ : yoneda.map Pᵥ.toBase = cᵥ.inv ≫ pullback.snd _ _ := by
    rw [← hcᵥ.toBase, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have ht₁'ᵥ : yoneda.map P₁'ᵥ.toBase = c₁'ᵥ.inv ≫ pullback.snd _ _ := by
    rw [← hc₁'ᵥ.toBase, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have ht₂'ᵥ : yoneda.map P₂'ᵥ.toBase = c₂'ᵥ.inv ≫ pullback.snd _ _ := by
    rw [← hc₂'ᵥ.toBase, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have ht'ᵥ : yoneda.map P'ᵥ.toBase = c'ᵥ.inv ≫ pullback.snd _ _ := by
    rw [← hc'ᵥ.toBase, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  -- The first piece over V.
  have hw₁ : (pullback.fst A₁.space.hom.hom (yoneda.map v) ≫ θ₁) ≫ A₁'.space.hom.hom =
      pullback.snd A₁.space.hom.hom (yoneda.map v) ≫ yoneda.map v' :=
    calc (pullback.fst A₁.space.hom.hom (yoneda.map v) ≫ θ₁) ≫ A₁'.space.hom.hom =
          pullback.fst A₁.space.hom.hom (yoneda.map v) ≫
            (A₁.space.hom.hom ≫ yoneda.map t) := by
            rw [Category.assoc, h₁.w]
      _ = (pullback.snd A₁.space.hom.hom (yoneda.map v) ≫ yoneda.map v) ≫ yoneda.map t := by
            rw [← Category.assoc, pullback.condition]
      _ = pullback.snd A₁.space.hom.hom (yoneda.map v) ≫ yoneda.map v' := by
            rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hv]
  let θ₁chart := pullback.lift (pullback.fst A₁.space.hom.hom (yoneda.map v) ≫ θ₁)
    (pullback.snd A₁.space.hom.hom (yoneda.map v)) hw₁
  have hθ₁chartfst : θ₁chart ≫ pullback.fst _ _ = pullback.fst _ _ ≫ θ₁ :=
    pullback.lift_fst _ _ _
  have hθ₁chartsnd : θ₁chart ≫ pullback.snd _ _ = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  let θ₁ᵥ : P₁ᵥ.total ⟶ P₁'ᵥ.total := yonedaEquiv (c₁ᵥ.inv ≫ θ₁chart ≫ c₁'ᵥ.hom)
  have hθ₁ᵥmap : yoneda.map θ₁ᵥ = c₁ᵥ.inv ≫ θ₁chart ≫ c₁'ᵥ.hom := by
    apply yonedaEquiv.injective
    show yonedaEquiv (yoneda.map θ₁ᵥ) = θ₁ᵥ
    simp only [yonedaEquiv_apply, CategoryTheory.yoneda_map_app, TypeCat.ofHom_apply,
      Category.id_comp]
  haveI : IsIso θ₁chart := pullback_lift_isIso_of_isPullback t v v' hv h₁
  haveI : IsIso (yoneda.map θ₁ᵥ) := by rw [hθ₁ᵥmap]; infer_instance
  haveI : IsIso θ₁ᵥ := CategoryTheory.Yoneda.fullyFaithful.isIso_of_isIso_map θ₁ᵥ
  let eθ₁ : P₁ᵥ.total ≅ P₁'ᵥ.total :=
    ⟨θ₁ᵥ, inv θ₁ᵥ, IsIso.hom_inv_id θ₁ᵥ, IsIso.inv_hom_id θ₁ᵥ⟩
  have hθ₁ᵥmap' : yoneda.map eθ₁.hom = c₁ᵥ.inv ≫ θ₁chart ≫ c₁'ᵥ.hom := hθ₁ᵥmap
  have hmark₁ : P₁ᵥ.marking i₁ ≫ eθ₁.hom = P₁'ᵥ.marking i₁ := by
    apply CategoryTheory.Yoneda.fullyFaithful.map_injective
    apply (cancel_mono c₁'ᵥ.inv).mp
    apply pullback.hom_ext
    · calc (yoneda.map (P₁ᵥ.marking i₁ ≫ eθ₁.hom) ≫ c₁'ᵥ.inv) ≫ pullback.fst _ _
          = (yoneda.map (P₁ᵥ.marking i₁) ≫ c₁ᵥ.inv ≫ pullback.fst _ _) ≫ θ₁ := by
            simp only [CategoryTheory.Functor.map_comp, hθ₁ᵥmap', Category.assoc,
              Iso.hom_inv_id_assoc, Category.id_comp, hθ₁chartfst]
        _ = (yoneda.map v ≫ (A₁.marking i₁).hom) ≫ θ₁ :=
            congrArg (· ≫ θ₁) (hc₁ᵥ.marking i₁)
        _ = yoneda.map v ≫ ((A₁.marking i₁).hom ≫ θ₁) := by simp only [Category.assoc]
        _ = yoneda.map v ≫ (yoneda.map t ≫ (A₁'.marking i₁).hom) := by rw [m₁]
        _ = yoneda.map v' ≫ (A₁'.marking i₁).hom := by
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hv]
        _ = (yoneda.map (P₁'ᵥ.marking i₁) ≫ c₁'ᵥ.inv) ≫ pullback.fst _ _ :=
            (hc₁'ᵥ.marking i₁).symm
    · calc (yoneda.map (P₁ᵥ.marking i₁ ≫ eθ₁.hom) ≫ c₁'ᵥ.inv) ≫ pullback.snd _ _
          = yoneda.map (P₁ᵥ.marking i₁) ≫ c₁ᵥ.inv ≫ pullback.snd _ _ := by
            simp only [CategoryTheory.Functor.map_comp, hθ₁ᵥmap', Category.assoc,
              Iso.hom_inv_id_assoc, Category.id_comp, hθ₁chartsnd]
        _ = yoneda.map (P₁ᵥ.marking i₁ ≫ P₁ᵥ.toBase) := by
            rw [← ht₁ᵥ]; exact (CategoryTheory.Functor.map_comp yoneda _ _).symm
        _ = 𝟙 (yoneda.obj V) := by
            rw [P₁ᵥ.marking_comp_toBase, CategoryTheory.Functor.map_id]
        _ = yoneda.map (P₁'ᵥ.marking i₁ ≫ P₁'ᵥ.toBase) := by
            rw [P₁'ᵥ.marking_comp_toBase, CategoryTheory.Functor.map_id]
        _ = yoneda.map (P₁'ᵥ.marking i₁) ≫ c₁'ᵥ.inv ≫ pullback.snd _ _ := by
            rw [CategoryTheory.Functor.map_comp, ht₁'ᵥ]
  have hoverθ₁ : eθ₁.hom ≫ P₁'ᵥ.toBase = P₁ᵥ.toBase := by
    apply CategoryTheory.Yoneda.fullyFaithful.map_injective
    calc yoneda.map (eθ₁.hom ≫ P₁'ᵥ.toBase) = c₁ᵥ.inv ≫ pullback.snd _ _ := by
          rw [CategoryTheory.Functor.map_comp, hθ₁ᵥmap']
          simp only [Category.assoc, hc₁'ᵥ.toBase, hθ₁chartsnd]
      _ = yoneda.map P₁ᵥ.toBase := ht₁ᵥ.symm
  -- The second piece over V.
  have hw₂ : (pullback.fst A₂.space.hom.hom (yoneda.map v) ≫ θ₂) ≫ A₂'.space.hom.hom =
      pullback.snd A₂.space.hom.hom (yoneda.map v) ≫ yoneda.map v' :=
    calc (pullback.fst A₂.space.hom.hom (yoneda.map v) ≫ θ₂) ≫ A₂'.space.hom.hom =
          pullback.fst A₂.space.hom.hom (yoneda.map v) ≫
            (A₂.space.hom.hom ≫ yoneda.map t) := by
            rw [Category.assoc, h₂.w]
      _ = (pullback.snd A₂.space.hom.hom (yoneda.map v) ≫ yoneda.map v) ≫ yoneda.map t := by
            rw [← Category.assoc, pullback.condition]
      _ = pullback.snd A₂.space.hom.hom (yoneda.map v) ≫ yoneda.map v' := by
            rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hv]
  let θ₂chart := pullback.lift (pullback.fst A₂.space.hom.hom (yoneda.map v) ≫ θ₂)
    (pullback.snd A₂.space.hom.hom (yoneda.map v)) hw₂
  have hθ₂chartfst : θ₂chart ≫ pullback.fst _ _ = pullback.fst _ _ ≫ θ₂ :=
    pullback.lift_fst _ _ _
  have hθ₂chartsnd : θ₂chart ≫ pullback.snd _ _ = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  let θ₂ᵥ : P₂ᵥ.total ⟶ P₂'ᵥ.total := yonedaEquiv (c₂ᵥ.inv ≫ θ₂chart ≫ c₂'ᵥ.hom)
  have hθ₂ᵥmap : yoneda.map θ₂ᵥ = c₂ᵥ.inv ≫ θ₂chart ≫ c₂'ᵥ.hom := by
    apply yonedaEquiv.injective
    show yonedaEquiv (yoneda.map θ₂ᵥ) = θ₂ᵥ
    simp only [yonedaEquiv_apply, CategoryTheory.yoneda_map_app, TypeCat.ofHom_apply,
      Category.id_comp]
  haveI : IsIso θ₂chart := pullback_lift_isIso_of_isPullback t v v' hv h₂
  haveI : IsIso (yoneda.map θ₂ᵥ) := by rw [hθ₂ᵥmap]; infer_instance
  haveI : IsIso θ₂ᵥ := CategoryTheory.Yoneda.fullyFaithful.isIso_of_isIso_map θ₂ᵥ
  let eθ₂ : P₂ᵥ.total ≅ P₂'ᵥ.total :=
    ⟨θ₂ᵥ, inv θ₂ᵥ, IsIso.hom_inv_id θ₂ᵥ, IsIso.inv_hom_id θ₂ᵥ⟩
  have hθ₂ᵥmap' : yoneda.map eθ₂.hom = c₂ᵥ.inv ≫ θ₂chart ≫ c₂'ᵥ.hom := hθ₂ᵥmap
  have hmark₂ : P₂ᵥ.marking i₂ ≫ eθ₂.hom = P₂'ᵥ.marking i₂ := by
    apply CategoryTheory.Yoneda.fullyFaithful.map_injective
    apply (cancel_mono c₂'ᵥ.inv).mp
    apply pullback.hom_ext
    · calc (yoneda.map (P₂ᵥ.marking i₂ ≫ eθ₂.hom) ≫ c₂'ᵥ.inv) ≫ pullback.fst _ _
          = (yoneda.map (P₂ᵥ.marking i₂) ≫ c₂ᵥ.inv ≫ pullback.fst _ _) ≫ θ₂ := by
            simp only [CategoryTheory.Functor.map_comp, hθ₂ᵥmap', Category.assoc,
              Iso.hom_inv_id_assoc, Category.id_comp, hθ₂chartfst]
        _ = (yoneda.map v ≫ (A₂.marking i₂).hom) ≫ θ₂ :=
            congrArg (· ≫ θ₂) (hc₂ᵥ.marking i₂)
        _ = yoneda.map v ≫ ((A₂.marking i₂).hom ≫ θ₂) := by simp only [Category.assoc]
        _ = yoneda.map v ≫ (yoneda.map t ≫ (A₂'.marking i₂).hom) := by rw [m₂]
        _ = yoneda.map v' ≫ (A₂'.marking i₂).hom := by
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hv]
        _ = (yoneda.map (P₂'ᵥ.marking i₂) ≫ c₂'ᵥ.inv) ≫ pullback.fst _ _ :=
            (hc₂'ᵥ.marking i₂).symm
    · calc (yoneda.map (P₂ᵥ.marking i₂ ≫ eθ₂.hom) ≫ c₂'ᵥ.inv) ≫ pullback.snd _ _
          = yoneda.map (P₂ᵥ.marking i₂) ≫ c₂ᵥ.inv ≫ pullback.snd _ _ := by
            simp only [CategoryTheory.Functor.map_comp, hθ₂ᵥmap', Category.assoc,
              Iso.hom_inv_id_assoc, Category.id_comp, hθ₂chartsnd]
        _ = yoneda.map (P₂ᵥ.marking i₂ ≫ P₂ᵥ.toBase) := by
            rw [← ht₂ᵥ]; exact (CategoryTheory.Functor.map_comp yoneda _ _).symm
        _ = 𝟙 (yoneda.obj V) := by
            rw [P₂ᵥ.marking_comp_toBase, CategoryTheory.Functor.map_id]
        _ = yoneda.map (P₂'ᵥ.marking i₂ ≫ P₂'ᵥ.toBase) := by
            rw [P₂'ᵥ.marking_comp_toBase, CategoryTheory.Functor.map_id]
        _ = yoneda.map (P₂'ᵥ.marking i₂) ≫ c₂'ᵥ.inv ≫ pullback.snd _ _ := by
            rw [CategoryTheory.Functor.map_comp, ht₂'ᵥ]
  have hoverθ₂ : eθ₂.hom ≫ P₂'ᵥ.toBase = P₂ᵥ.toBase := by
    apply CategoryTheory.Yoneda.fullyFaithful.map_injective
    calc yoneda.map (eθ₂.hom ≫ P₂'ᵥ.toBase) = c₂ᵥ.inv ≫ pullback.snd _ _ := by
          rw [CategoryTheory.Functor.map_comp, hθ₂ᵥmap']
          simp only [Category.assoc, hc₂'ᵥ.toBase, hθ₂chartsnd]
      _ = yoneda.map P₂ᵥ.toBase := ht₂ᵥ.symm
  -- The glued family over V.
  have hw : (pullback.fst A.space.hom.hom (yoneda.map v) ≫ θ) ≫ A'.space.hom.hom =
      pullback.snd A.space.hom.hom (yoneda.map v) ≫ yoneda.map v' :=
    calc (pullback.fst A.space.hom.hom (yoneda.map v) ≫ θ) ≫ A'.space.hom.hom =
          pullback.fst A.space.hom.hom (yoneda.map v) ≫
            (A.space.hom.hom ≫ yoneda.map t) := by
            rw [Category.assoc, hθ]
      _ = (pullback.snd A.space.hom.hom (yoneda.map v) ≫ yoneda.map v) ≫ yoneda.map t := by
            rw [← Category.assoc, pullback.condition]
      _ = pullback.snd A.space.hom.hom (yoneda.map v) ≫ yoneda.map v' := by
            rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hv]
  let θchart := pullback.lift (pullback.fst A.space.hom.hom (yoneda.map v) ≫ θ)
    (pullback.snd A.space.hom.hom (yoneda.map v)) hw
  have hθchartfst : θchart ≫ pullback.fst _ _ = pullback.fst _ _ ≫ θ :=
    pullback.lift_fst _ _ _
  have hθchartsnd : θchart ≫ pullback.snd _ _ = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  let θᵥ : Pᵥ.total ⟶ P'ᵥ.total := yonedaEquiv (cᵥ.inv ≫ θchart ≫ c'ᵥ.hom)
  have hθᵥmap : yoneda.map θᵥ = cᵥ.inv ≫ θchart ≫ c'ᵥ.hom := by
    apply yonedaEquiv.injective
    show yonedaEquiv (yoneda.map θᵥ) = θᵥ
    simp only [yonedaEquiv_apply, CategoryTheory.yoneda_map_app, TypeCat.ofHom_apply,
      Category.id_comp]
  have hoverθ : θᵥ ≫ P'ᵥ.toBase = Pᵥ.toBase := by
    apply CategoryTheory.Yoneda.fullyFaithful.map_injective
    calc yoneda.map (θᵥ ≫ P'ᵥ.toBase) = cᵥ.inv ≫ pullback.snd _ _ := by
          rw [CategoryTheory.Functor.map_comp, hθᵥmap]
          simp only [Category.assoc, hc'ᵥ.toBase, hθchartsnd]
      _ = yoneda.map Pᵥ.toBase := htᵥ.symm
  have hcompatθ₁ : ã₁ ≫ θᵥ = eθ₁.hom ≫ ã₁' := by
    apply CategoryTheory.Yoneda.fullyFaithful.map_injective
    apply (cancel_epi c₁ᵥ.hom).mp
    apply (cancel_mono c'ᵥ.inv).mp
    apply pullback.hom_ext
    · calc ((c₁ᵥ.hom ≫ yoneda.map (ã₁ ≫ θᵥ)) ≫ c'ᵥ.inv) ≫ pullback.fst _ _
          = (c₁ᵥ.hom ≫ yoneda.map ã₁ ≫ cᵥ.inv ≫ pullback.fst _ _) ≫ θ := by
            simp only [CategoryTheory.Functor.map_comp, hθᵥmap, Category.assoc,
              Iso.hom_inv_id_assoc, Category.id_comp, hθchartfst]
        _ = (pullback.fst _ _ ≫ ι₁) ≫ θ := by rw [hcompat₁]
        _ = pullback.fst _ _ ≫ θ₁ ≫ ι₁' := by
            rw [Category.assoc, hl]
        _ = (c₁ᵥ.hom ≫ yoneda.map (eθ₁.hom ≫ ã₁') ≫ c'ᵥ.inv) ≫ pullback.fst _ _ := by
            simp only [CategoryTheory.Functor.map_comp, hθ₁ᵥmap', Category.assoc,
              Iso.hom_inv_id_assoc, Category.id_comp, hcompat₁']
            rw [← Category.assoc (θ₁chart) (pullback.fst _ _) ι₁', hθ₁chartfst,
              Category.assoc]
    · calc ((c₁ᵥ.hom ≫ yoneda.map (ã₁ ≫ θᵥ)) ≫ c'ᵥ.inv) ≫ pullback.snd _ _
          = c₁ᵥ.hom ≫ yoneda.map ã₁ ≫ cᵥ.inv ≫ pullback.snd _ _ := by
            simp only [CategoryTheory.Functor.map_comp, hθᵥmap, Category.assoc,
              Iso.hom_inv_id_assoc, Category.id_comp, hθchartsnd]
        _ = c₁ᵥ.hom ≫ yoneda.map (ã₁ ≫ Pᵥ.toBase) := by
            rw [← htᵥ, ← CategoryTheory.Functor.map_comp]
        _ = c₁ᵥ.hom ≫ yoneda.map P₁ᵥ.toBase := by rw [hover₁]
        _ = pullback.snd _ _ := hc₁ᵥ.toBase
        _ = (c₁ᵥ.hom ≫ yoneda.map (eθ₁.hom ≫ ã₁') ≫ c'ᵥ.inv) ≫ pullback.snd _ _ := by
            simp only [CategoryTheory.Functor.map_comp, hθ₁ᵥmap', Category.assoc,
              Iso.hom_inv_id_assoc, Category.id_comp, ← ht'ᵥ]
            simp only [← CategoryTheory.Functor.map_comp, hover₁', hc₁'ᵥ.toBase, hθ₁chartsnd]
  have hcompatθ₂ : ã₂ ≫ θᵥ = eθ₂.hom ≫ ã₂' := by
    apply CategoryTheory.Yoneda.fullyFaithful.map_injective
    apply (cancel_epi c₂ᵥ.hom).mp
    apply (cancel_mono c'ᵥ.inv).mp
    apply pullback.hom_ext
    · calc ((c₂ᵥ.hom ≫ yoneda.map (ã₂ ≫ θᵥ)) ≫ c'ᵥ.inv) ≫ pullback.fst _ _
          = (c₂ᵥ.hom ≫ yoneda.map ã₂ ≫ cᵥ.inv ≫ pullback.fst _ _) ≫ θ := by
            simp only [CategoryTheory.Functor.map_comp, hθᵥmap, Category.assoc,
              Iso.hom_inv_id_assoc, Category.id_comp, hθchartfst]
        _ = (pullback.fst _ _ ≫ ι₂) ≫ θ := by rw [hcompat₂]
        _ = pullback.fst _ _ ≫ θ₂ ≫ ι₂' := by
            rw [Category.assoc, hr]
        _ = (c₂ᵥ.hom ≫ yoneda.map (eθ₂.hom ≫ ã₂') ≫ c'ᵥ.inv) ≫ pullback.fst _ _ := by
            simp only [CategoryTheory.Functor.map_comp, hθ₂ᵥmap', Category.assoc,
              Iso.hom_inv_id_assoc, Category.id_comp, hcompat₂']
            rw [← Category.assoc (θ₂chart) (pullback.fst _ _) ι₂', hθ₂chartfst,
              Category.assoc]
    · calc ((c₂ᵥ.hom ≫ yoneda.map (ã₂ ≫ θᵥ)) ≫ c'ᵥ.inv) ≫ pullback.snd _ _
          = c₂ᵥ.hom ≫ yoneda.map ã₂ ≫ cᵥ.inv ≫ pullback.snd _ _ := by
            simp only [CategoryTheory.Functor.map_comp, hθᵥmap, Category.assoc,
              Iso.hom_inv_id_assoc, Category.id_comp, hθchartsnd]
        _ = c₂ᵥ.hom ≫ yoneda.map (ã₂ ≫ Pᵥ.toBase) := by
            rw [← htᵥ, ← CategoryTheory.Functor.map_comp]
        _ = c₂ᵥ.hom ≫ yoneda.map P₂ᵥ.toBase := by rw [hover₂]
        _ = pullback.snd _ _ := hc₂ᵥ.toBase
        _ = (c₂ᵥ.hom ≫ yoneda.map (eθ₂.hom ≫ ã₂') ≫ c'ᵥ.inv) ≫ pullback.snd _ _ := by
            simp only [CategoryTheory.Functor.map_comp, hθ₂ᵥmap', Category.assoc,
              Iso.hom_inv_id_assoc, Category.id_comp, ← ht'ᵥ]
            simp only [← CategoryTheory.Functor.map_comp, hover₂', hc₂'ᵥ.toBase, hθ₂chartsnd]
  have hcompatdesc : P₁'ᵥ.marking i₁ ≫ (eθ₁.inv ≫ ã₁) =
      P₂'ᵥ.marking i₂ ≫ (eθ₂.inv ≫ ã₂) := by
    calc P₁'ᵥ.marking i₁ ≫ (eθ₁.inv ≫ ã₁) = P₁ᵥ.marking i₁ ≫ ã₁ := by
          rw [← hmark₁]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = P₂ᵥ.marking i₂ ≫ ã₂ := hpoᵥ.w
      _ = P₂'ᵥ.marking i₂ ≫ (eθ₂.inv ≫ ã₂) := by
          rw [← hmark₂]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
  let θᵥinv := hpo'ᵥ.desc (eθ₁.inv ≫ ã₁) (eθ₂.inv ≫ ã₂) hcompatdesc
  have hhom_inv : θᵥ ≫ θᵥinv = 𝟙 Pᵥ.total := by
    apply hpoᵥ.hom_ext
    · calc ã₁ ≫ (θᵥ ≫ θᵥinv) = eθ₁.hom ≫ (eθ₁.inv ≫ ã₁) := by
            rw [← Category.assoc, hcompatθ₁, Category.assoc,
              hpo'ᵥ.inl_desc (eθ₁.inv ≫ ã₁) (eθ₂.inv ≫ ã₂) hcompatdesc]
        _ = ã₁ := by
            rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        _ = ã₁ ≫ 𝟙 Pᵥ.total := (Category.comp_id _).symm
    · calc ã₂ ≫ (θᵥ ≫ θᵥinv) = eθ₂.hom ≫ (eθ₂.inv ≫ ã₂) := by
            rw [← Category.assoc, hcompatθ₂, Category.assoc,
              hpo'ᵥ.inr_desc (eθ₁.inv ≫ ã₁) (eθ₂.inv ≫ ã₂) hcompatdesc]
        _ = ã₂ := by
            rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        _ = ã₂ ≫ 𝟙 Pᵥ.total := (Category.comp_id _).symm
  have hinv_hom : θᵥinv ≫ θᵥ = 𝟙 P'ᵥ.total := by
    apply hpo'ᵥ.hom_ext
    · calc ã₁' ≫ (θᵥinv ≫ θᵥ) = eθ₁.inv ≫ (ã₁ ≫ θᵥ) := by
            rw [← Category.assoc,
              hpo'ᵥ.inl_desc (eθ₁.inv ≫ ã₁) (eθ₂.inv ≫ ã₂) hcompatdesc, Category.assoc]
        _ = ã₁' := by
            rw [hcompatθ₁, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        _ = ã₁' ≫ 𝟙 P'ᵥ.total := (Category.comp_id _).symm
    · calc ã₂' ≫ (θᵥinv ≫ θᵥ) = eθ₂.inv ≫ (ã₂ ≫ θᵥ) := by
            rw [← Category.assoc,
              hpo'ᵥ.inr_desc (eθ₁.inv ≫ ã₁) (eθ₂.inv ≫ ã₂) hcompatdesc, Category.assoc]
        _ = ã₂' := by
            rw [hcompatθ₂, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        _ = ã₂' ≫ 𝟙 P'ᵥ.total := (Category.comp_id _).symm
  let eθ : Pᵥ.total ≅ P'ᵥ.total := ⟨θᵥ, θᵥinv, hhom_inv, hinv_hom⟩
  have hθᵥmap' : yoneda.map eθ.hom = cᵥ.inv ≫ θchart ≫ c'ᵥ.hom := hθᵥmap
  refine ⟨eθ₁, eθ₂, eθ, θchart, hmark₁, hmark₂, ?_, ?_, hoverθ₁, hoverθ₂, ?_,
    hθchartfst, hθchartsnd, hθᵥmap'⟩
  · exact hcompatθ₁
  · exact hcompatθ₂
  · exact hoverθ

end HodgeAtoms
