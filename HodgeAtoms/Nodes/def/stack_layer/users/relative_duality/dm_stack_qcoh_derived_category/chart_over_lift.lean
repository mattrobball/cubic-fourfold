module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}

/-- The components of a chart arrow built from components are those components. -/
private theorem chartHom_α_ofComponents {U V : AlgebraicSpaceEtaleObject X P} (φ : U.V ⟶ V.V)
    (α : ∀ (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T),
      (U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app T x))))
    (naturality : _) (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    (EtaleSiteHom.ofComponents φ α naturality).α T x = α T x := by
  apply Iso.ext
  change (Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.ofComponents φ α naturality).iso ⟨T⟩)).hom.app
      (ULift.up (Discrete.mk x)) = (α T x).hom
  rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  rfl

/-- The components of a composite chart arrow. -/
private theorem chartHom_α_comp {U V W : AlgebraicSpaceEtaleObject X P} (f : U ⟶ V) (g : V ⟶ W)
    (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    EtaleSiteHom.α (f ≫ g) T x =
      EtaleSiteHom.α f T x ≪≫ EtaleSiteHom.α g T ((EtaleSiteHom.φ f).hom.app T x) :=
  chartHom_α_ofComponents _ _ _ T x

/-- In the category of algebraic-space charts of `X` with chart property `P`, a morphism of
algebraic spaces `φ : W ⟶ V` lying over `U` (its composite with the space map of `h : V ⟶ U` is
the space map of `w : W ⟶ U`) lifts to a morphism `W ⟶ V` of charts with space map `φ` whose
composite with `h` is `w`. -/
@[blueprint "chart_over_lift"]
theorem chart_overLift {U V W : AlgebraicSpaceEtaleObject X P} (w : W ⟶ U) (h : V ⟶ U)
    (φ : W.V ⟶ V.V) (hφ : φ ≫ EtaleSiteHom.φ h = EtaleSiteHom.φ w) :
    ∃ ℓ : W ⟶ V, EtaleSiteHom.φ ℓ = φ ∧ ℓ ≫ h = w := by
  obtain ⟨wφ, wiso⟩ := w
  change φ ≫ h.φ = wφ at hφ
  subst hφ
  have key : ∀ {T' : Scheme.{u}ᵒᵖ} (a b : V.V.obj.obj T') (p : a = b),
      (V.v.app ⟨T'⟩).toFunctor.map
          (⟨p⟩ : (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk b))) ≫ (h.α T' b).hom =
        (h.α T' a).hom ≫ (U.v.app ⟨T'⟩).toFunctor.map
          (⟨by subst p; rfl⟩ : (ULift.up (Discrete.mk (h.φ.hom.app T' a))) ⟶
            (ULift.up (Discrete.mk (h.φ.hom.app T' b)))) := by
    rintro T' a b rfl
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]
  refine ⟨EtaleSiteHom.ofComponents φ
    (fun T x => EtaleSiteHom.α ⟨φ ≫ h.φ, wiso⟩ T x ≪≫ (h.α T (φ.hom.app T x)).symm)
    (fun {T T'} u x => ?_), rfl, ?_⟩
  · have hw := EtaleSiteHom.α_naturality ⟨φ ≫ h.φ, wiso⟩ u x
    have hh := h.α_naturality u (φ.hom.app T x)
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) hw).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    refine (Iso.eq_inv_comp _).mpr ?_
    refine (cancel_mono ((X.map u.toLoc).toFunctor.map (h.α T (φ.hom.app T x)).hom)).mp ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) hh.symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (key _ _ _).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).trans ?_
    refine congrArg (_ ≫ ·) ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·)
      ((X.map u.toLoc).toFunctor.mapIso (h.α T (φ.hom.app T x))).inv_hom_id).trans ?_
    refine (Category.comp_id _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ _) ?_
    refine Eq.trans ?_ (Functor.map_comp _ _ _)
    rfl
  · refine EtaleSiteHom.ext_α rfl (fun T x => heq_of_eq ?_)
    rw [chartHom_α_comp, chartHom_α_ofComponents]
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))

/-- Two morphisms of algebraic-space charts with the same map of algebraic spaces and the same
composite with a third chart morphism are equal. -/
@[blueprint "chart_hom_eq_of_comp_eq"]
theorem chartHom_eq_of_comp_eq {U V W : AlgebraicSpaceEtaleObject X P} {k k' : W ⟶ V}
    (h : V ⟶ U) (hφ : EtaleSiteHom.φ k = EtaleSiteHom.φ k') (hk : k ≫ h = k' ≫ h) : k = k' := by
  have congr_α : ∀ {f g : W ⟶ U} (_ : f = g) (T : Scheme.{u}ᵒᵖ) (x : W.V.obj.obj T),
      HEq (EtaleSiteHom.α f T x).hom (EtaleSiteHom.α g T x).hom := by
    rintro f _ rfl T x
    rfl
  obtain ⟨φ, i⟩ := k
  obtain ⟨φ', i'⟩ := k'
  change φ = φ' at hφ
  subst hφ
  refine EtaleSiteHom.ext_α rfl fun T x => heq_of_eq ?_
  have h₁ := congr_α hk T x
  rw [chartHom_α_comp, chartHom_α_comp] at h₁
  exact (cancel_mono (EtaleSiteHom.α h T (φ.hom.app T x)).hom).1 (eq_of_heq h₁)

end HodgeAtoms.Stack
