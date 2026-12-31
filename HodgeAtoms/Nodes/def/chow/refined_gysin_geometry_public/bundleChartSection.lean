module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_comp
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_transApp_slice_comparison

/-!
# Sections of a stack bundle from maps to its total space on charts

For a finite locally free module `E` on a stack `X`, an arrow `a : x ⟶ u` of test points and a map
from the scheme of `x` to the total space of `E|_u` over the scheme of `u`, the corresponding section
of `E` at `x`, its restriction along arrows into `x`, and its independence of the chart `u`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

variable {X : StackInGroupoids.{u}}

/-- The section of `E` at a test point `x` given by an arrow `a : x ⟶ u` and a map over the scheme of
`u` from the scheme of `x` to the total space of the bundle `E|_u`. -/
noncomputable def bundleChartSection (E : StackFiniteLocallyFreeModule X)
    {x u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (a : x ⟶ u)
    (φ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (E.pullback u))) :
    (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op x) :=
  ((E.pullbackIso u).inv.app (op (Over.mk a))).hom
    (Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)
      (totalSpaceHomEquiv (E.pullback u) (Over.mk a.base) φ))

private theorem pullbackIso_hom_inv (E : StackFiniteLocallyFreeModule X)
    {x u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (a : x ⟶ u)
    (s : (Scheme.Modules.pullback a.base |>.obj (E.pullback u).obj).val.obj (op ⊤)) :
    ((E.pullbackIso u).hom.app (op (Over.mk a))).hom
      (((E.pullbackIso u).inv.app (op (Over.mk a))).hom s) = s :=
  congrArg (fun k => (k.app (op (Over.mk a))).hom s) (E.pullbackIso u).inv_hom_id

private theorem pullbackIso_inv_hom (E : StackFiniteLocallyFreeModule X)
    {x u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (a : x ⟶ u)
    (s : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op x)) :
    ((E.pullbackIso u).inv.app (op (Over.mk a))).hom
      (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s) = s :=
  congrArg (fun k => (k.app (op (Over.mk a))).hom s) (E.pullbackIso u).hom_inv_id

/-- A map to the total space is determined by the section it gives: `φ` is the map of a section `s` of
`E` exactly when `s` is the section of `φ`. -/
theorem bundleChartSection_eq_iff (E : StackFiniteLocallyFreeModule X)
    {x u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (a : x ⟶ u)
    (φ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (E.pullback u)))
    (s : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op x)) :
    bundleChartSection E a φ = s ↔
      (totalSpaceHomEquiv (E.pullback u) (Over.mk a.base)).symm
        ((Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
          (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s)) = φ := by
  constructor
  · intro h
    subst h
    refine (Equiv.symm_apply_eq _).2 ((Equiv.symm_apply_eq _).2 ?_)
    exact pullbackIso_hom_inv E a _
  · intro h
    subst h
    refine (congrArg ((E.pullbackIso u).inv.app (op (Over.mk a))).hom ?_).trans
      (pullbackIso_inv_hom E a s)
    exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _)

private theorem unitHomEquivTop_totalSpaceHomEquiv_comp {B : Scheme.{u}}
    (F : FiniteLocallyFreeSheaf B) {T' T : Over B} (g : T' ⟶ T)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ B).obj ((totalSpaceScheme B).obj F)) :
    Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback T'.hom).obj F.obj)
        (totalSpaceHomEquiv F T' (g ≫ t)) =
      Scheme.Modules.bigSectionsRestrict F.obj g
        (Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback T.hom).obj F.obj)
          (totalSpaceHomEquiv F T t)) := by
  rw [totalSpaceHomEquiv_comp, Scheme.Modules.bigSectionsRestrict_apply]
  erw [Scheme.Modules.unitHomEquivTop_apply]
  change (((Scheme.Modules.pullbackComp g.left T.hom).hom.app F.obj ≫
      (Scheme.Modules.pullbackCongr (Over.w g)).hom.app F.obj).app ⊤)
    ((((Scheme.Modules.pullback g.left).map (totalSpaceHomEquiv F T t)).app ⊤)
      (((Scheme.Modules.pullbackObjUnitIso g.left).inv.app ⊤) (1 : Γ(T'.left, ⊤)))) = _
  congr 1
  have hn := Scheme.Hom.pullbackSections_naturality g.left (𝟙_ T.left.Modules) ⊤
    (totalSpaceHomEquiv F T t) (1 : Γ(T.left, ⊤))
  rw [← Scheme.Hom.pullbackObjUnitIso_inv_app_one g.left] at hn
  erw [Scheme.Modules.unitHomEquivTop_apply]
  exact hn

/-- The section of a map to the total space restricts along `f` to the section of the composite. -/
theorem map_bundleChartSection (E : StackFiniteLocallyFreeModule X)
    {x' x u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (f : x' ⟶ x) (a : x ⟶ u)
    (φ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (E.pullback u))) :
    (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map f.op
        (bundleChartSection E a φ) =
      bundleChartSection E (f ≫ a)
        ((Over.homMk f.base rfl : Over.mk (f ≫ a).base ⟶ Over.mk a.base) ≫ φ) := by
  let h : Over.mk (f ≫ a) ⟶ Over.mk a := Over.homMk f rfl
  have hnat := congrArg (fun k => k.hom (Scheme.Modules.unitHomEquivTop
      ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)
      (totalSpaceHomEquiv (E.pullback u) (Over.mk a.base) φ)))
    ((E.pullbackIso u).inv.naturality h.op)
  exact hnat.symm.trans (congrArg ((E.pullbackIso u).inv.app (op (Over.mk (f ≫ a)))).hom
    (unitHomEquivTop_totalSpaceHomEquiv_comp (E.pullback u)
      (Over.homMk f.base rfl : Over.mk (f ≫ a).base ⟶ Over.mk a.base) φ).symm)

/-- The transition of a stack bundle along an arrow `f` of test points, as a map of modules. -/
private noncomputable def transMod (E : StackFiniteLocallyFreeModule X)
    {x u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (f : x ⟶ u) :
    (Scheme.Modules.pullback f.base).obj (E.pullback u).obj ⟶ (E.pullback x).obj :=
  eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (E.pullback u)).symm ≫
    (stackFiniteLocallyFree_trans E f).hom.hom

private theorem transMod_comp (E : StackFiniteLocallyFreeModule X)
    {x u' u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (f : x ⟶ u') (g : u' ⟶ u) :
    (Scheme.Modules.pullbackComp f.base g.base).hom.app (E.pullback u).obj ≫ transMod E (f ≫ g) =
      (Scheme.Modules.pullback f.base).map (transMod E g) ≫ transMod E f := by
  have h := congrArg (fun k => k.hom.hom) (stackFiniteLocallyFree_trans_comp E f g)
  have h' : (stackFiniteLocallyFree_trans E (f ≫ g)).hom.hom =
      (((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (E.pullback u)).hom ≫
        ((FiniteLocallyFreeSheaf.pullback f.base).map (stackFiniteLocallyFree_trans E g).hom).hom) ≫
        (stackFiniteLocallyFree_trans E f).hom.hom := h
  rw [FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, FiniteLocallyFreeSheaf.pullback_map_hom] at h'
  have h'' := congrArg (fun k =>
    (Scheme.Modules.pullbackComp f.base g.base).hom.app (E.pullback u).obj ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ g).base (E.pullback u)).symm ≫ k) h'
  dsimp only [transMod]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Iso.hom_inv_id_app_assoc] at h'' ⊢
  exact h''

private theorem transMod_app_top (E : StackFiniteLocallyFreeModule X)
    {x u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (f : x ⟶ u)
    (s : ((Scheme.Modules.pullback f.base).obj (E.pullback u).obj).val.obj (op ⊤)) :
    (transMod E f).val.app (op ⊤) s =
      ((Scheme.Modules.pullbackId x.base).hom.app (E.pullback x).obj).val.app (op ⊤)
        ((E.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))
          ((E.pullbackIso u).inv.app (op (Over.mk f)) s)) := by
  have h := congrArg (fun k => k
    ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (E.pullback u)).symm).val.app (op ⊤) s))
    (stackFiniteLocallyFree_transApp_top_slice E f)
  have hc : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (E.pullback u))).val.app (op ⊤)
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (E.pullback u)).symm).val.app
        (op ⊤) s) = s :=
    congrArg (fun k => (k.val.app (op ⊤)) s)
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (E.pullback u))).inv_hom_id
  exact h.trans (congrArg (fun t =>
    ((Scheme.Modules.pullbackId x.base).hom.app (E.pullback x).obj).val.app (op ⊤)
      ((E.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))
        ((E.pullbackIso u).inv.app (op (Over.mk f)) t))) hc)

/-- The comparison `E|_x` with the pullbacks of `E|_u'` and of `E|_u` along `f : x ⟶ u'` and
`g : u' ⟶ u` agree. -/
private theorem pullbackIso_inv_comp (E : StackFiniteLocallyFreeModule X)
    {x u' u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (f : x ⟶ u') (g : u' ⟶ u)
    (s : ((Scheme.Modules.pullback f.base).obj
      ((Scheme.Modules.pullback g.base).obj (E.pullback u).obj)).val.obj (op ⊤)) :
    (E.pullbackIso u).inv.app (op (Over.mk (f ≫ g)))
        (((Scheme.Modules.pullbackComp f.base g.base).hom.app (E.pullback u).obj).val.app (op ⊤) s) =
      (E.pullbackIso u').inv.app (op (Over.mk f))
        (((Scheme.Modules.pullback f.base).map (transMod E g)).val.app (op ⊤) s) := by
  have h := congrArg (fun k => k.val.app (op ⊤) s) (transMod_comp E f g)
  have h₁ := (transMod_app_top E (f ≫ g) _).symm.trans (h.trans (transMod_app_top E f _))
  have h₂ := congrArg
    (((Scheme.Modules.pullbackId x.base).inv.app (E.pullback x).obj).val.app (op ⊤)) h₁
  have hid : ∀ w, ((Scheme.Modules.pullbackId x.base).inv.app (E.pullback x).obj).val.app (op ⊤)
      (((Scheme.Modules.pullbackId x.base).hom.app (E.pullback x).obj).val.app (op ⊤) w) = w :=
    fun w => congrArg (fun k => (k.val.app (op ⊤)) w)
      ((Scheme.Modules.pullbackId x.base).app (E.pullback x).obj).hom_inv_id
  have h₃ := congrArg ((E.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))).hom
    ((hid _).symm.trans (h₂.trans (hid _)))
  exact (pullbackIso_inv_hom E (𝟙 x) _).symm.trans (h₃.trans (pullbackIso_inv_hom E (𝟙 x) _))

/-- For an arrow `g : u' ⟶ u` of test points, the map from the total space of `E|_u'` to the total
space of `E|_u` over the scheme of `u`. -/
noncomputable def bundleChartTransition (E : StackFiniteLocallyFreeModule X)
    {u' u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (g : u' ⟶ u) :
    (Over.map g.base).obj ((MorphismProperty.Over.forget _ _ u'.base).obj
      ((totalSpaceScheme u'.base).obj (E.pullback u'))) ⟶
      (MorphismProperty.Over.forget _ _ u.base).obj ((totalSpaceScheme u.base).obj (E.pullback u)) :=
  (Over.map g.base).map ((MorphismProperty.Over.forget _ _ u'.base).map
      ((totalSpaceScheme u'.base).map (stackFiniteLocallyFree_trans E g).inv)) ≫
    totalSpacePullbackFst g.base (E.pullback u)

/-- The transition map is the comparison of the two bundles followed by the projection of a pulled-back
total space. -/
theorem bundleChartTransition_eq (E : StackFiniteLocallyFreeModule X)
    {u' u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (g : u' ⟶ u) :
    bundleChartTransition E g = (Over.map g.base).map ((MorphismProperty.Over.forget _ _ u'.base).map
      ((totalSpaceScheme u'.base).map (stackFiniteLocallyFree_trans E g).inv)) ≫
        totalSpacePullbackFst g.base (E.pullback u) := by
  rfl

private theorem totalSpaceHomEquiv_transition (E : StackFiniteLocallyFreeModule X)
    {x u' u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (f : x ⟶ u') (g : u' ⟶ u)
    (φ : Over.mk f.base ⟶ (MorphismProperty.Over.forget _ _ u'.base).obj
      ((totalSpaceScheme u'.base).obj (E.pullback u'))) :
    totalSpaceHomEquiv (E.pullback u) ((Over.map g.base).obj (Over.mk f.base))
        ((Over.map g.base).map φ ≫ bundleChartTransition E g) =
      totalSpaceHomEquiv (E.pullback u') (Over.mk f.base) φ ≫
        (Scheme.Modules.pullback f.base).map ((stackFiniteLocallyFree_trans E g).inv.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (E.pullback u))) ≫
          (Scheme.Modules.pullbackComp f.base g.base).hom.app (E.pullback u).obj := by
  have h₀ : (Over.map g.base).map φ ≫ bundleChartTransition E g =
      (Over.map g.base).map (φ ≫ (MorphismProperty.Over.forget _ _ u'.base).map
        ((totalSpaceScheme u'.base).map (stackFiniteLocallyFree_trans E g).inv)) ≫
        totalSpacePullbackFst g.base (E.pullback u) :=
    ((Over.map g.base).map_comp_assoc φ _ _).symm
  refine (congrArg _ h₀).trans
    ((totalSpaceHomEquiv_map_comp_totalSpacePullbackFst g.base (E.pullback u) _).trans ?_)
  refine (congrArg (· ≫ _) (totalSpaceHomEquiv_comp_map _ _ φ)).trans ?_
  rw [Functor.map_comp, eqToHom_map]
  simp only [Category.assoc]
  rfl

/-- **Independence of the chart.** For `f : x ⟶ u'` and `g : u' ⟶ u`, a map `φ` from the scheme of `x`
to the total space of `E|_u'` gives the same section of `E` as its composite with the map to the
total space of `E|_u`. -/
theorem bundleChartSection_transition (E : StackFiniteLocallyFreeModule X)
    {x u' u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (f : x ⟶ u') (g : u' ⟶ u)
    (φ : Over.mk f.base ⟶ (MorphismProperty.Over.forget _ _ u'.base).obj
      ((totalSpaceScheme u'.base).obj (E.pullback u'))) :
    bundleChartSection E (f ≫ g) ((Over.map g.base).map φ ≫ bundleChartTransition E g) =
      bundleChartSection E f φ := by
  let t := totalSpaceHomEquiv (E.pullback u') (Over.mk f.base) φ
  let ρ := (stackFiniteLocallyFree_trans E g).inv.hom ≫
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (E.pullback u))
  have hρ : ρ ≫ transMod E g = 𝟙 _ := by
    dsimp only [ρ, transMod]
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (fun k => k.hom) (stackFiniteLocallyFree_trans E g).inv_hom_id
  have hs := congrArg (Scheme.Modules.unitHomEquivTop
    ((Scheme.Modules.pullback (f ≫ g).base).obj (E.pullback u).obj))
    (totalSpaceHomEquiv_transition E f g φ)
  refine (congrArg ((E.pullbackIso u).inv.app (op (Over.mk (f ≫ g)))).hom hs).trans ?_
  let s := Scheme.Modules.unitHomEquivTop
    ((Scheme.Modules.pullback f.base).obj (E.pullback u').obj) t
  have hc := Scheme.Modules.unitHomEquivTop_comp
    ((Scheme.Modules.pullback f.base).obj (E.pullback u').obj) t
    ((Scheme.Modules.pullback f.base).map ρ ≫
      (Scheme.Modules.pullbackComp f.base g.base).hom.app (E.pullback u).obj)
  refine (congrArg ((E.pullbackIso u).inv.app (op (Over.mk (f ≫ g)))).hom hc).trans ?_
  refine (pullbackIso_inv_comp E f g
    (((Scheme.Modules.pullback f.base).map ρ).val.app (op ⊤) s)).trans ?_
  have hm : (Scheme.Modules.pullback f.base).map ρ ≫
      (Scheme.Modules.pullback f.base).map (transMod E g) = 𝟙 _ :=
    ((Scheme.Modules.pullback f.base).map_comp _ _).symm.trans
      ((congrArg _ hρ).trans ((Scheme.Modules.pullback f.base).map_id _))
  exact congrArg ((E.pullbackIso u').inv.app (op (Over.mk f))).hom
    (congrArg (fun k => k.val.app (op ⊤) s) hm)

end HodgeAtoms.Stack
