module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.dual_tensor_carrier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c_pullback_map_helpers.stack_finite_locally_free_carrier_iso_of_pullback_iso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The dual map of a morphism of finite locally free sheaves, defined by precomposition,
is the map of the dualization functor. -/
theorem homMk_pre_eq_dualFunctor_map {X : Scheme.{u}} {P Q : FiniteLocallyFreeSheaf X}
    (f : P ⟶ Q) :
    ObjectProperty.homMk ((MonoidalClosed.pre f.hom).app (𝟙_ X.Modules)) =
      FiniteLocallyFreeSheaf.dualFunctor.map f.op := by
  apply ObjectProperty.hom_ext
  simp only [FiniteLocallyFreeSheaf.dualFunctor_map_hom]
  change (MonoidalClosed.pre f.hom).app (𝟙_ X.Modules) = _
  rfl

/-- A composite of two dual maps defined by precomposition is the dual map of the
composite. -/
theorem homMk_pre_comp_eq_dualFunctor_map {X : Scheme.{u}} {P Q R : FiniteLocallyFreeSheaf X}
    (f : P ⟶ Q) (g : Q ⟶ R) :
    (ObjectProperty.homMk ((MonoidalClosed.pre g.hom).app (𝟙_ X.Modules)) :
        R.dual ⟶ Q.dual) ≫
        (ObjectProperty.homMk ((MonoidalClosed.pre f.hom).app (𝟙_ X.Modules)) :
          Q.dual ⟶ P.dual) =
      FiniteLocallyFreeSheaf.dualFunctor.map (f ≫ g).op :=
  (congrArg₂ CategoryTheory.CategoryStruct.comp (homMk_pre_eq_dualFunctor_map g)
    (homMk_pre_eq_dualFunctor_map f)).trans
    ((FiniteLocallyFreeSheaf.dualFunctor.map_comp _ _).symm.trans
      (congrArg _ (rfl : g.op ≫ f.op = (f ≫ g).op)))

/-- A composite of two dual maps defined by precomposition is the dual map defined by
precomposition with the composite. -/
theorem homMk_pre_comp {X : Scheme.{u}} {P Q R : FiniteLocallyFreeSheaf X} (f : P ⟶ Q)
    (g : Q ⟶ R) :
    (ObjectProperty.homMk ((MonoidalClosed.pre g.hom).app (𝟙_ X.Modules)) :
        R.dual ⟶ Q.dual) ≫
        (ObjectProperty.homMk ((MonoidalClosed.pre f.hom).app (𝟙_ X.Modules)) :
          Q.dual ⟶ P.dual) =
      ObjectProperty.homMk ((MonoidalClosed.pre (f ≫ g).hom).app (𝟙_ X.Modules)) := by
  rw [← ObjectProperty.homMk_comp]
  congr 1
  simp only [ObjectProperty.FullSubcategory.comp_hom, MonoidalClosed.pre_map,
    NatTrans.comp_app]

/-- For finite locally free sheaves `E` and `F` on a scheme `T`, the canonical isomorphism
`(E ⊞ F).dual ≅ E.dual ⊞ F.dual`: its forward map is the lift of the duals of the two
inclusions, and its inverse is the desc of the duals of the two projections. -/
noncomputable def finiteLocallyFree_dualBiprodIso {T : Scheme.{u}}
    (E F : FiniteLocallyFreeSheaf T) : (E ⊞ F).dual ≅ E.dual ⊞ F.dual where
  hom := biprod.lift
    (ObjectProperty.homMk ((MonoidalClosed.pre (biprod.inl : E ⟶ E ⊞ F).hom).app
      (𝟙_ T.Modules)))
    (ObjectProperty.homMk ((MonoidalClosed.pre (biprod.inr : F ⟶ E ⊞ F).hom).app
      (𝟙_ T.Modules)))
  inv := biprod.desc
    (ObjectProperty.homMk ((MonoidalClosed.pre (biprod.fst : E ⊞ F ⟶ E).hom).app
      (𝟙_ T.Modules)))
    (ObjectProperty.homMk ((MonoidalClosed.pre (biprod.snd : E ⊞ F ⟶ F).hom).app
      (𝟙_ T.Modules)))
  hom_inv_id := by
    have hAdd : ∀ {X : Scheme.{u}} {P Q : FiniteLocallyFreeSheaf X} (f g : P ⟶ Q),
        FiniteLocallyFreeSheaf.dualFunctor.map (f + g).op =
          FiniteLocallyFreeSheaf.dualFunctor.map f.op +
            FiniteLocallyFreeSheaf.dualFunctor.map g.op := by
      intro X P Q f g
      haveI : MonoidalPreadditive X.Modules :=
        TauCeti.SheafOfModules.monoidalPreadditive (R := X.sheaf)
      apply ObjectProperty.hom_ext
      change (MonoidalClosed.pre (f.hom + g.hom)).app (𝟙_ X.Modules) =
        (MonoidalClosed.pre f.hom).app (𝟙_ X.Modules) +
          (MonoidalClosed.pre g.hom).app (𝟙_ X.Modules)
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq, MonoidalPreadditive.whiskerLeft_add,
        Preadditive.add_comp, ← MonoidalClosed.uncurry_eq, ← MonoidalClosed.uncurry_eq,
        MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_pre,
        MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]
    rw [biprod.lift_desc, homMk_pre_comp_eq_dualFunctor_map biprod.fst biprod.inl,
      homMk_pre_comp_eq_dualFunctor_map biprod.snd biprod.inr]
    have hdual : FiniteLocallyFreeSheaf.dualFunctor.map (biprod.fst ≫ biprod.inl).op +
        FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd ≫ biprod.inr).op =
        𝟙 (FiniteLocallyFreeSheaf.dualFunctor.obj (op (E ⊞ F))) := by
      rw [← hAdd (biprod.fst ≫ biprod.inl) (biprod.snd ≫ biprod.inr), biprod.total]
      exact FiniteLocallyFreeSheaf.dualFunctor.map_id _
    exact hdual
  inv_hom_id := by
    have hAdd : ∀ {X : Scheme.{u}} {P Q : FiniteLocallyFreeSheaf X} (f g : P ⟶ Q),
        FiniteLocallyFreeSheaf.dualFunctor.map (f + g).op =
          FiniteLocallyFreeSheaf.dualFunctor.map f.op +
            FiniteLocallyFreeSheaf.dualFunctor.map g.op := by
      intro X P Q f g
      haveI : MonoidalPreadditive X.Modules :=
        TauCeti.SheafOfModules.monoidalPreadditive (R := X.sheaf)
      apply ObjectProperty.hom_ext
      change (MonoidalClosed.pre (f.hom + g.hom)).app (𝟙_ X.Modules) =
        (MonoidalClosed.pre f.hom).app (𝟙_ X.Modules) +
          (MonoidalClosed.pre g.hom).app (𝟙_ X.Modules)
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq, MonoidalPreadditive.whiskerLeft_add,
        Preadditive.add_comp, ← MonoidalClosed.uncurry_eq, ← MonoidalClosed.uncurry_eq,
        MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_pre,
        MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]
    have hZero : ∀ {X : Scheme.{u}} {P Q : FiniteLocallyFreeSheaf X},
        FiniteLocallyFreeSheaf.dualFunctor.map (0 : P ⟶ Q).op = 0 := by
      intro X P Q
      have h := hAdd (0 : P ⟶ Q) (0 : P ⟶ Q)
      simp only [add_zero] at h
      exact add_eq_left.mp h.symm
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst, Category.id_comp,
          biprod.inl_fst]
        rw [homMk_pre_comp_eq_dualFunctor_map biprod.inl biprod.fst, biprod.inl_fst]
        exact FiniteLocallyFreeSheaf.dualFunctor.map_id _
      · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd, Category.id_comp,
          biprod.inl_snd]
        rw [homMk_pre_comp_eq_dualFunctor_map biprod.inr biprod.fst, biprod.inr_fst]
        exact hZero
    · apply biprod.hom_ext
      · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst, Category.id_comp,
          biprod.inr_fst]
        rw [homMk_pre_comp_eq_dualFunctor_map biprod.inl biprod.snd, biprod.inl_snd]
        exact hZero
      · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd, Category.id_comp,
          biprod.inr_snd]
        rw [homMk_pre_comp_eq_dualFunctor_map biprod.inr biprod.snd, biprod.inr_snd]
        exact FiniteLocallyFreeSheaf.dualFunctor.map_id _

/-- Transporting a composite of dual maps by precomposition along an equality of the
underlying composites. -/
theorem homMk_pre_comp_conj {X : Scheme.{u}} {P Q R S : FiniteLocallyFreeSheaf X}
    (f : P ⟶ Q) (g : Q ⟶ R) (f' : P ⟶ S) (g' : S ⟶ R) (hh : f ≫ g = f' ≫ g') :
    (ObjectProperty.homMk ((MonoidalClosed.pre g.hom).app (𝟙_ X.Modules)) :
        R.dual ⟶ Q.dual) ≫
        (ObjectProperty.homMk ((MonoidalClosed.pre f.hom).app (𝟙_ X.Modules)) :
          Q.dual ⟶ P.dual) =
      (ObjectProperty.homMk ((MonoidalClosed.pre g'.hom).app (𝟙_ X.Modules)) :
        R.dual ⟶ S.dual) ≫
        (ObjectProperty.homMk ((MonoidalClosed.pre f'.hom).app (𝟙_ X.Modules)) :
          S.dual ⟶ P.dual) := by
  rw [homMk_pre_comp, hh, ← homMk_pre_comp]

/-- Pulling back along `g` and then applying `d`, the first inclusion of the
direct sum is carried to the first inclusion of the pulled-back direct sum. -/
theorem dualBiprodIso_transition_inl {T' T : Scheme.{u}} (g : T' ⟶ T)
    {E F : FiniteLocallyFreeSheaf T} {E' F' : FiniteLocallyFreeSheaf T'}
    (d : (FiniteLocallyFreeSheaf.pullback g).obj (E ⊞ F) ≅ E' ⊞ F')
    (d₁ : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E')
    (d₂ : (FiniteLocallyFreeSheaf.pullback g).obj F ≅ F')
    (hd : d = finiteLocallyFree_pullbackBiprodIso g E F ≪≫ biprod.mapIso d₁ d₂) :
    (FiniteLocallyFreeSheaf.pullback g).map biprod.inl ≫ d.hom = d₁.hom ≫ biprod.inl := by
    have h : (FiniteLocallyFreeSheaf.pullback g).map biprod.inl ≫
        biprod.lift ((FiniteLocallyFreeSheaf.pullback g).map (biprod.fst : E ⊞ F ⟶ E))
          ((FiniteLocallyFreeSheaf.pullback g).map (biprod.snd : E ⊞ F ⟶ F)) =
        biprod.inl := by
      apply biprod.hom_ext
      · simp only [Category.assoc, biprod.lift_fst, ← Functor.map_comp, biprod.inl_fst,
          biprod.inl_fst]
        exact (FiniteLocallyFreeSheaf.pullback g).map_id _
      · simp only [Category.assoc, biprod.lift_snd, ← Functor.map_comp, biprod.inl_snd]
        simp
    rw [hd]
    simp only [CategoryTheory.Iso.trans_hom, finiteLocallyFree_pullbackBiprodIso_hom, biprod.mapIso_hom]
    rw [← Category.assoc, h, biprod.inl_map]

/-- The inverse form of `dualBiprodIso_transition_inl`. -/
theorem dualBiprodIso_transition_inv_inl {T' T : Scheme.{u}} (g : T' ⟶ T)
    {E F : FiniteLocallyFreeSheaf T} {E' F' : FiniteLocallyFreeSheaf T'}
    (d : (FiniteLocallyFreeSheaf.pullback g).obj (E ⊞ F) ≅ E' ⊞ F')
    (d₁ : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E')
    (d₂ : (FiniteLocallyFreeSheaf.pullback g).obj F ≅ F')
    (hd : d = finiteLocallyFree_pullbackBiprodIso g E F ≪≫ biprod.mapIso d₁ d₂) :
    d₁.inv ≫ (FiniteLocallyFreeSheaf.pullback g).map biprod.inl = biprod.inl ≫ d.inv := by
    calc d₁.inv ≫ (FiniteLocallyFreeSheaf.pullback g).map biprod.inl
        = d₁.inv ≫ ((FiniteLocallyFreeSheaf.pullback g).map biprod.inl ≫ d.hom) ≫ d.inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = d₁.inv ≫ (d₁.hom ≫ biprod.inl) ≫ d.inv := by rw [dualBiprodIso_transition_inl g d d₁ d₂ hd]
      _ = biprod.inl ≫ d.inv := by
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Pulling back along `g` and then applying `d`, the second inclusion of the
direct sum is carried to the second inclusion of the pulled-back direct sum. -/
theorem dualBiprodIso_transition_inr {T' T : Scheme.{u}} (g : T' ⟶ T)
    {E F : FiniteLocallyFreeSheaf T} {E' F' : FiniteLocallyFreeSheaf T'}
    (d : (FiniteLocallyFreeSheaf.pullback g).obj (E ⊞ F) ≅ E' ⊞ F')
    (d₁ : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E')
    (d₂ : (FiniteLocallyFreeSheaf.pullback g).obj F ≅ F')
    (hd : d = finiteLocallyFree_pullbackBiprodIso g E F ≪≫ biprod.mapIso d₁ d₂) :
    (FiniteLocallyFreeSheaf.pullback g).map biprod.inr ≫ d.hom = d₂.hom ≫ biprod.inr := by
    have h : (FiniteLocallyFreeSheaf.pullback g).map biprod.inr ≫
        biprod.lift ((FiniteLocallyFreeSheaf.pullback g).map (biprod.fst : E ⊞ F ⟶ E))
          ((FiniteLocallyFreeSheaf.pullback g).map (biprod.snd : E ⊞ F ⟶ F)) =
        biprod.inr := by
      apply biprod.hom_ext
      · simp only [Category.assoc, biprod.lift_fst, ← Functor.map_comp, biprod.inr_fst,
          biprod.inr_fst]
        simp
      · simp only [Category.assoc, biprod.lift_snd, ← Functor.map_comp, biprod.inr_snd]
        simp
    rw [hd]
    simp only [CategoryTheory.Iso.trans_hom, finiteLocallyFree_pullbackBiprodIso_hom, biprod.mapIso_hom]
    rw [← Category.assoc, h, biprod.inr_map]

/-- The inverse form of `dualBiprodIso_transition_inr`. -/
theorem dualBiprodIso_transition_inv_inr {T' T : Scheme.{u}} (g : T' ⟶ T)
    {E F : FiniteLocallyFreeSheaf T} {E' F' : FiniteLocallyFreeSheaf T'}
    (d : (FiniteLocallyFreeSheaf.pullback g).obj (E ⊞ F) ≅ E' ⊞ F')
    (d₁ : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E')
    (d₂ : (FiniteLocallyFreeSheaf.pullback g).obj F ≅ F')
    (hd : d = finiteLocallyFree_pullbackBiprodIso g E F ≪≫ biprod.mapIso d₁ d₂) :
    d₂.inv ≫ (FiniteLocallyFreeSheaf.pullback g).map biprod.inr = biprod.inr ≫ d.inv := by
    calc d₂.inv ≫ (FiniteLocallyFreeSheaf.pullback g).map biprod.inr
        = d₂.inv ≫ ((FiniteLocallyFreeSheaf.pullback g).map biprod.inr ≫ d.hom) ≫ d.inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = d₂.inv ≫ (d₂.hom ≫ biprod.inr) ≫ d.inv := by rw [dualBiprodIso_transition_inr g d d₁ d₂ hd]
      _ = biprod.inr ≫ d.inv := by
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The first component of `finiteLocallyFree_dualBiprodIso` is the dual map of
the first inclusion. -/
theorem finiteLocallyFree_dualBiprodIso_hom_fst {T : Scheme.{u}} (E F : FiniteLocallyFreeSheaf T) :
    (finiteLocallyFree_dualBiprodIso E F).hom ≫ biprod.fst = (ObjectProperty.homMk ((MonoidalClosed.pre (biprod.inl : E ⟶ E ⊞ F).hom).app (𝟙_ T.Modules))) := by
    rw [show (finiteLocallyFree_dualBiprodIso E F).hom = biprod.lift (ObjectProperty.homMk ((MonoidalClosed.pre (biprod.inl : E ⟶ E ⊞ F).hom).app (𝟙_ T.Modules))) (ObjectProperty.homMk ((MonoidalClosed.pre (biprod.inr : F ⟶ E ⊞ F).hom).app (𝟙_ T.Modules))) from rfl, biprod.lift_fst]

/-- The second component of `finiteLocallyFree_dualBiprodIso` is the dual map of
the second inclusion. -/
theorem finiteLocallyFree_dualBiprodIso_hom_snd {T : Scheme.{u}} (E F : FiniteLocallyFreeSheaf T) :
    (finiteLocallyFree_dualBiprodIso E F).hom ≫ biprod.snd = (ObjectProperty.homMk ((MonoidalClosed.pre (biprod.inr : F ⟶ E ⊞ F).hom).app (𝟙_ T.Modules))) := by
    rw [show (finiteLocallyFree_dualBiprodIso E F).hom = biprod.lift (ObjectProperty.homMk ((MonoidalClosed.pre (biprod.inl : E ⟶ E ⊞ F).hom).app (𝟙_ T.Modules))) (ObjectProperty.homMk ((MonoidalClosed.pre (biprod.inr : F ⟶ E ⊞ F).hom).app (𝟙_ T.Modules))) from rfl, biprod.lift_snd]


/-- The first component of the compatibility of `finiteLocallyFree_dualBiprodIso` with
pullback: after the first projection, the two isomorphisms agree. -/
theorem dualBiprodIso_transition_hom_fst {T' T : Scheme.{u}} (g : T' ⟶ T)
    {E F : FiniteLocallyFreeSheaf T} {E' F' : FiniteLocallyFreeSheaf T'}
    (d : (FiniteLocallyFreeSheaf.pullback g).obj (E ⊞ F) ≅ E' ⊞ F')
    (d₁ : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E')
    (d₂ : (FiniteLocallyFreeSheaf.pullback g).obj F ≅ F')
    (hd : d = finiteLocallyFree_pullbackBiprodIso g E F ≪≫ biprod.mapIso d₁ d₂) :
    ((FiniteLocallyFreeSheaf.pullback g).mapIso (finiteLocallyFree_dualBiprodIso E F) ≪≫ (finiteLocallyFree_pullbackBiprodIso g E.dual F.dual ≪≫ biprod.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₁.op).symm) (FiniteLocallyFreeSheaf.pullbackDualIso g F ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₂.op).symm))).hom ≫ biprod.fst =
      ((FiniteLocallyFreeSheaf.pullbackDualIso g (E ⊞ F) ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso d.op).symm) ≪≫ (finiteLocallyFree_dualBiprodIso E' F')).hom ≫ biprod.fst := by
  have hnat : (FiniteLocallyFreeSheaf.pullback g).map (ObjectProperty.homMk ((MonoidalClosed.pre (biprod.inl : E ⟶ E ⊞ F).hom).app (𝟙_ T.Modules))) ≫ (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom =
      (FiniteLocallyFreeSheaf.pullbackDualIso g (E ⊞ F)).hom ≫ (ObjectProperty.homMk ((MonoidalClosed.pre ((FiniteLocallyFreeSheaf.pullback g).map biprod.inl).hom).app (𝟙_ T'.Modules))) :=
    FiniteLocallyFreeSheaf.pullbackDualIso_naturality g biprod.inl
  simp only [CategoryTheory.Iso.trans_hom, Functor.mapIso_hom, biprod.mapIso_hom, Iso.symm_hom,
    Functor.mapIso_inv, Iso.op_inv, Category.assoc]
  simp only [finiteLocallyFree_pullbackBiprodIso_hom, biprod.map_fst, biprod.lift_fst_assoc,
    ← Functor.map_comp_assoc, finiteLocallyFree_dualBiprodIso_hom_fst, Category.assoc]
  rw [show (FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₁.op).symm).hom = (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫ (ObjectProperty.homMk ((MonoidalClosed.pre (d₁.inv).hom).app (𝟙_ T'.Modules))) from rfl,
    show (((FiniteLocallyFreeSheaf.pullbackDualIso g (E ⊞ F)) ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso d.op).symm) ≪≫ (finiteLocallyFree_dualBiprodIso E' F')).hom =
      ((FiniteLocallyFreeSheaf.pullbackDualIso g (E ⊞ F)).hom ≫ (ObjectProperty.homMk ((MonoidalClosed.pre (d.inv).hom).app (𝟙_ T'.Modules)))) ≫ (finiteLocallyFree_dualBiprodIso E' F').hom from rfl]
  rw [← Category.assoc, hnat, Category.assoc]
  erw [homMk_pre_comp_conj (d₁.inv) ((FiniteLocallyFreeSheaf.pullback g).map biprod.inl) biprod.inl d.inv (dualBiprodIso_transition_inv_inl g d d₁ d₂ hd)]
  erw [← Category.assoc]
  conv_rhs => rw [CategoryTheory.Category.assoc, finiteLocallyFree_dualBiprodIso_hom_fst]
  rfl

/-- The second component of the compatibility of `finiteLocallyFree_dualBiprodIso` with
pullback: after the second projection, the two isomorphisms agree. -/
theorem dualBiprodIso_transition_hom_snd {T' T : Scheme.{u}} (g : T' ⟶ T)
    {E F : FiniteLocallyFreeSheaf T} {E' F' : FiniteLocallyFreeSheaf T'}
    (d : (FiniteLocallyFreeSheaf.pullback g).obj (E ⊞ F) ≅ E' ⊞ F')
    (d₁ : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E')
    (d₂ : (FiniteLocallyFreeSheaf.pullback g).obj F ≅ F')
    (hd : d = finiteLocallyFree_pullbackBiprodIso g E F ≪≫ biprod.mapIso d₁ d₂) :
    ((FiniteLocallyFreeSheaf.pullback g).mapIso (finiteLocallyFree_dualBiprodIso E F) ≪≫ (finiteLocallyFree_pullbackBiprodIso g E.dual F.dual ≪≫ biprod.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₁.op).symm) (FiniteLocallyFreeSheaf.pullbackDualIso g F ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₂.op).symm))).hom ≫ biprod.snd =
      ((FiniteLocallyFreeSheaf.pullbackDualIso g (E ⊞ F) ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso d.op).symm) ≪≫ (finiteLocallyFree_dualBiprodIso E' F')).hom ≫ biprod.snd := by
  have hnat : (FiniteLocallyFreeSheaf.pullback g).map (ObjectProperty.homMk ((MonoidalClosed.pre (biprod.inr : F ⟶ E ⊞ F).hom).app (𝟙_ T.Modules))) ≫ (FiniteLocallyFreeSheaf.pullbackDualIso g F).hom =
      (FiniteLocallyFreeSheaf.pullbackDualIso g (E ⊞ F)).hom ≫ (ObjectProperty.homMk ((MonoidalClosed.pre ((FiniteLocallyFreeSheaf.pullback g).map biprod.inr).hom).app (𝟙_ T'.Modules))) :=
    FiniteLocallyFreeSheaf.pullbackDualIso_naturality g biprod.inr
  simp only [CategoryTheory.Iso.trans_hom, Functor.mapIso_hom, biprod.mapIso_hom, Iso.symm_hom,
    Functor.mapIso_inv, Iso.op_inv, Category.assoc]
  simp only [finiteLocallyFree_pullbackBiprodIso_hom, biprod.map_snd, biprod.lift_snd_assoc,
    ← Functor.map_comp_assoc, finiteLocallyFree_dualBiprodIso_hom_snd, Category.assoc]
  rw [show (FiniteLocallyFreeSheaf.pullbackDualIso g F ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₂.op).symm).hom = (FiniteLocallyFreeSheaf.pullbackDualIso g F).hom ≫ (ObjectProperty.homMk ((MonoidalClosed.pre (d₂.inv).hom).app (𝟙_ T'.Modules))) from rfl,
    show (((FiniteLocallyFreeSheaf.pullbackDualIso g (E ⊞ F)) ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso d.op).symm) ≪≫ (finiteLocallyFree_dualBiprodIso E' F')).hom =
      ((FiniteLocallyFreeSheaf.pullbackDualIso g (E ⊞ F)).hom ≫ (ObjectProperty.homMk ((MonoidalClosed.pre (d.inv).hom).app (𝟙_ T'.Modules)))) ≫ (finiteLocallyFree_dualBiprodIso E' F').hom from rfl]
  rw [← Category.assoc, hnat, Category.assoc]
  erw [homMk_pre_comp_conj (d₂.inv) ((FiniteLocallyFreeSheaf.pullback g).map biprod.inr) biprod.inr d.inv (dualBiprodIso_transition_inv_inr g d d₁ d₂ hd)]
  erw [← Category.assoc]
  conv_rhs => rw [CategoryTheory.Category.assoc, finiteLocallyFree_dualBiprodIso_hom_snd]
  rfl

/-- The isomorphism `finiteLocallyFree_dualBiprodIso` is compatible with pullback followed by
isomorphisms on the two summands. -/
theorem dualBiprodIso_transition {T' T : Scheme.{u}} (g : T' ⟶ T)
    {E F : FiniteLocallyFreeSheaf T} {E' F' : FiniteLocallyFreeSheaf T'}
    (d : (FiniteLocallyFreeSheaf.pullback g).obj (E ⊞ F) ≅ E' ⊞ F')
    (d₁ : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E')
    (d₂ : (FiniteLocallyFreeSheaf.pullback g).obj F ≅ F')
    (hd : d = finiteLocallyFree_pullbackBiprodIso g E F ≪≫ biprod.mapIso d₁ d₂) :
    (FiniteLocallyFreeSheaf.pullback g).mapIso (finiteLocallyFree_dualBiprodIso E F) ≪≫
        (finiteLocallyFree_pullbackBiprodIso g E.dual F.dual ≪≫
          biprod.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₁.op).symm)
            (FiniteLocallyFreeSheaf.pullbackDualIso g F ≪≫
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₂.op).symm)) =
      (FiniteLocallyFreeSheaf.pullbackDualIso g (E ⊞ F) ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso d.op).symm) ≪≫
        finiteLocallyFree_dualBiprodIso E' F' := by
  apply Iso.ext
  apply biprod.hom_ext
  · exact dualBiprodIso_transition_hom_fst g d d₁ d₂ hd
  · exact dualBiprodIso_transition_hom_snd g d d₁ d₂ hd

/-- On a stack, the dual of the direct sum of two Cartesian finite locally free modules is
the direct sum of their duals, as sheaves of modules. -/
theorem stackFiniteLocallyFree_dual_biprod_carrierIso {Z : StackInGroupoids.{u}}
    (A B : StackFiniteLocallyFreeModule Z) :
    Nonempty ((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_biprod A B)).carrier ≅
      (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_dual A)
        (stackFiniteLocallyFree_dual B)).carrier) := by
  have htrans : ∀ {W : StackInGroupoids.{u}} (M N : StackFiniteLocallyFreeModule W)
      {y' y : W.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      stackFiniteLocallyFree_trans (stackFiniteLocallyFree_biprod M N) f =
        finiteLocallyFree_pullbackBiprodIso f.base (M.pullback y) (N.pullback y) ≪≫
          biprod.mapIso (stackFiniteLocallyFree_trans M f)
            (stackFiniteLocallyFree_trans N f) := by
    intro W M N y' y f
    exact stackFiniteLocallyFree_trans_ofTrans _ _
      (stackFiniteLocallyFree_biprod_trans_id M N)
      (fun f g => stackFiniteLocallyFree_biprod_trans_comp M N f g) f
  obtain ⟨e, -⟩ := stackFiniteLocallyFree_carrierIso_of_pullbackIso
    (M₀ := stackFiniteLocallyFree_dual (stackFiniteLocallyFree_biprod A B))
    (M₁ := stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_dual A)
      (stackFiniteLocallyFree_dual B))
    (fun y => finiteLocallyFree_dualBiprodIso (A.pullback y) (B.pullback y)) (by
      intro y' y f
      rw [htrans (stackFiniteLocallyFree_dual A) (stackFiniteLocallyFree_dual B) f,
        stackFiniteLocallyFree_trans_dual A f, stackFiniteLocallyFree_trans_dual B f,
        stackFiniteLocallyFree_trans_dual (stackFiniteLocallyFree_biprod A B) f, htrans A B f]
      exact dualBiprodIso_transition f.base
        (finiteLocallyFree_pullbackBiprodIso f.base (A.pullback y) (B.pullback y) ≪≫
          biprod.mapIso (stackFiniteLocallyFree_trans A f)
            (stackFiniteLocallyFree_trans B f))
        (stackFiniteLocallyFree_trans A f) (stackFiniteLocallyFree_trans B f) rfl)
  exact ⟨e⟩

end HodgeAtoms.Stack
