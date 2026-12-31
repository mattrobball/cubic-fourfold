module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- For a morphism to a complex stack admitting affine nodal scheme charts, every cell between two composites natural over all arrows between projected objects on each test scheme descends to a cell on the base. -/
theorem projection_cell_fppf_descent
    {M : StackOver (Spec (.of ℂ))} {U B : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M.X)
    (p p' : St M.X ⟶ St B)
    (δ : (π ≫ p : St U ⟶ St B) ≅ π ≫ p')
    (hc : hasAffineNodalSchemeCharts π)
    (hn : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x y : (St U).obj T)
        (a : (π.app T).toFunctor.obj x ⟶ (π.app T).toFunctor.obj y),
        (p.app T).toFunctor.map a ≫ (δ.hom.as.app T).toNatTrans.app y =
          (δ.hom.as.app T).toNatTrans.app x ≫ (p'.app T).toFunctor.map a) :
    ∃ e : p ≅ p', Bicategory.whiskerLeftIso π e = δ := by
  classical
  -- Step 1: `π` is locally essentially surjective for the fppf topology.
  have hπ_ess : π.IsLocallyEssSurj Scheme.fppfTopology := by
    rw [Pseudofunctor.StrongTrans.isLocallyEssSurj_iff_localImageSieve_mem]
    intro T z
    let a : StackInGroupoids.Hom (schemeStack T) M.X :=
      Pseudofunctor.yonedaPullbackObj.{1} (St M.X) T z
    have hcharts := (hasAffineNodalSchemeCharts_iff π).mp hc T a
    choose C r _ het hpt hcell using hcharts
    let f : ∀ x : T, (C x).curve ⟶ T := fun x => (C x).family ≫ r x
    have hcov : Sieve.ofArrows (fun x : T => (C x).curve) f ∈ Scheme.fppfTopology T := by
      have hmem : Presieve.ofArrows (fun x : T => (C x).curve) f ∈ Scheme.fppfPrecoverage T := by
        refine ⟨?_, ?_⟩
        · rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
          intro x
          obtain ⟨y, hy⟩ := hpt x
          have : TauCeti.AlgebraicGeometry.PrestableFamily (C x).family := (C x).prestable
          have hsurj : Function.Surjective (C x).family :=
            (inferInstance : AlgebraicGeometry.Surjective (C x).family).surj
          obtain ⟨w, hw⟩ := hsurj y
          refine ⟨(C x).curve, f x, Presieve.ofArrows.mk x, w, ?_⟩
          change (r x) ((C x).family w) = x
          rw [hw, hy]
        · rintro Z g ⟨x⟩
          have : TauCeti.AlgebraicGeometry.PrestableFamily (C x).family := (C x).prestable
          have : AlgebraicGeometry.Etale (r x) := het x
          exact ⟨inferInstance, inferInstance⟩
      exact Precoverage.generate_mem_toGrothendieck hmem
    refine Scheme.fppfTopology.superset_covering ?_ hcov
    rintro W g ⟨V, h, _, ⟨x⟩, rfl⟩
    refine (π.localImageSieve z).downward_closed ?_ h
    rw [Pseudofunctor.StrongTrans.mem_localImageSieve_iff]
    let Wx : Scheme.{0} := (C x).curve
    let idW : (schemeStack Wx).toSchPseudofunctor.obj (.mk (op Wx)) :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Wx) (op Wx)).symm (𝟙 Wx)
    refine ⟨((C x).toCurve.app (.mk (op Wx))).toFunctor.obj idW, ⟨?_⟩⟩
    let c1 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (cartesianSquareCell (C x).cartesian) (.mk (op Wx)))).app idW
    let eCell := Classical.choice (hcell x)
    let c2 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eCell.symm (.mk (op Wx)))).app
      (((schemeStackMap (C x).family).app (.mk (op Wx))).toFunctor.obj idW)
    have hpt_eq :
        ((schemeStackMap (r x)).app (.mk (op Wx))).toFunctor.obj
          (((schemeStackMap (C x).family).app (.mk (op Wx))).toFunctor.obj idW) =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op Wx)).symm (f x) := by
      have h1 : ((schemeStackMap (C x).family).app (.mk (op Wx))).toFunctor.obj idW =
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (C x).base) (op Wx)).symm
            (C x).family := by
        rw [schemeStackMap_def]
        refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (C x).base) (op Wx)).injective ?_
        exact (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
          (yoneda.map (C x).family) idW).trans
          (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact Category.id_comp (C x).family)
      rw [h1, schemeStackMap_def]
      refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op Wx)).injective ?_
      exact (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (yoneda.map (r x)) _).trans
        (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)
    have hval :
        (a.app (.mk (op Wx))).toFunctor.obj
          (((schemeStackMap (r x)).app (.mk (op Wx))).toFunctor.obj
            (((schemeStackMap (C x).family).app (.mk (op Wx))).toFunctor.obj idW)) =
        ((St M.X).map (f x).op.toLoc).toFunctor.obj z := by
      rw [hpt_eq]
      exact (Pseudofunctor.yonedaPullbackApp_toFunctor_obj (St M.X) T z (.mk (op Wx)) _).trans
        (by rw [Equiv.apply_symm_apply])
    exact c1 ≪≫ c2 ≪≫ eqToIso hval
  -- Step 2: Essential image sub-pseudofunctor `P` of `π` on `St M.X`.
  let P : (St M.X).ObjectProperty :=
    { prop T := fun y => (π.app T).toFunctor.essImage y }
  have hPclosed : P.IsClosedUnderMapObj :=
    ⟨fun hM f => π.map_obj_mem_essImage f hM⟩
  have hι_full : ∀ a, ((P.ι).app a).toFunctor.Full := fun a => by
    change (P.prop a).ι.Full
    infer_instance
  have hι_locFull : P.ι.IsLocallyFull Scheme.fppfTopology :=
    Pseudofunctor.StrongTrans.isLocallyFull_of_full Scheme.fppfTopology P.ι
  have hι_locEssSurj : P.ι.IsLocallyEssSurj Scheme.fppfTopology := by
    rw [Pseudofunctor.StrongTrans.isLocallyEssSurj_iff_localImageSieve_mem]
    intro T z
    refine Scheme.fppfTopology.superset_covering ?_ (π.localImageSieve_mem Scheme.fppfTopology z)
    intro V g hg
    rw [Pseudofunctor.StrongTrans.mem_localImageSieve_iff] at hg ⊢
    exact ⟨⟨((St M.X).map g.op.toLoc).toFunctor.obj z, hg⟩, ⟨Iso.refl _⟩⟩
  -- Step 3: Build `γ : P.ι ≫ p ≅ P.ι ≫ p'` from `δ` using `hn`.
  let δApp (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (St U).obj T) :
      (p.app T).toFunctor.obj ((π.app T).toFunctor.obj x) ⟶
        (p'.app T).toFunctor.obj ((π.app T).toFunctor.obj x) :=
    (δ.hom.as.app T).toNatTrans.app x
  have hn' : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x y : (St U).obj T)
      (a : (π.app T).toFunctor.obj x ⟶ (π.app T).toFunctor.obj y),
      (p.app T).toFunctor.map a ≫ δApp T y = δApp T x ≫ (p'.app T).toFunctor.map a := hn
  let localIso (T : LocallyDiscrete Scheme.{0}ᵒᵖ) {y : (St M.X).obj T}
      (hy : (π.app T).toFunctor.essImage y) :
      (p.app T).toFunctor.obj y ≅ (p'.app T).toFunctor.obj y :=
    (p.app T).toFunctor.mapIso hy.getIso.symm ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp δ T)).app hy.witness ≪≫
      (p'.app T).toFunctor.mapIso hy.getIso
  have hlocalIso_hom : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) {y : (St M.X).obj T}
      (hy : (π.app T).toFunctor.essImage y),
      (localIso T hy).hom =
        (p.app T).toFunctor.map hy.getIso.inv ≫
          δApp T hy.witness ≫
          (p'.app T).toFunctor.map hy.getIso.hom := fun T _ hy => by
    change (p.app T).toFunctor.map hy.getIso.inv ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp δ T)).app hy.witness).hom ≫
        (p'.app T).toFunctor.map hy.getIso.hom = _
    rw [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have hlocalIso_eq : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) {y : (St M.X).obj T}
      (hy : (π.app T).toFunctor.essImage y)
      (x : (St U).obj T) (e : (π.app T).toFunctor.obj x ≅ y),
      (localIso T hy).hom =
        (p.app T).toFunctor.map e.inv ≫ δApp T x ≫ (p'.app T).toFunctor.map e.hom := by
    intro T y hy x e
    have h := hn' T hy.witness x (hy.getIso.hom ≫ e.inv)
    calc (localIso T hy).hom
        = (p.app T).toFunctor.map hy.getIso.inv ≫
            δApp T hy.witness ≫
            (p'.app T).toFunctor.map hy.getIso.hom := hlocalIso_hom T hy
      _ = (p.app T).toFunctor.map hy.getIso.inv ≫
            δApp T hy.witness ≫
            (p'.app T).toFunctor.map (hy.getIso.hom ≫ e.inv) ≫
            (p'.app T).toFunctor.map e.hom := by
          rw [← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = (p.app T).toFunctor.map hy.getIso.inv ≫
            ((p.app T).toFunctor.map (hy.getIso.hom ≫ e.inv) ≫ δApp T x) ≫
            (p'.app T).toFunctor.map e.hom := by
          rw [← Category.assoc (δApp T _), ← h]
      _ = (p.app T).toFunctor.map e.inv ≫ δApp T x ≫ (p'.app T).toFunctor.map e.hom := by
          rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp,
            Iso.inv_hom_id_assoc, Category.assoc]
  have hlocalIso_nat : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) {y₁ y₂ : (St M.X).obj T}
      (hy₁ : (π.app T).toFunctor.essImage y₁) (hy₂ : (π.app T).toFunctor.essImage y₂)
      (a : y₁ ⟶ y₂),
      (p.app T).toFunctor.map a ≫ (localIso T hy₂).hom =
        (localIso T hy₁).hom ≫ (p'.app T).toFunctor.map a := by
    intro T y₁ y₂ hy₁ hy₂ a
    have h := hn' T hy₁.witness hy₂.witness (hy₁.getIso.hom ≫ a ≫ hy₂.getIso.inv)
    calc (p.app T).toFunctor.map a ≫ (localIso T hy₂).hom
        = (p.app T).toFunctor.map (a ≫ hy₂.getIso.inv) ≫
            δApp T hy₂.witness ≫
            (p'.app T).toFunctor.map hy₂.getIso.hom := by
          rw [hlocalIso_hom, Functor.map_comp, Category.assoc]
      _ = (p.app T).toFunctor.map hy₁.getIso.inv ≫
            ((p.app T).toFunctor.map (hy₁.getIso.hom ≫ a ≫ hy₂.getIso.inv) ≫
              δApp T hy₂.witness) ≫
            (p'.app T).toFunctor.map hy₂.getIso.hom := by
          rw [← Category.assoc ((p.app T).toFunctor.map hy₁.getIso.inv),
            ← Category.assoc ((p.app T).toFunctor.map hy₁.getIso.inv),
            ← Functor.map_comp, Iso.inv_hom_id_assoc, Category.assoc]
      _ = (p.app T).toFunctor.map hy₁.getIso.inv ≫
            (δApp T hy₁.witness ≫
              (p'.app T).toFunctor.map (hy₁.getIso.hom ≫ a ≫ hy₂.getIso.inv)) ≫
            (p'.app T).toFunctor.map hy₂.getIso.hom := by
          rw [h]
      _ = (localIso T hy₁).hom ≫ (p'.app T).toFunctor.map a := by
          rw [hlocalIso_hom]
          simp only [Category.assoc, CategoryTheory.Functor.map_comp]
          rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
            Category.comp_id]
  have hδ_nat : ∀ {T₁ T₂ : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : T₁ ⟶ T₂) (x : (St U).obj T₁),
      δApp T₂ (((St U).map f).toFunctor.obj x) ≫
          (p'.app T₂).toFunctor.map (π.naturalityObjIso f x).hom ≫
          (p'.naturalityObjIso f ((π.app T₁).toFunctor.obj x)).hom =
        (p.app T₂).toFunctor.map (π.naturalityObjIso f x).hom ≫
          (p.naturalityObjIso f ((π.app T₁).toFunctor.obj x)).hom ≫
          ((St B).map f).toFunctor.map (δApp T₁ x) := by
    intro T₁ T₂ f x
    have h := Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom δ.hom f x
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h
    rw [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_hom]
    exact h.trans (Category.assoc _ _ _)
  have hlocalIso_map : ∀ {T₁ T₂ : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : T₁ ⟶ T₂)
      {y : (St M.X).obj T₁} (hy : (π.app T₁).toFunctor.essImage y)
      (hyf : (π.app T₂).toFunctor.essImage (((St M.X).map f).toFunctor.obj y)),
      (localIso T₂ hyf).hom ≫ (p'.naturalityObjIso f y).hom =
        (p.naturalityObjIso f y).hom ≫ ((St B).map f).toFunctor.map (localIso T₁ hy).hom := by
    intro T₁ T₂ f y hy hyf
    let e_map : (π.app T₂).toFunctor.obj (((St U).map f).toFunctor.obj hy.witness) ≅
        ((St M.X).map f).toFunctor.obj y :=
      π.naturalityObjIso f hy.witness ≪≫ ((St M.X).map f).toFunctor.mapIso hy.getIso
    have hloc := hlocalIso_eq T₂ hyf (((St U).map f).toFunctor.obj hy.witness) e_map
    have he_hom : e_map.hom = (π.naturalityObjIso f hy.witness).hom ≫
        ((St M.X).map f).toFunctor.map hy.getIso.hom := rfl
    have he_inv : e_map.inv = ((St M.X).map f).toFunctor.map hy.getIso.inv ≫
        (π.naturalityObjIso f hy.witness).inv := rfl
    rw [he_hom, he_inv] at hloc
    have hδ_step := congrArg
      (· ≫ ((St B).map f).toFunctor.map ((p'.app T₁).toFunctor.map hy.getIso.hom))
      (hδ_nat f hy.witness)
    simp only [Category.assoc] at hδ_step
    rw [hloc, hlocalIso_hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [p'.naturalityObjIso_hom_naturality f hy.getIso.hom, hδ_step,
      ← CategoryTheory.Functor.map_comp_assoc _ (π.naturalityObjIso f hy.witness).inv,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
      p.naturalityObjIso_hom_naturality_assoc f hy.getIso.inv]
  let γ_app (T : LocallyDiscrete Scheme.{0}ᵒᵖ) :
      ((P.ι ≫ p : P.fullsubcategory ⟶ St B).app T) ≅
        ((P.ι ≫ p' : P.fullsubcategory ⟶ St B).app T) :=
    Cat.Hom.isoMk (NatIso.ofComponents (F := (P.prop T).ι ⋙ (p.app T).toFunctor)
      (G := (P.prop T).ι ⋙ (p'.app T).toFunctor)
      (fun y => localIso T y.property) (fun a => hlocalIso_nat T _ _ a.hom))
  let γ : (P.ι ≫ p : P.fullsubcategory ⟶ St B) ≅ P.ι ≫ p' :=
    Pseudofunctor.StrongTrans.isoMk γ_app fun {T₁ T₂} f =>
      Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun y => by
        have hcomp_p := Pseudofunctor.StrongTrans.comp_naturality_hom_app P.ι p f y
        have hcomp_p' := Pseudofunctor.StrongTrans.comp_naturality_hom_app P.ι p' f y
        rw [hcomp_p, hcomp_p']
        simp only [Pseudofunctor.ObjectProperty.ι_naturality, Iso.refl_hom, Cat.Hom₂.id_app]
        have hmap := hlocalIso_map f y.property ((P.map f).obj y).property
        rw [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
          Pseudofunctor.StrongTrans.naturalityObjIso_hom] at hmap
        have hmid {D₁ D₂ : Type 1} [Category.{0} D₁] [Category.{0} D₂]
            (F G : D₁ ⥤ D₂) {A : D₁} {B C : D₂}
            (a : F.obj A ⟶ G.obj A) (b : G.obj A ⟶ B) (c : F.obj A ⟶ C) (d : C ⟶ B)
            (h : a ≫ b = c ≫ d) :
            a ≫ G.map (𝟙 A) ≫ b = (F.map (𝟙 A) ≫ c) ≫ d := by
          simp [h]
        exact hmid (p.app T₂).toFunctor (p'.app T₂).toFunctor _ _ _ _ hmap
  -- Step 4: Descend `γ` along `P.ι` into the prestack `St B`.
  have : (Bicategory.precomp (St B) P.ι).Full :=
    Pseudofunctor.StrongTrans.full_precomp (St B) P.ι Scheme.fppfTopology
  have : (Bicategory.precomp (St B) P.ι).Faithful :=
    Pseudofunctor.StrongTrans.faithful_precomp (St B) P.ι Scheme.fppfTopology
  let e : p ≅ p' := (Bicategory.precomp (St B) P.ι).preimageIso γ
  refine ⟨e, ?_⟩
  apply Iso.ext
  ext T : 2
  refine NatTrans.ext (funext fun x => ?_)
  have hpre : (Bicategory.precomp (St B) P.ι).map e.hom = γ.hom :=
    (Bicategory.precomp (St B) P.ι).map_preimage γ.hom
  let y : P.Obj T := ⟨(π.app T).toFunctor.obj x, Functor.obj_mem_essImage _ x⟩
  have he_y := congrArg (fun m => (m.as.app T).toNatTrans.app y) hpre
  simp only [Bicategory.precomp_map, Pseudofunctor.StrongTrans.whiskerLeft_as_app] at he_y
  have hγ_y : (γ.hom.as.app T).toNatTrans.app y = (localIso T y.property).hom := rfl
  have hloc := hlocalIso_eq T (Functor.obj_mem_essImage (π.app T).toFunctor x) x
    (Iso.refl ((π.app T).toFunctor.obj x))
  simp only [Iso.refl_inv, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id] at hloc
  simp only [Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Cat.whiskerLeft_app]
  exact he_y.trans (hγ_y.trans hloc)

end HodgeAtoms.Stack
