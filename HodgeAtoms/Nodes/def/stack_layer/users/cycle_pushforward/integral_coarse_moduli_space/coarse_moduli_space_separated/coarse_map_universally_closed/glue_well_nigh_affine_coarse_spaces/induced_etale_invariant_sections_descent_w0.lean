module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Descent of an invariant scheme morphism along a well-nigh affine presentation: if two
`V`-points with isomorphic images in `W` agree after `q : V ⟶ Y`, then `q` descends to a
morphism `w : W ⟶ h_Y`, compatible with `q` on `V`-points up to modification. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_invariant_sections_descent_w0"]
theorem wellNighAffine_coarseInduced_etale_invariantSections_descent_w0
    (W : StackInGroupoids.{u})
    (V : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (Y : Scheme.{u}) (q : V ⟶ Y)
    (hFact : ∀ {S : Scheme.{u}} {b₁ b₂ : S ⟶ V}
      {M₁ M₂ : (schemeStack V).toSchPseudofunctor.obj ⟨op S⟩},
      pt (yoneda.obj V) M₁ = b₁ → pt (yoneda.obj V) M₂ = b₂ →
      ((v.app ⟨op S⟩).toFunctor.obj M₁ ≅ (v.app ⟨op S⟩).toFunctor.obj M₂) →
      b₁ ≫ q = b₂ ≫ q) :
    ∃ w : StackInGroupoids.Hom W (schemeStack Y),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (v.vcomp w)
        (ofPresheafHom (yoneda.map q))) ∧
      (∀ (S : Scheme.{u}) (s : S ⟶ V),
        pt (yoneda.obj Y) (((v.vcomp w).app ⟨op S⟩).toFunctor.obj
          (show (schemeStack V).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨s⟩⟩)) = s ≫ q) := by
  -- For each test scheme and fibre object, choose an fppf cover lifting to `V`,
  -- remembered together with its representing space.
  have hCover : ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
      ∃ (R_x : SpaceRep v (pointTrans W.toSchPseudofunctor T x))
        (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R_x.space) (p : Z ⟶ T) (a : Z ⟶ V),
        Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
        yoneda.map a = e.hom ≫ R_x.toSource ∧ e.hom ≫ R_x.toBase = yoneda.map p ∧
        (∀ {Y : Scheme.{u}} (p₁ p₂ : Y ⟶ Z), p₁ ≫ p = p₂ ≫ p →
          p₁ ≫ (a ≫ q) = p₂ ≫ (a ≫ q)) := by
    intro T x
    obtain ⟨R_x, Z, e, p, hp_eq, _hFin, hFlat, hLfp, hSurj⟩ :=
      hv T (pointTrans W.toSchPseudofunctor T x)
    let a : Z ⟶ V := (e.hom ≫ R_x.toSource).app (Opposite.op Z) (𝟙 Z)
    have ha_eq : yoneda.map a = e.hom ≫ R_x.toSource := by
      apply CategoryTheory.NatTrans.ext
      ext Y g
      have hnat := (e.hom ≫ R_x.toSource).naturality (Opposite.op g)
      have h1 := congrArg (fun h => h (𝟙 Z)) hnat
      show g ≫ ((e.hom ≫ R_x.toSource).app (Opposite.op Z) (𝟙 Z)) = _
      simpa using h1.symm
    refine ⟨R_x, Z, e, p, a, hFlat, hLfp, hSurj, ha_eq, hp_eq, ?_⟩
    intro Y p₁ p₂ hp
    let r₁ : R_x.space.obj (Opposite.op Y) := (e.hom.app (Opposite.op Y)) p₁
    let r₂ : R_x.space.obj (Opposite.op Y) := (e.hom.app (Opposite.op Y)) p₂
    let o₁ := R_x.objOf r₁
    let o₂ := R_x.objOf r₂
    have hb₁ : pt (yoneda.obj V) o₁.fst = p₁ ≫ a := by
      have h1 : R_x.toSource.app (Opposite.op Y) r₁ = p₁ ≫ a := by
        have h := congrArg (fun α => (α.app (Opposite.op Y)) p₁) ha_eq
        simpa using h.symm
      exact h1
    have hb₂ : pt (yoneda.obj V) o₂.fst = p₂ ≫ a := by
      have h1 : R_x.toSource.app (Opposite.op Y) r₂ = p₂ ≫ a := by
        have h := congrArg (fun α => (α.app (Opposite.op Y)) p₂) ha_eq
        simpa using h.symm
      exact h1
    have hc₁ : pt (yoneda.obj T) o₁.snd = p₁ ≫ p := by
      have h1 : R_x.toBase.app (Opposite.op Y) r₁ = p₁ ≫ p := by
        have h := congrArg (fun α => (α.app (Opposite.op Y)) p₁) hp_eq
        simpa using h
      exact h1
    have hc₂ : pt (yoneda.obj T) o₂.snd = p₂ ≫ p := by
      have h1 : R_x.toBase.app (Opposite.op Y) r₂ = p₂ ≫ p := by
        have h := congrArg (fun α => (α.app (Opposite.op Y)) p₂) hp_eq
        simpa using h
      exact h1
    -- The two second-factor objects coincide (same underlying `T`-point).
    have hsnd : o₁.snd = o₂.snd := by
      have hpt : pt (yoneda.obj T) o₁.snd = pt (yoneda.obj T) o₂.snd := by
        rw [hc₁, hc₂, hp]
      exact ULift.ext (CategoryTheory.Discrete.ext hpt)
    -- Iso between the two `V`-points over `Y` via the common `W`-point.
    have iso₂' : ((v.app ⟨Opposite.op Y⟩).toFunctor.obj o₂.fst) ≅
        ((pointTrans W.toSchPseudofunctor T x).app ⟨Opposite.op Y⟩).toFunctor.obj o₁.snd := by
      have h := o₂.iso
      rw [← hsnd] at h
      exact h
    let iso : ((v.app ⟨Opposite.op Y⟩).toFunctor.obj o₁.fst) ≅
        ((v.app ⟨Opposite.op Y⟩).toFunctor.obj o₂.fst) :=
      o₁.iso.trans iso₂'.symm
    have hEq : (p₁ ≫ a) ≫ q = (p₂ ≫ a) ≫ q := hFact hb₁ hb₂ iso
    calc p₁ ≫ (a ≫ q) = (p₁ ≫ a) ≫ q := (Category.assoc p₁ a q).symm
      _ = (p₂ ≫ a) ≫ q := hEq
      _ = p₂ ≫ (a ≫ q) := Category.assoc p₂ a q
  -- Descent along a singleton fppf cover for sections of `yoneda.obj Y`.
  have hDescend : ∀ {T Z : Scheme.{u}} (p : Z ⟶ T) [Flat p]
      [LocallyOfFinitePresentation p] [Surjective p] (φ : Z ⟶ Y),
      (∀ {Y : Scheme.{u}} (p₁ p₂ : Y ⟶ Z), p₁ ≫ p = p₂ ≫ p →
        p₁ ≫ φ = p₂ ≫ φ) → ∃ ψ : T ⟶ Y, p ≫ ψ = φ := by
    intro T Z p hFlat hLfp hSurj φ hcompat
    have hP : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj Y) :=
      (isSheaf_iff_isSheaf_of_type _ (yoneda.obj Y)).2
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
    have hP' : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj Y) :=
      (isSheaf_iff_isSheaf_of_type _ _).1 hP
    have hr : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology T :=
      Precoverage.generate_mem_toGrothendieck p.singleton_mem_fppfPrecoverage
    have hfor : Presieve.IsSheafFor (yoneda.obj Y) (Presieve.singleton p) :=
      hP'.isSheafFor _ hr
    have hfor' := (Presieve.isSheafFor_singleton.mp hfor) φ
      (fun {Y} p₁ p₂ h' => hcompat p₁ p₂ h')
    exact ⟨hfor'.choose, hfor'.choose_spec.1⟩
  have hDescendUniq : ∀ {T Z : Scheme.{u}} (p : Z ⟶ T) [Flat p]
      [LocallyOfFinitePresentation p] [Surjective p] {ψ₁ ψ₂ : T ⟶ Y},
      p ≫ ψ₁ = p ≫ ψ₂ → ψ₁ = ψ₂ := by
    intro T Z p hFlat hLfp hSurj ψ₁ ψ₂ h
    have hP : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj Y) :=
      (isSheaf_iff_isSheaf_of_type _ (yoneda.obj Y)).2
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
    have hP' : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj Y) :=
      (isSheaf_iff_isSheaf_of_type _ _).1 hP
    have hr : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology T :=
      Precoverage.generate_mem_toGrothendieck p.singleton_mem_fppfPrecoverage
    have hsep : Presieve.IsSeparatedFor (yoneda.obj Y)
        (Sieve.generate (Presieve.singleton p)).arrows :=
      hP'.isSeparated _ hr
    have hsep' : Presieve.IsSeparatedFor (yoneda.obj Y) (Presieve.singleton p) :=
      Presieve.isSeparatedFor_iff_generate.mpr hsep
    exact Presieve.isSeparatedFor_singleton.mp hsep' h
  -- Point assignment via descended maps, with the covering data remembered.
  have hPointExists : ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
      ∃ (ψ : T ⟶ Y) (R_x : SpaceRep v (pointTrans W.toSchPseudofunctor T x))
        (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R_x.space) (p : Z ⟶ T) (a : Z ⟶ V),
        Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
        yoneda.map a = e.hom ≫ R_x.toSource ∧ e.hom ≫ R_x.toBase = yoneda.map p ∧
        p ≫ ψ = a ≫ q := by
    intro T x
    obtain ⟨R_x, Z, e, p, a, hFlat, hLfp, hSurj, ha_eq, hp_eq, hcompat⟩ := hCover T x
    haveI : Flat p := hFlat
    haveI : LocallyOfFinitePresentation p := hLfp
    haveI : Surjective p := hSurj
    obtain ⟨ψ, hψ⟩ := hDescend p (a ≫ q) hcompat
    exact ⟨ψ, R_x, Z, e, p, a, hFlat, hLfp, hSurj, ha_eq, hp_eq, hψ⟩
  choose pointK Rk Zk ek pk ak hFlatK hLfpK hSurjK haK hpK hψK using hPointExists
  -- Point assignment is functorial; the descended map and its properties follow.
  have hMapEq : ∀ (V' : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {x y : W.toSchPseudofunctor.obj V'}, (x ⟶ y) →
      pointK V'.as.unop x = pointK V'.as.unop y := by
    intro V' x y k
    let T := V'.as.unop
    have hT : T = V'.as.unop := rfl
    -- Covers for `x` and `y`.
    let R₁ := Rk T x
    let Z₁ := Zk T x
    let e₁ := ek T x
    let p₁ := pk T x
    let a₁ := ak T x
    let ψ₁ := pointK T x
    let R₂ := Rk T y
    let Z₂ := Zk T y
    let e₂ := ek T y
    let p₂ := pk T y
    let a₂ := ak T y
    let ψ₂ := pointK T y
    have hFlat₁ : Flat p₁ := hFlatK T x
    have hLfp₁ : LocallyOfFinitePresentation p₁ := hLfpK T x
    have hSurj₁ : Surjective p₁ := hSurjK T x
    have hFlat₂ : Flat p₂ := hFlatK T y
    have hLfp₂ : LocallyOfFinitePresentation p₂ := hLfpK T y
    have hSurj₂ : Surjective p₂ := hSurjK T y
    have hψ₁ : p₁ ≫ ψ₁ = a₁ ≫ q := hψK T x
    have hψ₂ : p₂ ≫ ψ₂ = a₂ ≫ q := hψK T y
    -- Fibre product of the two covers.
    let W₀ := Limits.pullback p₁ p₂
    let q₁ : W₀ ⟶ Z₁ := Limits.pullback.fst p₁ p₂
    let q₂ : W₀ ⟶ Z₂ := Limits.pullback.snd p₁ p₂
    have hcond : q₁ ≫ p₁ = q₂ ≫ p₂ := Limits.pullback.condition
    haveI : Flat p₁ := hFlat₁
    haveI : Flat p₂ := hFlat₂
    -- Base-change instances (expected from stability under base change).
    have hFlatq₁ : Flat q₁ := by
      infer_instance
    have hLfpq₁ : LocallyOfFinitePresentation q₁ := by
      infer_instance
    have hSurjq₁ : Surjective q₁ := by
      infer_instance
    haveI : Flat p₁ := hFlat₁
    haveI : Flat q₁ := hFlatq₁
    -- Reduce to an equality over the fibre product.
    have hW₀ : q₁ ≫ (p₁ ≫ ψ₁) = q₁ ≫ (p₁ ≫ ψ₂) := by
      have heq₁ : q₁ ≫ (p₁ ≫ ψ₁) = (q₁ ≫ a₁) ≫ q := by
        rw [hψ₁, ← Category.assoc]
      have heq₂ : q₁ ≫ (p₁ ≫ ψ₂) = (q₂ ≫ a₂) ≫ q := by
        rw [← Category.assoc, hcond, Category.assoc, hψ₂, ← Category.assoc]
      rw [heq₁, heq₂]
      -- Points of the two representing spaces over `W₀`.
      have ha₁ := haK T x
      have hp₁' := hpK T x
      have ha₂ := haK T y
      have hp₂' := hpK T y
      let rZ₁ : R₁.space.obj (Opposite.op Z₁) := (e₁.hom.app (Opposite.op Z₁)) (𝟙 Z₁)
      let rZ₂ : R₂.space.obj (Opposite.op Z₂) := (e₂.hom.app (Opposite.op Z₂)) (𝟙 Z₂)
      have hsrcZ₁ : R₁.toSource.app (Opposite.op Z₁) rZ₁ = a₁ := by
        have h := congrArg (fun α => (α.app (Opposite.op Z₁)) (𝟙 Z₁)) ha₁
        simp only [CategoryTheory.comp_apply, CategoryTheory.yoneda_map_app,
          CategoryTheory.Category.id_comp] at h
        exact h.symm
      have hbaseZ₁ : R₁.toBase.app (Opposite.op Z₁) rZ₁ = p₁ := by
        have h := congrArg (fun α => (α.app (Opposite.op Z₁)) (𝟙 Z₁)) hp₁'
        simp only [CategoryTheory.comp_apply, CategoryTheory.yoneda_map_app,
          CategoryTheory.Category.id_comp] at h
        exact h
      have hsrcZ₂ : R₂.toSource.app (Opposite.op Z₂) rZ₂ = a₂ := by
        have h := congrArg (fun α => (α.app (Opposite.op Z₂)) (𝟙 Z₂)) ha₂
        simp only [CategoryTheory.comp_apply, CategoryTheory.yoneda_map_app,
          CategoryTheory.Category.id_comp] at h
        exact h.symm
      have hbaseZ₂ : R₂.toBase.app (Opposite.op Z₂) rZ₂ = p₂ := by
        have h := congrArg (fun α => (α.app (Opposite.op Z₂)) (𝟙 Z₂)) hp₂'
        simp only [CategoryTheory.comp_apply, CategoryTheory.yoneda_map_app,
          CategoryTheory.Category.id_comp] at h
        exact h
      let r₁' : R₁.space.obj (Opposite.op W₀) := R₁.space.map q₁.op rZ₁
      let r₂' : R₂.space.obj (Opposite.op W₀) := R₂.space.map q₂.op rZ₂
      have hsrc₁' : R₁.toSource.app (Opposite.op W₀) r₁' = q₁ ≫ a₁ := by
        have hnat := R₁.toSource.naturality q₁.op
        have h := congrArg (fun f => f rZ₁) hnat
        simp only [CategoryTheory.comp_apply] at h
        rw [hsrcZ₁] at h
        exact h
      have hbase₁' : R₁.toBase.app (Opposite.op W₀) r₁' = q₁ ≫ p₁ := by
        have hnat := R₁.toBase.naturality q₁.op
        have h := congrArg (fun f => f rZ₁) hnat
        simp only [CategoryTheory.comp_apply] at h
        rw [hbaseZ₁] at h
        exact h
      have hsrc₂' : R₂.toSource.app (Opposite.op W₀) r₂' = q₂ ≫ a₂ := by
        have hnat := R₂.toSource.naturality q₂.op
        have h := congrArg (fun f => f rZ₂) hnat
        simp only [CategoryTheory.comp_apply] at h
        rw [hsrcZ₂] at h
        exact h
      have hbase₂' : R₂.toBase.app (Opposite.op W₀) r₂' = q₂ ≫ p₂ := by
        have hnat := R₂.toBase.naturality q₂.op
        have h := congrArg (fun f => f rZ₂) hnat
        simp only [CategoryTheory.comp_apply] at h
        rw [hbaseZ₂] at h
        exact h
      let o₁' := R₁.objOf r₁'
      let o₂' := R₂.objOf r₂'
      have hM₁ : pt (yoneda.obj V) o₁'.fst = q₁ ≫ a₁ := hsrc₁'
      have hM₂ : pt (yoneda.obj V) o₂'.fst = q₂ ≫ a₂ := hsrc₂'
      have hN₁ : pt (yoneda.obj T) o₁'.snd = q₁ ≫ p₁ := hbase₁'
      have hN₂ : pt (yoneda.obj T) o₂'.snd = q₂ ≫ p₂ := hbase₂'
      have hN : o₁'.snd = o₂'.snd := by
        have hpt : pt (yoneda.obj T) o₁'.snd = pt (yoneda.obj T) o₂'.snd := by
          rw [hN₁, hN₂, hcond]
        exact ULift.ext (CategoryTheory.Discrete.ext hpt)
      -- Iso between the `W`-points from `x ≅ y`.
      have isoT : ((pointTrans W.toSchPseudofunctor T x).app ⟨Opposite.op W₀⟩).toFunctor.obj o₁'.snd ≅
          ((pointTrans W.toSchPseudofunctor T y).app ⟨Opposite.op W₀⟩).toFunctor.obj o₂'.snd := by
        have h1 : ((pointTrans W.toSchPseudofunctor T x).app ⟨Opposite.op W₀⟩).toFunctor.obj o₁'.snd =
            (W.toSchPseudofunctor.map (q₁ ≫ p₁).op.toLoc).toFunctor.obj x := by
          show (W.toSchPseudofunctor.map (pt (yoneda.obj T) o₁'.snd).op.toLoc).toFunctor.obj x = _
          rw [hN₁]
        have h2 : ((pointTrans W.toSchPseudofunctor T y).app ⟨Opposite.op W₀⟩).toFunctor.obj o₂'.snd =
            (W.toSchPseudofunctor.map (q₁ ≫ p₁).op.toLoc).toFunctor.obj y := by
          show (W.toSchPseudofunctor.map (pt (yoneda.obj T) o₂'.snd).op.toLoc).toFunctor.obj y = _
          rw [hN₂, hcond]
        rw [h1, h2]
        haveI : IsIso k := inferInstance
        have hIso : x ≅ y := ⟨k, inv k, CategoryTheory.IsIso.hom_inv_id k,
          CategoryTheory.IsIso.inv_hom_id k⟩
        exact (W.toSchPseudofunctor.map (q₁ ≫ p₁).op.toLoc).toFunctor.mapIso hIso
      have isoV : ((v.app ⟨Opposite.op W₀⟩).toFunctor.obj o₁'.fst) ≅
          ((v.app ⟨Opposite.op W₀⟩).toFunctor.obj o₂'.fst) :=
        o₁'.iso.trans (isoT.trans o₂'.iso.symm)
      exact hFact hM₁ hM₂ isoV
    have h₁ : p₁ ≫ ψ₁ = p₁ ≫ ψ₂ := by
      haveI : LocallyOfFinitePresentation q₁ := hLfpq₁
      haveI : Surjective q₁ := hSurjq₁
      exact hDescendUniq q₁ hW₀
    haveI : LocallyOfFinitePresentation p₁ := hLfp₁
    haveI : Surjective p₁ := hSurj₁
    exact hDescendUniq p₁ h₁
  have hPullEq : ∀ {V' W' : LocallyDiscrete Scheme.{u}ᵒᵖ} (v' : V' ⟶ W')
      (x : W.toSchPseudofunctor.obj V'),
      pointK W'.as.unop ((W.toSchPseudofunctor.map v').toFunctor.obj x) =
        v'.as.unop ≫ pointK V'.as.unop x := by
    intro V' W' v' x
    let T₁ := V'.as.unop
    let T₂ := W'.as.unop
    let f : T₂ ⟶ T₁ := v'.as.unop
    let x₁ := x
    let x₂ := (W.toSchPseudofunctor.map v').toFunctor.obj x₁
    -- Covers.
    let R₁ := Rk T₁ x₁
    let Z₁ := Zk T₁ x₁
    let e₁ := ek T₁ x₁
    let p₁ := pk T₁ x₁
    let a₁ := ak T₁ x₁
    let ψ₁ := pointK T₁ x₁
    let R₂ := Rk T₂ x₂
    let Z₂ := Zk T₂ x₂
    let e₂ := ek T₂ x₂
    let p₂ := pk T₂ x₂
    let a₂ := ak T₂ x₂
    let ψ₂ := pointK T₂ x₂
    have hFlat₁ : Flat p₁ := hFlatK T₁ x₁
    have hLfp₁ : LocallyOfFinitePresentation p₁ := hLfpK T₁ x₁
    have hSurj₁ : Surjective p₁ := hSurjK T₁ x₁
    have hFlat₂ : Flat p₂ := hFlatK T₂ x₂
    have hLfp₂ : LocallyOfFinitePresentation p₂ := hLfpK T₂ x₂
    have hSurj₂ : Surjective p₂ := hSurjK T₂ x₂
    have hψ₁ : p₁ ≫ ψ₁ = a₁ ≫ q := hψK T₁ x₁
    have hψ₂ : p₂ ≫ ψ₂ = a₂ ≫ q := hψK T₂ x₂
    -- Fibre product of `p₁` and `p₂ ∘ f` over `T₁`.
    let W₀ := Limits.pullback p₁ (p₂ ≫ f)
    let q₁ : W₀ ⟶ Z₁ := Limits.pullback.fst p₁ (p₂ ≫ f)
    let q₂ : W₀ ⟶ Z₂ := Limits.pullback.snd p₁ (p₂ ≫ f)
    have hcond : q₁ ≫ p₁ = q₂ ≫ (p₂ ≫ f) := Limits.pullback.condition
    have hFlatq₂ : Flat q₂ := by
      haveI : Flat p₁ := hFlat₁
      infer_instance
    have hLfpq₂ : LocallyOfFinitePresentation q₂ := by
      haveI : Flat p₁ := hFlat₁
      infer_instance
    have hSurjq₂ : Surjective q₂ := by
      haveI : Flat p₁ := hFlat₁
      infer_instance
    haveI : Flat p₂ := hFlat₂
    haveI : Flat q₂ := hFlatq₂
    -- Reduce to an equality over the fibre product.
    have hW₀ : q₂ ≫ (p₂ ≫ ψ₂) = q₂ ≫ (p₂ ≫ (f ≫ ψ₁)) := by
      have heq₂ : q₂ ≫ (p₂ ≫ ψ₂) = (q₂ ≫ a₂) ≫ q := by
        rw [hψ₂, ← Category.assoc]
      have heq₁ : q₂ ≫ (p₂ ≫ (f ≫ ψ₁)) = (q₁ ≫ a₁) ≫ q := by
        rw [← Category.assoc, ← Category.assoc, Category.assoc q₂ p₂ f, ← hcond,
          Category.assoc, hψ₁, ← Category.assoc]
      rw [heq₂, heq₁]
      have ha₁ := haK T₁ x₁
      have hp₁' := hpK T₁ x₁
      have ha₂ := haK T₂ x₂
      have hp₂' := hpK T₂ x₂
      let rZ₁ : R₁.space.obj (Opposite.op Z₁) := (e₁.hom.app (Opposite.op Z₁)) (𝟙 Z₁)
      let rZ₂ : R₂.space.obj (Opposite.op Z₂) := (e₂.hom.app (Opposite.op Z₂)) (𝟙 Z₂)
      have hsrcZ₁ : R₁.toSource.app (Opposite.op Z₁) rZ₁ = a₁ := by
        have h := congrArg (fun α => (α.app (Opposite.op Z₁)) (𝟙 Z₁)) ha₁
        simp only [CategoryTheory.comp_apply, CategoryTheory.yoneda_map_app,
          CategoryTheory.Category.id_comp] at h
        exact h.symm
      have hbaseZ₁ : R₁.toBase.app (Opposite.op Z₁) rZ₁ = p₁ := by
        have h := congrArg (fun α => (α.app (Opposite.op Z₁)) (𝟙 Z₁)) hp₁'
        simp only [CategoryTheory.comp_apply, CategoryTheory.yoneda_map_app,
          CategoryTheory.Category.id_comp] at h
        exact h
      have hsrcZ₂ : R₂.toSource.app (Opposite.op Z₂) rZ₂ = a₂ := by
        have h := congrArg (fun α => (α.app (Opposite.op Z₂)) (𝟙 Z₂)) ha₂
        simp only [CategoryTheory.comp_apply, CategoryTheory.yoneda_map_app,
          CategoryTheory.Category.id_comp] at h
        exact h.symm
      have hbaseZ₂ : R₂.toBase.app (Opposite.op Z₂) rZ₂ = p₂ := by
        have h := congrArg (fun α => (α.app (Opposite.op Z₂)) (𝟙 Z₂)) hp₂'
        simp only [CategoryTheory.comp_apply, CategoryTheory.yoneda_map_app,
          CategoryTheory.Category.id_comp] at h
        exact h
      let r₁' : R₁.space.obj (Opposite.op W₀) := R₁.space.map q₁.op rZ₁
      let r₂' : R₂.space.obj (Opposite.op W₀) := R₂.space.map q₂.op rZ₂
      have hsrc₁' : R₁.toSource.app (Opposite.op W₀) r₁' = q₁ ≫ a₁ := by
        have hnat := R₁.toSource.naturality q₁.op
        have h := congrArg (fun f => f rZ₁) hnat
        simp only [CategoryTheory.comp_apply] at h
        rw [hsrcZ₁] at h
        exact h
      have hbase₁' : R₁.toBase.app (Opposite.op W₀) r₁' = q₁ ≫ p₁ := by
        have hnat := R₁.toBase.naturality q₁.op
        have h := congrArg (fun f => f rZ₁) hnat
        simp only [CategoryTheory.comp_apply] at h
        rw [hbaseZ₁] at h
        exact h
      have hsrc₂' : R₂.toSource.app (Opposite.op W₀) r₂' = q₂ ≫ a₂ := by
        have hnat := R₂.toSource.naturality q₂.op
        have h := congrArg (fun f => f rZ₂) hnat
        simp only [CategoryTheory.comp_apply] at h
        rw [hsrcZ₂] at h
        exact h
      have hbase₂' : R₂.toBase.app (Opposite.op W₀) r₂' = q₂ ≫ p₂ := by
        have hnat := R₂.toBase.naturality q₂.op
        have h := congrArg (fun f => f rZ₂) hnat
        simp only [CategoryTheory.comp_apply] at h
        rw [hbaseZ₂] at h
        exact h
      let o₁' := R₁.objOf r₁'
      let o₂' := R₂.objOf r₂'
      have hM₁ : pt (yoneda.obj V) o₁'.fst = q₁ ≫ a₁ := hsrc₁'
      have hM₂ : pt (yoneda.obj V) o₂'.fst = q₂ ≫ a₂ := hsrc₂'
      have hN₁ : pt (yoneda.obj T₁) o₁'.snd = q₁ ≫ p₁ := hbase₁'
      have hN₂ : pt (yoneda.obj T₂) o₂'.snd = q₂ ≫ p₂ := hbase₂'
      have isoT : ((pointTrans W.toSchPseudofunctor T₁ x₁).app ⟨Opposite.op W₀⟩).toFunctor.obj o₁'.snd ≅
          ((pointTrans W.toSchPseudofunctor T₂ x₂).app ⟨Opposite.op W₀⟩).toFunctor.obj o₂'.snd := by
        have h1 : ((pointTrans W.toSchPseudofunctor T₁ x₁).app ⟨Opposite.op W₀⟩).toFunctor.obj o₁'.snd =
            (W.toSchPseudofunctor.map (q₁ ≫ p₁).op.toLoc).toFunctor.obj x₁ := by
          show (W.toSchPseudofunctor.map (pt (yoneda.obj T₁) o₁'.snd).op.toLoc).toFunctor.obj x₁ = _
          rw [hN₁]
        have h2 : ((pointTrans W.toSchPseudofunctor T₂ x₂).app ⟨Opposite.op W₀⟩).toFunctor.obj o₂'.snd ≅
            (W.toSchPseudofunctor.map (q₁ ≫ p₁).op.toLoc).toFunctor.obj x₁ := by
          show (W.toSchPseudofunctor.map (pt (yoneda.obj T₂) o₂'.snd).op.toLoc).toFunctor.obj x₂ ≅ _
          rw [hN₂]
          show (W.toSchPseudofunctor.map (q₂ ≫ p₂).op.toLoc).toFunctor.obj
              ((W.toSchPseudofunctor.map v').toFunctor.obj x₁) ≅ _
          have h : v' ≫ (q₂ ≫ p₂).op.toLoc = (q₁ ≫ p₁).op.toLoc := by
            have h1 : q₁ ≫ p₁ = q₂ ≫ (p₂ ≫ v'.as.unop) := hcond
            rw [h1]
            rfl
          rw [← h]
          exact ((Cat.Hom.toNatIso (W.toSchPseudofunctor.mapComp v' (q₂ ≫ p₂).op.toLoc)).app x₁).symm
        rw [h1]
        exact h2.symm
      have isoV : ((v.app ⟨Opposite.op W₀⟩).toFunctor.obj o₁'.fst) ≅
          ((v.app ⟨Opposite.op W₀⟩).toFunctor.obj o₂'.fst) :=
        o₁'.iso.trans (isoT.trans o₂'.iso.symm)
      exact (hFact hM₁ hM₂ isoV).symm
    have h₁ : p₂ ≫ ψ₂ = p₂ ≫ (f ≫ ψ₁) := by
      haveI : LocallyOfFinitePresentation q₂ := hLfpq₂
      haveI : Surjective q₂ := hSurjq₂
      exact hDescendUniq q₂ hW₀
    haveI : LocallyOfFinitePresentation p₂ := hLfp₂
    haveI : Surjective p₂ := hSurj₂
    exact hDescendUniq p₂ h₁
  -- The descended morphism `w : W ⟶ h_U`.
  let w : StackInGroupoids.Hom W (schemeStack Y) :=
    schemeStackHomOfPoints (fun V x => pointK V.as.unop x) hMapEq hPullEq
  have hwApp : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : W.toSchPseudofunctor.obj b),
      pt (yoneda.obj Y) ((w.app b).toFunctor.obj x) = pointK b.as.unop x := fun b x => rfl
  -- Compatibility on `V`-points: `w` sends the `v`-image of `s : S ⟶ V` to `s ≫ q`.
  have hCompatPoint : ∀ (S : Scheme.{u}) (s : S ⟶ V),
      pointK S ((v.app ⟨Opposite.op S⟩).toFunctor.obj (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op S⟩ from ⟨⟨s⟩⟩)) =
        s ≫ q := by
    intro S s
    let xS := (v.app ⟨Opposite.op S⟩).toFunctor.obj (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op S⟩ from ⟨⟨s⟩⟩)
    let Rx := Rk S xS
    let Z := Zk S xS
    let e := ek S xS
    let p := pk S xS
    let a := ak S xS
    let ψ := pointK S xS
    have hFlat : Flat p := hFlatK S xS
    have hLfp : LocallyOfFinitePresentation p := hLfpK S xS
    have hSurj : Surjective p := hSurjK S xS
    have ha : yoneda.map a = e.hom ≫ Rx.toSource := haK S xS
    have hp : e.hom ≫ Rx.toBase = yoneda.map p := hpK S xS
    have hψ : p ≫ ψ = a ≫ q := hψK S xS
    haveI : Flat p := hFlat
    haveI : LocallyOfFinitePresentation p := hLfp
    haveI : Surjective p := hSurj
    apply hDescendUniq p
    rw [hψ]
    -- Reduce to `(p ≫ s) ≫ q = a ≫ q` via `hFact`.
    let hr : Rx.space.obj (Opposite.op Z) := (e.hom.app (Opposite.op Z)) (𝟙 Z)
    let o := Rx.objOf hr
    have hb : pt (yoneda.obj V) o.fst = a := by
      have h1 : Rx.toSource.app (Opposite.op Z) hr = a := by
        have h := congrArg (fun α => (α.app (Opposite.op Z)) (𝟙 Z)) ha
        simpa using h.symm
      exact h1
    have hbase : pt (yoneda.obj V) (⟨⟨p ≫ s⟩⟩ : (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op Z⟩) = p ≫ s :=
      rfl
    have hM₁ : pt (yoneda.obj V) (⟨⟨p ≫ s⟩⟩ : (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op Z⟩) = p ≫ s := rfl
    have hM₂ : pt (yoneda.obj V) o.fst = a := hb
    have hc : pt (yoneda.obj S) o.snd = p := by
      have h1 : Rx.toBase.app (Opposite.op Z) hr = p := by
        have h := congrArg (fun α => (α.app (Opposite.op Z)) (𝟙 Z)) hp
        simpa using h
      exact h1
    have hT : ((pointTrans W.toSchPseudofunctor S xS).app ⟨Opposite.op Z⟩).toFunctor.obj o.snd =
        (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj xS := by
      show (W.toSchPseudofunctor.map (pt (yoneda.obj S) o.snd).op.toLoc).toFunctor.obj xS = _
      rw [hc]
    have hV : ((v.app ⟨Opposite.op Z⟩).toFunctor.obj (⟨⟨p ≫ s⟩⟩ : (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op Z⟩)) ≅
        (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj xS := by
      exact (Cat.Hom.toNatIso (v.naturality p.op.toLoc)).app (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op S⟩ from ⟨⟨s⟩⟩)
    have isoV : ((v.app ⟨Opposite.op Z⟩).toFunctor.obj (⟨⟨p ≫ s⟩⟩ : (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op Z⟩)) ≅
        ((v.app ⟨Opposite.op Z⟩).toFunctor.obj o.fst) :=
      hV.trans (hT ▸ o.iso).symm
    have hFactEq : (p ≫ s) ≫ q = a ≫ q := hFact hM₁ hM₂ isoV
    rw [← Category.assoc]
    exact hFactEq.symm
  have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))) := by
    refine ⟨{
      app := fun a => (Cat.Hom.isoMk (NatIso.ofComponents
        (fun sObj => ?_) (fun {X Y} k => by
          apply CategoryTheory.Discrete.hom_eq
          ))).hom
      naturality := by
        intro a b f
        apply CategoryTheory.Cat.Hom₂.ext
        ext sObj
        exact CategoryTheory.Discrete.hom_eq
    }⟩
    ·
      have hEq : pt (yoneda.obj Y) (((v.vcomp w).app a).toFunctor.obj sObj) =
          pt (yoneda.obj Y) (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app a).toFunctor.obj sObj) := by
        have h1 : pt (yoneda.obj Y) (((v.vcomp w).app a).toFunctor.obj sObj) =
            pointK a.as.unop ((v.app a).toFunctor.obj sObj) := rfl
        have h2 : pt (yoneda.obj Y) (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app a).toFunctor.obj sObj) =
            pt (yoneda.obj V) sObj ≫ q := rfl
        rw [h1, h2]
        exact hCompatPoint a.as.unop (pt (yoneda.obj V) sObj)
      exact CategoryTheory.eqToIso (ULift.ext (CategoryTheory.Discrete.ext hEq))
  refine ⟨w, hmod, ?_⟩
  intro S s
  exact hCompatPoint S s

end HodgeAtoms.Stack
