module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import Hironaka.AnalyticSpace.KSpace
import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.Algebra.Order.Monoid.Submonoid
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.Data.FunLike.Fintype
import Mathlib.RingTheory.LocalRing.LocalSubring
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Sheaves.Abelian
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.GroupTheory.Finiteness

/-!
# Affine categorical moduli space of a well-nigh affine stack

Stacks Project, Lemma 106.13.4 (Tag 0DUP): from the finite locally free groupoid
`R ⇉ V` of a well-nigh affine presentation and the spectrum `U` of its ring of
invariants, there is a morphism `w : W ⟶ h_U` whose composite with `v` is
modification-related to the invariants map `q : V ⟶ U`, and which is initial among
morphisms from `W` to affine schemes.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- From the groupoid of a well-nigh affine presentation and the spectrum of its invariants,
there is a morphism `w : W ⟶ h_U` compatible with `q` up to modification and initial among
morphisms from `W` to affine schemes (Stacks Project, Tag 0DUP). -/
@[blueprint "well_nigh_affine_coarse_among_affines"]
theorem wellNighAffine_coarse_among_affines (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v)
    (Rrep : SpaceRep v v) (R : Scheme.{u}) (ε : yoneda.obj R ≅ Rrep.space)
    (s t : R ⟶ V) (sec : V ⟶ R)
    (ht_id : ε.hom ≫ Rrep.toBase = yoneda.map t)
    (hs_id : ε.hom ≫ Rrep.toSource = yoneda.map s)
    (hsSec : sec ≫ s = 𝟙 V) (htSec : sec ≫ t = 𝟙 V)
    (hR : IsAffine R)
    (hsFin : IsFinite s) (hsFlat : Flat s)
    (hsLfp : LocallyOfFinitePresentation s) (hsSurj : Surjective s)
    (htFin : IsFinite t) (htFlat : Flat t)
    (htLfp : LocallyOfFinitePresentation t) (htSurj : Surjective t)
    (U : Scheme.{u}) (q : V ⟶ U)
    (hUeq : U = s.affineCoequalizer t)
    (hqeq : q ≫ eqToHom hUeq = s.affineCoequalizerπ t) :
    ∃ (w : StackInGroupoids.Hom W (schemeStack U)),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (v.vcomp w)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))) ∧
      (∀ (A : Scheme.{u}) (_hA : IsAffine A)
        (h : StackInGroupoids.Hom W (schemeStack A)),
        ∃! d : U ⟶ A,
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
            h)) := by
  classical
  have hUaff : IsAffine U := by
    rw [hUeq]
    infer_instance
  have hq_comp : s ≫ q = t ≫ q := by
    have h := Scheme.Hom.affineCoequalizer_condition s t
    rw [← hqeq] at h
    rw [← Category.assoc, ← Category.assoc] at h
    -- `eqToHom hUeq` is an isomorphism, hence cancellable on the right
    exact (CategoryTheory.cancel_mono (eqToHom hUeq)).mp h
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
    obtain ⟨R_x, Z, e, p, hp_eq, hFin, hFlat, hLfp, hSurj⟩ :=
      hv.2.2 T (pointTrans W.toSchPseudofunctor T x)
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
    -- The corresponding point of the representing space `R`.
    let c : CategoryTheory.Limits.CategoricalPullback
        (v.app ⟨Opposite.op Y⟩).toFunctor (v.app ⟨Opposite.op Y⟩).toFunctor :=
      ⟨o₁.fst, o₂.fst, iso⟩
    let r : Rrep.space.obj (Opposite.op Y) := Rrep.pointOf c
    have hIso : Nonempty (c ≅ Rrep.objOf r) := by
      have h1 : Rrep.pointOf c = Rrep.pointOf (Rrep.objOf r) := by
        rw [SpaceRep.pointOf_objOf]
      exact (SpaceRep.pointOf_eq_iff (R := Rrep)).mp h1
    obtain ⟨f⟩ := hIso
    have hfst : Rrep.toSource.app (Opposite.op Y) r = p₁ ≫ a := by
      have h := hom_eq (yoneda.obj V) f.hom.fst
      show pt (yoneda.obj V) (Rrep.objOf r).fst = p₁ ≫ a
      rw [← h]
      exact hb₁
    have hsnd' : Rrep.toBase.app (Opposite.op Y) r = p₂ ≫ a := by
      have h := hom_eq (yoneda.obj V) f.hom.snd
      show pt (yoneda.obj V) (Rrep.objOf r).snd = p₂ ≫ a
      rw [← h]
      exact hb₂
    let ρ : Y ⟶ R := (ε.inv.app (Opposite.op Y)) r
    have hρs : ρ ≫ s = p₁ ≫ a := by
      have h1 : Rrep.toSource.app (Opposite.op Y) ((ε.hom.app (Opposite.op Y)) ρ) = ρ ≫ s := by
        have h := congrArg (fun α => (α.app (Opposite.op Y)) ρ) hs_id
        simpa using h
      have h2 : (ε.hom.app (Opposite.op Y)) ρ = r := by
        have h := congrArg (fun α => (α.app (Opposite.op Y)) r) ε.inv_hom_id
        exact h
      rw [h2] at h1
      rw [h1] at hfst
      exact hfst
    have hρt : ρ ≫ t = p₂ ≫ a := by
      have h1 : Rrep.toBase.app (Opposite.op Y) ((ε.hom.app (Opposite.op Y)) ρ) = ρ ≫ t := by
        have h := congrArg (fun α => (α.app (Opposite.op Y)) ρ) ht_id
        simpa using h
      have h2 : (ε.hom.app (Opposite.op Y)) ρ = r := by
        have h := congrArg (fun α => (α.app (Opposite.op Y)) r) ε.inv_hom_id
        exact h
      rw [h2] at h1
      rw [h1] at hsnd'
      exact hsnd'
    calc p₁ ≫ (a ≫ q) = (p₁ ≫ a) ≫ q := by rw [Category.assoc]
      _ = (ρ ≫ s) ≫ q := by rw [hρs]
      _ = ρ ≫ (s ≫ q) := by rw [Category.assoc]
      _ = ρ ≫ (t ≫ q) := by rw [hq_comp]
      _ = (ρ ≫ t) ≫ q := by rw [← Category.assoc]
      _ = (p₂ ≫ a) ≫ q := by rw [hρt]
      _ = p₂ ≫ (a ≫ q) := by rw [← Category.assoc]
  -- Descent along a singleton fppf cover for sections of `yoneda.obj U`.
  have hDescend : ∀ {T Z : Scheme.{u}} (p : Z ⟶ T) [Flat p]
      [LocallyOfFinitePresentation p] [Surjective p] (φ : Z ⟶ U),
      (∀ {Y : Scheme.{u}} (p₁ p₂ : Y ⟶ Z), p₁ ≫ p = p₂ ≫ p →
        p₁ ≫ φ = p₂ ≫ φ) → ∃ ψ : T ⟶ U, p ≫ ψ = φ := by
    intro T Z p hFlat hLfp hSurj φ hcompat
    have hP : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj U) :=
      (isSheaf_iff_isSheaf_of_type _ (yoneda.obj U)).2
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
    have hP' : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj U) :=
      (isSheaf_iff_isSheaf_of_type _ _).1 hP
    have hr : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology T :=
      Precoverage.generate_mem_toGrothendieck p.singleton_mem_fppfPrecoverage
    have hfor : Presieve.IsSheafFor (yoneda.obj U) (Presieve.singleton p) :=
      hP'.isSheafFor _ hr
    have hfor' := (Presieve.isSheafFor_singleton.mp hfor) φ
      (fun {Y} p₁ p₂ h' => hcompat p₁ p₂ h')
    exact ⟨hfor'.choose, hfor'.choose_spec.1⟩
  have hDescendUniq : ∀ {T Z : Scheme.{u}} (p : Z ⟶ T) [Flat p]
      [LocallyOfFinitePresentation p] [Surjective p] {ψ₁ ψ₂ : T ⟶ U},
      p ≫ ψ₁ = p ≫ ψ₂ → ψ₁ = ψ₂ := by
    intro T Z p hFlat hLfp hSurj ψ₁ ψ₂ h
    have hP : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj U) :=
      (isSheaf_iff_isSheaf_of_type _ (yoneda.obj U)).2
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
    have hP' : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj U) :=
      (isSheaf_iff_isSheaf_of_type _ _).1 hP
    have hr : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology T :=
      Precoverage.generate_mem_toGrothendieck p.singleton_mem_fppfPrecoverage
    have hsep : Presieve.IsSeparatedFor (yoneda.obj U)
        (Sieve.generate (Presieve.singleton p)).arrows :=
      hP'.isSeparated _ hr
    have hsep' : Presieve.IsSeparatedFor (yoneda.obj U) (Presieve.singleton p) :=
      Presieve.isSeparatedFor_iff_generate.mpr hsep
    exact Presieve.isSeparatedFor_singleton.mp hsep' h
  -- Point assignment via descended maps, with the covering data remembered.
  have hPointExists : ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
      ∃ (ψ : T ⟶ U) (R_x : SpaceRep v (pointTrans W.toSchPseudofunctor T x))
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
  -- If two `V`-points over `Y` have isomorphic images in `W`, they agree after `q`.
  have hFact : ∀ {Y : Scheme.{u}} {b₁ b₂ : Y ⟶ V}
      {M₁ M₂ : (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op Y⟩},
      pt (yoneda.obj V) M₁ = b₁ → pt (yoneda.obj V) M₂ = b₂ →
      ((v.app ⟨Opposite.op Y⟩).toFunctor.obj M₁ ≅
        (v.app ⟨Opposite.op Y⟩).toFunctor.obj M₂) →
      b₁ ≫ q = b₂ ≫ q := by
    intro Y b₁ b₂ M₁ M₂ hb₁ hb₂ iso
    let c : CategoryTheory.Limits.CategoricalPullback
        (v.app ⟨Opposite.op Y⟩).toFunctor (v.app ⟨Opposite.op Y⟩).toFunctor :=
      ⟨M₁, M₂, iso⟩
    let r : Rrep.space.obj (Opposite.op Y) := Rrep.pointOf c
    have hIso : Nonempty (c ≅ Rrep.objOf r) := by
      have h1 : Rrep.pointOf c = Rrep.pointOf (Rrep.objOf r) := by
        rw [SpaceRep.pointOf_objOf]
      exact (SpaceRep.pointOf_eq_iff (R := Rrep)).mp h1
    obtain ⟨f⟩ := hIso
    have hfst : Rrep.toSource.app (Opposite.op Y) r = b₁ := by
      have h := hom_eq (yoneda.obj V) f.hom.fst
      show pt (yoneda.obj V) (Rrep.objOf r).fst = b₁
      rw [← h]
      exact hb₁
    have hsnd' : Rrep.toBase.app (Opposite.op Y) r = b₂ := by
      have h := hom_eq (yoneda.obj V) f.hom.snd
      show pt (yoneda.obj V) (Rrep.objOf r).snd = b₂
      rw [← h]
      exact hb₂
    let ρ : Y ⟶ R := (ε.inv.app (Opposite.op Y)) r
    have hρs : ρ ≫ s = b₁ := by
      have h1 : Rrep.toSource.app (Opposite.op Y) ((ε.hom.app (Opposite.op Y)) ρ) = ρ ≫ s := by
        have h := congrArg (fun α => (α.app (Opposite.op Y)) ρ) hs_id
        simpa using h
      have h2 : (ε.hom.app (Opposite.op Y)) ρ = r := by
        have h := congrArg (fun α => (α.app (Opposite.op Y)) r) ε.inv_hom_id
        exact h
      rw [h2] at h1
      rw [h1] at hfst
      exact hfst
    have hρt : ρ ≫ t = b₂ := by
      have h1 : Rrep.toBase.app (Opposite.op Y) ((ε.hom.app (Opposite.op Y)) ρ) = ρ ≫ t := by
        have h := congrArg (fun α => (α.app (Opposite.op Y)) ρ) ht_id
        simpa using h
      have h2 : (ε.hom.app (Opposite.op Y)) ρ = r := by
        have h := congrArg (fun α => (α.app (Opposite.op Y)) r) ε.inv_hom_id
        exact h
      rw [h2] at h1
      rw [h1] at hsnd'
      exact hsnd'
    calc b₁ ≫ q = (ρ ≫ s) ≫ q := by rw [hρs]
      _ = ρ ≫ (s ≫ q) := by rw [Category.assoc]
      _ = ρ ≫ (t ≫ q) := by rw [hq_comp]
      _ = (ρ ≫ t) ≫ q := by rw [← Category.assoc]
      _ = b₂ ≫ q := by rw [hρt]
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
  let w : StackInGroupoids.Hom W (schemeStack U) :=
    schemeStackHomOfPoints (fun V x => pointK V.as.unop x) hMapEq hPullEq
  have hwApp : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : W.toSchPseudofunctor.obj b),
      pt (yoneda.obj U) ((w.app b).toFunctor.obj x) = pointK b.as.unop x := fun b x => rfl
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
      have hEq : pt (yoneda.obj U) (((v.vcomp w).app a).toFunctor.obj sObj) =
          pt (yoneda.obj U) (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app a).toFunctor.obj sObj) := by
        have h1 : pt (yoneda.obj U) (((v.vcomp w).app a).toFunctor.obj sObj) =
            pointK a.as.unop ((v.app a).toFunctor.obj sObj) := rfl
        have h2 : pt (yoneda.obj U) (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app a).toFunctor.obj sObj) =
            pt (yoneda.obj V) sObj ≫ q := rfl
        rw [h1, h2]
        exact hCompatPoint a.as.unop (pt (yoneda.obj V) sObj)
      exact CategoryTheory.eqToIso (ULift.ext (CategoryTheory.Discrete.ext hEq))
  have haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
        (h : StackInGroupoids.Hom W (schemeStack A)),
        ∃! d : U ⟶ A,
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
            h) := by
    intro A _hA h
    let phi : V ⟶ A :=
      pt (yoneda.obj A) (((v.vcomp h).app ⟨Opposite.op V⟩).toFunctor.obj
        (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩))
    have hPointV : ∀ (Y : Scheme.{u}) (b : Y ⟶ V),
        pt (yoneda.obj A) (((v.vcomp h).app ⟨Opposite.op Y⟩).toFunctor.obj
          (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op Y⟩ from ⟨⟨b⟩⟩)) = b ≫ phi := by
      intro Y b
      let eta := v.vcomp h
      have hNat : ((eta.app ⟨Opposite.op Y⟩).toFunctor.obj
            (((schemeStack V).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
              (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩))) ≅
            (((schemeStack A).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
              ((eta.app ⟨Opposite.op V⟩).toFunctor.obj
                (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩))) :=
        (Cat.Hom.toNatIso (eta.naturality b.op.toLoc)).app
          (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩)
      have hF : ((schemeStack V).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩) =
          (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op Y⟩ from ⟨⟨b⟩⟩) := by
        apply ULift.ext; apply CategoryTheory.Discrete.ext
        show (yoneda.obj V).map (Opposite.op b) (𝟙 V) = b
        simp
      have hG : ((schemeStack A).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((eta.app ⟨Opposite.op V⟩).toFunctor.obj
              (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩)) =
          (show (schemeStack A).toSchPseudofunctor.obj ⟨Opposite.op Y⟩ from ⟨⟨b ≫ phi⟩⟩) := by
        apply ULift.ext; apply CategoryTheory.Discrete.ext
        show (yoneda.obj A).map (Opposite.op b) phi = b ≫ phi
        simp
      rw [hF, hG] at hNat
      exact hom_eq (yoneda.obj A) hNat.hom
    have hST : s ≫ phi = t ≫ phi := by
      have hMap : yoneda.map (s ≫ phi) = yoneda.map (t ≫ phi) := by
        apply CategoryTheory.NatTrans.ext
        ext Y r
        let hrY : Rrep.space.obj (Y) := (ε.hom.app (Y)) r
        let oY := Rrep.objOf hrY
        have hfst : pt (yoneda.obj V) oY.fst = r ≫ s := by
          have h1 : Rrep.toSource.app (Y) hrY = r ≫ s := by
            have h := congrArg (fun α => (α.app (Y)) r) hs_id
            simpa using h
          exact h1
        have hsnd : pt (yoneda.obj V) oY.snd = r ≫ t := by
          have h1 : Rrep.toBase.app (Y) hrY = r ≫ t := by
            have h := congrArg (fun α => (α.app (Y)) r) ht_id
            simpa using h
          exact h1
        have hEq : pt (yoneda.obj A) (((v.vcomp h).app ⟨Y⟩).toFunctor.obj
                (show (schemeStack V).toSchPseudofunctor.obj ⟨Y⟩ from ⟨⟨r ≫ s⟩⟩)) =
            pt (yoneda.obj A) (((v.vcomp h).app ⟨Y⟩).toFunctor.obj
                (show (schemeStack V).toSchPseudofunctor.obj ⟨Y⟩ from ⟨⟨r ≫ t⟩⟩)) := by
          have hIso : ((v.app ⟨Y⟩).toFunctor.obj oY.fst) ≅
              ((v.app ⟨Y⟩).toFunctor.obj oY.snd) := oY.iso
          have eFst : oY.fst = (show (schemeStack V).toSchPseudofunctor.obj ⟨Y⟩ from ⟨⟨r ≫ s⟩⟩) :=
            ULift.ext (CategoryTheory.Discrete.ext hfst)
          have eSnd : oY.snd = (show (schemeStack V).toSchPseudofunctor.obj ⟨Y⟩ from ⟨⟨r ≫ t⟩⟩) :=
            ULift.ext (CategoryTheory.Discrete.ext hsnd)
          rw [eFst, eSnd] at hIso
          have hIsoH := (h.app ⟨Y⟩).toFunctor.mapIso hIso
          have h1 : ((v.vcomp h).app ⟨Y⟩).toFunctor.obj
                (show (schemeStack V).toSchPseudofunctor.obj ⟨Y⟩ from ⟨⟨r ≫ s⟩⟩) ≅
              ((v.vcomp h).app ⟨Y⟩).toFunctor.obj
                (show (schemeStack V).toSchPseudofunctor.obj ⟨Y⟩ from ⟨⟨r ≫ t⟩⟩) :=
            hIsoH
          exact hom_eq (yoneda.obj A) h1.hom
        have e1 := hPointV Y.unop (r ≫ s)
        have e2 := hPointV Y.unop (r ≫ t)
        show r ≫ (s ≫ phi) = r ≫ (t ≫ phi)
        rw [← Category.assoc, ← Category.assoc]
        rw [← e1, ← e2, hEq]
      exact (inferInstance : CategoryTheory.Functor.Faithful yoneda).map_injective hMap
    have hFactor : ∀ (phi' : V ⟶ A), s ≫ phi' = t ≫ phi' →
        ∃! d : U ⟶ A, q ≫ d = phi' := by
      intro phi' hEq
      let C := s.appTop.hom.eqLocus t.appTop.hom
      have hRing : s.appTop.hom.comp phi'.appTop.hom = t.appTop.hom.comp phi'.appTop.hom := by
        have h1 := congrArg (fun f => f.appTop.hom) hEq
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at h1
        exact h1
      have hMem : ∀ c, phi'.appTop.hom c ∈ C := by
        intro c
        have h2 := RingHom.congr_fun hRing c
        simp only [RingHom.comp_apply] at h2
        exact RingHom.mem_eqLocus.mpr h2
      let dRing : Γ(A, ⊤) →+* C := phi'.appTop.hom.codRestrict C hMem
      have hSub : C.subtype.comp dRing = phi'.appTop.hom := by
        ext c
        rfl
      let d : U ⟶ A :=
        eqToHom hUeq ≫ Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv
      have hd : q ≫ d = phi' := by
        calc q ≫ d = q ≫ (eqToHom hUeq ≫ Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv) := rfl
        _ = (q ≫ eqToHom hUeq) ≫ (Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv) := by
          rw [Category.assoc]
        _ = Scheme.Hom.affineCoequalizerπ s t ≫ (Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv) := by
          rw [hqeq]
        _ = (V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom C.subtype)) ≫
              (Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv) := by
          rw [Scheme.Hom.affineCoequalizerπ_def]
        _ = V.toSpecΓ ≫ ((Spec.map (CommRingCat.ofHom C.subtype) ≫
              Spec.map (CommRingCat.ofHom dRing)) ≫ A.isoSpec.inv) := by
          simp only [Category.assoc]
        _ = V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (C.subtype.comp dRing)) ≫ A.isoSpec.inv := by
          rw [← Spec.map_comp]
          simp
        _ = V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom phi'.appTop.hom) ≫ A.isoSpec.inv := by
          rw [hSub]
        _ = phi' := by
          have h := Scheme.isoSpec_inv_naturality phi'
          have h' : Spec.map (CommRingCat.ofHom phi'.appTop.hom) ≫ A.isoSpec.inv =
              V.isoSpec.inv ≫ phi' := h
          rw [h', ← Category.assoc, Scheme.toSpecΓ_isoSpec_inv, Category.id_comp]
      refine ⟨d, hd, ?_⟩
      intro d' hd'
      have hUniq : d' = d := by
        let d'' : Spec (CommRingCat.of C) ⟶ A := (eqToIso hUeq).inv ≫ d'
        have hcomp : Scheme.Hom.affineCoequalizerπ s t ≫ d'' = phi' := by
          calc Scheme.Hom.affineCoequalizerπ s t ≫ d'' =
                (q ≫ eqToHom hUeq) ≫ ((eqToIso hUeq).inv ≫ d') := by
                rw [hqeq]
            _ = q ≫ d' := by
                simp [Category.assoc, Iso.hom_inv_id]
            _ = phi' := hd'
        have hInj : Function.Injective (Scheme.Hom.affineCoequalizerπ s t).appTop.hom := by
          have hEq : (Scheme.Hom.affineCoequalizerπ s t).appTop.hom =
              C.subtype.comp (Scheme.ΓSpecIso (CommRingCat.of ↥C)).hom.hom := by
            show (Scheme.Hom.affineCoequalizerπ s t).appTop.hom =
              ((CommRingCat.Hom.hom (Scheme.Hom.appTop s)).eqLocus
                (CommRingCat.Hom.hom (Scheme.Hom.appTop t))).subtype.comp
                  (Scheme.ΓSpecIso (CommRingCat.of ↥((CommRingCat.Hom.hom
                    (Scheme.Hom.appTop s)).eqLocus
                    (CommRingCat.Hom.hom (Scheme.Hom.appTop t))))).hom.hom
            simp [Scheme.Hom.affineCoequalizerπ_def]
          rw [hEq]
          intro a b h
          have h2 : C.subtype (((Scheme.ΓSpecIso (CommRingCat.of ↥C)).hom.hom a)) =
              C.subtype (((Scheme.ΓSpecIso (CommRingCat.of ↥C)).hom.hom b)) := h
          have h3 : (Scheme.ΓSpecIso (CommRingCat.of ↥C)).hom.hom a =
              (Scheme.ΓSpecIso (CommRingCat.of ↥C)).hom.hom b :=
            Subtype.val_injective h2
          have h4 := congrArg (Scheme.ΓSpecIso (CommRingCat.of ↥C)).inv.hom h3
          simpa using h4
        have hAppEq : d''.appTop.hom = (Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv).appTop.hom := by
          ext c
          apply hInj
          have hconstr : Scheme.Hom.affineCoequalizerπ s t ≫
              (Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv) = phi' := by
            calc Scheme.Hom.affineCoequalizerπ s t ≫
                  (Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv) =
                q ≫ d := by
                  rw [← hqeq]
                  simp [d, Category.assoc, Iso.hom_inv_id]
            _ = phi' := hd
          have e1 : (Scheme.Hom.affineCoequalizerπ s t ≫ d'').appTop.hom c =
              (Scheme.Hom.affineCoequalizerπ s t ≫
                (Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv)).appTop.hom c := by
            rw [hcomp, hconstr]
          simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
            RingHom.comp_apply] at e1
          exact e1
        have hd''Eq : d'' = Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv := by
          have hIso : (Spec (CommRingCat.of C)).isoSpec.hom ≫
              Spec.map d''.appTop ≫ A.isoSpec.inv = d'' := by
            rw [Scheme.isoSpec_inv_naturality]
            simp
          have hIso2 : (Spec (CommRingCat.of C)).isoSpec.hom ≫
              Spec.map (Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv).appTop ≫
                A.isoSpec.inv = Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv := by
            rw [Scheme.isoSpec_inv_naturality]
            simp
          rw [← hIso, ← hIso2]
          have hAppTopEq : d''.appTop =
              (Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv).appTop :=
            CommRingCat.hom_ext hAppEq
          rw [hAppTopEq]
        have hEq : d' = d := by
          calc d' = (eqToIso hUeq).hom ≫ d'' := by
                show d' = (eqToIso hUeq).hom ≫ ((eqToIso hUeq).inv ≫ d')
                rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
          _ = (eqToIso hUeq).hom ≫ (Spec.map (CommRingCat.ofHom dRing) ≫ A.isoSpec.inv) := by
              rw [hd''Eq]
          _ = d := by simp [d]
        exact hEq
      exact hUniq
    obtain ⟨d, hdQ, hUniqQ⟩ := hFactor phi hST
    have hDescendA : ∀ {T Z : Scheme.{u}} (p : Z ⟶ T) [Flat p]
        [LocallyOfFinitePresentation p] [Surjective p] (φ : Z ⟶ A),
        (∀ {Y : Scheme.{u}} (p₁ p₂ : Y ⟶ Z), p₁ ≫ p = p₂ ≫ p →
          p₁ ≫ φ = p₂ ≫ φ) → ∃ ψ : T ⟶ A, p ≫ ψ = φ := by
      intro T Z p hFlat hLfp hSurj φ hcompat
      have hP : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj A) :=
        (isSheaf_iff_isSheaf_of_type _ (yoneda.obj A)).2
          (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
      have hP' : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj A) :=
        (isSheaf_iff_isSheaf_of_type _ _).1 hP
      have hr : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology T :=
        Precoverage.generate_mem_toGrothendieck p.singleton_mem_fppfPrecoverage
      have hfor : Presieve.IsSheafFor (yoneda.obj A) (Presieve.singleton p) :=
        hP'.isSheafFor _ hr
      have hfor' := (Presieve.isSheafFor_singleton.mp hfor) φ
        (fun {Y} p₁ p₂ h' => hcompat p₁ p₂ h')
      exact ⟨hfor'.choose, hfor'.choose_spec.1⟩
    have hDescendUniqA : ∀ {T Z : Scheme.{u}} (p : Z ⟶ T) [Flat p]
        [LocallyOfFinitePresentation p] [Surjective p] {ψ₁ ψ₂ : T ⟶ A},
        p ≫ ψ₁ = p ≫ ψ₂ → ψ₁ = ψ₂ := by
      intro T Z p hFlat hLfp hSurj ψ₁ ψ₂ h
      have hP : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj A) :=
        (isSheaf_iff_isSheaf_of_type _ (yoneda.obj A)).2
          (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
      have hP' : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj A) :=
        (isSheaf_iff_isSheaf_of_type _ _).1 hP
      have hr : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology T :=
        Precoverage.generate_mem_toGrothendieck p.singleton_mem_fppfPrecoverage
      have hsep : Presieve.IsSeparatedFor (yoneda.obj A)
          (Sieve.generate (Presieve.singleton p)).arrows :=
        hP'.isSeparated _ hr
      have hsep' : Presieve.IsSeparatedFor (yoneda.obj A) (Presieve.singleton p) :=
        Presieve.isSeparatedFor_iff_generate.mpr hsep
      exact Presieve.isSeparatedFor_singleton.mp hsep' h
    have hPointEq : ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
        pointK T x ≫ d =
          pt (yoneda.obj A) ((h.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
      intro T x
      let Rx := Rk T x
      let Z := Zk T x
      let e := ek T x
      let p := pk T x
      let a := ak T x
      have hFlat : Flat p := hFlatK T x
      have hLfp : LocallyOfFinitePresentation p := hLfpK T x
      have hSurj : Surjective p := hSurjK T x
      have ha : yoneda.map a = e.hom ≫ Rx.toSource := haK T x
      have hp : e.hom ≫ Rx.toBase = yoneda.map p := hpK T x
      have hψ : p ≫ pointK T x = a ≫ q := hψK T x
      haveI : Flat p := hFlat
      haveI : LocallyOfFinitePresentation p := hLfp
      haveI : Surjective p := hSurj
      apply hDescendUniqA p
      have eL : p ≫ (pointK T x ≫ d) = a ≫ phi := by
        rw [← Category.assoc, hψ, Category.assoc, hdQ]
      have eR : p ≫ pt (yoneda.obj A) ((h.app ⟨Opposite.op T⟩).toFunctor.obj x) = a ≫ phi := by
        let hr : Rx.space.obj (Opposite.op Z) := (e.hom.app (Opposite.op Z)) (𝟙 Z)
        let o := Rx.objOf hr
        have hb : pt (yoneda.obj V) o.fst = a := by
          have h1 : Rx.toSource.app (Opposite.op Z) hr = a := by
            have h := congrArg (fun α => (α.app (Opposite.op Z)) (𝟙 Z)) ha
            simpa using h.symm
          exact h1
        have hc : pt (yoneda.obj T) o.snd = p := by
          have h1 : Rx.toBase.app (Opposite.op Z) hr = p := by
            have h := congrArg (fun α => (α.app (Opposite.op Z)) (𝟙 Z)) hp
            simpa using h
          exact h1
        have hT : ((pointTrans W.toSchPseudofunctor T x).app ⟨Opposite.op Z⟩).toFunctor.obj o.snd =
            (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x := by
          show (W.toSchPseudofunctor.map (pt (yoneda.obj T) o.snd).op.toLoc).toFunctor.obj x = _
          rw [hc]
        have hNat : ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
              ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) ≅
            (((schemeStack A).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
              ((h.app ⟨Opposite.op T⟩).toFunctor.obj x)) :=
          (Cat.Hom.toNatIso (h.naturality p.op.toLoc)).app x
        have hH : pt (yoneda.obj A) ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
              ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) =
            p ≫ pt (yoneda.obj A) ((h.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
          have hEq : ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
                ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) ≅
              (((schemeStack A).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
                ((h.app ⟨Opposite.op T⟩).toFunctor.obj x)) := hNat
          have hpt1 : pt (yoneda.obj A) (((schemeStack A).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
                ((h.app ⟨Opposite.op T⟩).toFunctor.obj x)) =
              p ≫ pt (yoneda.obj A) ((h.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
            show (yoneda.obj A).map (Opposite.op p) (pt (yoneda.obj A) ((h.app ⟨Opposite.op T⟩).toFunctor.obj x)) = _
            simp
          exact hom_eq (yoneda.obj A) hEq.hom |>.trans hpt1
        have hIsoH : ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
              ((v.app ⟨Opposite.op Z⟩).toFunctor.obj o.fst)) ≅
            ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
              ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) := by
          have h1 : ((v.app ⟨Opposite.op Z⟩).toFunctor.obj o.fst) ≅
              ((pointTrans W.toSchPseudofunctor T x).app ⟨Opposite.op Z⟩).toFunctor.obj o.snd :=
              o.iso
          rw [hT] at h1
          exact (h.app ⟨Opposite.op Z⟩).toFunctor.mapIso h1
        have hPtIso : pt (yoneda.obj A) ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
              ((v.app ⟨Opposite.op Z⟩).toFunctor.obj o.fst)) =
            pt (yoneda.obj A) ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
              ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) :=
          hom_eq (yoneda.obj A) hIsoH.hom
        have hPtV : pt (yoneda.obj A) ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
              ((v.app ⟨Opposite.op Z⟩).toFunctor.obj o.fst)) = a ≫ phi := by
          have hEqObj : o.fst =
              (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op Z⟩ from ⟨⟨a⟩⟩) :=
            ULift.ext (CategoryTheory.Discrete.ext hb)
          rw [hEqObj]
          exact hPointV Z a
        rw [hPtV, hH] at hPtIso
        exact hPtIso.symm
      rw [eL, eR]
    refine ⟨d, ?_, ?_⟩
    · refine ⟨{
        app := fun a => (Cat.Hom.isoMk (NatIso.ofComponents
          (fun xObj => ?_) (fun {X Y} k => by
            apply CategoryTheory.Discrete.hom_eq
            ))).hom
        naturality := by
          intro a b f
          apply CategoryTheory.Cat.Hom₂.ext
          ext xObj
          exact CategoryTheory.Discrete.hom_eq
      }⟩
      ·
        have hEq : pt (yoneda.obj A) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))).app a).toFunctor.obj xObj) =
            pt (yoneda.obj A) ((h.app a).toFunctor.obj xObj) := by
          have h1 : pt (yoneda.obj A) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))).app a).toFunctor.obj xObj) =
              pointK a.as.unop xObj ≫ d := rfl
          rw [h1]
          exact hPointEq a.as.unop xObj
        exact CategoryTheory.eqToIso (ULift.ext (CategoryTheory.Discrete.ext hEq))
    · intro d' hMod'
      have hQd' : q ≫ d' = phi := by
        obtain ⟨mod'⟩ := hMod'
        let xV := (v.app ⟨Opposite.op V⟩).toFunctor.obj
          (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩)
        have hIso : (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d'))).app ⟨Opposite.op V⟩).toFunctor.obj xV) ≅
            ((h.app ⟨Opposite.op V⟩).toFunctor.obj xV) := by
          have hcomp := (mod'.app ⟨Opposite.op V⟩).toNatTrans.app xV
          haveI : IsIso hcomp := inferInstance
          exact ⟨hcomp, inv hcomp, CategoryTheory.IsIso.hom_inv_id hcomp,
            CategoryTheory.IsIso.inv_hom_id hcomp⟩
        have hEq : pt (yoneda.obj A) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d'))).app ⟨Opposite.op V⟩).toFunctor.obj xV) =
            pt (yoneda.obj A) ((h.app ⟨Opposite.op V⟩).toFunctor.obj xV) :=
          hom_eq (yoneda.obj A) hIso.hom
        have hL : pt (yoneda.obj A) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d'))).app ⟨Opposite.op V⟩).toFunctor.obj xV) =
            q ≫ d' := by
          have h1 : pt (yoneda.obj A) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d'))).app ⟨Opposite.op V⟩).toFunctor.obj xV) =
              pointK V xV ≫ d' := rfl
          have h2 : pointK V xV = q := by
            have h := hCompatPoint V (𝟙 V)
            simpa using h
          rw [h1, h2]
        have hR : pt (yoneda.obj A) ((h.app ⟨Opposite.op V⟩).toFunctor.obj xV) = phi := by
          have h1 : pt (yoneda.obj A) ((h.app ⟨Opposite.op V⟩).toFunctor.obj xV) =
              pt (yoneda.obj A) (((v.vcomp h).app ⟨Opposite.op V⟩).toFunctor.obj
                (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩)) := rfl
          rw [h1]
        rw [hL, hR] at hEq
        exact hEq
      exact hUniqQ d' hQd'
  exact ⟨w, hmod, haff⟩

end HodgeAtoms.Stack
