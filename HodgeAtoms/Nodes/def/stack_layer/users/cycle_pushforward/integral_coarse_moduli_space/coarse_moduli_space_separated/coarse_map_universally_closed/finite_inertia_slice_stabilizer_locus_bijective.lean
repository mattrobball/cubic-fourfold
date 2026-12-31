module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_atlas_cover_surjective
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Objects whose atlas lifts land in the locus have bijective automorphism map

General step of `finite_inertia_slice_stabilizer_locus_open` (Stacks Project,
Morphisms of Stacks Lemma 101.45.4, Tag 0DUA): for an algebraic stack `W0`
presented by `a0 : h_U0 ⟶ W0`, representable by algebraic spaces that are flat
and locally of finite presentation and surjective on point spaces, an arbitrary
morphism `f0 : W0 ⟶ X` to any stack in groupoids, and any morphism
`o : U ⟶ U0`, if every map `u : T ⟶ U0` factoring through `o` has `f0`
bijective on automorphisms of the object obtained via `a0`, after every base
change `S ⟶ T`, then every object `y` of `W0` over `T` all of whose lifts to
`U0` (over every `S ⟶ T`) factor through `o` has `f0` bijective on its
automorphism groups.  Only the forward direction of the locus criterion is
used: `y` lifts to `U0` fppf-locally on `T`, each lift factors through `o`, and
fppf descent of morphisms in `W0` and `X` gives bijectivity over `T`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For an algebraic stack `W0` with a representable, flat, locally finitely
presented atlas `a0 : h_U0 ⟶ W0` surjective on point spaces, an arbitrary
morphism `f0 : W0 ⟶ X` to any stack in groupoids, and any morphism
`o : U ⟶ U0`: if `f0` is bijective on automorphisms of every object obtained
via `a0` from a map factoring through `o`, after every base change, then it is
bijective on automorphisms of every object of `W0` all of whose lifts to `U0`
factor through `o`. -/
@[blueprint "finite_inertia_slice_stabilizer_locus_bijective"]
theorem finiteInertia_sliceStabilizerLocusOpen_bijective (X W0 : StackInGroupoids.{u})
    (hW0 : IsAlgebraicStack W0)
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (ha0flat : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : ∀ y : dmFiniteTypeProperStacks.points W0,
      y ∈ Set.range (Classical.choose (stackPoints_map_continuous a0)))
    (f0 : StackInGroupoids.Hom W0 X)
    (U : Scheme.{u}) (o : U ⟶ U0)
    (hforw : ∀ (T : Scheme.{u}) (u : T ⟶ U0),
      (∃ w : T ⟶ U, w ≫ o = u) →
      ∀ (S : Scheme.{u}) (g : S ⟶ T),
        Function.Bijective
          (fun (α : ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
              ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
                ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) ⟶
            ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
              ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
                ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))))) =>
            (f0.app ⟨op S⟩).toFunctor.map α)) :
    ∀ (T : Scheme.{u}) (y : W0.toSchPseudofunctor.obj ⟨op T⟩),
      (∀ (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ U0),
        Nonempty (((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
            ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
        ∃ w : S ⟶ U, w ≫ o = u) →
      Function.Bijective
        (fun (α : y ⟶ y) => (f0.app ⟨op T⟩).toFunctor.map α) := by
  intro T y hT
  classical
  -- Transport of bijectivity on automorphism groups along an isomorphism in `W0(S)`.
  have htrans : ∀ {S : Scheme.{u}} {a b : W0.toSchPseudofunctor.obj ⟨op S⟩} (e : a ≅ b),
      Function.Bijective (fun (α : b ⟶ b) => (f0.app ⟨op S⟩).toFunctor.map α) →
      Function.Bijective (fun (α : a ⟶ a) => (f0.app ⟨op S⟩).toFunctor.map α) := by
    intro S a b e h
    constructor
    · intro α β hαβ
      have hc : e.inv ≫ α ≫ e.hom = e.inv ≫ β ≫ e.hom := by
        apply h.injective
        simp only [Functor.map_comp]
        exact congrArg (fun δ => (f0.app ⟨op S⟩).toFunctor.map e.inv ≫ δ ≫
          (f0.app ⟨op S⟩).toFunctor.map e.hom) hαβ
      calc α = e.hom ≫ (e.inv ≫ α ≫ e.hom) ≫ e.inv := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc,
              Iso.hom_inv_id, Category.comp_id]
        _ = e.hom ≫ (e.inv ≫ β ≫ e.hom) ≫ e.inv := by rw [hc]
        _ = β := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc,
              Iso.hom_inv_id, Category.comp_id]
    · intro δ
      obtain ⟨γ, hγ⟩ := h.surjective
        ((f0.app ⟨op S⟩).toFunctor.map e.inv ≫ δ ≫ (f0.app ⟨op S⟩).toFunctor.map e.hom)
      refine ⟨e.hom ≫ γ ≫ e.inv, ?_⟩
      simp only [Functor.map_comp, hγ, ← Functor.mapIso_hom, ← Functor.mapIso_inv,
        Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  -- Represent the 2-fibre product of `a0 : h_U0 ⟶ W0` and `y : h_T ⟶ W0`.
  let t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor :=
    Pseudofunctor.yonedaPullbackObj W0.toSchPseudofunctor T y
  obtain ⟨_, _, hrep⟩ := (isRepresentableWith_iff a0).mp ha0flat
  obtain ⟨R, hRflat⟩ := hrep T t
  obtain ⟨π, hπprop⟩ := (holdsViaSome_iff_exists R.toBase).mp hRflat
  let p : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  have hp_map : yoneda.map p = π.a ≫ R.toBase := yoneda.map_preimage _
  have : Flat p := hπprop.1
  have : LocallyOfFinitePresentation p := hπprop.2
  have : Surjective p :=
    finiteGroupoid_atlas_cover_surjective W0 U0 a0 ha0surj t R π p hp_map
  -- The induced map `u : π.U ⟶ U0` and the isomorphism `p^* y ≅ a0(u)` in `W0(π.U)`.
  let u : π.U ⟶ U0 := yoneda.preimage (π.a ≫ R.toSource)
  have hu_map : yoneda.map u = π.a ≫ R.toSource := yoneda.map_preimage _
  let r0 : R.space.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U)
  let c0 : Limits.CategoricalPullback (a0.app ⟨op π.U⟩).toFunctor (t.app ⟨op π.U⟩).toFunctor :=
    (R.equiv (op π.U)).obj ⟨⟨r0⟩⟩
  have hc0_fst :
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U0) (op π.U) c0.fst = u := by
    have h1 : R.toSource.app (op π.U) r0 =
        Pseudofunctor.ofPresheaf.objEquiv (op π.U) c0.fst :=
      R.toSource_app (op π.U) r0
    have h2 : (π.a ≫ R.toSource).app (op π.U) (𝟙 π.U) = u := by
      rw [← hu_map]; rfl
    exact h1.symm.trans h2
  have hc0_snd :
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op π.U) c0.snd = p := by
    have h1 : R.toBase.app (op π.U) r0 =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op π.U) c0.snd :=
      R.toBase_app (op π.U) r0
    have h2 : (π.a ≫ R.toBase).app (op π.U) (𝟙 π.U) = p := by
      rw [← hp_map]; rfl
    exact h1.symm.trans h2
  have hp_obj_eq :
      (t.app ⟨op π.U⟩).toFunctor.obj c0.snd =
        (W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y := by
    change (W0.toSchPseudofunctor.map
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op π.U) c0.snd).op.toLoc).toFunctor.obj y = _
    rw [hc0_snd]
  have hu_obj_eq :
      (a0.app ⟨op π.U⟩).toFunctor.obj c0.fst =
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
          ⟨op π.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 π.U))) := by
    have hfst : c0.fst = (ULift.up (Discrete.mk u) :
        ULift.{u + 1} (Discrete (π.U ⟶ U0))) :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U0) (op π.U)).injective hc0_fst
    rw [hfst]
    change (a0.app ⟨op π.U⟩).toFunctor.obj (ULift.up (Discrete.mk u)) =
      (a0.app ⟨op π.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 π.U ≫ u)))
    rw [Category.id_comp]
  let eV : (W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y ≅
      (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
        ⟨op π.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 π.U))) :=
    eqToIso hp_obj_eq.symm ≪≫ c0.iso.symm ≪≫ eqToIso hu_obj_eq
  -- By hypothesis, `u` factors through `o`.
  have hu_fact : ∃ w : π.U ⟶ U, w ≫ o = u := hT π.U p u ⟨eV⟩
  -- The fppf covering sieve generated by `p : π.U ⟶ T`.
  let Rcov : Sieve T := Sieve.generate (Presieve.singleton p)
  have hRcov : Rcov ∈ Scheme.fppfTopology T :=
    Precoverage.generate_mem_toGrothendieck p.singleton_mem_fppfPrecoverage
  -- For every arrow `g : S ⟶ T` in `Rcov`, `f0` is bijective on `Aut(g^* y)`.
  have hbij_R : ∀ ⦃S : Scheme.{u}⦄ (g : S ⟶ T), Rcov g →
      Function.Bijective
        (fun (α : (W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y ⟶
            (W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) =>
          (f0.app ⟨op S⟩).toFunctor.map α) := by
    intro S g hg
    obtain ⟨Z, r, q, hq, hcomp⟩ := hg
    cases hq
    have hisoS : (W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y ≅
        (W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
            ⟨op π.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 π.U)))) :=
      (Cat.Hom.toNatIso (W0.toSchPseudofunctor.mapComp' p.op.toLoc r.op.toLoc g.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hcomp]))).app y ≪≫
        (W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.mapIso eV
    exact htrans hisoS (hforw π.U u hu_fact S r)
  -- Conjugated action of `f0` on `Aut(g^* y) → Aut(g^* (f0 y))`.
  let cIso {S : Scheme.{u}} (g : S ⟶ T) :
      (f0.app ⟨op S⟩).toFunctor.obj ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) ≅
        (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj ((f0.app ⟨op T⟩).toFunctor.obj y) :=
    (Cat.Hom.toNatIso (f0.naturality g.op.toLoc)).app y
  let φ {S : Scheme.{u}} (g : S ⟶ T)
      (α : (W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y ⟶
        (W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) :
      (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj ((f0.app ⟨op T⟩).toFunctor.obj y) ⟶
        (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj ((f0.app ⟨op T⟩).toFunctor.obj y) :=
    (cIso g).inv ≫ (f0.app ⟨op S⟩).toFunctor.map α ≫ (cIso g).hom
  have hφ_bij : ∀ ⦃S : Scheme.{u}⦄ (g : S ⟶ T), Rcov g → Function.Bijective (φ g) := by
    intro S g hg
    have hb := hbij_R g hg
    constructor
    · intro α β hαβ
      apply hb.injective
      have h1 := congrArg (fun δ => (cIso g).hom ≫ δ ≫ (cIso g).inv) hαβ
      simpa only [φ, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
        using h1
    · intro β
      obtain ⟨α, hα⟩ := hb.surjective ((cIso g).hom ≫ β ≫ (cIso g).inv)
      refine ⟨α, ?_⟩
      simp only [φ, hα, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hφ_map : ∀ {S : Scheme.{u}} (g : S ⟶ T) (α : y ⟶ y),
      φ g ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.map α) =
        (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((f0.app ⟨op T⟩).toFunctor.map α) := by
    intro S g α
    have hnat := (Cat.Hom.toNatIso (f0.naturality g.op.toLoc)).hom.naturality α
    dsimp only [φ, cIso]
    change (cIso g).inv ≫
        ((f0.app ⟨op S⟩).toFunctor.map ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.map α) ≫
          (cIso g).hom) = _
    rw [show (f0.app ⟨op S⟩).toFunctor.map ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.map α) ≫
          (cIso g).hom =
        (cIso g).hom ≫ (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((f0.app ⟨op T⟩).toFunctor.map α) from hnat]
    simp only [Iso.inv_hom_id_assoc]
  have hφ_pullHom : ∀ ⦃S : Scheme.{u}⦄ (g : S ⟶ T)
      (α : (W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y ⟶
        (W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)
      ⦃S' : Scheme.{u}⦄ (h : S' ⟶ S) (g' : S' ⟶ T) (e : h ≫ g = g'),
      φ g' (Pseudofunctor.LocallyDiscreteOpToCat.pullHom α h g' g' e e) =
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (φ g α) h g' g' e e := by
    intro S g α S' h g' e
    subst e
    let mcW := W0.toSchPseudofunctor.mapComp g.op.toLoc h.op.toLoc
    let mcX := X.toSchPseudofunctor.mapComp g.op.toLoc h.op.toLoc
    let nat_hg := Cat.Hom.toNatIso (f0.naturality (g.op.toLoc ≫ h.op.toLoc))
    let nat_g := Cat.Hom.toNatIso (f0.naturality g.op.toLoc)
    let nat_h := Cat.Hom.toNatIso (f0.naturality h.op.toLoc)
    have hmcW_ih : (f0.app ⟨op S'⟩).toFunctor.map (mcW.inv.toNatTrans.app y) ≫
        (f0.app ⟨op S'⟩).toFunctor.map (mcW.hom.toNatTrans.app y) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp,
        show mcW.inv.toNatTrans.app y ≫ mcW.hom.toNatTrans.app y = 𝟙 _ from
          congrArg (fun t => t.toNatTrans.app y) mcW.inv_hom_id,
        CategoryTheory.Functor.map_id]
    have hmcX_hi : mcX.hom.toNatTrans.app ((f0.app ⟨op T⟩).toFunctor.obj y) ≫
        mcX.inv.toNatTrans.app ((f0.app ⟨op T⟩).toFunctor.obj y) = 𝟙 _ :=
      congrArg (fun t => t.toNatTrans.app ((f0.app ⟨op T⟩).toFunctor.obj y)) mcX.hom_inv_id
    have hnat_g_hi : (X.toSchPseudofunctor.map h.op.toLoc).toFunctor.map (nat_g.hom.app y) ≫
        (X.toSchPseudofunctor.map h.op.toLoc).toFunctor.map (nat_g.inv.app y) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    have hnc :
        nat_hg.hom.app y ≫ mcX.hom.toNatTrans.app ((f0.app ⟨op T⟩).toFunctor.obj y) =
        (f0.app ⟨op S'⟩).toFunctor.map (mcW.hom.toNatTrans.app y) ≫
          nat_h.hom.app ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) ≫
          (X.toSchPseudofunctor.map h.op.toLoc).toFunctor.map (nat_g.hom.app y) := by
      have raw := congrArg (fun t => t.toNatTrans.app y)
        (f0.naturality_comp g.op.toLoc h.op.toLoc)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans,
        Functor.associator_hom_app, Functor.associator_inv_app,
        Cat.Hom.comp_toFunctor, Functor.comp_obj,
        Category.id_comp, Category.comp_id] at raw
      exact raw
    have hnc_inv :
        (f0.app ⟨op S'⟩).toFunctor.map (mcW.inv.toNatTrans.app y) ≫ nat_hg.hom.app y =
        nat_h.hom.app ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) ≫
          (X.toSchPseudofunctor.map h.op.toLoc).toFunctor.map (nat_g.hom.app y) ≫
          mcX.inv.toNatTrans.app ((f0.app ⟨op T⟩).toFunctor.obj y) := by
      have h1 := ((f0.app ⟨op S'⟩).toFunctor.map (mcW.inv.toNatTrans.app y) ≫= hnc) =≫
        mcX.inv.toNatTrans.app ((f0.app ⟨op T⟩).toFunctor.obj y)
      simp only [Category.assoc, hmcX_hi, reassoc_of% hmcW_ih] at h1
      dsimp only [nat_hg, nat_g, nat_h, Cat.Hom.comp_toFunctor, Functor.comp_obj] at h1
      rw [Category.comp_id] at h1
      exact h1
    have hnat_h :
        (f0.app ⟨op S'⟩).toFunctor.map ((W0.toSchPseudofunctor.map h.op.toLoc).toFunctor.map α) ≫
          nat_h.hom.app ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) =
        nat_h.hom.app ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) ≫
          (X.toSchPseudofunctor.map h.op.toLoc).toFunctor.map ((f0.app ⟨op S⟩).toFunctor.map α) :=
      nat_h.hom.naturality α
    have hc_hom :
        (f0.app ⟨op S'⟩).toFunctor.map (mcW.hom.toNatTrans.app y) ≫
        (f0.app ⟨op S'⟩).toFunctor.map ((W0.toSchPseudofunctor.map h.op.toLoc).toFunctor.map α) ≫
        (f0.app ⟨op S'⟩).toFunctor.map (mcW.inv.toNatTrans.app y) ≫
        nat_hg.hom.app y =
        nat_hg.hom.app y ≫
        mcX.hom.toNatTrans.app ((f0.app ⟨op T⟩).toFunctor.obj y) ≫
        (X.toSchPseudofunctor.map h.op.toLoc).toFunctor.map (nat_g.inv.app y) ≫
        (X.toSchPseudofunctor.map h.op.toLoc).toFunctor.map ((f0.app ⟨op S⟩).toFunctor.map α) ≫
        (X.toSchPseudofunctor.map h.op.toLoc).toFunctor.map (nat_g.hom.app y) ≫
        mcX.inv.toNatTrans.app ((f0.app ⟨op T⟩).toFunctor.obj y) := by
      rw [hnc_inv, reassoc_of% hnat_h, reassoc_of% hnc]
      simp only [reassoc_of% hnat_g_hi]
    have hgoal := nat_hg.inv.app y ≫= hc_hom
    dsimp only [φ, cIso, Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
    have heqW : W0.toSchPseudofunctor.mapComp' g.op.toLoc h.op.toLoc (h ≫ g).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp]) = mcW :=
      W0.toSchPseudofunctor.mapComp'_eq_mapComp g.op.toLoc h.op.toLoc
    have heqX : X.toSchPseudofunctor.mapComp' g.op.toLoc h.op.toLoc (h ≫ g).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp]) = mcX :=
      X.toSchPseudofunctor.mapComp'_eq_mapComp g.op.toLoc h.op.toLoc
    rw [heqW, heqX]
    simp only [CategoryTheory.Functor.map_comp]
    have hgoal' :
        nat_hg.inv.app y ≫
          (f0.app ⟨op S'⟩).toFunctor.map (mcW.hom.toNatTrans.app y) ≫
          (f0.app ⟨op S'⟩).toFunctor.map ((W0.toSchPseudofunctor.map h.op.toLoc).toFunctor.map α) ≫
          (f0.app ⟨op S'⟩).toFunctor.map (mcW.inv.toNatTrans.app y) ≫
          nat_hg.hom.app y =
        mcX.hom.toNatTrans.app ((f0.app ⟨op T⟩).toFunctor.obj y) ≫
          (X.toSchPseudofunctor.map h.op.toLoc).toFunctor.map (nat_g.inv.app y) ≫
          (X.toSchPseudofunctor.map h.op.toLoc).toFunctor.map ((f0.app ⟨op S⟩).toFunctor.map α) ≫
          (X.toSchPseudofunctor.map h.op.toLoc).toFunctor.map (nat_g.hom.app y) ≫
          mcX.inv.toNatTrans.app ((f0.app ⟨op T⟩).toFunctor.obj y) := by
      simpa only [Category.assoc, Iso.inv_hom_id_app_assoc] using hgoal
    dsimp only [nat_hg, nat_g, nat_h] at hgoal'
    simp only [Category.assoc]
    exact hgoal'
  -- Establish bijectivity on `Aut(y)` using the prestack axioms for `W0` and `X`.
  have : W0.toSchPseudofunctor.IsPrestack Scheme.fppfTopology := W0.isStack.toIsPrestack
  have : X.toSchPseudofunctor.IsPrestack Scheme.fppfTopology := X.isStack.toIsPrestack
  constructor
  · intro α α' hαα'
    refine Pseudofunctor.IsPrestack.hom_ext (J := Scheme.fppfTopology) hRcov fun S g hg => ?_
    apply (hφ_bij g hg).injective
    rw [hφ_map, hφ_map]
    exact congrArg (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map hαα'
  · intro β
    let s : ∀ ⦃S : Scheme.{u}⦄ (g : S ⟶ T), Rcov g →
        ((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y ⟶
          (W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) :=
      fun _ g hg => Classical.choose ((hφ_bij g hg).surjective
        ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map β))
    have hs_spec : ∀ ⦃S : Scheme.{u}⦄ (g : S ⟶ T) (hg : Rcov g),
        φ g (s g hg) = (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map β :=
      fun _ g hg => Classical.choose_spec ((hφ_bij g hg).surjective
        ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map β))
    have hs_compat : ∀ ⦃S : Scheme.{u}⦄ (g : S ⟶ T) (hg : Rcov g)
        ⦃S' : Scheme.{u}⦄ (h : S' ⟶ S) (g' : S' ⟶ T) (hg' : Rcov g') (e : h ≫ g = g'),
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s g hg) h g' g' e e = s g' hg' := by
      intro S g hg S' h g' hg' e
      apply (hφ_bij g' hg').injective
      rw [hφ_pullHom g (s g hg) h g' e, hs_spec g hg, hs_spec g' hg']
      subst e
      dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
      have heqX : X.toSchPseudofunctor.mapComp' g.op.toLoc h.op.toLoc (h ≫ g).op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp]) =
          X.toSchPseudofunctor.mapComp g.op.toLoc h.op.toLoc :=
        X.toSchPseudofunctor.mapComp'_eq_mapComp g.op.toLoc h.op.toLoc
      rw [heqX]
      have hnat_mc' :
          (X.toSchPseudofunctor.mapComp g.op.toLoc h.op.toLoc).hom.toNatTrans.app
              ((f0.app ⟨op T⟩).toFunctor.obj y) ≫
            (X.toSchPseudofunctor.map h.op.toLoc).toFunctor.map
              ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map β) =
          (X.toSchPseudofunctor.map (g.op.toLoc ≫ h.op.toLoc)).toFunctor.map β ≫
            (X.toSchPseudofunctor.mapComp g.op.toLoc h.op.toLoc).hom.toNatTrans.app
              ((f0.app ⟨op T⟩).toFunctor.obj y) :=
        ((X.toSchPseudofunctor.mapComp g.op.toLoc h.op.toLoc).hom.toNatTrans).naturality β |>.symm
      have hmcX_hi :
          (X.toSchPseudofunctor.mapComp g.op.toLoc h.op.toLoc).hom.toNatTrans.app
              ((f0.app ⟨op T⟩).toFunctor.obj y) ≫
            (X.toSchPseudofunctor.mapComp g.op.toLoc h.op.toLoc).inv.toNatTrans.app
              ((f0.app ⟨op T⟩).toFunctor.obj y) = 𝟙 _ :=
        congrArg (fun t => t.toNatTrans.app ((f0.app ⟨op T⟩).toFunctor.obj y))
          (X.toSchPseudofunctor.mapComp g.op.toLoc h.op.toLoc).hom_inv_id
      have hres := hnat_mc' =≫
        (X.toSchPseudofunctor.mapComp g.op.toLoc h.op.toLoc).inv.toNatTrans.app
          ((f0.app ⟨op T⟩).toFunctor.obj y)
      simp only [Category.assoc, hmcX_hi] at hres
      rw [Category.comp_id] at hres
      exact hres
    obtain ⟨α, hα⟩ := Pseudofunctor.IsPrestack.exists_map_eq (J := Scheme.fppfTopology) hRcov s hs_compat
    refine ⟨α, ?_⟩
    refine Pseudofunctor.IsPrestack.hom_ext (J := Scheme.fppfTopology) hRcov fun S g hg => ?_
    rw [← hφ_map g α, hα g hg, hs_spec g hg]

end HodgeAtoms.Stack
