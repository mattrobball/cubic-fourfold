module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api

public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.fork
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.condition
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.mate.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.edge
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.transport
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.extension.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.test_edge.triple
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
/-- Pulling back a module transition in projection coordinates gives the same transition on the composite. -/
theorem dmLiftEdge_reindex {P W R T D : StackInGroupoids.{0}}
    (hP : IsDeligneMumford P) (w : IsDeligneMumford W) (hR : IsDeligneMumford R)
    (hT : IsDeligneMumford T) (hD : IsDeligneMumford D)
    (a b : StackInGroupoids.Hom R P) (l : StackInGroupoids.Hom W P)
    (d : StackInGroupoids.Hom T P) (q : StackInGroupoids.Hom T W)
    (i : StackInGroupoids.Hom T R) (g : StackInGroupoids.Hom D T)
    (ha : d = i.vcomp a) (hb : q.vcomp l = i.vcomp b)
    (pa : g.vcomp d = (g.vcomp i).vcomp a)
    (pb : (g.vcomp q).vcomp l = (g.vcomp i).vcomp b)
    (M : DifferentialStackModules P)
    (f : (dmModulePullback b hP hR).obj M ⟶ (dmModulePullback a hP hR).obj M)
    (E : (dmModulePullback (g.vcomp q) w hD).obj ((dmModulePullback l hP w).obj M) ⟶
      (dmModulePullback (g.vcomp d) hP hD).obj M) :
    E ≫ (dmModulePullbackComp g d hD hT hP).inv.app M =
      (dmModulePullbackComp g q hD hT w).inv.app ((dmModulePullback l hP w).obj M) ≫
        (dmModulePullback g hT hD).map
          ((dmModulePullbackComp q l hT w hP).hom.app M ≫
          (dmModulePullbackCongr hP hT hb).hom.app M ≫
          (dmModulePullbackComp i b hT hR hP).inv.app M ≫
          (dmModulePullback i hR hT).map f ≫
          (dmModulePullbackComp i a hT hR hP).hom.app M ≫
          (dmModulePullbackCongr hP hT ha.symm).hom.app M) →
    E ≫ (dmModulePullbackCongr hP hD pa).hom.app M =
      (dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
        (dmModulePullbackCongr hP hD pb).hom.app M ≫ (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
        (dmModulePullback (g.vcomp i) hR hD).map f ≫
        (dmModulePullbackComp (g.vcomp i) a hD hR hP).hom.app M := by
  intro H
  have congr_refl_app : ∀ {X Y : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
      (hY : IsDeligneMumford Y) {u : StackInGroupoids.Hom Y X}
      (N : DifferentialStackModules X),
      (dmModulePullbackCongr hX hY (rfl : u = u)).hom.app N = 𝟙 _ := by
    intro X Y hX hY u N
    simp [dmModulePullbackCongr_def]
  have congr_inv_app_assoc : ∀ {X Y : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
      (hY : IsDeligneMumford Y) {u v : StackInGroupoids.Hom Y X} (h : u = v)
      (N : DifferentialStackModules X) {Z : DifferentialStackModules Y}
      (t : (dmModulePullback v hX hY).obj N ⟶ Z),
      (dmModulePullbackCongr hX hY h.symm).hom.app N ≫
        (dmModulePullbackCongr hX hY h).hom.app N ≫ t = t := by
    intro X Y hX hY u v h N Z t
    subst h
    simp [dmModulePullbackCongr_def]
  have congr_trans_app_assoc : ∀ {X Y : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
      (hY : IsDeligneMumford Y) {u v s : StackInGroupoids.Hom Y X} (h1 : u = v) (h2 : v = s)
      (N : DifferentialStackModules X) {Z : DifferentialStackModules Y}
      (t : (dmModulePullback s hX hY).obj N ⟶ Z),
      (dmModulePullbackCongr hX hY (h1.trans h2)).hom.app N ≫ t =
        (dmModulePullbackCongr hX hY h1).hom.app N ≫
          (dmModulePullbackCongr hX hY h2).hom.app N ≫ t := by
    intro X Y hX hY u v s h1 h2 N Z t
    subst h1
    subst h2
    simp [dmModulePullbackCongr_def]
  have hTa : (dmModulePullbackCongr hP hD pa).hom.app M ≫
        (dmModulePullbackComp (g.vcomp i) a hD hR hP).inv.app M ≫
        (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback a hP hR).obj M) =
      (dmModulePullbackComp g d hD hT hP).inv.app M ≫
        (dmModulePullback g hT hD).map ((dmModulePullbackCongr hP hT ha).hom.app M ≫
          (dmModulePullbackComp i a hT hR hP).inv.app M) :=
    dmPullbackTriple_eq hP hR hT hD a i g d ha M pa
  have hTb : (dmModulePullbackCongr hP hD
        ((strongTrans_vcomp_assoc g q l).symm.trans pb)).hom.app M ≫
        (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
        (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback b hP hR).obj M) =
      (dmModulePullbackComp g (q.vcomp l) hD hT hP).inv.app M ≫
        (dmModulePullback g hT hD).map ((dmModulePullbackCongr hP hT hb).hom.app M ≫
          (dmModulePullbackComp i b hT hR hP).inv.app M) :=
    dmPullbackTriple_eq hP hR hT hD b i g (q.vcomp l) hb M
      ((strongTrans_vcomp_assoc g q l).symm.trans pb)
  have hTl : (dmModulePullbackCongr hP hD (strongTrans_vcomp_assoc g q l).symm).hom.app M ≫
        (dmModulePullbackComp (g.vcomp q) l hD w hP).inv.app M ≫
        (dmModulePullbackComp g q hD hT w).inv.app ((dmModulePullback l hP w).obj M) =
      (dmModulePullbackComp g (q.vcomp l) hD hT hP).inv.app M ≫
        (dmModulePullback g hT hD).map ((dmModulePullbackCongr hP hT
          (rfl : q.vcomp l = q.vcomp l)).hom.app M ≫
          (dmModulePullbackComp q l hT w hP).inv.app M) :=
    dmPullbackTriple_eq hP w hT hD l q g (q.vcomp l) rfl M
      (strongTrans_vcomp_assoc g q l).symm
  have hnat : (dmModulePullback (g.vcomp i) hR hD).map f ≫
        (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback a hP hR).obj M) =
      (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback b hP hR).obj M) ≫
        (dmModulePullback g hT hD).map ((dmModulePullback i hR hT).map f) :=
    (dmModulePullbackComp g i hD hT hR).inv.naturality f
  have hTl' : (dmModulePullbackCongr hP hD (strongTrans_vcomp_assoc g q l).symm).hom.app M ≫
        (dmModulePullbackComp (g.vcomp q) l hD w hP).inv.app M ≫
        (dmModulePullbackComp g q hD hT w).inv.app ((dmModulePullback l hP w).obj M) =
      (dmModulePullbackComp g (q.vcomp l) hD hT hP).inv.app M ≫
        (dmModulePullback g hT hD).map ((dmModulePullbackComp q l hT w hP).inv.app M) := by
    rw [congr_refl_app hP hT M, Category.id_comp] at hTl
    exact hTl
  have hstar : (dmModulePullbackComp g (q.vcomp l) hD hT hP).inv.app M =
      (dmModulePullbackCongr hP hD (strongTrans_vcomp_assoc g q l).symm).hom.app M ≫
        (dmModulePullbackComp (g.vcomp q) l hD w hP).inv.app M ≫
        (dmModulePullbackComp g q hD hT w).inv.app ((dmModulePullback l hP w).obj M) ≫
        (dmModulePullback g hT hD).map ((dmModulePullbackComp q l hT w hP).hom.app M) := by
    have h2 := congrArg (· ≫ (dmModulePullback g hT hD).map
      ((dmModulePullbackComp q l hT w hP).hom.app M)) hTl'
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app] at h2
    refine Eq.trans ?_ h2.symm
    exact (Category.comp_id _).symm.trans
      (congrArg ((dmModulePullbackComp g (q.vcomp l) hD hT hP).inv.app M ≫ ·)
        ((dmModulePullback g hT hD).map_id _).symm)
  have hP' : (dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
        (dmModulePullbackCongr hP hD (strongTrans_vcomp_assoc g q l).symm).inv.app M ≫
        (dmModulePullbackComp g (q.vcomp l) hD hT hP).inv.app M =
      (dmModulePullbackComp g q hD hT w).inv.app ((dmModulePullback l hP w).obj M) ≫
        (dmModulePullback g hT hD).map ((dmModulePullbackComp q l hT w hP).hom.app M) := by
    rw [hstar]
    simp only [Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]
  have hP'_assoc : ∀ {Z : DifferentialStackModules D}
      (t : (dmModulePullback g hT hD).obj
        ((dmModulePullback (q.vcomp l) hP hT).obj M) ⟶ Z),
      (dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
        (dmModulePullbackCongr hP hD (strongTrans_vcomp_assoc g q l).symm).inv.app M ≫
        (dmModulePullbackComp g (q.vcomp l) hD hT hP).inv.app M ≫ t =
      (dmModulePullbackComp g q hD hT w).inv.app ((dmModulePullback l hP w).obj M) ≫
        (dmModulePullback g hT hD).map ((dmModulePullbackComp q l hT w hP).hom.app M) ≫ t := by
    intro Z t
    calc (dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
          (dmModulePullbackCongr hP hD (strongTrans_vcomp_assoc g q l).symm).inv.app M ≫
          (dmModulePullbackComp g (q.vcomp l) hD hT hP).inv.app M ≫ t
        = ((dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
            (dmModulePullbackCongr hP hD (strongTrans_vcomp_assoc g q l).symm).inv.app M ≫
            (dmModulePullbackComp g (q.vcomp l) hD hT hP).inv.app M) ≫ t := by
          simp only [Category.assoc]
      _ = ((dmModulePullbackComp g q hD hT w).inv.app ((dmModulePullback l hP w).obj M) ≫
            (dmModulePullback g hT hD).map ((dmModulePullbackComp q l hT w hP).hom.app M)) ≫ t := by
          rw [hP']
      _ = (dmModulePullbackComp g q hD hT w).inv.app ((dmModulePullback l hP w).obj M) ≫
            (dmModulePullback g hT hD).map ((dmModulePullbackComp q l hT w hP).hom.app M) ≫ t := by
          simp only [Category.assoc]
  have hTb2 : (dmModulePullbackCongr hP hD (strongTrans_vcomp_assoc g q l).symm).hom.app M ≫
        (dmModulePullbackCongr hP hD pb).hom.app M ≫
        (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
        (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback b hP hR).obj M) ≫
        (dmModulePullback g hT hD).map ((dmModulePullback i hR hT).map f) =
      (dmModulePullbackComp g (q.vcomp l) hD hT hP).inv.app M ≫
        (dmModulePullback g hT hD).map ((dmModulePullbackCongr hP hT hb).hom.app M ≫
          (dmModulePullbackComp i b hT hR hP).inv.app M ≫
          (dmModulePullback i hR hT).map f) := by
    calc (dmModulePullbackCongr hP hD (strongTrans_vcomp_assoc g q l).symm).hom.app M ≫
          (dmModulePullbackCongr hP hD pb).hom.app M ≫
          (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
          (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback b hP hR).obj M) ≫
          (dmModulePullback g hT hD).map ((dmModulePullback i hR hT).map f)
        = ((dmModulePullbackCongr hP hD
            ((strongTrans_vcomp_assoc g q l).symm.trans pb)).hom.app M ≫
            (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
            (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback b hP hR).obj M)) ≫
          (dmModulePullback g hT hD).map ((dmModulePullback i hR hT).map f) := by
          simp only [Category.assoc]
          rw [← congr_trans_app_assoc hP hD (strongTrans_vcomp_assoc g q l).symm pb M]
      _ = ((dmModulePullbackComp g (q.vcomp l) hD hT hP).inv.app M ≫
            (dmModulePullback g hT hD).map ((dmModulePullbackCongr hP hT hb).hom.app M ≫
              (dmModulePullbackComp i b hT hR hP).inv.app M)) ≫
          (dmModulePullback g hT hD).map ((dmModulePullback i hR hT).map f) := by
          rw [hTb]
      _ = (dmModulePullbackComp g (q.vcomp l) hD hT hP).inv.app M ≫
            (dmModulePullback g hT hD).map ((dmModulePullbackCongr hP hT hb).hom.app M ≫
              (dmModulePullbackComp i b hT hR hP).inv.app M ≫
              (dmModulePullback i hR hT).map f) := by
          simp only [Category.assoc, ← Functor.map_comp]
  have hmid : (dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
        (dmModulePullbackCongr hP hD pb).hom.app M ≫
        (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
        (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback b hP hR).obj M) ≫
        (dmModulePullback g hT hD).map ((dmModulePullback i hR hT).map f) =
      (dmModulePullbackComp g q hD hT w).inv.app ((dmModulePullback l hP w).obj M) ≫
        (dmModulePullback g hT hD).map ((dmModulePullbackComp q l hT w hP).hom.app M ≫
          (dmModulePullbackCongr hP hT hb).hom.app M ≫
          (dmModulePullbackComp i b hT hR hP).inv.app M ≫
          (dmModulePullback i hR hT).map f) := by
    calc (dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
          (dmModulePullbackCongr hP hD pb).hom.app M ≫
          (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
          (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback b hP hR).obj M) ≫
          (dmModulePullback g hT hD).map ((dmModulePullback i hR hT).map f)
        = (dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
          (dmModulePullbackCongr hP hD (strongTrans_vcomp_assoc g q l).symm).inv.app M ≫
          ((dmModulePullbackCongr hP hD (strongTrans_vcomp_assoc g q l).symm).hom.app M ≫
            (dmModulePullbackCongr hP hD pb).hom.app M ≫
            (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
            (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback b hP hR).obj M) ≫
            (dmModulePullback g hT hD).map ((dmModulePullback i hR hT).map f)) := by
          rw [Iso.inv_hom_id_app_assoc]
      _ = (dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
            (dmModulePullbackCongr hP hD (strongTrans_vcomp_assoc g q l).symm).inv.app M ≫
            ((dmModulePullbackComp g (q.vcomp l) hD hT hP).inv.app M ≫
              (dmModulePullback g hT hD).map ((dmModulePullbackCongr hP hT hb).hom.app M ≫
                (dmModulePullbackComp i b hT hR hP).inv.app M ≫
                (dmModulePullback i hR hT).map f)) := by
          rw [hTb2]
      _ = (dmModulePullbackComp g q hD hT w).inv.app ((dmModulePullback l hP w).obj M) ≫
            (dmModulePullback g hT hD).map ((dmModulePullbackComp q l hT w hP).hom.app M ≫
              (dmModulePullbackCongr hP hT hb).hom.app M ≫
              (dmModulePullbackComp i b hT hR hP).inv.app M ≫
              (dmModulePullback i hR hT).map f) := by
          rw [(dmModulePullback g hT hD).map_comp
            ((dmModulePullbackComp q l hT w hP).hom.app M)
            ((dmModulePullbackCongr hP hT hb).hom.app M ≫
              (dmModulePullbackComp i b hT hR hP).inv.app M ≫
              (dmModulePullback i hR hT).map f)]
          exact hP'_assoc _
  have hinner : (dmModulePullbackComp q l hT w hP).hom.app M ≫
        (dmModulePullbackCongr hP hT hb).hom.app M ≫
        (dmModulePullbackComp i b hT hR hP).inv.app M ≫
        (dmModulePullback i hR hT).map f ≫
        (dmModulePullbackComp i a hT hR hP).hom.app M ≫
        (dmModulePullbackCongr hP hT ha.symm).hom.app M ≫
        (dmModulePullbackCongr hP hT ha).hom.app M ≫
        (dmModulePullbackComp i a hT hR hP).inv.app M =
    (dmModulePullbackComp q l hT w hP).hom.app M ≫
      (dmModulePullbackCongr hP hT hb).hom.app M ≫
      (dmModulePullbackComp i b hT hR hP).inv.app M ≫
      (dmModulePullback i hR hT).map f := by
    rw [congr_inv_app_assoc hP hT ha M, Iso.hom_inv_id_app]
    exact Category.comp_id ((dmModulePullbackComp q l hT w hP).hom.app M ≫
      (dmModulePullbackCongr hP hT hb).hom.app M ≫
      (dmModulePullbackComp i b hT hR hP).inv.app M ≫
      (dmModulePullback i hR hT).map f)
  have hL : E ≫ (dmModulePullbackCongr hP hD pa).hom.app M ≫
        (dmModulePullbackComp (g.vcomp i) a hD hR hP).inv.app M ≫
        (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback a hP hR).obj M) =
      (dmModulePullbackComp g q hD hT w).inv.app ((dmModulePullback l hP w).obj M) ≫
        (dmModulePullback g hT hD).map ((dmModulePullbackComp q l hT w hP).hom.app M ≫
          (dmModulePullbackCongr hP hT hb).hom.app M ≫
          (dmModulePullbackComp i b hT hR hP).inv.app M ≫
          (dmModulePullback i hR hT).map f) := by
    calc E ≫ (dmModulePullbackCongr hP hD pa).hom.app M ≫
          (dmModulePullbackComp (g.vcomp i) a hD hR hP).inv.app M ≫
          (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback a hP hR).obj M)
        = E ≫ ((dmModulePullbackComp g d hD hT hP).inv.app M ≫
            (dmModulePullback g hT hD).map ((dmModulePullbackCongr hP hT ha).hom.app M ≫
              (dmModulePullbackComp i a hT hR hP).inv.app M)) := by
          rw [hTa]
      _ = (E ≫ (dmModulePullbackComp g d hD hT hP).inv.app M) ≫
            (dmModulePullback g hT hD).map ((dmModulePullbackCongr hP hT ha).hom.app M ≫
              (dmModulePullbackComp i a hT hR hP).inv.app M) := by
          simp only [Category.assoc]
      _ = ((dmModulePullbackComp g q hD hT w).inv.app ((dmModulePullback l hP w).obj M) ≫
            (dmModulePullback g hT hD).map ((dmModulePullbackComp q l hT w hP).hom.app M ≫
              (dmModulePullbackCongr hP hT hb).hom.app M ≫
              (dmModulePullbackComp i b hT hR hP).inv.app M ≫
              (dmModulePullback i hR hT).map f ≫
              (dmModulePullbackComp i a hT hR hP).hom.app M ≫
              (dmModulePullbackCongr hP hT ha.symm).hom.app M)) ≫
            (dmModulePullback g hT hD).map ((dmModulePullbackCongr hP hT ha).hom.app M ≫
              (dmModulePullbackComp i a hT hR hP).inv.app M) := by
          rw [H]
      _ = (dmModulePullbackComp g q hD hT w).inv.app ((dmModulePullback l hP w).obj M) ≫
            (dmModulePullback g hT hD).map ((dmModulePullbackComp q l hT w hP).hom.app M ≫
              (dmModulePullbackCongr hP hT hb).hom.app M ≫
              (dmModulePullbackComp i b hT hR hP).inv.app M ≫
              (dmModulePullback i hR hT).map f) := by
          simp only [Category.assoc, ← Functor.map_comp]
          rw [hinner]
  have hR' : (dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
        (dmModulePullbackCongr hP hD pb).hom.app M ≫
        (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
        (dmModulePullback (g.vcomp i) hR hD).map f ≫
        (dmModulePullbackComp (g.vcomp i) a hD hR hP).hom.app M ≫
        (dmModulePullbackComp (g.vcomp i) a hD hR hP).inv.app M ≫
        (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback a hP hR).obj M) =
      (dmModulePullbackComp g q hD hT w).inv.app ((dmModulePullback l hP w).obj M) ≫
        (dmModulePullback g hT hD).map ((dmModulePullbackComp q l hT w hP).hom.app M ≫
          (dmModulePullbackCongr hP hT hb).hom.app M ≫
          (dmModulePullbackComp i b hT hR hP).inv.app M ≫
          (dmModulePullback i hR hT).map f) := by
    calc (dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
          (dmModulePullbackCongr hP hD pb).hom.app M ≫
          (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
          (dmModulePullback (g.vcomp i) hR hD).map f ≫
          (dmModulePullbackComp (g.vcomp i) a hD hR hP).hom.app M ≫
          (dmModulePullbackComp (g.vcomp i) a hD hR hP).inv.app M ≫
          (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback a hP hR).obj M)
        = (dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
            (dmModulePullbackCongr hP hD pb).hom.app M ≫
            (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
            (dmModulePullback (g.vcomp i) hR hD).map f ≫
            (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback a hP hR).obj M) := by
          rw [Iso.hom_inv_id_app_assoc]
      _ = (dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
            (dmModulePullbackCongr hP hD pb).hom.app M ≫
            (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
            (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback b hP hR).obj M) ≫
            (dmModulePullback g hT hD).map ((dmModulePullback i hR hT).map f) := by
          rw [hnat]
      _ = (dmModulePullbackComp g q hD hT w).inv.app ((dmModulePullback l hP w).obj M) ≫
            (dmModulePullback g hT hD).map ((dmModulePullbackComp q l hT w hP).hom.app M ≫
              (dmModulePullbackCongr hP hT hb).hom.app M ≫
              (dmModulePullbackComp i b hT hR hP).inv.app M ≫
              (dmModulePullback i hR hT).map f) := hmid
  have key : E ≫ (dmModulePullbackCongr hP hD pa).hom.app M ≫
        (dmModulePullbackComp (g.vcomp i) a hD hR hP).inv.app M ≫
        (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback a hP hR).obj M) =
      (dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
        (dmModulePullbackCongr hP hD pb).hom.app M ≫
        (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
        (dmModulePullback (g.vcomp i) hR hD).map f ≫
        (dmModulePullbackComp (g.vcomp i) a hD hR hP).hom.app M ≫
        (dmModulePullbackComp (g.vcomp i) a hD hR hP).inv.app M ≫
        (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback a hP hR).obj M) :=
    hL.trans hR'.symm
  calc E ≫ (dmModulePullbackCongr hP hD pa).hom.app M
      = (E ≫ (dmModulePullbackCongr hP hD pa).hom.app M ≫
          (dmModulePullbackComp (g.vcomp i) a hD hR hP).inv.app M ≫
          (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback a hP hR).obj M)) ≫
        (dmModulePullbackComp g i hD hT hR).hom.app ((dmModulePullback a hP hR).obj M) ≫
        (dmModulePullbackComp (g.vcomp i) a hD hR hP).hom.app M := by
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
          Category.comp_id]
    _ = ((dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
          (dmModulePullbackCongr hP hD pb).hom.app M ≫
          (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
          (dmModulePullback (g.vcomp i) hR hD).map f ≫
          (dmModulePullbackComp (g.vcomp i) a hD hR hP).hom.app M ≫
          (dmModulePullbackComp (g.vcomp i) a hD hR hP).inv.app M ≫
          (dmModulePullbackComp g i hD hT hR).inv.app ((dmModulePullback a hP hR).obj M)) ≫
        (dmModulePullbackComp g i hD hT hR).hom.app ((dmModulePullback a hP hR).obj M) ≫
        (dmModulePullbackComp (g.vcomp i) a hD hR hP).hom.app M := by
        rw [key]
    _ = (dmModulePullbackComp (g.vcomp q) l hD w hP).hom.app M ≫
          (dmModulePullbackCongr hP hD pb).hom.app M ≫
          (dmModulePullbackComp (g.vcomp i) b hD hR hP).inv.app M ≫
          (dmModulePullback (g.vcomp i) hR hD).map f ≫
          (dmModulePullbackComp (g.vcomp i) a hD hR hP).hom.app M := by
        simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
          Category.comp_id]

end HodgeAtoms
