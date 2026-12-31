module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.curve_iso
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.prestack
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.stable_family_iso
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family».api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointed_genusZero

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem schemeModelIso_of_stable_chart {B : Scheme.{u}} {r : ℕ} {T : Over B}
    {X : MarkedCurveFamily T.left r}
    {𝒰 : Scheme.Cover Scheme.etalePrecoverage T.left}
    {Pp : (i : 𝒰.I₀) → PointedPrestableFamily (𝒰.X i) r}
    {ee : (i : 𝒰.I₀) → pullback X.space.hom.hom (yoneda.map (𝒰.f i)) ≅ yoneda.obj (Pp i).total}
    (hPbase : ∀ i, (ee i).hom ≫ yoneda.map (Pp i).toBase =
      pullback.snd X.space.hom.hom (yoneda.map (𝒰.f i)))
    (hPmark : ∀ (i : 𝒰.I₀) (j : Fin r),
      yoneda.map ((Pp i).marking j) ≫ (ee i).inv ≫
          pullback.fst X.space.hom.hom (yoneda.map (𝒰.f i)) =
        yoneda.map (𝒰.f i) ≫ (X.marking j).hom)
    (i : 𝒰.I₀) {W : Scheme.{u}} (x : W ⟶ 𝒰.X i) :
    ∃ e : yoneda.obj ((Pp i).pullback x).total ≅ (X.pullback (x ≫ 𝒰.f i)).space.left.obj,
      e.hom ≫ (X.pullback (x ≫ 𝒰.f i)).space.hom.hom =
          yoneda.map ((Pp i).pullback x).toBase ∧
        ∀ j, yoneda.map (((Pp i).pullback x).marking j) ≫ e.hom =
          ((X.pullback (x ≫ 𝒰.f i)).marking j).hom := by
  have hbase : (ee i).inv ≫ pullback.snd X.space.hom.hom (yoneda.map (𝒰.f i)) =
      yoneda.map (Pp i).toBase := by
    rw [← hPbase i]
    simp [Category.assoc]
  have hcond2 : (pullback.fst (yoneda.map (Pp i).toBase) (yoneda.map x) ≫ (ee i).inv) ≫
        pullback.snd X.space.hom.hom (yoneda.map (𝒰.f i)) =
      pullback.snd (yoneda.map (Pp i).toBase) (yoneda.map x) ≫ yoneda.map x := by
    calc (pullback.fst (yoneda.map (Pp i).toBase) (yoneda.map x) ≫ (ee i).inv) ≫
          pullback.snd X.space.hom.hom (yoneda.map (𝒰.f i))
        = pullback.fst (yoneda.map (Pp i).toBase) (yoneda.map x) ≫
            ((ee i).inv ≫ pullback.snd X.space.hom.hom (yoneda.map (𝒰.f i))) :=
          Category.assoc _ _ _
      _ = pullback.fst (yoneda.map (Pp i).toBase) (yoneda.map x) ≫ yoneda.map (Pp i).toBase := by
          rw [hbase]
      _ = pullback.snd (yoneda.map (Pp i).toBase) (yoneda.map x) ≫ yoneda.map x :=
          pullback.condition
  let e2 : pullback (yoneda.map (Pp i).toBase) (yoneda.map x) ≅
      pullback (pullback.snd X.space.hom.hom (yoneda.map (𝒰.f i))) (yoneda.map x) :=
    { hom := pullback.lift (pullback.fst (yoneda.map (Pp i).toBase) (yoneda.map x) ≫ (ee i).inv)
        (pullback.snd (yoneda.map (Pp i).toBase) (yoneda.map x)) hcond2
      inv := pullback.map (pullback.snd X.space.hom.hom (yoneda.map (𝒰.f i))) (yoneda.map x)
        (yoneda.map (Pp i).toBase) (yoneda.map x) (ee i).hom (𝟙 (yoneda.obj W))
        (𝟙 (yoneda.obj (𝒰.X i))) (by simp [hPbase i]) (by simp)
      hom_inv_id := by
        apply pullback.hom_ext <;>
          simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
            pullback.lift_fst_assoc, pullback.lift_snd_assoc,
            Iso.inv_hom_id, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext <;>
          simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
            pullback.lift_fst_assoc, pullback.lift_snd_assoc,
            Iso.inv_hom_id, Iso.hom_inv_id, Category.comp_id, Category.id_comp] }
  let e1 := PreservesPullback.iso yoneda (Pp i).toBase x
  let e3 := pullbackLeftPullbackSndIso X.space.hom.hom (yoneda.map (𝒰.f i)) (yoneda.map x)
  refine ⟨e1 ≪≫ e2 ≪≫ e3, ?_, ?_⟩
  · calc (e1 ≪≫ e2 ≪≫ e3).hom ≫ (X.pullback (x ≫ 𝒰.f i)).space.hom.hom
        = e1.hom ≫ e2.hom ≫ e3.hom ≫
            pullback.snd X.space.hom.hom (yoneda.map x ≫ yoneda.map (𝒰.f i)) :=
          (congrArg (· ≫ (X.pullback (x ≫ 𝒰.f i)).space.hom.hom) (Iso.trans_hom _ _)).trans
            ((Category.assoc _ _ _).trans
              (congrArg (fun φ => e1.hom ≫ φ) (Category.assoc _ _ _)))
      _ = e1.hom ≫ e2.hom ≫ pullback.snd (pullback.snd X.space.hom.hom (yoneda.map (𝒰.f i)))
            (yoneda.map x) :=
          congrArg (fun φ => e1.hom ≫ e2.hom ≫ φ)
            (pullbackLeftPullbackSndIso_hom_snd (f := X.space.hom.hom)
              (g := yoneda.map (𝒰.f i)) (g' := yoneda.map x))
      _ = e1.hom ≫ pullback.snd (yoneda.map (Pp i).toBase) (yoneda.map x) :=
          congrArg (fun φ => e1.hom ≫ φ) (pullback.lift_snd _ _ _)
      _ = yoneda.map (pullback.snd (Pp i).toBase x) :=
          PreservesPullback.iso_hom_snd (G := yoneda) (f := (Pp i).toBase) (g := x)
      _ = yoneda.map ((Pp i).pullback x).toBase := rfl
  · intro j
    apply pullback.hom_ext
    · calc (yoneda.map (((Pp i).pullback x).marking j) ≫ (e1 ≪≫ e2 ≪≫ e3).hom) ≫
            pullback.fst X.space.hom.hom (yoneda.map (x ≫ 𝒰.f i))
          = yoneda.map (((Pp i).pullback x).marking j) ≫ e1.hom ≫ e2.hom ≫ e3.hom ≫
              pullback.fst X.space.hom.hom (yoneda.map (x ≫ 𝒰.f i)) :=
            (congrArg (fun φ => (yoneda.map (((Pp i).pullback x).marking j) ≫ φ) ≫
              pullback.fst X.space.hom.hom (yoneda.map (x ≫ 𝒰.f i))) (Iso.trans_hom _ _)).trans
              ((Category.assoc _ _ _).trans
                (congrArg (fun φ => yoneda.map (((Pp i).pullback x).marking j) ≫ φ)
                  ((Category.assoc _ _ _).trans
                    (congrArg (fun φ => e1.hom ≫ φ) (Category.assoc _ _ _)))))
        _ = yoneda.map (((Pp i).pullback x).marking j) ≫ e1.hom ≫ e2.hom ≫
              (pullback.fst (pullback.snd X.space.hom.hom (yoneda.map (𝒰.f i))) (yoneda.map x) ≫
                pullback.fst X.space.hom.hom (yoneda.map (𝒰.f i))) :=
            congrArg (fun φ => yoneda.map (((Pp i).pullback x).marking j) ≫ e1.hom ≫ e2.hom ≫ φ)
              (pullbackLeftPullbackSndIso_hom_fst (f := X.space.hom.hom)
                (g := yoneda.map (𝒰.f i)) (g' := yoneda.map x))
        _ = yoneda.map (((Pp i).pullback x).marking j) ≫ e1.hom ≫
              ((pullback.fst (yoneda.map (Pp i).toBase) (yoneda.map x) ≫ (ee i).inv) ≫
                pullback.fst X.space.hom.hom (yoneda.map (𝒰.f i))) :=
            congrArg (fun φ => yoneda.map (((Pp i).pullback x).marking j) ≫ e1.hom ≫ φ)
              (pullback.lift_fst_assoc _ _ _ _)
        _ = (yoneda.map (((Pp i).pullback x).marking j) ≫
              (e1.hom ≫ pullback.fst (yoneda.map (Pp i).toBase) (yoneda.map x))) ≫
              (ee i).inv ≫ pullback.fst X.space.hom.hom (yoneda.map (𝒰.f i)) :=
            (congrArg (fun φ => yoneda.map (((Pp i).pullback x).marking j) ≫ φ)
              (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
        _ = (yoneda.map (((Pp i).pullback x).marking j) ≫
              yoneda.map (pullback.fst (Pp i).toBase x)) ≫
              (ee i).inv ≫ pullback.fst X.space.hom.hom (yoneda.map (𝒰.f i)) :=
            congrArg (fun φ => (yoneda.map (((Pp i).pullback x).marking j) ≫ φ) ≫ (ee i).inv ≫
              pullback.fst X.space.hom.hom (yoneda.map (𝒰.f i)))
              (PreservesPullback.iso_hom_fst (G := yoneda) (f := (Pp i).toBase) (g := x))
        _ = (yoneda.map x ≫ yoneda.map ((Pp i).marking j)) ≫
              ((ee i).inv ≫ pullback.fst X.space.hom.hom (yoneda.map (𝒰.f i))) :=
            congrArg (· ≫ ((ee i).inv ≫ pullback.fst X.space.hom.hom (yoneda.map (𝒰.f i))))
              ((yoneda.map_comp _ _).symm.trans
                ((congrArg yoneda.map ((Pp i).pullback_marking_fst x j)).trans
                  (yoneda.map_comp _ _)))
        _ = yoneda.map x ≫ (yoneda.map ((Pp i).marking j) ≫
              ((ee i).inv ≫ pullback.fst X.space.hom.hom (yoneda.map (𝒰.f i)))) :=
            Category.assoc _ _ _
        _ = yoneda.map x ≫ (yoneda.map (𝒰.f i) ≫ (X.marking j).hom) :=
            congrArg (yoneda.map x ≫ ·) (hPmark i j)
        _ = ((X.pullback (x ≫ 𝒰.f i)).marking j).hom ≫
              pullback.fst X.space.hom.hom (yoneda.map (x ≫ 𝒰.f i)) :=
            by
              have hfin : ((X.pullback (x ≫ 𝒰.f i)).marking j).hom ≫
                    pullback.fst X.space.hom.hom (yoneda.map (x ≫ 𝒰.f i)) =
                  (AlgSpace.ofScheme.map (x ≫ 𝒰.f i)).hom ≫ (X.marking j).hom :=
                pullback.lift_fst _ _ _
              rw [hfin, AlgSpace.ofScheme_map_hom, ← Category.assoc, ← yoneda.map_comp]
    · calc (yoneda.map (((Pp i).pullback x).marking j) ≫ (e1 ≪≫ e2 ≪≫ e3).hom) ≫
            pullback.snd X.space.hom.hom (yoneda.map (x ≫ 𝒰.f i))
          = yoneda.map (((Pp i).pullback x).marking j) ≫ e1.hom ≫ e2.hom ≫ e3.hom ≫
              pullback.snd X.space.hom.hom (yoneda.map (x ≫ 𝒰.f i)) :=
            (congrArg (fun φ => (yoneda.map (((Pp i).pullback x).marking j) ≫ φ) ≫
              pullback.snd X.space.hom.hom (yoneda.map (x ≫ 𝒰.f i))) (Iso.trans_hom _ _)).trans
              ((Category.assoc _ _ _).trans
                (congrArg (fun φ => yoneda.map (((Pp i).pullback x).marking j) ≫ φ)
                  ((Category.assoc _ _ _).trans
                    (congrArg (fun φ => e1.hom ≫ φ) (Category.assoc _ _ _)))))
        _ = yoneda.map (((Pp i).pullback x).marking j) ≫ e1.hom ≫ e2.hom ≫
              pullback.snd (pullback.snd X.space.hom.hom (yoneda.map (𝒰.f i)))
                (yoneda.map x) :=
            congrArg (fun φ => yoneda.map (((Pp i).pullback x).marking j) ≫ e1.hom ≫ e2.hom ≫ φ)
              (pullbackLeftPullbackSndIso_hom_snd (f := X.space.hom.hom)
                (g := yoneda.map (𝒰.f i)) (g' := yoneda.map x))
        _ = yoneda.map (((Pp i).pullback x).marking j) ≫ e1.hom ≫
              pullback.snd (yoneda.map (Pp i).toBase) (yoneda.map x) :=
            congrArg (fun φ => yoneda.map (((Pp i).pullback x).marking j) ≫ e1.hom ≫ φ)
              (pullback.lift_snd _ _ _)
        _ = yoneda.map (((Pp i).pullback x).marking j) ≫
              yoneda.map (pullback.snd (Pp i).toBase x) :=
            congrArg (fun φ => yoneda.map (((Pp i).pullback x).marking j) ≫ φ)
              (PreservesPullback.iso_hom_snd (G := yoneda) (f := (Pp i).toBase) (g := x))
        _ = 𝟙 (yoneda.obj W) :=
            (yoneda.map_comp _ _).symm.trans
              ((congrArg yoneda.map
                ((Pp i).pullback_marking_snd x j)).trans (yoneda.map_id W))
        _ = 𝟙 ((AlgSpace.ofScheme.obj W).obj) := rfl
        _ = ((X.pullback (x ≫ 𝒰.f i)).marking j).hom ≫
              pullback.snd X.space.hom.hom (yoneda.map (x ≫ 𝒰.f i)) :=
            (pullback.lift_snd _ _ _).symm

end HodgeAtoms.Stack
