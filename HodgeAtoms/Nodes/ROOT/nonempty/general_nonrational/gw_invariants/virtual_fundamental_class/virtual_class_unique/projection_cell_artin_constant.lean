module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import HodgeAtoms.Nodes.Concepts.EtaleNilpotentThickeningMapLift
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.GeometricPoints
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleTwoIsoAffineChart
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.GeometricFibresDirectImage
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.GeometricFibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child1

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

/-- Affine-valued morphisms cannot distinguish sections of a prestable family. -/
theorem prestable_sections_affine_eq {X S V : Scheme.{0}} [IsAffine V]
    (f : X ⟶ S) [PrestableFamily f] (a b : S ⟶ X) (ha : a ≫ f = 𝟙 S)
    (hb : b ≫ f = 𝟙 S) (d : X ⟶ V) : a ≫ d = b ≫ d := by
  have : GeometricallyReduced f :=
    (Stacks.AlgebraicGeometry.geometricallyReduced_iff_forall_isAlgClosed f).mpr
      fun K _ _ s => Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.prestableFamily_geometricFiber_isReduced f K s
  have : IsIso f.c :=
    (Stacks.AlgebraicGeometry.ProperFlatStructureSheaf.isIso_c_and_isIso_c_of_isPullback f).1
  have : IsIso (Scheme.Γ.map f.op) := inferInstanceAs (IsIso (f.c.app (.op ⊤)))
  have he : Scheme.Γ.map a.op = Scheme.Γ.map b.op := by
    apply (cancel_epi (Scheme.Γ.map f.op)).mp
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, ha, hb]
  apply Stacks.AlgebraicGeometry.hom_ext_of_isAffine_target
  exact (Scheme.Γ.map_comp d.op a.op).trans
    ((congrArg (Scheme.Γ.map d.op ≫ ·) he).trans (Scheme.Γ.map_comp d.op b.op).symm)

/-- A map to an algebraic space constant on a nilpotent closed fibre takes
the same value at any two sections of a prestable curve. -/
theorem projection_cell_artin_constant
    {X₀ X S : Scheme.{0}} (f : X ⟶ S) [PrestableFamily f]
    (j : X₀ ⟶ X) [IsClosedImmersion j] [Surjective j] (hj : IsNilpotent j.ker)
    {Z : SchemePresheaf.{0}} (hZ : IsAlgebraicSpace Z) (z : yoneda.obj X ⟶ Z)
    {k : Type} [Field k] [IsAlgClosed k] (t : X₀ ⟶ Spec (.of k))
    (z₀ : yoneda.obj (Spec (.of k)) ⟶ Z) (hz : yoneda.map j ≫ z = yoneda.map t ≫ z₀)
    (a b : S ⟶ X) (ha : a ≫ f = 𝟙 S) (hb : b ≫ f = 𝟙 S) :
    yoneda.map a ≫ z = yoneda.map b ≫ z := by
  obtain ⟨V, u, hu⟩ := hZ.exists_etaleAtlas
  let r := hu.relativelyRepresentable
  have := hu.etale_snd z₀
  have := hu.surjective_snd z₀
  obtain ⟨s, hs⟩ := Stacks.AlgebraicGeometry.Space.exists_section_of_surjective_etale_spec k (r.snd z₀)
  let v := s ≫ r.fst' z₀
  have hv : yoneda.map v ≫ u = z₀ := by
    rw [show v = _ from rfl, Functor.map_comp, Category.assoc, (r.isPullback' z₀).w,
      ← Category.assoc, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id, Category.id_comp]
  have htv : yoneda.map (t ≫ v) ≫ u = yoneda.map j ≫ z := by
    rw [Functor.map_comp, Category.assoc, hv, hz]
  let g := r.snd z
  have : Etale g := hu.etale_snd z
  let l := r.lift (yoneda.map (t ≫ v)) j htv
  have hl : l ≫ g = j := r.lift_snd _ _ _
  let i : Scheme.Etale.mk (𝟙 X₀) ⟶ Scheme.Etale.mk (pullback.snd g j) :=
    MorphismProperty.Over.homMk (pullback.lift l (𝟙 X₀) (hl.trans (Category.id_comp j).symm))
      (pullback.lift_snd _ _ _)
  have hid : IsPullback j (𝟙 X₀) (𝟙 X) j := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨m, hm, _⟩ := existsUnique_etale_nilpotent_thickening_map_lift j hj i
    (V' := Scheme.Etale.mk (𝟙 X)) (W' := Scheme.Etale.mk g)
    j (pullback.fst g j) hid (IsPullback.of_hasPullback g j)
  let w := m.left ≫ r.fst' z
  have hw : yoneda.map w ≫ u = z := by
    have he : m.left ≫ g = 𝟙 X := MorphismProperty.Over.w m
    dsimp only [w]
    erw [Functor.map_comp, Category.assoc, (r.isPullback' z).w, ← Category.assoc,
      ← Functor.map_comp, he, CategoryTheory.Functor.map_id, Category.id_comp]
  have hjw : j ≫ w = t ≫ v := by
    have he : j ≫ m.left = l := hm.symm.trans (pullback.lift_fst _ _ _)
    apply yoneda.map_injective
    dsimp only [w]
    erw [← Category.assoc j, he, Functor.map_comp, r.map_fst']
    exact r.lift_fst _ _ _
  obtain ⟨c, y, hy⟩ := V.affineCover.exists_eq (v ⟨⊥, inferInstance⟩)
  let o := V.affineCover.f c
  have hr : Set.range w.base ⊆ Set.range o.base := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨x₀, rfl⟩ := j.surjective x
    refine ⟨y, ?_⟩
    change o y = (j ≫ w) x₀
    rw [hjw, Scheme.Hom.comp_apply, Subsingleton.elim (t x₀) (⟨⊥, inferInstance⟩ : Spec (.of k))]
    exact hy
  let d := IsOpenImmersion.lift o w hr
  have hd := prestable_sections_affine_eq f a b ha hb d
  have hw' : a ≫ w = b ≫ w :=
    calc
      a ≫ w = a ≫ d ≫ o := congrArg (a ≫ ·) (IsOpenImmersion.lift_fac o w hr).symm
      _ = (a ≫ d) ≫ o := (Category.assoc a d o).symm
      _ = (b ≫ d) ≫ o := congrArg (· ≫ o) hd
      _ = b ≫ d ≫ o := Category.assoc b d o
      _ = b ≫ w := congrArg (b ≫ ·) (IsOpenImmersion.lift_fac o w hr)
  have eq (i : S ⟶ X) : yoneda.map i ≫ z = yoneda.map (i ≫ w) ≫ u :=
    (congrArg (yoneda.map i ≫ ·) hw.symm).trans (yoneda.map_comp_assoc i w u).symm
  exact (eq a).trans ((congrArg (fun k => yoneda.map k ≫ u) hw').trans (eq b).symm)

end HodgeAtoms.Stack
