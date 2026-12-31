module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening

public section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

/-- On a scheme locally of finite type over an algebraically closed field,
étale neighbourhoods of rational points suffice for checking equality. -/
theorem etale_local_eq_of_closed_points {X : Scheme.{0}} {Z : SchemePresheaf.{0}}
    {k : Type} [Field k] [IsAlgClosed k] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (hZ : IsAlgebraicSpace Z) (f g : yoneda.obj X ⟶ Z)
    (h : ∀ (i : Spec (.of k) ⟶ X), i ≫ p = 𝟙 _ →
      ∃ (W : Scheme.{0}) (w : W ⟶ X), Etale w ∧
        (∃ t : Spec (.of k) ⟶ W, t ≫ w = i) ∧ yoneda.map w ≫ f = yoneda.map w ≫ g) :
    f = g := by
  classical
  let I := {i : Spec (.of k) ⟶ X // i ≫ p = 𝟙 _}
  choose W w hw ht he using fun i : I => h i.val i.property
  have hcov : ∀ x : X, ∃ i, x ∈ Set.range (w i) := by
    intro x
    by_contra! hn
    letI := LocallyOfFiniteType.jacobsonSpace p
    have hc : IsClosed (⋃ i, Set.range (w i))ᶜ := by
      apply IsOpen.isClosed_compl
      exact isOpen_iUnion fun i => (w i).isOpenMap.isOpen_range
    obtain ⟨y, hy, hy'⟩ := nonempty_inter_closedPoints ⟨x, by simpa using hn⟩ hc.isLocallyClosed
    have hcy := mem_closedPoints_iff.mp hy'
    let i : I := ⟨pointOfClosedPoint p y hcy, pointOfClosedPoint_comp p y hcy⟩
    obtain ⟨t, e⟩ := ht i
    apply hy
    refine Set.mem_iUnion.mpr ⟨i, t (IsLocalRing.closedPoint k), ?_⟩
    change (t ≫ w i) _ = y
    rw [e]
    exact pointOfClosedPoint_apply _ _ _ _
  have hm := ofArrows_mem_fppfTopology_of_etale w hw hcov
  apply yonedaEquiv.injective
  let a : PUnit ⟶ Z.obj (.op X) := TypeCat.ofHom fun _ => yonedaEquiv f
  let b : PUnit ⟶ Z.obj (.op X) := TypeCat.ofHom fun _ => yonedaEquiv g
  have e : a = b := by
    apply hZ.isSheaf.hom_ext_ofArrows w hm
    intro i
    ext x
    change Z.map (w i).op (yonedaEquiv f) = Z.map (w i).op (yonedaEquiv g)
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality, he]
  exact ConcreteCategory.congr_hom e PUnit.unit

end HodgeAtoms.Stack
