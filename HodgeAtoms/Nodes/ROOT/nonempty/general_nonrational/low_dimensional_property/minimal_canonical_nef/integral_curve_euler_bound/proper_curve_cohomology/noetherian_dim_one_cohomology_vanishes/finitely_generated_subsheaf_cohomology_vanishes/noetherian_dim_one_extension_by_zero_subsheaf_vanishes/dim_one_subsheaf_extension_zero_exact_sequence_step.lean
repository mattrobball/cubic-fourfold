module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Functors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.closed_support_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.closed_support_cohomology.closed_pushforward_cohomology
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.finitely_generated_subsheaf_cohomology_vanishes.noetherian_dim_one_extension_by_zero_subsheaf_vanishes.dim_one_subsheaf_extension_zero_exact_sequence_step"]
theorem dim_one_subsheaf_extension_zero_exact_sequence_step
    {T : TopCat.{u}} (Y A : Set T) (hY : IsClosed Y) (hA : IsClosed A)
    (G J : T.Sheaf AddCommGrpCat.{u}) (p : ℕ) :
    let i : TopCat.of Y ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let a : TopCat.of A ⟶ T := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    ∀ (f : J ⟶ G)
      (hzero : f ≫ (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app G = 0)
      (_hexact : (ShortComplex.mk f
        ((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app G) hzero).ShortExact)
      (_hJ : ∀ x : T, x ∉ A → IsZero (Presheaf.stalk J.obj x))
      (_hAcoh : Subsingleton (Sheaf.H ((Sheaf.pullback AddCommGrpCat.{u} a).obj J) p))
      (_hYcoh : Subsingleton (Sheaf.H ((Sheaf.pullback AddCommGrpCat.{u} i).obj G) p)),
      Subsingleton (Sheaf.H G p) := by
  intro i a f hzero hexact hJ hAcoh hYcoh
  let g := (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app G
  let K : T.Sheaf AddCommGrpCat.{u} := (Sheaf.pushforward AddCommGrpCat.{u} i).obj
    ((Sheaf.pullback AddCommGrpCat.{u} i).obj G)
  let groupK : AddCommGroup (Sheaf.H.{u} K p) := Abelian.Ext.instAddCommGroup
  let groupJ : AddCommGroup (Sheaf.H.{u} J p) := Abelian.Ext.instAddCommGroup
  let groupY : AddCommGroup (Sheaf.H.{u} ((Sheaf.pullback AddCommGrpCat.{u} i).obj G) p) :=
    Abelian.Ext.instAddCommGroup
  let groupA : AddCommGroup (Sheaf.H.{u} ((Sheaf.pullback AddCommGrpCat.{u} a).obj J) p) :=
    Abelian.Ext.instAddCommGroup
  have hK : Subsingleton (Sheaf.H K p) := by
    obtain ⟨e⟩ := HodgeAtoms.closed_pushforward_cohomology Y hY
      ((Sheaf.pullback AddCommGrpCat.{u} i).obj G) p
    refine ⟨fun x y => ?_⟩
    apply e.injective
    exact hYcoh.elim _ _
  have hJH : Subsingleton (Sheaf.H J p) := by
    obtain ⟨e⟩ := HodgeAtoms.closed_support_cohomology A hA J hJ p
    refine ⟨fun x y => ?_⟩
    apply e.injective
    exact hAcoh.elim _ _
  refine ⟨fun x y => ?_⟩
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hexact x
    (@Subsingleton.elim (Sheaf.H K p) hK _ _)
  obtain ⟨y₁, hy₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hexact y
    (@Subsingleton.elim (Sheaf.H K p) hK _ _)
  rw [← hx₁, ← hy₁, @Subsingleton.elim (Sheaf.H J p) hJH x₁ y₁]

end HodgeAtoms
