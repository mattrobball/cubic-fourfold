module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.chowDimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.atlas_dim_le
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition.dimension_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.dimension_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- At every geometric point a separated Deligne-Mumford stack `X` of finite type over a field has
a dimension, and it is at most `X.chowDimension`. -/
theorem exists_hasDimensionAt_le_chowDimension {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (x : GeometricPoint X.X) : ∃ n : ℤ, HasDimensionAt X x n ∧ n ≤ X.chowDimension := by
  obtain ⟨U, p, -, hlft, het, hsurj, hd, hdim⟩ := exists_affine_etale_atlas_krullDim_le X hX ⟨x⟩
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) p.left := by
    refine ⟨het.1, het.2.1, fun S s => ?_⟩
    obtain ⟨R, π, hπ⟩ := het.2.2 S s
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let A : SmoothAtlas X.X.toSchPseudofunctor := ⟨U.left, p.left, hsm, hsurj⟩
  let _ := x.instField
  let _ := x.instIsAlgClosed
  obtain ⟨ι, ⟨φ⟩⟩ := A.lift_geometricPoint x.K
    ((x.point.app (.mk (op (Spec (CommRingCat.of x.K))))).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of x.K)))
        (op (Spec (CommRingCat.of x.K)))).symm (𝟙 _)))
  let z : U.left := ι.base (IsLocalRing.closedPoint x.K)
  have hle : Stacks.topologicalKrullDimAt U.left z ≤
      WithBot.some (Int.toNat X.chowDimension : ℕ∞) := by
    refine le_trans ?_ hdim
    rw [Stacks.AlgebraicGeometry.topologicalKrullDim_eq_iSup_dimAt]
    exact le_iSup (fun w => Stacks.topologicalKrullDimAt U.left w) z
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp (Stacks.topologicalKrullDimAt_ne_bot z)
  rw [← he] at hle
  have hle' : e ≤ (Int.toNat X.chowDimension : ℕ∞) := WithBot.coe_le_coe.mp hle
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle')
  have hn : n ≤ Int.toNat X.chowDimension := by exact_mod_cast hle'
  refine ⟨n, hasDimensionAt_of_etale_atlas_lift X U p hlft het hsurj x ι φ n he.symm, ?_⟩
  have h0 : 0 ≤ X.chowDimension := hd
  omega

/-- A nonempty open substack of a separated Deligne-Mumford stack of finite type over a field has
dimension at most that of the stack. -/
theorem chowDimension_le_of_representableOpenImmersion {K : Type u} [Field K]
    {X U : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (hne : Nonempty (GeometricPoint U.X)) (g : StackOver.Hom U X)
    (hg : representableOpenImmersion X.X.toSchPseudofunctor U.X.toSchPseudofunctor g.left) :
    U.chowDimension ≤ X.chowDimension := by
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) g.left := by
    refine ⟨hg.1, hg.2.1, fun S s => ?_⟩
    obtain ⟨R, W, e, hW⟩ := hg.2.2 S s
    have : IsOpenImmersion (yoneda.preimage (e.inv ≫ R.toBase)) := hW
    refine ⟨R, ⟨W, e.inv, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, ?_⟩
    infer_instance
  obtain ⟨-, hpure⟩ := representableOpenImmersion_flat_pure_zero g.left hg
  have hover : Nonempty (@Iso (U.X.toSchPseudofunctor ⟶ _) Pseudofunctor.StrongTrans.homCategory
      (g.left.vcomp X.toBase) U.toBase) := ⟨eqToIso (CategoryTheory.Over.w g)⟩
  refine csSup_le ?_ ?_
  · obtain ⟨y⟩ := hne
    obtain ⟨n, hn, -⟩ := exists_hasDimensionAt_le_chowDimension hU y
    exact ⟨n, y, hn⟩
  · rintro m ⟨y, hm⟩
    let _ := y.instField
    let _ := y.instIsAlgClosed
    obtain ⟨n, hn, hle⟩ := exists_hasDimensionAt_le_chowDimension hX ⟨y.K, y.point.vcomp g.left⟩
    have h := hasDimensionAt_add_of_smooth_of_pureRelativeDimension g.left hsm 0 hpure hover y hn
    rw [hasDimensionAt_unique hU.1.isAlgebraicStack hm h]
    simpa using hle

end HodgeAtoms.Stack
