module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.EtaleLocalSection
import StacksFrontier.AlgebraicGeometry.Size.OpenCover
import StacksFrontier.AlgebraicGeometry.Size.Monomorphism
import StacksFrontier.AlgebraicGeometry.Size.FiniteType

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry CategoryTheory.Limits

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Let `A'` be a smooth atlas of a pseudofunctor `F` on all schemes, `V` a scheme of the big fppf
site `B` and `t : h_V ⟶ F`. Étale-locally on `V` the point `t` lifts through the atlas: there are
a scheme `V'` of `B`, a surjective étale morphism `e : V' ⟶ V` and a morphism `s : V' ⟶ A'.U`
such that the restriction of `t` along `e` is isomorphic, in the fibre of `F` over `V'`, to the
image of `s` under the atlas map. -/
@[blueprint "def.stack_layer.stacks_bridge.atlas_point_local_lift"]
theorem exists_etale_local_lift_atlas (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {F : SchPseudofunctor.{u}}
    (A' : SmoothAtlas F) {V : Scheme.{u}} (hV : B.Contains V)
    (t : (schemeStack V).toSchPseudofunctor.StrongTrans F) :
    ∃ (V' : Scheme.{u}) (e : V' ⟶ V) (s : V' ⟶ A'.U), B.Contains V' ∧ Etale e ∧ Surjective e ∧
      Nonempty ((t.app (.mk (op V'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V' ⟶ V)) from ⟨⟨e⟩⟩) ≅
        (A'.map.app (.mk (op V'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V' ⟶ A'.U)) from ⟨⟨s⟩⟩)) := by
  classical
  -- a representation of `A'.U ×_F V` with a smooth and surjective étale presentation
  obtain ⟨R, π, hπsm⟩ := A'.isSmooth.2.2 V t
  obtain ⟨R₂, hR₂⟩ := A'.isSurjective.2.2 V t
  have hsurj : HoldsViaSome @Surjective R.toBase :=
    (representation_invariance (Or.inr (Or.inl rfl)) R₂ R).1 hR₂
  have hevery : HoldsViaEvery @Surjective R.toBase :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) R.isAlgebraicSpace _).1 hsurj
  let g : π.U ⟶ V := yoneda.preimage (π.a ≫ R.toBase)
  have : Smooth g := hπsm
  have : Surjective g := hevery π
  -- étale-local sections (Stacks 055U)
  have hloc : ∀ v : V, ∃ (N : Stacks.AlgebraicGeometry.EtaleNeighborhood V v) (σ : N.scheme ⟶ π.U), σ ≫ g = N.toBase :=
    fun v => Stacks.AlgebraicGeometry.exists_etaleNeighborhood_lift_of_smooth g v (g.surjective v)
  choose N σ hσ using hloc
  have haff : ∀ v : V, ∃ O : (N v).scheme.Opens, IsAffineOpen O ∧ (N v).point ∈ O := by
    intro v
    obtain ⟨O, hO, hx, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := (N v).scheme) (x := (N v).point) (U := ⊤) trivial
    exact ⟨O, hO, hx⟩
  choose O hO hmem using haff
  let Y : V → Scheme.{u} := fun v => (O v).toScheme
  let e : ∐ Y ⟶ V := Sigma.desc fun v => (O v).ι ≫ (N v).toBase
  let l : ∐ Y ⟶ π.U := Sigma.desc fun v => (O v).ι ≫ σ v
  have hle : l ≫ g = e := Sigma.hom_ext _ _ fun v => by simp [l, e, hσ]
  let x : R.space.obj (op (∐ Y)) := π.a.app (op (∐ Y)) l
  let c := (R.equiv (op (∐ Y))).obj (show ULift.{u + 1} (Discrete (R.space.obj (op (∐ Y))))
    from ⟨⟨x⟩⟩)
  have h1 : R.toBase.app (op (∐ Y)) x = e := by
    have := congrArg (fun f => f.app (op (∐ Y)) l) (yoneda.map_preimage (π.a ≫ R.toBase))
    rw [← hle]
    exact this.symm
  have hc : c.snd = (show ULift.{u + 1} (Discrete (∐ Y ⟶ V)) from ⟨⟨e⟩⟩) := by
    change (show ULift.{u + 1} (Discrete (∐ Y ⟶ V)) from ⟨⟨R.toBase.app (op (∐ Y)) x⟩⟩) = _
    rw [h1]
  let : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u})
  refine ⟨∐ Y, e, c.fst.down.as, ?_, ?_, ?_, ⟨?_⟩⟩
  · refine lt_of_le_of_lt (Stacks.AlgebraicGeometry.schemeSize_coproduct_le Y (2 ^ (Stacks.AlgebraicGeometry.Scheme.size V)) ?_ (Stacks.AlgebraicGeometry.Scheme.mk_le_two_pow_size V)
      fun v => ?_) (B.cutoff_isStrongPrelimit hV)
    · exact (Stacks.AlgebraicGeometry.Scheme.aleph0_le_size V).trans (Cardinal.cantor _).le
    · have : IsAffine (O v).toScheme := hO v
      exact (Stacks.AlgebraicGeometry.Scheme.size_le_of_locallyOfFiniteType ((O v).ι ≫ (N v).toBase)).trans
        (Cardinal.cantor _).le
  · exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{u}) fun v => inferInstance
  · refine Surjective.sigmaDesc_of_union_range_eq_univ
      (Set.eq_univ_iff_forall.mpr fun v => Set.mem_iUnion.mpr ⟨v, ⟨⟨(N v).point, hmem v⟩, ?_⟩⟩)
    exact (N v).map_point
  · exact eqToIso (congrArg _ hc.symm) ≪≫ c.iso.symm



end HodgeAtoms.Stack.StacksBridge
