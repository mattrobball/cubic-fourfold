module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso
public import TauCeti.AlgebraicGeometry.NormalCone.Regular.Basic
import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import StacksFrontier.AlgebraicGeometry.RegularImmersion.CodimLocal
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularIdealSheaf.FlatBaseChange

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Flat base change of a regular closed immersion of schemes of codimension `d`,
in TauCeti's sense: in a Cartesian square over a flat morphism, the base change
of a regular immersion of codimension `d` is again one of codimension `d`. -/
theorem isRegularImmersion_of_isPullback_flat
    {U U' P P' : Scheme.{u}} {i : U ⟶ P} [IsClosedImmersion i]
    {i' : U' ⟶ P'} [IsClosedImmersion i'] {g : U' ⟶ U} {r : P' ⟶ P} [Flat r]
    (sq : IsPullback i' g r i) {d : ℕ} (hi : i.IsRegularImmersion d) :
    i'.IsRegularImmersion d := by
  classical
  have equiv : ∀ {W Y : Scheme.{u}} (j : W ⟶ Y) [IsClosedImmersion j] {c : ℕ},
      j.IsRegularImmersion c ↔
        Stacks.AlgebraicGeometry.RegularIdealSheaf.IsRegularClosedImmersionOfCodim j c := by
    intro W Y j _ c
    rw [Stacks.AlgebraicGeometry.RegularIdealSheaf.isRegularClosedImmersionOfCodim_iff_kerGeneratedBy]
    constructor
    · intro hjreg
      rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion,
        Scheme.IdealSheafData.isLocallyRegular_iff] at hjreg
      intro x hx
      have hxsupp : x ∈ ((Scheme.Hom.ker j).support : Set Y) := by
        rw [Scheme.Hom.support_ker]
        exact hx
      obtain ⟨U, hxU, rs, hlen, hreg, hideal⟩ := hjreg x hxsupp
      refine ⟨U, hxU, rs.length, rs.get, ?_, ?_⟩
      · rw [← Scheme.Hom.ker_apply, hideal]
        conv_lhs => rw [← List.ofFn_get rs]
        rw [Stacks.Ideal.ofList_ofFn]
      · refine ⟨hlen, ?_⟩
        rw [List.ofFn_get]
        exact hreg.toIsWeaklyRegular
    · intro hker
      rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion,
        Scheme.IdealSheafData.isLocallyRegular_iff]
      intro x hxsupp
      have hx : x ∈ closure (Set.range j.base) := by
        have h : x ∈ ((Scheme.Hom.ker j).support : Set Y) := hxsupp
        rw [Scheme.Hom.support_ker] at h
        exact h
      obtain ⟨U, hxU, r, f, hkereq, hrc, hweak⟩ := hker x hx
      have hleprime : (Scheme.Hom.ker j).ideal U ≤
          (U.property.primeIdealOf ⟨x, hxU⟩).asIdeal :=
        (Scheme.IdealSheafData.mem_support_iff_ideal_le_primeIdealOf _ U hxU).mp hxsupp
      have hprimene : (U.property.primeIdealOf ⟨x, hxU⟩).asIdeal ≠ ⊤ :=
        Ideal.IsPrime.ne_top inferInstance
      refine ⟨U, hxU, List.ofFn f, ?_, ?_, ?_⟩
      · rw [List.length_ofFn]
        exact hrc
      · refine ⟨hweak, ?_⟩
        intro htopEq
        have hsmul : Ideal.ofList (List.ofFn f) • (⊤ : Submodule Γ(Y, U.val) Γ(Y, U.val)) =
            Ideal.ofList (List.ofFn f) := by
          rw [Ideal.smul_eq_mul, Ideal.mul_top]
        have hidtop : (Scheme.Hom.ker j).ideal U = ⊤ := by
          rw [Scheme.Hom.ker_apply, hkereq, ← Stacks.Ideal.ofList_ofFn, ← hsmul]
          exact htopEq.symm
        rw [hidtop] at hleprime
        exact hprimene (top_le_iff.mp hleprime)
      · rw [Scheme.Hom.ker_apply, hkereq, Stacks.Ideal.ofList_ofFn]
  exact (equiv i' (c := d)).mpr
    (Stacks.AlgebraicGeometry.RegularIdealSheaf.IsRegularClosedImmersionOfCodim.of_isPullback
      sq.flip ((equiv i (c := d)).mp hi))

/-- The conormal comparison of a Cartesian square over a flat morphism, for closed
immersions that are regular of codimension `d`, as an isomorphism of finite locally
free sheaves of rank `d` whose underlying morphism is the canonical conormal
comparison map: the pullback of the conormal sheaf of `i` is the conormal sheaf of
its base change `i'`. -/
theorem conormalCartesianFLFIso
    {U U' P P' : Scheme.{u}} {i : U ⟶ P} [IsClosedImmersion i]
    {i' : U' ⟶ P'} [IsClosedImmersion i'] {g : U' ⟶ U} {r : P' ⟶ P} [Flat r]
    (sq : IsPullback i' g r i) {d : ℕ} (hi : i.IsRegularImmersion d)
    (hi' : i'.IsRegularImmersion d) :
    ∃ e : (FiniteLocallyFreeSheaf.pullback g).obj hi.conormal.obj ≅ hi'.conormal.obj,
      e.hom.hom =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g hi.conormal.obj) ≫
        eqToHom (congrArg (Scheme.Modules.pullback g).obj
          (Scheme.Hom.IsRegularImmersion.conormal_obj_obj hi)) ≫
        conormalCartesianMap sq ≫
        eqToHom (Scheme.Hom.IsRegularImmersion.conormal_obj_obj hi').symm := by
  haveI : IsIso (conormalCartesianMap sq) := relativeAmbientDifferenceFlatConormalIso sq
  exact ⟨ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree U')
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g hi.conormal.obj) ≪≫
      eqToIso (congrArg (Scheme.Modules.pullback g).obj
        (Scheme.Hom.IsRegularImmersion.conormal_obj_obj hi)) ≪≫
      asIso (conormalCartesianMap sq) ≪≫
      eqToIso (Scheme.Hom.IsRegularImmersion.conormal_obj_obj hi').symm), rfl⟩

end HodgeAtoms.Stack
