module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_pushout
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

public section
open AlgebraicGeometry CategoryTheory Limits Opposite HodgeAtoms.Stack
open scoped AlgebraicGeometry
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The affine product immersion is defined by the sum of the two extended defining ideals. -/
theorem bigJFixed_cone_square_ideal {U V W P Q R S : Scheme.{0}} [IsAffine S]
    (i : U ⟶ P) (j : V ⟶ Q) (k : W ⟶ R)
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion j]
    [AlgebraicGeometry.IsClosedImmersion k]
    (h : IsAffineOpen (⊤ : P.Opens)) (s : IsAffineOpen (⊤ : Q.Opens))
    (t : IsAffineOpen (⊤ : R.Opens))
    (l : R ⟶ P) (r : R ⟶ Q) (a : P ⟶ S) (b : Q ⟶ S) (p : W ⟶ U) (q : W ⟶ V)
    (e : k ≫ l = p ≫ i) (e' : k ≫ r = q ≫ j)
    (sq : IsPullback l r a b) (sq' : IsPullback p q (i ≫ a) (j ≫ b)) :
    let I := i.ker.ideal ⟨⊤,h⟩
    let J := j.ker.ideal ⟨⊤,s⟩
    let L := k.ker.ideal ⟨⊤,t⟩
    L = I.map l.appTop.hom ⊔ J.map r.appTop.hom := by
  haveI : IsAffine P := by
    have hP : IsAffine (⊤ : P.Opens).toScheme := h
    exact IsAffine.of_isIso P.topIso.inv
  haveI : IsAffine Q := by
    have hQ : IsAffine (⊤ : Q.Opens).toScheme := s
    exact IsAffine.of_isIso Q.topIso.inv
  haveI : IsAffine R := by
    have hR : IsAffine (⊤ : R.Opens).toScheme := t
    exact IsAffine.of_isIso R.topIso.inv
  have hi_aff := IsClosedImmersion.isAffine_surjective_of_isAffine i
  have hj_aff := IsClosedImmersion.isAffine_surjective_of_isAffine j
  have hk_aff := IsClosedImmersion.isAffine_surjective_of_isAffine k
  haveI : IsAffine U := hi_aff.1
  haveI : IsAffine V := hj_aff.1
  haveI : IsAffine W := hk_aff.1
  have hi_surj : Function.Surjective i.appTop.hom := hi_aff.2
  have hj_surj : Function.Surjective j.appTop.hom := hj_aff.2
  have sqR : IsPushout a.appTop b.appTop l.appTop r.appTop :=
    isPushout_appTop_of_isPullback sq
  have sq'R0 : IsPushout (i ≫ a).appTop (j ≫ b).appTop p.appTop q.appTop :=
    isPushout_appTop_of_isPullback sq'
  have sq'R : IsPushout (a.appTop ≫ i.appTop) (b.appTop ≫ j.appTop) p.appTop q.appTop := by
    simpa only [Scheme.Hom.comp_appTop] using sq'R0
  have hl : l.appTop ≫ k.appTop = i.appTop ≫ p.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, e]
  have hr : r.appTop ≫ k.appTop = j.appTop ≫ q.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, e']
  have hker := bigJFixed_graded_kernel sqR sq'R hi_surj hj_surj hl hr
  have hk_eq : k.ker.ideal ⟨⊤, t⟩ = RingHom.ker k.appTop.hom :=
    (Scheme.Hom.ker_appTop_eq_ideal_ker k).symm
  have hi_eq : i.ker.ideal ⟨⊤, h⟩ = RingHom.ker i.appTop.hom :=
    (Scheme.Hom.ker_appTop_eq_ideal_ker i).symm
  have hj_eq : j.ker.ideal ⟨⊤, s⟩ = RingHom.ker j.appTop.hom :=
    (Scheme.Hom.ker_appTop_eq_ideal_ker j).symm
  show k.ker.ideal ⟨⊤, t⟩ =
    (i.ker.ideal ⟨⊤, h⟩).map l.appTop.hom ⊔ (j.ker.ideal ⟨⊤, s⟩).map r.appTop.hom
  rw [hk_eq, hi_eq, hj_eq]
  exact hker

end HodgeAtoms
