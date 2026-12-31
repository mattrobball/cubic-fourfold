module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fibre_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.smooth_from_lifts.relative_dimension
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The smooth chart fibres cancel in the dimension difference. -/
theorem regularSpecialization_centreDimension
    {k : Type} [Field k] {B B' : StackOver (Spec (.of k))} {d : ℤ} {c : ℕ}
    (hB : SmoothAlgebraicStackOfDimension B d)
    (hB' : SmoothAlgebraicStackOfDimension B' (d - c))
    (j : StackInGroupoids.Hom B'.X B.X) (hj : IsClosedImmersion j)
    {C U : Scheme.{0}} (i : C ⟶ U) [Mono i]
    (m : StackInGroupoids.Hom (schemeStack C) B'.X)
    (a : StackInGroupoids.Hom (schemeStack U) B.X)
    (hm : IsRepresentableWith (HoldsViaSome @Smooth) m)
    (ha : IsRepresentableWith (HoldsViaSome @Smooth) a)
    (sq : IsTwoCartesian m (schemeStackMap i) j a)
    {K' : Type} [Field K'] [IsAlgClosed K'] (t : Spec (.of K') ⟶ C) :
    ∃ n : ℕ, TauCeti.topologicalKrullDimAt C (t (IsLocalRing.closedPoint K')) =
      ((n : ℕ∞) : WithBot ℕ∞) ∧
      TauCeti.topologicalKrullDimAt U (i (t (IsLocalRing.closedPoint K'))) =
        (((n+c : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  have hsq : IsTwoCartesian (C := schemeStack U) m (ofPresheafHom (yoneda.map i)) j a := by
    rw [schemeStackMap_def] at sq
    exact sq
  obtain ⟨e, _⟩ := hsq.exists_lift_isEquivalence
  let s : (schemeStack (Spec (CommRingCat.of K'))).toSchPseudofunctor ⟶
      B'.X.toSchPseudofunctor := HodgeAtoms.Stack.ofPresheafHom (yoneda.map t) ≫ m
  obtain ⟨R, hR⟩ := ha.2.2 (Spec (CommRingCat.of K')) (s ≫ j)
  let φ : (m.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj C)
          (op (Spec (CommRingCat.of K')))).symm t) ≅
      (s.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of K')))
          (op (Spec (CommRingCat.of K')))).symm (𝟙 _)) :=
    eqToIso (congrArg ((m.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj)
      (ULift.ext (Discrete.ext (Category.id_comp t).symm)))
  obtain ⟨φ', R', ξ, ξ', hξ, hξ', hdim⟩ :=
    pullbackCommFunctor_exists_spaceRep i m a j e s (regularSpecialization_fibreEquivalence i m a j hj hsq e s) R
      (op (Spec (CommRingCat.of K'))) t _ φ
  obtain ⟨n, hn⟩ := exists_hasSpaceDimensionAt_of_smooth R hR ξ
  obtain ⟨p, hp, ep⟩ := dimAt_scheme_of_representable_smooth hB' m hm
    ⟨K', s⟩ t φ R' ξ' hξ' n (hdim _ n hn)
  obtain ⟨q, hq, eq⟩ := dimAt_scheme_of_representable_smooth hB a ha
    ⟨K', s ≫ j⟩ (t ≫ i) φ' R ξ hξ n hn
  have h : q = p + c := by omega
  exact ⟨p, hp, h ▸ hq⟩

end HodgeAtoms.Stack
