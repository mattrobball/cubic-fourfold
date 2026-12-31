module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.generator_open
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
public import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Choose local equations on the atlas and retain the Cartesian centre. -/
theorem regularSpecialization_generatorAtlas {Y' Y : StackInGroupoids.{0}} {c : ℕ}
    (i : StackInGroupoids.Hom Y' Y) (hi : IsStackRegularClosedImmersionOfCodimension c i)
    {U T : Scheme.{0}} (k : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion k]
    (j : StackInGroupoids.Hom (schemeStack U) Y')
    (t : StackInGroupoids.Hom (schemeStack T) Y)
    (ht : IsRepresentableWith (HoldsViaSome @Smooth) t)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (sq : IsTwoCartesian j (schemeStackMap k) i t) (x : U) :
    ∃ V : T.Opens, k x ∈ V ∧ ∃ hV : IsAffineOpen V,
      IsTwoCartesian ((schemeStackMap (k ⁻¹ᵁ V).ι).vcomp j) (schemeStackMap (k ∣_ V))
        i ((schemeStackMap V.ι).vcomp t) ∧
      letI : IsAffine V.toScheme := hV
      ∃ v : Fin c → Γ(V.toScheme, ⊤), (k ∣_ V).ker.ideal ⟨⊤, isAffineOpen_top V.toScheme⟩ =
        Ideal.span (Set.range v) := by
  let a : SmoothAtlas Y.toSchPseudofunctor := ⟨T, t, ht, hs⟩
  obtain ⟨V, rs, hx, hc, -, hr⟩ :=
    (((isStackRegularClosedImmersionOfCodimension_iff c i).mp hi).2.2 a U k j sq).2 x
  exact ⟨V, hx, V.property, isTwoCartesian_paste_left sq
    (schemePullbackIsTwoCartesian (isPullback_morphismRestrict k V).flip) rfl rfl,
    regularSpecialization_generatorOpen k V rs hc hr⟩

end HodgeAtoms.Stack
