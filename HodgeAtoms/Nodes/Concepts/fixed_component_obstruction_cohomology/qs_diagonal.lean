module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_dm_isom_scheme_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.diagonal_of_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.isom_pointwise_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition_child2
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.separated_to_quasi_separated
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

open StacksBridge

universe u

set_option backward.isDefEq.respectTransparency false

/-- Over a field the pointwise Isom presheaf of any two objects of a separated
DM stack is finite over the test scheme. It is supported on the equalizer
of the two maps to the base. -/
theorem finite_isomPointwise_over_field {k : Type u} [Field k]
    (X : StackOver (Spec (CommRingCat.of k))) (hX : IsDeligneMumford X.X)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) X.X) :
    ∃ (Z : Scheme.{u}) (g : Z ⟶ T), IsFinite g ∧
      ∃ e : yoneda.obj Z ≅ isomPointwise a b, e.hom ≫ isomPointwiseToBase a b = yoneda.map g := by
  let u₁ := yoneda.preimage (homOfStrongTrans (a.vcomp X.toBase))
  let u₂ := yoneda.preimage (homOfStrongTrans (b.vcomp X.toBase))
  let W := equalizer u₁ u₂
  let j : W ⟶ T := equalizer.ι u₁ u₂
  haveI hj : AlgebraicGeometry.IsClosedImmersion j :=
    isClosedImmersion_equalizer_ι (u := u₁) (v := u₂)
      (terminal.from (Spec (CommRingCat.of k))) (terminalIsTerminal.hom_ext _ _)
  have eval (p : StackInGroupoids.Hom (schemeStack T) X.X) :
      X.str ((((schemeStackMap j).vcomp p).app ⟨op W⟩).toFunctor.obj (mapObj (𝟙 W))) =
        j ≫ yoneda.preimage (homOfStrongTrans (p.vcomp X.toBase)) := by
    have e := (X.toBase.app ⟨op W⟩).toFunctor.mapIso (schemeStackMapCompObjIso j p)
    have he := hom_eq (yoneda.obj (Spec (CommRingCat.of k))) e.hom
    have h := schemeStackStrongTrans_app_mapObj (p.vcomp X.toBase) j
    refine he.trans ?_
    change pt (yoneda.obj (Spec (CommRingCat.of k)))
      (((p.vcomp X.toBase).app ⟨op W⟩).toFunctor.obj (mapObj j)) = _
    rw [h, mapObj_eq]
    rfl
  obtain ⟨Z, g, hg, e, he⟩ := exists_finite_isomScheme (Z := X) hX hsep W
    ((schemeStackMap j).vcomp a) ((schemeStackMap j).vcomp b)
    ((eval a).trans ((equalizer.condition u₁ u₂).trans (eval b).symm))
  obtain ⟨v, hv⟩ := isomPointwise_schemeStack_iso_yonedaEqualizer
    (a.vcomp X.toBase) (b.vcomp X.toBase)
  let q := isomPointwiseComp X.toBase a b ≫ v.hom
  have hq : 𝟙 _ ≫ isomPointwiseToBase a b = q ≫ yoneda.map j := by
    rw [Category.id_comp]
    exact ((Category.assoc _ _ _).trans
      ((congrArg (isomPointwiseComp X.toBase a b ≫ ·) hv).trans
        (isomPointwiseComp_toBase X.toBase a b))).symm
  have P := isomPointwiseRestrict_isPullback j a b
  haveI : Mono (isomPointwiseRestrict j a b) := P.mono_fst_of_mono
  haveI : IsSplitEpi (isomPointwiseRestrict j a b) :=
    ⟨⟨P.lift (𝟙 _) q hq, P.lift_fst _ _ _⟩⟩
  haveI := isIso_of_mono_of_isSplitEpi (isomPointwiseRestrict j a b)
  refine ⟨Z, g ≫ j, inferInstance, e ≪≫ asIso (isomPointwiseRestrict j a b), ?_⟩
  rw [Iso.trans_hom, asIso_hom, Category.assoc, isomPointwiseRestrict_toBase,
    ← Category.assoc, he, yoneda.map_comp]

/-- A separated DM stack over a field has quasi-compact and quasi-separated
diagonal, including for pairs of test objects with different base maps. -/
theorem qcqsDiagonal_of_separated_over_field {k : Type u} [Field k]
    (X : StackOver (Spec (CommRingCat.of k))) (hX : IsDeligneMumford X.X)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack X) :
    dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X.X := by
  intro T a b
  obtain ⟨R, -⟩ := (scheme_to_DMStack_representable hX T a).2.2 T b
  obtain ⟨Z, g, hg, e, he⟩ := finite_isomPointwise_over_field X hX hsep T a b
  have hp : IsProperHom (yoneda.map g) :=
    (scheme_agreement g).2.2.2.2.2.2.2.2.mpr inferInstance
  have hq := (isProperHom_iff_of_iso e he).mp hp
  obtain ⟨v, hv, -⟩ := isomSpace_iso_isomPointwise R
  have h : v.hom ≫ isomPointwiseToBase a b = R.isomToBase := by
    ext U x
    obtain ⟨i, hi⟩ := hv U x
    change (isomPointwiseToBase a b).app U (v.hom.app U x) = R.isomToBase.app U x
    rw [hi, isomPointwiseToBase_app]
  have hs := (isProperHom_iff R.isomToBase).mp ((isProperHom_iff_of_iso v h).mpr hq)
  exact ⟨R, hs.2.1.1, dmFiniteTypeProperStacks_isQuasiSeparatedHom_of_isSeparatedHom _ hs.1⟩

end HodgeAtoms.Stack
