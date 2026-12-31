module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.normalization_stack_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_retarget_field_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.finite_presheaf_lft_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.open_immersion_presheaf_lft_separated

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Two normalization data of integral closed substacks whose underlying stacks in
groupoids agree have equivalent source stacks: there are morphisms of stacks in
groupoids between the sources, inverse up to modification, compatible with the
normalization morphisms after the identification of the underlying substacks. -/
@[blueprint "stack_div_anchor_model_retarget_source_equiv"]
theorem stackDivAnchorModelRetargetSourceEquiv {K K' : Type u}
    [Field K] [Field K']
    (X : StackOver (Spec (CommRingCat.of K)))
    (Y : StackOver (Spec (CommRingCat.of K')))
    (W : IntegralClosedSubstack X)
    (W' : IntegralClosedSubstack Y)
    (hToStack : W'.W.toStack = W.W.toStack)
    (ν : normalizationDatum X W) (νY : normalizationDatum Y W') :
    ∃ Φ : StackInGroupoids.Hom ν.source.X νY.source.X,
      ∃ Ψ : StackInGroupoids.Hom νY.source.X ν.source.X,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (Φ.vcomp Ψ) (Pseudofunctor.StrongTrans.id _)) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (Ψ.vcomp Φ) (Pseudofunctor.StrongTrans.id _)) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (Φ.vcomp (Eq.ndrec
            (motive := fun Z : StackInGroupoids.{u} =>
              StackInGroupoids.Hom νY.source.X Z) νY.nu.left hToStack))
          ν.nu.left) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (Ψ.vcomp ν.nu.left)
          (Eq.ndrec
            (motive := fun Z : StackInGroupoids.{u} =>
              StackInGroupoids.Hom νY.source.X Z) νY.nu.left hToStack)) := by
  -- The transports of `νY.nu.left` and `νY.birationalOpenMap.left` along `hToStack`.
  let νL : StackInGroupoids.Hom νY.source.X W.W.toStack :=
    Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
      StackInGroupoids.Hom νY.source.X Z) νY.nu.left hToStack
  let jL : StackInGroupoids.Hom νY.birationalOpen.X W.W.toStack :=
    Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
      StackInGroupoids.Hom νY.birationalOpen.X Z) νY.birationalOpenMap.left hToStack
  -- `HEq` of an `Eq.ndrec` transport with the original term.
  have heq_ndrec : ∀ {V Z₁ Z₂ : StackInGroupoids.{u}} (h : Z₁ = Z₂)
      (a : StackInGroupoids.Hom V Z₁),
      HEq (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom V Z) a h) a := by
    intro V Z₁ Z₂ h a
    subst h
    exact HEq.rfl
  -- Finiteness transports along `hToStack`.
  have hfin : IsRepresentableWith
      (fun _ _ q => MorphismProperty.presheaf @IsFinite q) νL := by
    have key : ∀ (Z : StackInGroupoids.{u}) (hZ : W'.W.toStack = Z)
        (g : StackInGroupoids.Hom νY.source.X Z), HEq g νY.nu.left →
        IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf @IsFinite q) g := by
      intro Z hZ g hg
      subst hZ
      have hgg : g = νY.nu.left := eq_of_heq hg
      subst hgg
      exact νY.finite
    exact key W.W.toStack hToStack νL (heq_ndrec hToStack νY.nu.left)
  -- The open-immersion property transports along `hToStack`.
  have hrepOI : representableOpenImmersion (W.W.toStackOver X).X.toSchPseudofunctor
      νY.birationalOpen.X.toSchPseudofunctor jL := by
    have key : ∀ (Z : StackInGroupoids.{u}) (hZ : W'.W.toStack = Z)
        (g : StackInGroupoids.Hom νY.birationalOpen.X Z),
        HEq g νY.birationalOpenMap.left →
        representableOpenImmersion Z.toSchPseudofunctor
          νY.birationalOpen.X.toSchPseudofunctor g := by
      intro Z hZ g hg
      subst hZ
      have hgg : g = νY.birationalOpenMap.left := eq_of_heq hg
      subst hgg
      exact νY.birationalOpenImmersion.2.2.2.2.2.2
    exact key W.W.toStack hToStack jL (heq_ndrec hToStack νY.birationalOpenMap.left)
  -- The rebased source and birational open over `Spec K`, and the morphisms over `Spec K`.
  let S' : StackOver (Spec (CommRingCat.of K)) :=
    ⟨νY.source.X, νL.vcomp (W.W.toStackOver X).toBase⟩
  let V' : StackOver (Spec (CommRingCat.of K)) :=
    ⟨νY.birationalOpen.X, jL.vcomp (W.W.toStackOver X).toBase⟩
  let ν' : StackOver.Hom S' (W.W.toStackOver X) :=
    StackOver.Hom.mk' νL (fun T x => rfl)
  let j' : StackOver.Hom V' (W.W.toStackOver X) :=
    StackOver.Hom.mk' jL (fun T x => rfl)
  -- Local finite type and separatedness of `ν'` and `j'` from the presheaf conversions.
  have hfinLft : IsRepresentableWith
      (fun _ _ q => MorphismProperty.presheaf @LocallyOfFiniteType q) ν'.left :=
    ⟨hfin.1, hfin.2.1, fun T t => by
      obtain ⟨R, hR⟩ := hfin.2.2 T t
      exact ⟨R, (stackFinitePresheafLftSeparated R.toBase hR).1⟩⟩
  have hfinSep : IsRepresentableWith IsSeparatedHom ν'.left :=
    ⟨hfin.1, hfin.2.1, fun T t => by
      obtain ⟨R, hR⟩ := hfin.2.2 T t
      exact ⟨R, (stackFinitePresheafLftSeparated R.toBase hR).2⟩⟩
  have hjLft : IsRepresentableWith
      (fun _ _ q => MorphismProperty.presheaf @LocallyOfFiniteType q) j'.left := by
    have hiff := (representableOpenImmersion_iff jL).mp hrepOI
    refine ⟨hiff.1, hiff.2.1, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := hiff.2.2 T t
    exact ⟨R, (stackOpenImmersionPresheafLftSeparated R.toBase hR).1⟩
  have hjSep : IsRepresentableWith IsSeparatedHom j'.left := by
    have hiff := (representableOpenImmersion_iff jL).mp hrepOI
    refine ⟨hiff.1, hiff.2.1, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := hiff.2.2 T t
    exact ⟨R, (stackOpenImmersionPresheafLftSeparated R.toBase hR).2⟩
  -- Finite type and separatedness of the rebased stacks over `Spec K`.
  -- The two atlases over K' still cover the same underlying stacks over K.
  -- Their quasi-compactness over either field is compactness of the atlas scheme.
  have hS'FT : dmFiniteTypeProperStacks.IsFiniteTypeStack S' := by
    apply (stackDivAnchorModelRetargetFiniteType S' (W.W.toStackOver X) ν' hfinLft
      (closedSubstack_is_finite_type X W)).2.mpr
    obtain ⟨_, A, hqc, _⟩ := νY.sourceWhole.isFiniteType
    exact ⟨A, (quasiCompact_iff_compactSpace (S'.atlasStr A)).mpr
      ((quasiCompact_iff_compactSpace (νY.source.atlasStr A)).mp hqc)⟩
  have hS'Sep : dmFiniteTypeProperStacks.IsSeparatedStack S' :=
    stackDivAnchorModelRetargetSeparated S' (W.W.toStackOver X) ν' hfinSep
      (closedSubstack_is_separated X W)
  have hV'FT : dmFiniteTypeProperStacks.IsFiniteTypeStack V' := by
    apply (stackDivAnchorModelRetargetFiniteType V' (W.W.toStackOver X) j' hjLft
      (closedSubstack_is_finite_type X W)).2.mpr
    obtain ⟨_, A, hqc, _⟩ := νY.birationalOpenImmersion.2.2.2.2.2.1
    exact ⟨A, (quasiCompact_iff_compactSpace (V'.atlasStr A)).mpr
      ((quasiCompact_iff_compactSpace (νY.birationalOpen.atlasStr A)).mp hqc)⟩
  have hV'Sep : dmFiniteTypeProperStacks.IsSeparatedStack V' :=
    stackDivAnchorModelRetargetSeparated V' (W.W.toStackOver X) j' hjSep
      (closedSubstack_is_separated X W)
  have hOpen : dmStackOpenImmersion (W.W.toStackOver X) V' j' :=
    ⟨closedSubstack_is_delignemumford X W, νY.birationalOpenImmersion.2.1,
      closedSubstack_is_separated X W, hV'Sep,
      closedSubstack_is_finite_type X W, hV'FT, hrepOI⟩
  -- The whole integral closed substack of the rebased source.
  let SW' : IntegralClosedSubstack S' :=
    { isSeparated := hS'Sep
      isFiniteType := hS'FT
      isDeligneMumford := νY.sourceWhole.isDeligneMumford
      W := νY.sourceWhole.W
      irreducible := νY.sourceWhole.irreducible
      etaleAtlas_exists := νY.sourceWhole.etaleAtlas_exists
      etaleAtlases_reduced := νY.sourceWhole.etaleAtlases_reduced
      dimension := νY.sourceWhole.dimension
      dimension_eq_atlas := νY.sourceWhole.dimension_eq_atlas }
  -- The function field isomorphism and its pullback property, by the field child.
  obtain ⟨φ, hφpull, hdense⟩ := stackDivAnchorModelRetargetFieldPullback X Y W W'
    hToStack νY S' V' ν' j' SW' rfl rfl HEq.rfl HEq.rfl νY.source_is_whole rfl hOpen
  -- The fiberwise equivalence of the second projection transports along `hToStack`.
  have hfb : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := twoFibreProductStack νL jL) (Y := νY.birationalOpen.X)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} νL jL) := by
    have key : ∀ (Z : StackInGroupoids.{u}) (hZ : W'.W.toStack = Z)
        (g : StackInGroupoids.Hom νY.source.X Z)
        (jj : StackInGroupoids.Hom νY.birationalOpen.X Z),
        HEq g νY.nu.left → HEq jj νY.birationalOpenMap.left →
        StackInGroupoids.Hom.IsFiberwiseEquiv
          (X := twoFibreProductStack g jj) (Y := νY.birationalOpen.X)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g jj) := by
      intro Z hZ g jj hg hj
      subst hZ
      have hg' : g = νY.nu.left := eq_of_heq hg
      subst hg'
      have hj' : jj = νY.birationalOpenMap.left := eq_of_heq hj
      subst hj'
      exact νY.birationalProjectionEquivalence
    exact key W.W.toStack hToStack νL jL (heq_ndrec hToStack νY.nu.left)
      (heq_ndrec hToStack νY.birationalOpenMap.left)
  -- The rebased normalization datum of `W`.
  let νY' : normalizationDatum X W :=
    { source := S'
      sourceWhole := SW'
      source_is_whole := νY.source_is_whole
      nu := ν'
      normal := νY.normal
      finite := hfin
      birationalOpen := V'
      birationalOpenMap := j'
      birationalOpenImmersion := hOpen
      birationalDense := hdense
      birationalProjectionEquivalence := hfb
      fieldIso := φ
      fieldIso_pullback := hφpull }
  -- Apply the same-base uniqueness of normalization data.
  obtain ⟨Φ, Ψ, h1, h2, h3, h4⟩ := normalization_stack_equiv X W ν νY'
  exact ⟨Φ.left, Ψ.left, h1, h2, h3, h4⟩

end HodgeAtoms.Stack
