module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_birational
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_scheme_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_integral
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_local
import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.points_map_unique
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Normalization data from a normalization of the selected coarse dense affine open

New-layer restatement (stacks over `Spec K` for a field `K`, any universe `u`) of the old
`normalization_from_coarse_affine` (stated there over `Spec ℂ` at universe 0). Nothing in it uses
the complex numbers, but it needs a base over which normalizations of finite-type spaces are
finite (a Nagata base): over a general base the normalization of the coarse space can fail to be
finite away from the dense open. A field is such a base.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `K` be a field, `X` a stack over `K` and `W` an integral closed substack of `X` (separated,
Deligne–Mumford, of finite type over `K`), and let `V` be the selected dense affine open of the
selected coarse space of `W`. If `N` is a normal integral scheme with a finite dominant morphism
`f : N ⟶ V` inducing a bijection of function fields, then `W` has a normalization datum. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine"]
theorem normalization_from_coarse_affine (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (V : Scheme.{u}) (N : Scheme.{u}) (f : N ⟶ V) [AlgebraicGeometry.IsIntegral N] [AlgebraicGeometry.IsIntegral V] [IsDominant f]
    (hfFin : IsFinite f) (hfNorm : IsNormalScheme N)
    (hfBij : Function.Bijective (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom)
    (hV : V = (selectedCoarseDenseAffineOpen X W).2.2.1) :
    Nonempty (normalizationDatum X W) := by
  obtain ⟨U, p, hpEt, hpSurj, U', q, hqFin, hqNorm, U₀, ι, hιOpen, hιDense, hqIso,
      hqPreimageDense⟩ :=
    normalization_from_coarse_affine_source_atlas K X W
  let : IsOpenImmersion ι := hιOpen
  have hqWit : IsModification.Witness q ι.opensRange := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Scheme.Hom.coe_opensRange]
      exact hιDense
    · have hpre : ((q ⁻¹ᵁ ι.opensRange : U'.Opens) : Set U') =
          Set.range (Limits.pullback.snd (f := ι) (g := q)) := by
        rw [← Scheme.Hom.opensRange_pullbackSnd (f := ι) (g := q), Scheme.Hom.coe_opensRange]
      rw [hpre]
      exact hqPreimageDense
    · have hIsoSnd : IsIso (Limits.pullback.snd q ι) := by
        have hcomp : (Limits.pullbackSymmetry ι q).hom ≫ Limits.pullback.snd q ι =
            Limits.pullback.fst (f := ι) (g := q) := Limits.pullbackSymmetry_hom_comp_snd ι q
        have : IsIso ((Limits.pullbackSymmetry ι q).hom ≫ Limits.pullback.snd q ι) := by
          rw [hcomp]
          exact hqIso
        exact IsIso.of_isIso_comp_left (Limits.pullbackSymmetry ι q).hom (Limits.pullback.snd q ι)
      let α := morphismRestrictOpensRange q ι
      have : IsIso α.hom.left := (Arrow.leftFunc.mapIso α).isIso_hom
      have : IsIso α.hom.right := (Arrow.rightFunc.mapIso α).isIso_hom
      have hcomm : (q ∣_ ι.opensRange) ≫ α.hom.right =
          α.hom.left ≫ Limits.pullback.snd q ι := α.hom.w.symm
      have : IsIso ((q ∣_ ι.opensRange) ≫ α.hom.right) := by
        rw [hcomm]
        infer_instance
      exact IsIso.of_isIso_comp_right (q ∣_ ι.opensRange) α.hom.right
  obtain ⟨bU, hbU⟩ := exists_atlas_str_comp (W.W.toStackOver X) p
  obtain ⟨B, hS, h𝒳, hA, h0, hBU, hUfin, htransfer⟩ :=
    normalization_from_coarse_affine_library_comparison K X W U p hpEt hpSurj bU hbU
  obtain ⟨hint, hchart⟩ :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isIntegralHom_normalization_and_isTwoFibreProduct_normSpace
      (StacksBridge.toAlgebraicStack B _ hS _ h𝒳 hA) h0
  obtain ⟨S, nu, hfinC, R, hRnorm⟩ := htransfer _ _ hint hchart
  obtain ⟨eNorm⟩ := scheme_normalization_eq_of_witness U U' q hqFin hqNorm ι.opensRange hqWit
    hUfin
  obtain ⟨eRnorm⟩ := hRnorm
  have hR : Nonempty (Over.mk (yoneda.map q) ≅ Over.mk R.toBase) := ⟨eNorm ≪≫ eRnorm⟩
  obtain ⟨sourceWhole, htop⟩ :=
    normalization_from_coarse_affine_source_descent_integral K X W U p hpEt hpSurj U' q hqFin
      hqNorm ι.opensRange hqWit S nu hfinC R hR
  have hRiso : ∃ e : yoneda.obj U' ≅ R.space, yoneda.map q = e.hom ≫ R.toBase :=
    ⟨(Over.forget _).mapIso (eNorm ≪≫ eRnorm), (Over.w (eNorm ≪≫ eRnorm).hom).symm⟩
  have hfin' : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q' : Z ⟶ yoneda.obj T) =>
        ∃ (Ux : Scheme.{u}) (e : yoneda.obj Ux ≅ Z),
          IsFinite (yoneda.preimage (e.hom ≫ q'))) nu.left := by
    refine ⟨hfinC.1, hfinC.2.1, fun T t => ?_⟩
    obtain ⟨RT, X', Y', f', hf', ⟨α⟩⟩ := hfinC.2.2 T t
    have : IsFinite f' := hf'
    let eL : yoneda.obj X' ≅ RT.space := Arrow.leftFunc.mapIso α
    let eR : Y' ≅ T := yoneda.preimageIso (Arrow.rightFunc.mapIso α)
    have hcomm : eL.hom ≫ RT.toBase = yoneda.map (f' ≫ eR.hom) := by
      simp [eL, eR]
    refine ⟨RT, X', eL, ?_⟩
    rw [hcomm, yoneda.preimage_map]
    infer_instance
  obtain ⟨normal, Ub, pb, hpbEt, hpbSurj, Ub₀, ib, hibOpen, hibDense, Rb, hRbIso⟩ :=
    normalization_from_coarse_affine_source_local K X W S sourceWhole htop nu hfin'
      U p hpEt hpSurj U' q hqNorm R hRiso U₀ ι hιOpen hιDense hqIso
  have hbirational :
      ∃ (Ub : Scheme.{u})
        (pb : (schemeStack Ub).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor),
        IsRepresentableWith (HoldsViaSome @Etale) pb ∧
        IsRepresentableWith (HoldsViaSome @Surjective) pb ∧
        ∃ (Ub₀ : Scheme.{u}) (ib : Ub₀ ⟶ Ub),
          IsOpenImmersion ib ∧ DenseRange ib ∧
          ∃ Rb : SpaceRep nu.left
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ib)).vcomp pb),
            IsIso Rb.toBase :=
    ⟨Ub, pb, hpbEt, hpbSurj, Ub₀, ib, hibOpen, hibDense, Rb, hRbIso⟩
  have hrep : IsRepresentableWith (fun _ _ _ => True) nu.left :=
    ⟨hfin'.1, hfin'.2.1, fun T t => let ⟨R, _⟩ := hfin'.2.2 T t; ⟨R, trivial⟩⟩
  obtain ⟨birationalOpen, birationalOpenMap, birationalOpenImmersion, birationalDense,
    birationalProjectionEquivalence, fieldIso, fieldIso_pullback⟩ :=
    normalization_from_coarse_affine_birational X W S sourceWhole htop nu hrep
      hbirational
  have hnormal : IsNormalDMStack S.X.toSchPseudofunctor :=
    fun U p hEt _ => normal U p hEt
  have hfinite : IsRepresentableWith
      (fun _ _ q => MorphismProperty.presheaf @IsFinite q) nu.left :=
    ⟨hfin'.1, hfin'.2.1, fun T t =>
      let ⟨R, hR⟩ := hfin'.2.2 T t
      ⟨R, (finite_presheaf_iff R.toBase).mpr hR⟩⟩
  have hdense :
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      DenseRange (Classical.choose (points_map_continuous (Y := W.W.toStack)
        birationalOpenMap.left)) := by
    obtain ⟨f, _, hf_scheme, hf_dense⟩ := birationalDense
    have hfeq : f = Classical.choose (points_map_continuous (Y := W.W.toStack)
        birationalOpenMap.left) :=
      points_map_unique (Y := W.W.toStack) birationalOpenMap.left hf_scheme
        (Classical.choose_spec (points_map_continuous (Y := W.W.toStack)
          birationalOpenMap.left)).2
    rwa [← hfeq]
  have heqv : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := twoFibreProductStack nu.left birationalOpenMap.left)
      (Y := birationalOpen.X)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} nu.left birationalOpenMap.left) :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T =>
      birationalProjectionEquivalence (Opposite.op T)
  exact ⟨⟨S, sourceWhole, htop, nu, hnormal, hfinite, birationalOpen, birationalOpenMap,
    birationalOpenImmersion, hdense, heqv, fieldIso, fieldIso_pullback⟩⟩

end HodgeAtoms.Stack.IntegralSubstack
