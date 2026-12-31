module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Mod
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.presheaf_scheme_comparison_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.fppf_torsor_left_quasiCompact
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient.api

/-!
# The relative isomorphism space of `[P/G]` is quasi-compact over the base

For the quotient stack `[P/G]` of a group scheme `G` over a quasi-separated base scheme `S` acting
on a scheme `P` quasi-separated over `S`, and two of its objects `a`, `b` over a scheme `T`, the
projection `Isom_T(a, b) ⟶ h_T` of any representation of the iso-comma product is quasi-compact
in the affine-tested sense.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}}

attribute [local instance] CategoryTheory.uliftCategory

/-- Pointwise range of the comparison `Isom(a, b) ×_{h_T} A ⟶ B ×_{h_T} A`: a point `(y, x)` of
`B ×_{h_T} A` comes from the comparison exactly when `y` and `x` have the same image in `h_U`. -/
theorem spaceRepComparison_range {X : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    {π : (schemeStack U).toSchPseudofunctor.StrongTrans X}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans X}
    (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b)
    (V : Scheme.{u}) (z : (pullback B.toBase A.toBase).obj (op V)) :
    (∃ c : (pullback R.isomToBase A.toBase).obj (op V),
        (spaceRepComparison A B R).app (op V) c = z) ↔
      ((pullback.fst B.toBase A.toBase ≫ B.toSource).app (op V) z =
        (pullback.snd B.toBase A.toBase ≫ A.toSource).app (op V) z) := by
  constructor
  · rintro ⟨c, rfl⟩
    have h1 := congrArg (fun m => m.app (op V) c) (spaceRepComparison_fst_toSource A B R)
    have h2 := congrArg (fun m => (m ≫ A.toSource).app (op V) c) (spaceRepComparison_snd A B R)
    simp only [Category.assoc] at h2
    exact h1.trans h2.symm
  · intro hz
    set y := (pullback.fst B.toBase A.toBase).app (op V) z with hy
    set x := (pullback.snd B.toBase A.toBase).app (op V) z with hx
    have hbase : B.toBase.app (op V) y = A.toBase.app (op V) x :=
      congrArg (fun m : pullback B.toBase A.toBase ⟶ yoneda.obj T => m.app (op V) z)
        (pullback.condition (f := B.toBase) (g := A.toBase))
    have hsrc : B.toSource.app (op V) y = A.toSource.app (op V) x := hz
    have hfst : (A.objOf x).fst = (B.objOf y).fst := by
      rw [A.objOf_fst, B.objOf_fst, hsrc]
    -- The iso-comma object `j⁻¹ ≫ k` across the identification of the first legs.
    let c0 : CategoricalPullback (a.app ⟨op V⟩).toFunctor (b.app ⟨op V⟩).toFunctor :=
      ⟨(A.objOf x).snd, (B.objOf y).snd,
        (A.objOf x).iso.symm ≪≫ (π.app ⟨op V⟩).toFunctor.mapIso (eqToIso hfst) ≪≫
          (B.objOf y).iso⟩
    have hc0iso : c0.iso.hom = (A.objOf x).iso.inv ≫
        (π.app ⟨op V⟩).toFunctor.map (eqToHom hfst) ≫ (B.objOf y).iso.hom := rfl
    let ρ : R.space.obj (op V) := R.pointOf c0
    have hρsrc : R.toSource.app (op V) ρ = A.toBase.app (op V) x := by
      rw [R.toSource_pointOf]
      show Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op V) (A.objOf x).snd = _
      rw [A.objOf_snd, objEquiv_schemePt]
    have hρbase : R.toBase.app (op V) ρ = B.toBase.app (op V) y := by
      rw [R.toBase_pointOf]
      show Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op V) (B.objOf y).snd = _
      rw [B.objOf_snd, objEquiv_schemePt]
    -- Lift `ρ` through the equalizer.
    let fρ : yoneda.obj V ⟶ R.space := yonedaEquiv.symm ρ
    have hfρ : fρ ≫ R.toSource = fρ ≫ R.toBase := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, hρsrc, hρbase, hbase]
    let r : R.isomSpace.obj (op V) := yonedaEquiv (equalizer.lift fρ hfρ)
    have hιr : (equalizer.ι R.toSource R.toBase).app (op V) r = ρ := by
      show (equalizer.ι R.toSource R.toBase).app (op V) (yonedaEquiv (equalizer.lift fρ hfρ)) = ρ
      rw [← yonedaEquiv_comp, equalizer.lift_ι]
      exact Equiv.apply_symm_apply _ _
    have hrbase : R.isomToBase.app (op V) r = A.toBase.app (op V) x := by
      rw [R.isomToBase_eq]
      show R.toBase.app (op V) ((equalizer.ι R.toSource R.toBase).app (op V) r) = _
      rw [hιr, hρbase, hbase]
    -- The point `(r, x)` of `Isom(a, b) ×_{h_T} A`.
    have hc : yonedaEquiv.symm r ≫ R.isomToBase = yonedaEquiv.symm x ≫ A.toBase := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        hrbase]
    let cc : yoneda.obj V ⟶ pullback R.isomToBase A.toBase := pullback.lift _ _ hc
    have hccfst : (pullback.fst R.isomToBase A.toBase).app (op V) (yonedaEquiv cc) = r := by
      rw [← yonedaEquiv_comp]
      show yonedaEquiv (pullback.lift _ _ hc ≫ pullback.fst R.isomToBase A.toBase) = r
      rw [pullback.lift_fst]
      exact Equiv.apply_symm_apply _ _
    have hccsnd : (pullback.snd R.isomToBase A.toBase).app (op V) (yonedaEquiv cc) = x := by
      rw [← yonedaEquiv_comp]
      show yonedaEquiv (pullback.lift _ _ hc ≫ pullback.snd R.isomToBase A.toBase) = x
      rw [pullback.lift_snd]
      exact Equiv.apply_symm_apply _ _
    -- The first projection of the image is `y`.
    have hmid : (A.objOf x).snd = (R.objOf ((equalizer.ι R.toSource R.toBase).app (op V) r)).fst := by
      rw [A.objOf_snd, R.objOf_fst]
      apply schemePt_ext
      rw [hιr, hρsrc]
    obtain ⟨ε⟩ : Nonempty (R.objOf ((equalizer.ι R.toSource R.toBase).app (op V) r) ≅ c0) :=
      (R.pointOf_eq_iff).1 (by rw [R.pointOf_objOf, hιr])
    have hS : (R.objOf ((equalizer.ι R.toSource R.toBase).app (op V) r)).snd = (B.objOf y).snd :=
      eq_of_hom_schemeFibre ε.hom.snd
    have hεs : ε.hom.snd = eqToHom hS := hom_schemeFibre_eq _ _
    have hid : eqToHom hmid ≫ ε.hom.fst = 𝟙 _ := hom_schemeFibre_eq _ _
    have hw := ε.hom.w
    rw [hεs] at hw
    have hfirst : B.pointOf (spaceRepCompObj A B R r x hrbase) = y := by
      conv_rhs => rw [← B.pointOf_objOf y]
      refine (B.pointOf_eq_iff).2 ?_
      rw [spaceRepCompObj_eq A B R r x hrbase hmid]
      refine ⟨CategoricalPullback.mkIso (eqToIso hfst) (eqToIso hS) ?_⟩
      simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
      rw [← hw, ← CategoryTheory.Functor.map_comp_assoc, hid, CategoryTheory.Functor.map_id,
        Category.id_comp, hc0iso,
        Iso.hom_inv_id_assoc]
    have hpcc : R.isomToBase.app (op V)
        ((pullback.fst R.isomToBase A.toBase).app (op V) (yonedaEquiv cc)) =
        A.toBase.app (op V) ((pullback.snd R.isomToBase A.toBase).app (op V) (yonedaEquiv cc)) :=
      congrArg (fun m : pullback R.isomToBase A.toBase ⟶ yoneda.obj T =>
        m.app (op V) (yonedaEquiv cc)) (pullback.condition (f := R.isomToBase) (g := A.toBase))
    refine ⟨yonedaEquiv cc, ?_⟩
    rw [← yonedaEquiv_comp, ← Equiv.eq_symm_apply]
    apply pullback.hom_ext
    · apply yonedaEquiv.injective
      rw [Category.assoc, yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
        spaceRepComparison_fst, spaceRepComparisonFst_app A B R _ hpcc,
        spaceRepCompObj_congr A B R hccfst hccsnd hpcc hrbase, hfirst]
    · apply yonedaEquiv.injective
      rw [Category.assoc, spaceRepComparison_snd, yonedaEquiv_comp, yonedaEquiv_comp,
        Equiv.apply_symm_apply, hccsnd]


/-- Quasi-compactness of `Isom(a, b) ⟶ h_T` from presentations of `A` and `B` (representations of
`π ×_X a` and `π ×_X b`) by the total spaces of two quotient-stack objects over `T`. -/
private theorem isomToBase_qc_of_torsorReps (G P : Over S) [GrpObj G] [QuasiCompact G.hom]
    [ModObj G P] [QuasiSeparatedSpace P.left] {X : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {gA gB : T ⟶ S} (QA : QuotientStackObj G P (Over.mk gA))
    (QB : QuotientStackObj G P (Over.mk gB))
    {π : (schemeStack P.left).toSchPseudofunctor.StrongTrans X}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans X}
    (A : SpaceRep π a) (B : SpaceRep π b) (R : SpaceRep a b)
    (eA : A.space ≅ yoneda.obj QA.E.left)
    (heA_src : eA.inv ≫ A.toSource = yoneda.map QA.eps.left)
    (heA_base : eA.inv ≫ A.toBase = yoneda.map QA.π.left)
    (eB : B.space ≅ yoneda.obj QB.E.left)
    (heB_src : eB.inv ≫ B.toSource = yoneda.map QB.eps.left)
    (heB_base : eB.inv ≫ B.toBase = yoneda.map QB.π.left) :
    IsQuasiCompactHom R.isomToBase := by
  let := QA.act
  have := QA.isTorsor
  let := QB.act
  have := QB.isTorsor
  have : QuasiCompact QB.π.left := fppfTorsor_left_quasiCompact (G := G) QB.π
  have := spaceRepComparison_mono A B R
  have heA_T : eA.hom ≫ yoneda.map QA.π.left = A.toBase := by
    rw [← heA_base, Iso.hom_inv_id_assoc]
  have heA_P : eA.hom ≫ yoneda.map QA.eps.left = A.toSource := by
    rw [← heA_src, Iso.hom_inv_id_assoc]
  have heB_T : eB.hom ≫ yoneda.map QB.π.left = B.toBase := by
    rw [← heB_base, Iso.hom_inv_id_assoc]
  have heB_P : eB.hom ≫ yoneda.map QB.eps.left = B.toSource := by
    rw [← heB_src, Iso.hom_inv_id_assoc]
  exact presheafSchemeComparison_isQuasiCompactHom QA.π.left QB.π.left QA.eps.left QB.eps.left
    inferInstance inferInstance inferInstance heA_T heA_P heB_T heB_P
    (spaceRepComparison_snd A B R) (spaceRepComparison_range A B R)

/-- For the quotient stack `[P/G]` over a quasi-separated base, with `P` quasi-separated over `S`,
the projection `Isom_T(a, b) ⟶ h_T` from a representation `R` of `h_T ×_{a, [P/G], b} h_T` is
quasi-compact. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.isom_to_base_qc"]
theorem quotientStackByGroupScheme_isomToBase_qc (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [ModObj G P]
    [QuasiSeparatedSpace S] [QuasiSeparated P.hom]
    (T : Scheme.{u})
    (a b : StackInGroupoids.Hom (schemeStack T)
      (StackOver.ofSlice (quotientSlice G P)
        (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop)))
        (quotientSlice_isStack G P)).X)
    (R : SpaceRep a b) :
    IsQuasiCompactHom R.isomToBase := by
  have : QuasiSeparatedSpace P.left := quasiSeparatedSpace_of_quasiSeparated P.hom
  obtain ⟨πP, -, huniv, -⟩ := quotientPointRep G P
  obtain ⟨A, eA, heA_src, heA_base⟩ := huniv T a
  obtain ⟨B, eB, heB_src, heB_base⟩ := huniv T b
  exact isomToBase_qc_of_torsorReps G P _ _ A B R eA heA_src heA_base eB heB_src heB_base

end HodgeAtoms.Stack
