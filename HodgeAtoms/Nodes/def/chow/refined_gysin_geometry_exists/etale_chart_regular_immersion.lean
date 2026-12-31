module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_test
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_glue_strong_trans
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_smooth_rep_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_surj_rep_of_summands
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.NormalCone.Regular.Basic

/-!
# Regularity of arbitrary smooth or étale charts of a regular closed immersion of stacks

`IsStackRegularClosedImmersionOfCodimension d i` tests regularity on every smooth covering atlas
of the target stack. Extending an arbitrary smooth (in particular, étale) chart by disjoint union
with an atlas and restricting back along the open summand inclusion shows that the pullback of `i`
to any smooth or étale chart is a regular immersion of codimension `d` in TauCeti's sense.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- On any smooth chart `t : T ⟶ Y` (not necessarily surjective), the 2-Cartesian pullback of a
regular closed immersion of stacks of constant codimension `d` is a regular immersion of schemes
of codimension `d`. -/
theorem isRegularImmersion_of_isStackRegularClosedImmersionOfCodimension_smooth
    {X Y : StackInGroupoids.{u}} {i : StackInGroupoids.Hom X Y} {d : ℕ}
    (hi : IsStackRegularClosedImmersionOfCodimension d i)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) Y)
    (ht : IsRepresentableWith (HoldsViaSome @Smooth) t)
    {U : Scheme.{u}} (j : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion j]
    (q : StackInGroupoids.Hom (schemeStack U) X)
    (hsq : IsTwoCartesian q (schemeStackMap j) i t) :
    j.IsRegularImmersion d := by
  obtain ⟨hci, ⟨a⟩, hreg⟩ := (isStackRegularClosedImmersionOfCodimension_iff d i).mp hi
  let V : Bool → Scheme.{u} := fun b => Bool.casesOn b a.U T
  let q₀ : ∀ b : Bool, (schemeStack (V b)).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor :=
    fun b => Bool.casesOn b a.map t
  have hSmooth : ∀ b : Bool, IsRepresentableWith (HoldsViaSome @Smooth) (q₀ b) := fun b =>
    Bool.casesOn b a.isSmooth ht
  have hRep : ∀ b : Bool, IsRepresentableWith
      (HoldsViaSome (fun {S₁ S₂ : Scheme.{u}} (_ : S₁ ⟶ S₂) => True)) (q₀ b) := fun b => by
    refine ⟨(hSmooth b).1, (hSmooth b).2.1, fun S s => ?_⟩
    obtain ⟨R, π, -⟩ := (hSmooth b).2.2 S s
    exact ⟨R, π, trivial⟩
  have hSurj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (x : Y.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      ∃ (b : Bool) (pt : Spec (CommRingCat.of K) ⟶ V b),
        Nonempty (((q₀ b).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ V b)) from ⟨⟨pt⟩⟩) ≅ x) := by
    intro K _ _ x
    obtain ⟨pt, hpt⟩ := a.lift_geometricPoint K x
    exact ⟨false, pt, hpt⟩
  obtain ⟨qσ, hcompat⟩ := coproduct_glueStrongTrans_of_summands Y V q₀
  let atlas : SmoothAtlas Y.toSchPseudofunctor :=
    { U := ∐ V
      map := qσ
      isSmooth := coproduct_smoothRep_of_summands Y V q₀ qσ hcompat hSmooth
      isSurjective := coproduct_surjRep_of_summands Y V q₀ qσ hcompat hRep hSurj }
  obtain ⟨Uσ, jσ, qσ', hjσ, hsqσ⟩ := exists_scheme_closed_chart i hci qσ
  have : AlgebraicGeometry.IsClosedImmersion jσ := hjσ
  obtain ⟨-, hseq⟩ := hreg atlas Uσ jσ qσ' hsqσ
  have hjσ_reg : jσ.IsRegularImmersion d := by
    rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion,
      Scheme.IdealSheafData.isLocallyRegular_iff]
    intro y hy
    have : QuasiCompact jσ := inferInstance
    have hy' : y ∈ ((Scheme.Hom.ker jσ).support : Set ↥(∐ V)) := hy
    rw [Scheme.Hom.support_ker, jσ.isClosedEmbedding.isClosed_range.closure_eq] at hy'
    obtain ⟨z, rfl⟩ := hy'
    obtain ⟨W, rs, hzW, hlen, hregW, hideal⟩ := hseq z
    exact ⟨W, hzW, rs, hlen, hregW, hideal.symm⟩
  obtain ⟨cσ, hcσb, hcσ⟩ := hsqσ.exists_terminal_arrow
  obtain ⟨c, hcb, hc⟩ := hsq.exists_terminal_arrow
  obtain ⟨γ⟩ := hcompat true
  let ιT : T ⟶ ∐ V := Limits.Sigma.ι V true
  have hιT_open : AlgebraicGeometry.IsOpenImmersion ιT := (sigmaOpenCover V).map_prop true
  have hιT_flat : Flat ιT := inferInstance
  -- Build the arrow `r : schemePointObject t ⟶ schemePointObject qσ` with base `ιT`.
  let pT : (schemeStack T).toSchPseudofunctor.CoGrothendieck :=
    ⟨T, show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩⟩
  let zT := (Pseudofunctor.CoGrothendieck.map (schemeStackMap ιT)).obj pT
  have hzT : (show ULift.{u + 1} (Discrete (T ⟶ ∐ V)) from zT.fiber).down.as = ιT := by
    dsimp only [zT, pT]
    rw [schemeStackMap_def]
    exact Category.id_comp ιT
  obtain ⟨k, hk⟩ := exists_schemeStack_arrow
    (show ULift.{u + 1} (Discrete (T ⟶ ∐ V)) from zT.fiber).down.as (𝟙 (∐ V)) ιT
    ((Category.comp_id _).trans hzT.symm)
  let eFiber : (schemePointObject t).fiber ⟶ ((Pseudofunctor.CoGrothendieck.map qσ).obj zT).fiber :=
    (γ.inv.as.app ⟨op T⟩).toNatTrans.app (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  let e : schemePointObject t ⟶ (Pseudofunctor.CoGrothendieck.map qσ).obj zT :=
    (Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor T).map eFiber
  let r : schemePointObject t ⟶ schemePointObject qσ :=
    e ≫ (Pseudofunctor.CoGrothendieck.map qσ).map k
  have hrb : r.base = ιT := by
    have hkb : ((Pseudofunctor.CoGrothendieck.map qσ).map k).base = ιT := hk
    exact (congrArg (𝟙 T ≫ ·) hkb).trans (Category.id_comp ιT)
  obtain ⟨μ, hμ, -⟩ := (terminal_arrow_iff cσ).1 hcσ (schemePointObject q) (c ≫ r)
  have hpb0 : IsPullback μ.base c.base cσ.base r.base :=
    isPullback_of_terminal_arrows cσ hcσ c hc r μ hμ.symm
  have hpb : IsPullback j μ.base ιT jσ := by
    rw [← hcb, ← hcσb, ← hrb]
    exact hpb0.flip
  exact @isRegularImmersion_of_isPullback_flat _ _ _ _ jσ hjσ j ‹_› μ.base ιT hιT_flat hpb d hjσ_reg

/-- On any étale chart `t : T ⟶ Y` (not necessarily surjective), the 2-Cartesian pullback of a
regular closed immersion of stacks of constant codimension `d` is a regular immersion of schemes
of codimension `d`. -/
theorem isRegularImmersion_of_isStackRegularClosedImmersionOfCodimension_etale
    {X Y : StackInGroupoids.{u}} {i : StackInGroupoids.Hom X Y} {d : ℕ}
    (hi : IsStackRegularClosedImmersionOfCodimension d i)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) Y)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    {U : Scheme.{u}} (j : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion j]
    (q : StackInGroupoids.Hom (schemeStack U) X)
    (hsq : IsTwoCartesian q (schemeStackMap j) i t) :
    j.IsRegularImmersion d := by
  have htSmooth : IsRepresentableWith (HoldsViaSome @Smooth) t := by
    refine ⟨ht.1, ht.2.1, fun S s => ?_⟩
    obtain ⟨R, π, hπ⟩ := ht.2.2 S s
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  exact isRegularImmersion_of_isStackRegularClosedImmersionOfCodimension_smooth hi t htSmooth j q hsq

end HodgeAtoms.Stack
