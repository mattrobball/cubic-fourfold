module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.pull_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.scheme_approximation.api
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.spanning
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- An open scheme inside a vector bundle with a fibrewise codimension bound on its complement and sections spanning the given module on the open. -/
def QrrSpanningOpen (B : StackOver S₀) (hB : IsSeparatedDMFiniteType B) (L : StackFiniteLocallyFreeModule B.X) (a : ℕ) : Prop :=
  ∃ (w n : ℕ) (_ : n + a ≤ w) (E : StackFiniteLocallyFreeModule B.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 w E) (Z : ClosedSubstack (bundleTotalSpace hB.1 V).X),
    IsFibreDimensionLE (closedBundleMap hB V Z) n ∧
    QrrSpanning L (bundleProj hB.1 V).left Z ∧
    ∃ (U : Over S₀) (e : StackOver.Hom (schemeOverStack U) (Z.openComplement (bundleTotalSpace hB.1 V)).1),
      e.left.IsFiberwiseEquiv

/-- The bundle, complement and sections witnessing a spanning scheme open. -/
theorem qrrSpanningOpen_iff (B : StackOver S₀) (hB : IsSeparatedDMFiniteType B) (L : StackFiniteLocallyFreeModule B.X) (a : ℕ) :
    QrrSpanningOpen B hB L a ↔
  ∃ (w n : ℕ) (_ : n + a ≤ w) (E : StackFiniteLocallyFreeModule B.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 w E) (Z : ClosedSubstack (bundleTotalSpace hB.1 V).X),
    IsFibreDimensionLE (closedBundleMap hB V Z) n ∧
    QrrSpanning L (bundleProj hB.1 V).left Z ∧
    ∃ (U : Over S₀) (e : StackOver.Hom (schemeOverStack U) (Z.openComplement (bundleTotalSpace hB.1 V)).1),
      e.left.IsFiberwiseEquiv := Iff.rfl

/-- A spanning open in arbitrarily high codimension supplies a smooth approximation detecting Chow groups after base change and generating the pulled back module. -/
theorem qrrGeneratedApproximation {B : StackOver S₀} (hB : IsSeparatedDMFiniteType B) {b : ℤ}
    (smooth : SmoothAlgebraicStackOfDimension B b) (L : StackFiniteLocallyFreeModule B.X)
    (h : ∀ a, QrrSpanningOpen B hB L a) :
    ∀ (M : StackOver S₀) (hM : IsSeparatedDMFiniteType M)
      (g : StackOver.Hom M B),
      ∃ (P : Over S₀) (n : ℕ) (q : StackOver.Hom (schemeOverStack P) B),
        (Smooth P.hom ∧ IsSeparated P.hom ∧ QuasiCompact P.hom) ∧
        (IsFlatMorphismDMStacks q.left ∧ IsPureRelativeDimensionDMStacks q.left n) ∧
        IsRepresentableWith (HoldsViaSome @Smooth) q.left ∧
        (∃ (I : Type) (_ : Finite I) (φ : SheafOfModules.free I ⟶
          (L.pullback ⟨P.left,(q.left.app ⟨op P.left⟩).toFunctor.obj ⟨⟨𝟙 P.left⟩⟩⟩).obj), Epi φ) ∧
        ∃ (hM' : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g q))
          (flat : IsFlatMorphismDMStacks (StackOver.twoFibreProductFst g q).left)
          (rel : IsPureRelativeDimensionDMStacks (StackOver.twoFibreProductFst g q).left n),
          ∀ d : ℤ, Function.Injective
            (rationalChowFlatPullback hM' hM (StackOver.twoFibreProductFst g q) flat n rel d) := by
  intro M hM g
  obtain ⟨D, hD⟩ := exists_dimension_bound hM
  obtain ⟨w, n, hn, E, V, Z, dim, span, U, e, he⟩ := (qrrSpanningOpen_iff _ _ _ _).mp (h (D + 1))
  obtain ⟨sm, prop, hU, flat, rel⟩ := schemePart_properties hB smooth V Z U e he
  obtain ⟨E', V', Z', dim', e', he', ⟨cell⟩⟩ := exists_pullback_open hB hM g V Z dim U e he
  obtain ⟨flat', rel'⟩ := twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hB hU hM _ g flat w rel
  refine ⟨U, w, _, prop, ⟨flat, rel⟩, sm, ?_, twoFibreProduct_dmFiniteType hU hB hM _ g, flat', rel', ?_⟩
  · let y := (e.left.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩
    change ∃ (I : Type) (_ : Finite I) (φ : SheafOfModules.free I ⟶
      (L.pullback ⟨U.left,((openBundleMap hB V Z).left.app ⟨op U.left⟩).toFunctor.obj y⟩).obj), Epi φ
    rw [openBundleMap_left]
    exact qrrSpanEpi L (bundleProj hB.1 V).left Z span ⟨U.left,y.obj⟩ y.property
  intro d
  by_cases hd : d < 0
  · have := rationalChowGroup_subsingleton_of_neg M.X d hd
    exact Function.injective_of_subsingleton _
  · refine bundleOpenComplement_flatPullback_injective _ hM _ flat' w rel' d E' V' Z' ?_ e' he' cell
    intro W hW _
    have hle := hD _ _ n dim' W
    rw [hW] at hle
    have h1 : ((Int.toNat (d + (w : ℤ)) : ℕ) : ℕ∞) ≤ ((D + n : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp hle
    have h2 : Int.toNat (d + (w : ℤ)) ≤ D + n := by exact_mod_cast h1
    omega

end HodgeAtoms
