module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_fibre_atlas_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_fibre_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_closed_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_comp_of_flat
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.scheme_flat_pure_dim_comp
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- A flat scheme map `g` of a fibre-product chart has pure relative dimension `n`:
third step of `dm_stack_flat_inverse_image_chart_generic_point`. -/
@[blueprint "dm_stack_flat_inverse_image_fibre_flat_pure"]
theorem flat_inverse_image_fibre_flat_pure
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z)
    (U_V : Scheme.{u}) (p_V : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (sV : U_V ⟶ Spec (CommRingCat.of K))
    (U_Z : Scheme.{u}) (p_Z : StackInGroupoids.Hom (schemeStack U_Z) Z.W.toStack)
    (sZ : U_Z ⟶ Spec (CommRingCat.of K))
    (r : StackInGroupoids.Hom (schemeStack U_Z)
      (twoFibreProductStack
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V))
    (g : U_Z ⟶ U_V)
    (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (_eZ : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (ClosedSubstack.liftOver Z.W V.W f (by
        intro T w
        exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ p_Z)
    (_eV : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (ClosedSubstack.liftOver Z.W V.W f (by
        intro T w
        exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ schemeStackMap g)
    (heq : g ≫ sV = sZ) (hFlat : Flat g) :
    TauCeti.AlgebraicGeometry.PureRelativeDimension n g := by
  obtain ⟨W, A, i, φ, ψ, qA, hi, hcomm, hφpure, hφLFT, hψLFT, hqAEtale, hqASurj,
    hqAsnd, hmax⟩ :=
    flat_inverse_image_fibre_atlas_restriction K hX hY f hf n hn k V hV hk Z hZ U_V p_V sV
  obtain ⟨C, c₁, c₂, hc₁E, hc₁S, hc₂E, hgLFT, hcomm2⟩ :=
    flat_inverse_image_fibre_common_refinement K hX hY f hf n hn k V hV hk Z hZ
      U_V p_V sV U_Z p_Z sZ r g hr _eZ _eV heq hFlat
      i φ ψ qA hi hcomm hφpure hφLFT hψLFT hqAEtale hqASurj hqAsnd
  haveI := hi
  haveI := hφpure
  haveI := hc₁E
  haveI := hc₁S
  haveI := hc₂E
  haveI := hgLFT
  haveI := hFlat
  have hmax' : ∀ a : A, (∀ a' : A, (i ≫ φ) a' = (i ≫ φ) a → a' ⤳ a → a' = a) →
      ∀ w : W, φ w = φ (i a) → w ⤳ i a → w ∈ Set.range i := by
    intro a ha w hw hspec
    exact hmax a (fun a' ha' hspec' => ha a' (by rw [hcomm]; exact ha') hspec') w hw hspec
  have hψpure : TauCeti.AlgebraicGeometry.PureRelativeDimension n ψ := by
    rw [← hcomm]
    exact pureRelativeDimension_closedRestriction i φ n hmax'
  have hcomp : TauCeti.AlgebraicGeometry.PureRelativeDimension (n + 0) (c₂ ≫ ψ) :=
    pureRelativeDimension_comp_of_flat c₂ ψ 0 n inferInstance inferInstance hψLFT
      (PureRelativeDimension.of_locallyQuasiFinite c₂) hψpure
  have hcg : TauCeti.AlgebraicGeometry.PureRelativeDimension n (c₁ ≫ g) := by
    rw [hcomm2]
    simpa using hcomp
  have hdesc := (scheme_flat_and_pure_rel_dim_of_etale_cover c₁ (𝟙 C) g (c₁ ≫ g) (𝟙 U_V)
    (by simp) inferInstance inferInstance).2 n 0 hgLFT inferInstance inferInstance hcg
    (PureRelativeDimension.of_locallyQuasiFinite (𝟙 U_V))
  simpa using hdesc

end HodgeAtoms.Stack
