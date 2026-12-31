module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_first_chern
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import Mathlib.Algebra.Category.Grp.Zero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.diagonal_infra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.raised_twice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.raised_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.diagonal_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.specialized_theory

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M
local notation "tri(" hX "," hY "," hZ "," a "," b "," α "," M ")" =>
  Iso.hom (dmModulePullbackCompIso hX hY hZ a b M).symm ≫ (dmModulePullbackTwoIso hX hZ α M).hom
/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)

/-- **Virtual classes and a diagonal condition.** Let `W` have an obstruction theory `E` over a smooth
base `D` and two maps to a smooth scheme `Y`, and let `Q` be the locus where they agree. Suppose the
two differentials lift to `E`, and `Q` has an obstruction theory over `D` whose complex is the cone of
the difference of the two lifts on `Q`. Suppose moreover that the differential of the common map
`u : Q ⟶ Y` lifts to that theory by the second lift. Then the class of `Q` is the refined Gysin pullback of the
class of `W` along the diagonal of `Y`. -/
theorem behrendFantechiVirtualClass_diagonalPullback {K : Type} [Field K]
    {W D : StackOver (Spec (CommRingCat.of K))} {Y : Over (Spec (CommRingCat.of K))}
    {b : ℤ} {r₁ r₀ s₁ s₀ c : ℕ}
    (hW : IsSeparatedDMFiniteType W) (hY : IsSeparatedDMFiniteType (schemeOverStack Y))
    (hT : IsSeparatedDMFiniteType (schemeOverStack sq(Y)))
    (hD : SmoothAlgebraicStackOfDimension D b)
    (smooth : SmoothAlgebraicStackOfDimension (schemeOverStack Y) c)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    (p : StackOver.Hom W D) (test : StackOver.Hom W (schemeOverStack sq(Y)))
    (i : StackOver.Hom (schemeOverStack Y) (schemeOverStack sq(Y)))
    (_ : i.left = schemeStackMap (pullback.lift (𝟙 Y.left) (𝟙 Y.left) rfl))
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (E : RelativePerfectObstructionTheory (X := W.X) (Y := D.X) p.left hW.1 hD.1)
    (hE : BehrendFantechiConeWitness (E := E) hW hD p r₁ r₀) :
    let Q := StackOver.twoFibreProduct test i
    let g : StackInGroupoids.Hom Q.X W.X := (StackOver.twoFibreProductFst test i).left
    let u : StackInGroupoids.Hom Q.X (schemeStack Y.left) := (StackOver.twoFibreProductSnd test i).left
    let hQ : IsSeparatedDMFiniteType Q := twoFibreProduct_dmFiniteType hY hT hW i test
    let y : StackInGroupoids.Hom (schemeStack Y.left) (schemeStack (Spec (CommRingCat.of K))) :=
      schemeStackMap Y.hom
    let t₁ : StackInGroupoids.Hom W.X (schemeStack Y.left) :=
      test.left.vcomp (schemeStackMap (pullback.fst Y.hom Y.hom))
    let t₂ : StackInGroupoids.Hom W.X (schemeStack Y.left) :=
      test.left.vcomp (schemeStackMap (pullback.snd Y.hom Y.hom))
    ∀ (q : StackOver.Hom Q D)
      (_ : q = @CategoryStruct.comp _ _ Q.toOver W.toOver D.toOver
        (StackOver.twoFibreProductFst test i) p)
      (E' : RelativePerfectObstructionTheory (X := Q.X) (Y := D.X) q.left hQ.1 hD.1)
      (hE' : BehrendFantechiConeWitness (E := E') hQ hD q s₁ s₀)
      (ε₁ : Cell(Q.X, schemeStack Y.left; g.vcomp t₁, u))
      (ε₂ : Cell(Q.X, schemeStack Y.left; g.vcomp t₂, u))
      (d₁ : Cell(W.X, schemeStack (Spec (CommRingCat.of K)); t₁.vcomp y, p.left.vcomp D.toBase))
      (d₂ : Cell(W.X, schemeStack (Spec (CommRingCat.of K)); t₂.vcomp y, p.left.vcomp D.toBase))
      (A : RelativeDmCotangentPresentation y) (Ω : Mod[schemeStack Y.left])
      (_ : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack Y.left).toSchPseudofunctor)) Ω)
      (φ : (deg(schemeStack Y.left,0)).obj Ω ≅ A.cotangentObject (SDM Y.left) hS)
      (tri : CoincidenceTriangle hQ.1 hS E (DerivedCategory.Q.obj E'.resolution) t₁ t₂ y D.toBase
        g u ε₁ ε₂ d₁ d₂ A φ)
      (_ : ∀ dQ : Cell(Q.X, schemeStack (Spec (CommRingCat.of K)); u.vcomp y, q.left.vcomp D.toBase),
        single(u,(SDM Y.left),hQ.1,0,Ω) ≫ (tri.ω₂ ≫ tri.j) ≫ E'.morphism =
          (dmStackDerivedPullback u (SDM Y.left) hQ.1).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Y.left) hQ.1 hS hD.1 y q.left u D.toBase dQ A
              E'.presentation).val)
      (hd : b + (r₀ : ℤ) - r₁ - c = b + (s₀ : ℤ) - s₁),
        rationalChowReindex (X := Q.X) hd (refinedGysin hY hT hW i test c hi _
          (behrendFantechiVirtualClass hW hD p E hE)) =
            behrendFantechiVirtualClass hQ hD q E' hE' := by
  intro Q g u hQ y t₁ t₂ q hq E' hE' ε₁ ε₂ d₁ d₂ A Ω hΩ φ tri node hd
  have hsm : Smooth Y.hom := smooth_of_schemeOverStack smooth
  have hr₁ := diagonal_rankPullback hW hS smooth A Ω hΩ φ t₁
  have hr₂ := diagonal_rankPullback hW hS smooth A Ω hΩ φ t₂
  have hru := diagonal_rankPullback hQ hS smooth A Ω hΩ φ u
  -- the bases `D × Y` and `D × Y × Y`
  obtain ⟨B₁, π₁, v₁, hB₁, hπ₁, sq₁, up₁⟩ := exists_smoothProduct hD smooth
  obtain ⟨B₂, π₂, v₂, hB₂, hπ₂, sq₂, up₂⟩ := exists_smoothProduct hB₁ smooth
  obtain ⟨T₁, T₂, hT₁, hT₂⟩ := exists_components test
  obtain ⟨p₁, ⟨e₁⟩, k₁⟩ := up₁ W p T₁
  obtain ⟨p₂, ⟨e₂⟩, k₂⟩ := up₂ W p₁ T₂
  have k₁' : p₁.left.vcomp v₁.left = t₁ := k₁.trans hT₁.symm
  have k₂' : p₂.left.vcomp v₂.left = t₂ := k₂.trans hT₂.symm
  obtain ⟨t, ⟨ht₁, ht₂⟩, -⟩ := existsUnique_hom_square
    (@CategoryStruct.comp _ _ B₂.toOver B₁.toOver (schemeOverStack Y).toOver π₂ v₁) v₂
  have htest : test.left = p₂.left.vcomp t.left :=
    left_eq_vcomp_of_components test v₁ π₂ v₂ p₁ p₂ e₂ k₁' k₂' t ht₁ ht₂
  -- the theory of `W`, raised twice
  obtain ⟨C, hC, E₁, x₁, w₁, x₂, w₂, tr₁, tr₂, clC⟩ := exists_raisedTwice hW hD hB₁ hB₂ hS π₁ v₁ hπ₁ sq₁
    π₂ v₂ hπ₂ sq₂ p p₁ p₂ e₁ e₂ E hE t₁ t₂ (eqToIso k₁') (eqToIso k₂') d₁ d₂ A Ω hΩ φ hr₁ hr₂ tri.σ₁
    tri.σ₂ tri.lift₁ tri.lift₂
  -- specialization to the diagonal
  let π' : StackOver.Hom (StackOver.twoFibreProduct t i) D :=
    @CategoryStruct.comp _ _ (StackOver.twoFibreProduct t i).toOver B₂.toOver D.toOver
      (StackOver.twoFibreProductFst t i)
      (@CategoryStruct.comp _ _ B₂.toOver B₁.toOver D.toOver π₂ π₁)
  have sq' : IsTwoCartesian (StackOver.twoFibreProductSnd t i).left π'.left (schemeStackMap Y.hom)
      D.toBase := productDiagonal_isTwoCartesian π₁ v₁ sq₁ π₂ v₂ sq₂ t ht₁ ht₂ i ‹_›
  obtain ⟨hB, hπ'⟩ := smooth_of_isTwoCartesian hD smooth π' _ sq'
  have hbc : b + (c : ℤ) + (c : ℤ) - (c : ℤ) = b + (c : ℤ) := by omega
  have hB' : SmoothAlgebraicStackOfDimension (StackOver.twoFibreProduct t i)
      (b + (c : ℤ) + (c : ℤ) - (c : ℤ)) := by
    rw [hbc]
    exact hB
  obtain ⟨p', FC, hFC, ⟨a₁⟩, ⟨a₂⟩, ⟨θ⟩, clG⟩ := exists_specializedTheory hW hY hT hB₂ p₂ t i test htest hi
    C hC hB'
  obtain ⟨e'⟩ := nonempty_iso_of_lifts e₁ e₂ a₁
  have hq' : q.left = g ≫ p.left := congrArg CommaMorphism.left hq
  have hdQ : u ≫ y = q.left ≫ D.toBase :=
    (Over.w (StackOver.twoFibreProductSnd test i)).trans (Over.w q).symm
  have cl := behrendFantechiVirtualClass_eq_of_raised hQ hB' hD hS π' (StackOver.twoFibreProductSnd t i)
    hπ' sq' q p' ((eqToIso (congrArg (𝟙 _ ≫ ·) hq')) ≪≫ e') E' hE' FC hFC u a₂ (eqToIso hdQ) A Ω hΩ φ hru
    (tri.ω₂ ≫ tri.j) (node (eqToIso hdQ))
    (fun F x w hF => (tri.nonempty_iso_cone hΩ tr₁ tr₂ hF).map (θ.symm ≪≫ ·)) hbc
    (by push_cast; omega)
  rw [← cl, ← clG, ← clC, refinedGysin_reindex hY hT hW i test c hi _ (by push_cast; omega)]
  exact (rationalChowReindex_trans_apply _ _ _).trans (rationalChowReindex_trans_apply _ _ _).symm

end HodgeAtoms.Stack
