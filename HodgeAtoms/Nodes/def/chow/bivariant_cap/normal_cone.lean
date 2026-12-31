module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Composition
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback.flat_pullback_bundleProj
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper_cancel
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.bundle_scheme
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.exists
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.unique
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.flat
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.specialization

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Modules on a stack. -/
local notation "Mod(" X ")" =>
  SheafOfModules.{1} (structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X)))
local notation "Inv(" X "," L ")" => TauCeti.SheafOfModules.IsInvertible
  (R := structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X))) L
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

variable {W P : Over S₀} [LocallyOfFiniteType W.hom] [LocallyOfFiniteType P.hom] {g : W ⟶ P}
    [LocallyOfFiniteType g.left] {p : ℤ}
    {c : Stacks.Chow.BivariantClass C₀ G₀ W.hom P.hom g.left (Over.w g) p}

/-- The square of `T'` over `T` along `W ⟶ P`. -/
local notation "Sq(" a "," r "," b ")" => IsTwoCartesian (Over.Hom.left r) (Over.Hom.left b) (Over.Hom.left a)
  (Over.Hom.left (schemeOverStackMap g))

/-- The cap relation is unchanged by transport of degrees. -/
theorem IsBivariantCap.reindex {T T' : StackOver S₀} {a : StackOver.Hom T (schemeOverStack P)}
    {r : StackOver.Hom T' T} {b : StackOver.Hom T' (schemeOverStack W)} {k k' l l' : ℤ}
    {x : rationalChowGroup T.X k} {x' : rationalChowGroup T'.X l} (h : IsBivariantCap g c a r b x x')
    (hk : k = k') (hl : l = l') :
    IsBivariantCap g c a r b (rationalChowReindex hk x) (rationalChowReindex hl x') := by
  subst hk hl
  rwa [rationalChowReindex_rfl, rationalChowReindex_rfl]

/-- **The cap with a bivariant class commutes with the virtual pullback of a normal cone in a bundle.** -/
theorem IsBivariantCap.normalCone {F Z F₁ Z₁ : StackOver S₀} {w : StackOver.Hom F Z} {w₁ : StackOver.Hom F₁ Z₁}
    {hF : IsSeparatedDMFiniteType F} {hF₁ : IsSeparatedDMFiniteType F₁} {d : ℕ}
    {E : StackFiniteLocallyFreeModule F.X} {E₁ : StackFiniteLocallyFreeModule F₁.X}
    (G : NormalConeEmbeddingInBundle w hF d E) (G₁ : NormalConeEmbeddingInBundle w₁ hF₁ d E₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    {a : StackOver.Hom Z (schemeOverStack P)} {r : StackOver.Hom Z₁ Z} {b : StackOver.Hom Z₁ (schemeOverStack W)}
    (sq : Sq(a,r,b)) (X : Over S₀) (e : StackOver.Hom (schemeOverStack X) Z) (he : e.left.IsFiberwiseEquiv)
    (q : StackOver.Hom F₁ F) (hq : IsTwoCartesian q.left w₁.left w.left r.left)
    (m : StackOver.Hom G₁.deformation.total G.deformation.total)
    (hm : m.left.vcomp G.deformation.parameter = G₁.deformation.parameter)
    (hmP : Cell(G₁.deformation.total,Z;m.left.vcomp G.deformation.projection.left,
      G₁.deformation.projection.left.vcomp r.left))
    (m₀ : StackOver.Hom (G₁.deformation.zero.toStackOver G₁.deformation.total)
      (G.deformation.zero.toStackOver G.deformation.total))
    (hm₀ : IsTwoCartesian m₀.left (G₁.deformation.zero.inclusionOver G₁.deformation.total).left
      (G.deformation.zero.inclusionOver G.deformation.total).left m.left)
    (u : StackOver.Hom (bundleTotalSpace hF₁.1 G₁.bundle) (bundleTotalSpace hF.1 G.bundle))
    (hu : IsTwoCartesian u.left (bundleProj hF₁.1 G₁.bundle).left (bundleProj hF.1 G.bundle).left q.left)
    (hue : Cell((G₁.deformation.zero.toStackOver G₁.deformation.total),(bundleTotalSpace hF.1 G.bundle);
      m₀.left.vcomp G.embed.left,G₁.embed.left.vcomp u.left)) {k l : ℤ} (hkl : k - p = l)
    {x : rationalChowGroup Z.X k} {x' : rationalChowGroup Z₁.X l} (h : IsBivariantCap g c a r b x x') :
    IsBivariantCap g c cmp(w,a;F,(schemeOverStack P)) q cmp(w₁,b;F₁,(schemeOverStack W))
      (normalConeBundleVirtualPullback G hZ k x) (normalConeBundleVirtualPullback G₁ hZ₁ l x') := by
  obtain ⟨XF, eF, heF⟩ := exists_scheme_of_isClosedImmersion w G.deformation.centreClosed X e he
  obtain ⟨XN, eN, heN⟩ := exists_scheme_bundleTotalSpace hF G.bundle XF eF heF
  let N := bundleTotalSpace hF.1 G.bundle
  let N₁ := bundleTotalSpace hF₁.1 G₁.bundle
  let C := G.deformation.zero.toStackOver G.deformation.total
  let C₁ := G₁.deformation.zero.toStackOver G₁.deformation.total
  let aF : StackOver.Hom F (schemeOverStack P) := cmp(w,a;F,(schemeOverStack P))
  let bF : StackOver.Hom F₁ (schemeOverStack W) := cmp(w₁,b;F₁,(schemeOverStack W))
  have sqF : Sq(aF,q,bF) := isTwoCartesian_paste_top hq sq
  let aN : StackOver.Hom N (schemeOverStack P) := cmp((bundleProj hF.1 G.bundle),aF;N,(schemeOverStack P))
  let bN : StackOver.Hom N₁ (schemeOverStack W) := cmp((bundleProj hF₁.1 G₁.bundle),bF;N₁,(schemeOverStack W))
  have sqN : Sq(aN,u,bN) := isTwoCartesian_paste_top hu sqF
  let C' := StackOver.twoFibreProduct u G.embed
  have hC' : IsSeparatedDMFiniteType C' :=
    twoFibreProduct_dmFiniteType G.coneFinite G.bundleFinite G₁.bundleFinite G.embed u
  let f' : StackOver.Hom C' N₁ := StackOver.twoFibreProductFst u G.embed
  let rC : StackOver.Hom C' C := StackOver.twoFibreProductSnd u G.embed
  have sq' : IsTwoCartesian f'.left rC.left u.left G.embed.left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian u.left G.embed.left
  let aC : StackOver.Hom C (schemeOverStack P) := cmp(G.embed,aN;C,(schemeOverStack P))
  let bC : StackOver.Hom C' (schemeOverStack W) := cmp(f',bN;C',(schemeOverStack W))
  have sqC : Sq(aC,rC,bC) := isTwoCartesian_paste_top (isTwoCartesian_swap sq') sqN
  obtain ⟨i, hi₁, hi₂⟩ := exists_twoFibreProduct_lift u G.embed G₁.embed m₀ (hue.map Iso.symm)
  have hf' : IsProperMorphismDMStacks hC' G₁.bundleFinite f' :=
    isProperMorphismDMStacks_of_isTwoCartesian G.coneFinite G.bundleFinite hC' G₁.bundleFinite G.embedProper
      (isTwoCartesian_swap sq')
  have hi : IsProperMorphismDMStacks G₁.coneFinite hC' i :=
    isProper_of_comp G₁.coneFinite hC' G₁.bundleFinite i f' G₁.embed hi₁ G₁.embedProper
  have cone := nonempty_iso_cone (𝒞 := SchPseudofunctor.{0}) (G.deformation.zero.inclusionOver G.deformation.total).left
    G.deformation.projection.left a.left G.embed.left (bundleProj hF.1 G.bundle).left w.left
    G.deformation.zeroProjection.left G.overCentre G.deformation.zeroProjection_comm
  have cone₁ := nonempty_iso_cone (𝒞 := SchPseudofunctor.{0}) (G₁.deformation.zero.inclusionOver G₁.deformation.total).left
    G₁.deformation.projection.left b.left G₁.embed.left (bundleProj hF₁.1 G₁.bundle).left w₁.left
    G₁.deformation.zeroProjection.left G₁.overCentre G₁.deformation.zeroProjection_comm
  have first := nonempty_iso_first (𝒞 := SchPseudofunctor.{0}) i.left f'.left bN.left G₁.embed.left hi₁
  have h₁ := IsBivariantCap.specialization G.deformation G₁.deformation hZ hZ₁ G.deformationFinite
    G₁.deformationFinite G.parameterFlat G₁.parameterFlat G.openFlat G.openDim G₁.openFlat G₁.openDim G₁.coneFinite
    sq X e he q hq m hm hmP m₀ hm₀ hC' (aC := aC) (rC := rC) (bC := bC) sqC cone i hi₂
    (first.elim fun s => cone₁.elim fun s' => ⟨s ≪≫ s'.symm⟩) hi h
  have h₂ := h₁.properPushforward G.bundleFinite G₁.bundleFinite G.coneFinite hC' (a := aN) (r := u) (b := bN) sqN XN eN heN
    G.embed f' sq' ⟨Iso.refl _⟩ ⟨Iso.refl _⟩ G.embedProper hf'
  have push := LinearMap.congr_fun (chowProperPushforward_comp_eq_of_iso G₁.coneFinite hC' G₁.bundleFinite i f' G₁.embed
    hi hf' G₁.embedProper hi₁ l) (stackDeformationSpecialization G₁.deformation hZ₁ G₁.deformationFinite
      G₁.parameterFlat G₁.openFlat G₁.openDim l x')
  rw [LinearMap.comp_apply] at push
  rw [← push] at h₂
  have h₃ := h₂.reindex (Int.sub_add_cancel k (d : ℤ)).symm (Int.sub_add_cancel l (d : ℤ)).symm
  rw [← flatPullback_normalConeBundleVirtualPullback G hZ k x,
    ← flatPullback_normalConeBundleVirtualPullback G₁ hZ₁ l x'] at h₃
  obtain ⟨y, hy⟩ := IsBivariantCap.exists_cap (c := c) hF hF₁ sqF XF eF heF (k := k - d) (l := l - d) (by omega)
    (normalConeBundleVirtualPullback G hZ k x)
  have h₄ := hy.flatPullback hF hF₁ G.bundleFinite G₁.bundleFinite (a₁ := aN) (r₁ := u) (b₁ := bN) XN eN heN
    (bundleProj hF.1 G.bundle) (bundleProj hF₁.1 G₁.bundle) (isTwoCartesian_swap hu) ⟨Iso.refl _⟩ ⟨Iso.refl _⟩
    G.bundleFlat G₁.bundleFlat d G.bundleDim G₁.bundleDim
  have h₅ := h₄.unique sqN h₃
  have h₆ := congrArg (rationalChowZeroSectionGysin F₁ hF₁ d E₁ G₁.bundle G₁.bundleFinite G₁.bundleFlat G₁.bundleDim
    (l - (d : ℤ))) h₅
  have h₇ := (rationalChowZeroSectionGysin_rationalChowFlatPullback F₁ hF₁ d E₁ G₁.bundle G₁.bundleFinite
    G₁.bundleFlat G₁.bundleDim (l - (d : ℤ)) y).symm.trans (h₆.trans
      (rationalChowZeroSectionGysin_rationalChowFlatPullback F₁ hF₁ d E₁ G₁.bundle G₁.bundleFinite
        G₁.bundleFlat G₁.bundleDim (l - (d : ℤ)) (normalConeBundleVirtualPullback G₁ hZ₁ l x')))
  exact h₇ ▸ hy

end HodgeAtoms.Stack
