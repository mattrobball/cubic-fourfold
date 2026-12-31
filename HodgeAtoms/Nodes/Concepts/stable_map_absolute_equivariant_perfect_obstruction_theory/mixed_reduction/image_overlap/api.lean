module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.coefficient_comparison_paste

public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

public import Mathlib.CategoryTheory.CommSq

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.roof_paste
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.tensor_roof
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.tensor_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.triangle_comparison_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.image_overlap
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.image_overlap
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.line_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.tensor_overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.finite_locally_free.api
public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "F[" f "," hS "," hX "]" => unboundedTotalDirectImage (E[f,hS,hX])


open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] CategoryTheory.Sheaf.pullback_symmetric_monoidal
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "Der[" X "]" => DerivedCategory (Mod[X])


local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
attribute [local instance 2000] SheafOfModules.instAbelian
attribute [local irreducible] instCategoryDerivedCategory

/-- Transport the tensor comparison through the two projections and the
action. The line identifications on the overlap only need to respect
the two trace comparisons on the common curve. -/
theorem nodalTraceTensorOverlap {P Z X R W : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom P Z) (p : StackInGroupoids.Hom P X)
    (a b : StackInGroupoids.Hom R P) (t : StackInGroupoids.Hom R W)
    (s d : StackInGroupoids.Hom W X)
    (c : Cell[R,Z;a.vcomp q,b.vcomp q])
    (before : Cell[R,X;a.vcomp p,t.vcomp s]) (after : Cell[R,X;b.vcomp p,t.vcomp d])
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z) (hX : IsDeligneMumford X)
    (hR : IsDeligneMumford R) (hW : IsDeligneMumford W)


    {P₀ Z₀ X₀ R₀ W₀ : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom Z Z₀} {g : StackInGroupoids.Hom X X₀}
    {u : StackInGroupoids.Hom P P₀} {v : StackInGroupoids.Hom W W₀}
    {π : StackInGroupoids.Hom R R₀}
    {q₀ : StackInGroupoids.Hom P₀ Z₀} {p₀ : StackInGroupoids.Hom P₀ X₀}
    {a₀ b₀ : StackInGroupoids.Hom R₀ P₀} {t₀ : StackInGroupoids.Hom R₀ W₀}
    {s₀ d₀ : StackInGroupoids.Hom W₀ X₀}
    {c₀ : Cell[R₀,Z₀;a₀.vcomp q₀,b₀.vcomp q₀]}
    {h₁ : Cell[R₀,X₀;a₀.vcomp p₀,t₀.vcomp s₀]} {h₂ : Cell[R₀,X₀;b₀.vcomp p₀,t₀.vcomp d₀]}
    (hP₀ : IsDeligneMumford P₀) (hZ₀ : IsDeligneMumford Z₀) (hX₀ : IsDeligneMumford X₀)
    (hR₀ : IsDeligneMumford R₀) (hW₀ : IsDeligneMumford W₀)
    (sqY : Square[P.toSchPseudofunctor; q, u; f, q₀])
    (sqC : Square[P.toSchPseudofunctor; p, u; g, p₀])
    (sqPr : Square[W.toSchPseudofunctor; s, v; g, s₀])
    (sqSm : Square[W.toSchPseudofunctor; d, v; g, d₀])
    (sa : Square[R.toSchPseudofunctor; a, π; u, a₀])
    (sb : Square[R.toSchPseudofunctor; b, π; u, b₀])
    (st : Square[R.toSchPseudofunctor; t, π; v, t₀])
    (U₀ : Square[R.toSchPseudofunctor; b.vcomp q, π; f, b₀.vcomp q₀])
    (M : Square[R.toSchPseudofunctor; t.vcomp s, π; g, t₀.vcomp s₀])
    (N : Square[R.toSchPseudofunctor; t.vcomp d, π; g, t₀.vcomp d₀])
    (ha : IsNodalPasting sqY sa U₀ c c₀)
    (hb : IsNodalPasting sqY sb U₀ (Iso.refl _) (Iso.refl _))
    (hp : IsNodalPasting sqC sa M before h₁)
    (hd : IsNodalPasting sqC sb N after h₂)
    (hs : IsNodalPasting sqPr st M (Iso.refl _) (Iso.refl _))
    (ht : IsNodalPasting sqSm st N (Iso.refl _) (Iso.refl _))
    {tr tr' : SchemeNodalTraceFamily.{u}}
    (σ : NodalTraceDescentSystem tr) (τ : NodalTraceDescentSystem tr')
    (hf : hasAffineNodalSchemeCharts f) (hg : hasAffineNodalSchemeCharts g)
    (hu : hasAffineNodalSchemeCharts u) (hv : hasAffineNodalSchemeCharts v)
    (hπ : hasAffineNodalSchemeCharts π) :
    let H := (Shift[Z]).obj (σ.descent f hZ hZ₀ hf).data.line
    let V := (Shift[X]).obj (τ.descent g hX hX₀ hg).data.line
    let I := (Shift[P]).obj (σ.descent u hP hP₀ hu).data.line
    let J := (Shift[P]).obj (τ.descent u hP hP₀ hu).data.line
    let I' := (Shift[R]).obj (σ.descent π hR hR₀ hπ).data.line
    let J' := (Shift[R]).obj (τ.descent π hR hR₀ hπ).data.line
    let l := shiftedLinePullback E[q,hZ,hP] _ _
      (σ.lineBaseChange sqY hZ hZ₀ hP hP₀ hf hu).hom
    let r := shiftedLinePullback E[p,hX,hP] _ _
      (τ.lineBaseChange sqC hX hX₀ hP hP₀ hg hu).hom
    let la := shiftedLinePullback E[a,hP,hR] _ _
      (σ.lineBaseChange sa hP hP₀ hR hR₀ hu hπ).hom
    let lb := shiftedLinePullback E[b,hP,hR] _ _
      (σ.lineBaseChange sb hP hP₀ hR hR₀ hu hπ).hom
    let ra := shiftedLinePullback E[a,hP,hR] _ _
      (τ.lineBaseChange sa hP hP₀ hR hR₀ hu hπ).hom
    let rb := shiftedLinePullback E[b,hP,hR] _ _
      (τ.lineBaseChange sb hP hP₀ hR hR₀ hu hπ).hom
    let ls := shiftedLinePullback E[s,hX,hW] _ _
      (τ.lineBaseChange sqPr hX hX₀ hW hW₀ hg hv).hom
    let ld := shiftedLinePullback E[d,hX,hW] _ _
      (τ.lineBaseChange sqSm hX hX₀ hW hW₀ hg hv).hom
    ∀ {E : Der[Z]} {U : Der[X]}
    (j : (K[q,hZ,hP]).obj E ≅ (K[p,hX,hP]).obj U)
    (w : (K[q,hZ,hP]).obj (E ⊗ H) ≅ (K[p,hX,hP]).obj (U ⊗ V))
    (δ : (K[s,hX,hW]).obj U ≅ (K[d,hX,hW]).obj U)
    (η : (K[s,hX,hW]).obj V ≅ (K[d,hX,hW]).obj V)
    (ω : (K[s,hX,hW]).obj (U ⊗ V) ≅ (K[d,hX,hW]).obj (U ⊗ V))
    (β : I ≅ J) (γ : I' ≅ J'),
    (K[a,hP,hR]).map β.hom ≫ ra = la ≫ γ.hom →
    (K[b,hP,hR]).map β.hom ≫ rb = lb ≫ γ.hom →
    η.hom ≫ ld = ls →
    w.hom ≫ Functor.OplaxMonoidal.δ (K[p,hX,hP]) U V ≫ ((K[p,hX,hP]).obj U ◁ r) =
      (Functor.OplaxMonoidal.δ (K[q,hZ,hP]) E H ≫ ((K[q,hZ,hP]).obj E ◁ l)) ≫ (j.hom ⊗ₘ β.hom) →
    μ (K[s,hX,hW]) U V ≫ ω.hom = (δ.hom ⊗ₘ η.hom) ≫ μ (K[d,hX,hW]) U V →
    let A := K[a,hP,hR]
    let B := K[b,hP,hR]
    let D := K[t,hW,hR]
    let l₀ := dmEtaleDerivedTriangleComparison q a (b.vcomp q) c hP hZ hR
    let l₁ := dmEtaleDerivedTriangleComparison q b (b.vcomp q) (Iso.refl _) hP hZ hR
    let r₀ := dmEtaleDerivedTriangleComparison p a (t.vcomp s) before hP hX hR
    let r₁ := dmEtaleDerivedTriangleComparison p b (t.vcomp d) after hP hX hR
    let σ₀ := dmEtaleDerivedTriangleComparison s t (t.vcomp s) (Iso.refl _) hW hX hR
    let σ₁ := dmEtaleDerivedTriangleComparison d t (t.vcomp d) (Iso.refl _) hW hX hR

    (l₀.inv.app E ≫ A.map j.hom ≫ r₀.hom.app U) ≫
        (σ₀.inv.app U ≫ D.map δ.hom ≫ σ₁.hom.app U) =
      l₁.inv.app E ≫ B.map j.hom ≫ r₁.hom.app U →
    (l₀.inv.app (E ⊗ H) ≫ A.map w.hom ≫ r₀.hom.app (U ⊗ V)) ≫
        (σ₀.inv.app (U ⊗ V) ≫ D.map ω.hom ≫ σ₁.hom.app (U ⊗ V)) =
      l₁.inv.app (E ⊗ H) ≫ B.map w.hom ≫ r₁.hom.app (U ⊗ V) := by

  intro H V I J I' J' l r la lb ra rb ls ld E U j w δ η ω β γ hβ hγ hη hw hω
    A B D l₀ l₁ r₀ r₁ σ₀ σ₁ hcomp
  let x := shiftedLinePullback E[b.vcomp q,hZ,hR] _ _
      (σ.lineBaseChange U₀ hZ hZ₀ hR hR₀ hf hπ).hom
  let y := shiftedLinePullback E[t.vcomp s,hX,hR] _ _
      (τ.lineBaseChange M hX hX₀ hR hR₀ hg hπ).hom
  let z := shiftedLinePullback E[t.vcomp d,hX,hR] _ _
      (τ.lineBaseChange N hX hX₀ hR hR₀ hg hπ).hom

  have hfree : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      (τ.descent g hX hX₀ hg).data.line := by
    have := (τ.descent g hX hX₀ hg).data.invertible
    exact ⟨inferInstance, inferInstance⟩
  have : IsIso r := shiftedLinePullback_isIso_of_finiteLocallyFree E[p,hX,hP] _ _
    (τ.lineBaseChange sqC hX hX₀ hP hP₀ hg hu) hfree
  have : IsIso z := shiftedLinePullback_isIso_of_finiteLocallyFree E[t.vcomp d,hX,hR] _ _
    (τ.lineBaseChange N hX hX₀ hR hR₀ hg hπ) hfree
  let m := l ≫ β.hom ≫ inv r
  have hm : m ≫ r = l ≫ β.hom := by
    dsimp only [m]
    rw [Category.assoc l, Category.assoc β.hom, IsIso.inv_hom_id, Category.comp_id]
  refine nodalTensorOverlap q p a b t s d c before after hP hZ hX hR hW j w δ η ω β l r hw hω
    (x ≫ γ.hom) y z hcomp ?_ ?_ ?_
  · exact shiftedLineRoofComparison sqY sa U₀ c c₀ ha sqC M before h₁ hp
      hX hX₀ hZ hZ₀ hP hP₀ hR hR₀ hf hg hu hπ σ τ β.hom γ.hom m hm hβ
  · exact shiftedLineRoofComparison sqY sb U₀ (Iso.refl _) (Iso.refl _) hb sqC N after h₂ hd
      hX hX₀ hZ hZ₀ hP hP₀ hR hR₀ hf hg hu hπ σ τ β.hom γ.hom m hm hγ
  · have he := shiftedLineRoofComparison sqPr st M (Iso.refl _) (Iso.refl _) hs
      sqSm N (Iso.refl _) (Iso.refl _) ht hX hX₀ hX hX₀ hW hW₀ hR hR₀ hg hg hv hπ
      τ τ (𝟙 _) (𝟙 _) η.hom (by rw [Category.comp_id]; exact hη)
      (by rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
    exact he.trans (Category.comp_id y)

end HodgeAtoms
