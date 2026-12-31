module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_scalar_domain
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.zeroActionOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.chart_total_map
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "R(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj
set_option quotPrecheck false in
local notation "Snd(" B ", " b ", " π ")" =>
  TauCeti.Stack.twoFiberProduct.snd.{1,0} (TauCeti.Stack.twoFiberProduct.snd.{1,0}
    (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} B ↘ B)) b) π
set_option quotPrecheck false in
local notation "CG(" a ")" => Pseudofunctor.CoGrothendieck.map a
set_option quotPrecheck false in
local notation "pr(" P ")" => Pseudofunctor.CoGrothendieck.forget P

variable {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (b : StackInGroupoids.Hom X (schemeStack Base))
    {F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((pr(F)).op ⋙ R(Base))}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
    (h : m.functor ⋙ CG(totalStackProj P) = CG(π) ⋙ E)

set_option quotPrecheck false in
local notation "nM" => (m.functor ⋙ totalStackComparison P)
set_option quotPrecheck false in
local notation "sD" => Snd(Base, b, π)
set_option quotPrecheck false in
local notation "cD" => normalActionScalarCoordinate π b

set_option backward.isDefEq.respectTransparency false in
/-- The scalar and zero maps lifted to the small stack, retaining the equations
on arrows and their projected cells before imposing the monoid laws. -/
structure NormalScalarDiagram where
  s : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
    Γ(z.base, ⊤) ≃+* R(Base).obj (op ((nM).obj z).base.base)
  res : ∀ {z w : N.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ w) (r : Γ(w.base, ⊤)),
    s z (f.base.appTop r) = R(Base).map ((nM).map f).base.base.op (s w r)
  value : ∀ z r, HEq (s z r).down r
  z : X.toSchPseudofunctor ⟶ N.toSchPseudofunctor
  zero : CG(z) ⋙ m.functor ≅ E ⋙ CG(scalarZeroSection L)
  zOver : z ≫ π ≅ 𝟙 X.toSchPseudofunctor
  hz : (E ⋙ CG(scalarZeroSection L)) ⋙ CG(totalStackProj P) =
    CG(𝟙 X.toSchPseudofunctor) ⋙ E
  zProj : ∀ x, CG(totalStackProj P).map (zero.hom.app x) ≫ (eqToIso hz).hom.app x =
    (eqToIso h).hom.app (CG(z).obj x) ≫ E.map (totalModificationComponent zOver x).hom
  α : actionDomain X N π b ⟶ N.toSchPseudofunctor
  over : α ≫ π ≅ sD ≫ π
  Ψ : (actionDomain X N π b).CoGrothendieck ⥤ P.CoGrothendieck
  τ : CG(α) ⋙ nM ≅ Ψ
  hn : nM ⋙ pr(P) = CG(π) ⋙ E
  hΨ : Ψ ⋙ pr(P) = CG(sD ≫ π) ⋙ E
  proj : ∀ d, pr(P).map (τ.hom.app d) ≫ (eqToIso hΨ).hom.app d =
    (eqToIso hn).hom.app (CG(α).obj d) ≫ E.map (totalModificationComponent over d).hom
  obj : ∀ d, Ψ.obj d =
    (⟨((nM).obj (CG(sD).obj d)).base, (L.scalar ((nM).obj (CG(sD).obj d)).base
      (s (CG(sD).obj d) (cD d))).obj ((nM).obj (CG(sD).obj d)).fiber⟩ : P.CoGrothendieck)
  arrow : ∀ {d d'} (f : d ⟶ d'), ∃ hr, Ψ.map f ≫ eqToHom (obj d') =
    eqToHom (obj d) ≫ normalPicardScaledArrowFrom L ((nM).map (CG(sD).map f))
      (s (CG(sD).obj d') (cD d')) (s (CG(sD).obj d) (cD d)) hr

set_option backward.isDefEq.respectTransparency false in
/-- Lift both diagrams over the stack, with the prescribed projection equations. -/
theorem normalSmallActionDiagram (hE : E.FullyFaithful)
    (ht : E ⋙ pr(F) ⋙ Over.forget Base = pr(X.toSchPseudofunctor)) :
    Nonempty (NormalScalarDiagram π b L E m h) := by
  have hn : nM ⋙ pr(P) = CG(π) ⋙ E := by
    rw [CategoryTheory.Functor.assoc, totalStackComparison_over, h]
  have ht' : nM ⋙ pr(P) ⋙ pr(F) ⋙ Over.forget Base = pr(N.toSchPseudofunctor) := by
    rw [← CategoryTheory.Functor.assoc, hn, CategoryTheory.Functor.assoc, ht]
    rfl
  obtain ⟨s, res, value, Ψ, obj, hΨ, arrow⟩ := normalSmallScalarDomain π b L nM ht'
  have hΨ' : Ψ ⋙ pr(P) = CG(sD ≫ π) ⋙ E := by
    rw [hΨ, CategoryTheory.Functor.assoc, hn, Pseudofunctor.CoGrothendieck.map_comp_eq]
    rfl
  have hz : (E ⋙ CG(scalarZeroSection L)) ⋙ CG(totalStackProj P) =
      CG(𝟙 X.toSchPseudofunctor) ⋙ E := by
    rw [CategoryTheory.Functor.assoc, ← Pseudofunctor.CoGrothendieck.map_comp_eq,
      scalarZeroSection_vcomp_totalStackProj_eq_id, Pseudofunctor.CoGrothendieck.map_id_eq,
      Pseudofunctor.CoGrothendieck.map_id_eq]
    rfl
  obtain ⟨z, zero, zOver, zProj⟩ := exists_chartMap_of_totalFunctor
    (W := X) (𝟙 X.toSchPseudofunctor) π (CG(totalStackProj P)) E hE
    (E ⋙ CG(scalarZeroSection L)) m (eqToIso h) (eqToIso hz)
  let B := StackInGroupoids.twoFiberProduct
    (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) b
  let W := StackInGroupoids.twoFiberProduct (X := B)
    (TauCeti.Stack.twoFiberProduct.snd.{1,0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) b) π
  let _ := totalStackComparison_isEquivalence P
  obtain ⟨α, τ, over, proj⟩ := exists_chartMap_of_totalFunctor (W := W)
    (sD ≫ π) π (pr(P)) E hE Ψ (nM).asEquivalence (eqToIso hn) (eqToIso hΨ')
  exact ⟨s, @res, value, z, zero, zOver, hz, zProj, α, over, Ψ, τ, hn, hΨ', proj, obj, @arrow⟩

end HodgeAtoms.Stack
