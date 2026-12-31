module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardChartRestriction

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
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

/-- A 2-Cartesian square commutes up to an isomorphism. -/
theorem nonempty_iso_of_isTwoCartesian {A B C D : StackInGroupoids.{0}}
    {a : StackInGroupoids.Hom A B} {l : StackInGroupoids.Hom A C}
    {r : StackInGroupoids.Hom B D} {b : StackInGroupoids.Hom C D} (h : IsTwoCartesian a l r b) :
    Nonempty (@Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (a.vcomp r) (l.vcomp b)) := by
  obtain ⟨⟨_, _, _, P, k, m, β, _⟩, hP, hk, hm⟩ := h
  change P = A.toSchPseudofunctor at hP
  subst hP
  change HEq k a at hk
  change HEq m l at hm
  cases eq_of_heq hk
  cases eq_of_heq hm
  exact ⟨β⟩

/-- The square of a fibre product of stacks over the base is 2-Cartesian. -/
theorem twoFibreProduct_cartesian {X Y U : StackOver S₀} (f : StackOver.Hom X Y) (g : StackOver.Hom U Y) :
    IsTwoCartesian (StackOver.twoFibreProductFst f g).left (StackOver.twoFibreProductSnd f g).left
      f.left g.left :=
  stackTwoFibreProductCartesianCell_isTwoCartesian f.left g.left

/-- A stack in a 2-Cartesian square of separated Deligne-Mumford stacks of finite type is one too. -/
theorem isSeparatedDM_of_cartesian {A B C D : StackOver S₀} (hB : IsSeparatedDMFiniteType B)
    (hC : IsSeparatedDMFiniteType C) (hD : IsSeparatedDMFiniteType D)
    {a : StackOver.Hom A B} {l : StackOver.Hom A C} {r : StackOver.Hom B D} {b : StackOver.Hom C D}
    (h : IsTwoCartesian a.left l.left r.left b.left) : IsSeparatedDMFiniteType A := by
  obtain ⟨e, he, -⟩ := isTwoCartesian_equiv_twoFibreProduct b r l a h
  obtain ⟨e', he', -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  exact isSeparatedDMFiniteType_of_isFiberwiseEquiv e' he' (twoFibreProduct_dmFiniteType hC hD hB b r)

/-- Pulling a line bundle back in two steps is pulling it back along any map isomorphic to the
composite. -/
theorem pulledLine_iso {X Y Z : StackOver S₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y Z) (k : StackOver.Hom X Z)
    (e : Cell(X,Z;f.left.vcomp g.left,k.left)) (L : Mod(Z)) :
    Nonempty (rationalSectionPullbackTarget f.left hX.1 hY.1
      (rationalSectionPullbackTarget g.left hY.1 hZ.1 L) ≅
        rationalSectionPullbackTarget k.left hX.1 hZ.1 L) := by
  obtain ⟨e⟩ := e
  have cancel : SheafOfModules.restrictScalars.{1} (structureSheafComparison Y.X).inv ⋙
      SheafOfModules.restrictScalars.{1} (structureSheafComparison Y.X).hom = 𝟭 _ := by
    rw [Stacks.SheafOfModules.restrictScalars_comp, Iso.hom_inv_id]
    rfl
  exact ⟨(SheafOfModules.restrictScalars.{1} (structureSheafComparison X.X).inv).mapIso
    ((CategoryTheory.Sheaf.modulePullback _ _
        (inducedEtaleRingedToposMorphism f.left hY.1 hX.1)).mapIso ((eqToIso cancel).app _) ≪≫
      (HodgeAtoms.etaleModuleCompIso g.left f.left hZ.1 hY.1 hX.1).symm.app _ ≪≫
      (HodgeAtoms.etaleModuleTwoIso e hZ.1 hX.1).app _)⟩

/-- Pullback of modules along a map of stacks preserves isomorphisms. -/
theorem pulledModule_iso {X Y : StackOver S₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (f : StackOver.Hom X Y) {L L' : Mod(Y)} (e : L ≅ L') :
    Nonempty (rationalSectionPullbackTarget f.left hX.1 hY.1 L ≅
      rationalSectionPullbackTarget f.left hX.1 hY.1 L') :=
  ⟨(SheafOfModules.restrictScalars.{1} (structureSheafComparison X.X).inv).mapIso
    ((CategoryTheory.Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism f.left hY.1 hX.1)).mapIso
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Y.X).hom).mapIso e))⟩

/-- Pullback squares over a map of bases: if `C` and `C₁` are the pullbacks of `T ⟶ B` and of its
pullback `T₁ ⟶ B₁` to `M` and `M₁`, then a map `M₁ ⟶ M` over `B₁ ⟶ B` is covered by a map `C₁ ⟶ C`
that makes `C₁` the pullback of `C`. -/
theorem exists_familyMap {B T B₁ T₁ M C M₁ C₁ : StackOver S₀}
    {ρ : StackOver.Hom T B} {ρ₁ : StackOver.Hom T₁ B₁} {q : StackOver.Hom B₁ B} {v : StackOver.Hom T₁ T}
    (h : IsTwoCartesian v.left ρ₁.left ρ.left q.left)
    {g : StackOver.Hom M B} {π : StackOver.Hom C M} {t : StackOver.Hom C T}
    (hC : IsTwoCartesian t.left π.left ρ.left g.left)
    {g₁ : StackOver.Hom M₁ B₁} {π₁ : StackOver.Hom C₁ M₁} {t₁ : StackOver.Hom C₁ T₁}
    (hC₁ : IsTwoCartesian t₁.left π₁.left ρ₁.left g₁.left)
    (p : StackOver.Hom M₁ M) (e : Cell(M₁,B;p.left.vcomp g.left,g₁.left.vcomp q.left)) :
    ∃ c : StackOver.Hom C₁ C, IsTwoCartesian c.left π₁.left π.left p.left ∧
      Cell(C₁,T;t₁.left.vcomp v.left,c.left.vcomp t.left) := by
  obtain ⟨e⟩ := e
  obtain ⟨w, hw, ⟨i⟩⟩ := exists_isTwoCartesian_of_paste hC e
    (isTwoCartesian_paste_left h hC₁ rfl rfl)
  obtain ⟨c, rfl⟩ := exists_over_hom π π₁ p w (nonempty_iso_of_isTwoCartesian hw)
  exact ⟨c, hw, ⟨i.symm⟩⟩

/-- The part of a pulled-back family cut out by a closed substack that is proper over the base is
proper over the test stack. -/
theorem isProper_pulledCentre {B T S M C : StackOver S₀}
    (hB : IsSeparatedDMFiniteType B) (hT : IsSeparatedDMFiniteType T) (hS : IsSeparatedDMFiniteType S)
    (hM : IsSeparatedDMFiniteType M) (hC : IsSeparatedDMFiniteType C)
    (ρ : StackOver.Hom T B) (j : StackOver.Hom S T) (hp : IsProperMorphismDMStacks hS hB cmp(j,ρ;S,B))
    (g : StackOver.Hom M B) (π : StackOver.Hom C M) (t : StackOver.Hom C T)
    (h : IsTwoCartesian t.left π.left ρ.left g.left) :
    IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hS hT hC j t) hM
      cmp((StackOver.twoFibreProductFst t j),π;(StackOver.twoFibreProduct t j),M) := by
  refine isProperMorphismDMStacks_of_isTwoCartesian hS hB
    (twoFibreProduct_dmFiniteType hS hT hC j t) hM hp
    (g := g) (g' := StackOver.twoFibreProductSnd t j) ?_
  exact isTwoCartesian_swap (isTwoCartesian_paste_left (isTwoCartesian_swap h)
    (twoFibreProduct_cartesian t j) rfl rfl)

/-- Line bundles pulled back along the two ways around a square of stacks are isomorphic. -/
theorem pulledLine_square {B P M M₁ : StackOver S₀} (hB : IsSeparatedDMFiniteType B)
    (hP : IsSeparatedDMFiniteType P) (hM : IsSeparatedDMFiniteType M) (hM₁ : IsSeparatedDMFiniteType M₁)
    (g : StackOver.Hom M B) (q : StackOver.Hom P B) (p : StackOver.Hom M₁ M) (g₁ : StackOver.Hom M₁ P)
    (e : Cell(M₁,B;p.left.vcomp g.left,g₁.left.vcomp q.left)) (L : Mod(B)) (N : Mod(M))
    (eN : Nonempty (rationalSectionPullbackTarget g.left hM.1 hB.1 L ≅ N)) :
    Nonempty (rationalSectionPullbackTarget p.left hM₁.1 hM.1 N ≅
      rationalSectionPullbackTarget g₁.left hM₁.1 hP.1 (rationalSectionPullbackTarget q.left hP.1 hB.1 L)) := by
  obtain ⟨a⟩ := eN
  obtain ⟨a₁⟩ := pulledModule_iso hM₁ hM p a
  obtain ⟨a₂⟩ := pulledLine_iso hM₁ hM hB p g cmp(p,g;M₁,B) ⟨Iso.refl _⟩ L
  obtain ⟨a₃⟩ := pulledLine_iso hM₁ hP hB g₁ q cmp(p,g;M₁,B) (e.map Iso.symm) L
  exact ⟨a₁.symm ≪≫ a₂ ≪≫ a₃.symm⟩

/-- The pullback of a pulled-back line bundle along a map over the base. -/
theorem pulledLine_triangle {B M M₁ : StackOver S₀} (hB : IsSeparatedDMFiniteType B)
    (hM : IsSeparatedDMFiniteType M) (hM₁ : IsSeparatedDMFiniteType M₁)
    (g : StackOver.Hom M B) (p : StackOver.Hom M₁ M) (g₁ : StackOver.Hom M₁ B)
    (e : Cell(M₁,B;p.left.vcomp g.left,g₁.left)) (L : Mod(B)) (N : Mod(M))
    (eN : Nonempty (rationalSectionPullbackTarget g.left hM.1 hB.1 L ≅ N)) :
    Nonempty (rationalSectionPullbackTarget p.left hM₁.1 hM.1 N ≅
      rationalSectionPullbackTarget g₁.left hM₁.1 hB.1 L) := by
  obtain ⟨a⟩ := eN
  obtain ⟨a₁⟩ := pulledModule_iso hM₁ hM p a
  obtain ⟨a₂⟩ := pulledLine_iso hM₁ hM hB p g g₁ e L
  exact ⟨a₁.symm ≪≫ a₂⟩

/-- Two pullbacks of a family `T ⟶ B`, to `M` and to `M₁`, and a map `M₁ ⟶ M` over `B`: the pullback to `M₁` is the
pullback of the pullback to `M`. -/
theorem exists_testMap {B T M C M₁ C₁ : StackOver S₀} {ρ : StackOver.Hom T B}
    {g : StackOver.Hom M B} {π : StackOver.Hom C M} {t : StackOver.Hom C T}
    (hC : IsTwoCartesian t.left π.left ρ.left g.left)
    {g₁ : StackOver.Hom M₁ B} {π₁ : StackOver.Hom C₁ M₁} {t₁ : StackOver.Hom C₁ T}
    (hC₁ : IsTwoCartesian t₁.left π₁.left ρ.left g₁.left)
    (p : StackOver.Hom M₁ M) (e : Cell(M₁,B;p.left.vcomp g.left,g₁.left)) :
    ∃ c : StackOver.Hom C₁ C, IsTwoCartesian c.left π₁.left π.left p.left ∧
      Cell(C₁,T;t₁.left,c.left.vcomp t.left) := by
  obtain ⟨e⟩ := e
  obtain ⟨w, hw, ⟨i⟩⟩ := exists_isTwoCartesian_of_paste hC e hC₁
  obtain ⟨c, rfl⟩ := exists_over_hom π π₁ p w (nonempty_iso_of_isTwoCartesian hw)
  exact ⟨c, hw, ⟨i.symm⟩⟩

end HodgeAtoms.Stack
