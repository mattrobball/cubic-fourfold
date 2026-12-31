module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Rotate
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.CategoryTheory.Sites.LeftExact
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.Basic
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowNaturalTransformations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_proper_direct_image_upper_bound_small_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_flat_pullback_fst_preserves_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_quasicompact_quasiseparated_smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u uC uD vC vD w

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- The flat base-change mate is invertible on a derived object whose cohomology is
concentrated in a single degree with quasi-coherent cohomology sheaves: such an object
is isomorphic to its top cohomology sheaf placed in that degree. -/
private theorem dmFlatBaseChangeSingleCohomology
    {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g))
    (hSingle :
      ∀ (n : ℤ) (M : SheafOfModules.{u + 1} (O(X))), M.IsQuasicoherent →
        IsIso ((dmDerivedBaseChangeComparison f g hX hS hT hP).app
          ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj M)))
    (A : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(X))))
    (n : ℤ) (hAGE : A.IsGE n) (hALE : A.IsLE n)
    (hAQC : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj A).IsQuasicoherent) :
    IsIso ((dmDerivedBaseChangeComparison f g hX hS hT hP).app A) := by
  haveI : A.IsGE n := hAGE
  haveI : A.IsLE n := hALE
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE A n
  let a : (DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(X))) n).obj A ≅ Y :=
    ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(X))) n).mapIso e).trans
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso
        (SheafOfModules.{u + 1} (O(X))) n).app Y)
  let e' : A ≅ (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(X))) n).obj A) :=
    e.trans ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).mapIso a.symm)
  haveI : IsIso ((dmDerivedBaseChangeComparison f g hX hS hT hP).app
      ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj
        ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(X))) n).obj A))) :=
    hSingle n _ (hAQC n)
  have hnat := (dmDerivedBaseChangeComparison f g hX hS hT hP).naturality e'.hom
  exact IsIso.of_isIso_fac_right hnat.symm

/-- Five-lemma step in a pretriangulated category: a natural transformation between
triangulated functors that is invertible at the first and third objects of a
distinguished triangle, and at the first object shifted by `1` and the third object
shifted by `-1`, is invertible at the second object. No compatibility of the natural
transformation with shifts is assumed. -/
private theorem dmBaseChangeIsoMiddleOfTriangle
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasZeroObject D]
    [HasShift C ℤ] [HasShift D ℤ]
    [Preadditive C] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D]
    {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    (α : F ⟶ G) (T : Pretriangulated.Triangle C)
    (hT : T ∈ distTriang C)
    (h₁ : IsIso (α.app T.obj₁)) (h₃ : IsIso (α.app T.obj₃))
    (h₁s : IsIso (α.app (T.obj₁⟦(1 : ℤ)⟧))) (h₃m : IsIso (α.app (T.obj₃⟦(-1 : ℤ)⟧))) :
    IsIso (α.app T.obj₂) := by
  have hFT : F.mapTriangle.obj T ∈ distTriang D :=
    F.map_distinguished T hT
  have hGT : G.mapTriangle.obj T ∈ distTriang D :=
    G.map_distinguished T hT
  have hGIR : G.mapTriangle.obj T.invRotate ∈ distTriang D :=
    G.map_distinguished _ (Pretriangulated.inv_rot_of_distTriang T hT)
  have hFRT : F.mapTriangle.obj T.rotate ∈ distTriang D :=
    F.map_distinguished _ (Pretriangulated.rot_of_distTriang T hT)
  have nat₁ := α.naturality T.mor₁
  have nat₂ := α.naturality T.mor₂
  have nat₃ := α.naturality T.mor₃
  have natIR₁ : F.map T.invRotate.mor₁ ≫ α.app T.obj₁ =
      α.app (T.obj₃⟦(-1 : ℤ)⟧) ≫ G.map T.invRotate.mor₁ :=
    α.naturality T.invRotate.mor₁
  -- Kernel of postcomposition with `α.app T.obj₂` is zero.
  have hker : ∀ {X : D} (x : X ⟶ F.obj T.obj₂), x ≫ α.app T.obj₂ = 0 → x = 0 := by
    intro X x hx
    haveI := h₃
    have hx2 : x ≫ F.map T.mor₂ = 0 := by
      apply (cancel_mono (α.app T.obj₃)).mp
      rw [Category.assoc, nat₂, ← Category.assoc, hx, Limits.zero_comp, Limits.zero_comp]
    obtain ⟨y, hy⟩ := (F.mapTriangle.obj T).coyoneda_exact₂ hFT x hx2
    have hy' : x = y ≫ F.map T.mor₁ := hy
    have hy0 : (y ≫ α.app T.obj₁) ≫ G.map T.mor₁ = 0 := by
      rw [Category.assoc, ← nat₁, ← Category.assoc, ← hy', hx]
    obtain ⟨w, hw⟩ :=
      (G.mapTriangle.obj T.invRotate).coyoneda_exact₂ hGIR (y ≫ α.app T.obj₁) hy0
    have hw' : y ≫ α.app T.obj₁ = w ≫ G.map T.invRotate.mor₁ := hw
    haveI := h₁
    haveI := h₃m
    obtain ⟨w', hwχ⟩ : ∃ w' : X ⟶ F.obj (T.obj₃⟦(-1 : ℤ)⟧),
        w' ≫ α.app (T.obj₃⟦(-1 : ℤ)⟧) = w :=
      ⟨w ≫ inv (α.app (T.obj₃⟦(-1 : ℤ)⟧)),
        by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
    have hy_eq : w' ≫ F.map T.invRotate.mor₁ = y := by
      apply (cancel_mono (α.app T.obj₁)).mp
      rw [Category.assoc, natIR₁, ← Category.assoc, hwχ, ← hw']
    have hzero : T.invRotate.mor₁ ≫ T.mor₁ = 0 :=
      Pretriangulated.comp_distTriang_mor_zero₁₂ T.invRotate
        (Pretriangulated.inv_rot_of_distTriang T hT)
    calc x = y ≫ F.map T.mor₁ := hy'
      _ = (w' ≫ F.map T.invRotate.mor₁) ≫ F.map T.mor₁ := by rw [hy_eq]
      _ = w' ≫ F.map (T.invRotate.mor₁ ≫ T.mor₁) := by
          rw [Category.assoc, Functor.map_comp]
      _ = 0 := by rw [hzero, Functor.map_zero, Limits.comp_zero]
  have hinj : ∀ {X : D} {x y : X ⟶ F.obj T.obj₂},
      x ≫ α.app T.obj₂ = y ≫ α.app T.obj₂ → x = y := by
    intro X x y h
    have h0 : (x - y) ≫ α.app T.obj₂ = 0 := by rw [Preadditive.sub_comp, h, sub_self]
    exact sub_eq_zero.mp (hker (x - y) h0)
  -- Postcomposition with `α.app T.obj₂` is surjective.
  have hsurj : ∀ {X : D} (z : X ⟶ G.obj T.obj₂),
      ∃ x : X ⟶ F.obj T.obj₂, x ≫ α.app T.obj₂ = z := by
    intro X z
    haveI := h₁
    haveI := h₃
    haveI := h₁s
    obtain ⟨u, huα⟩ : ∃ u : X ⟶ F.obj T.obj₃, u ≫ α.app T.obj₃ = z ≫ G.map T.mor₂ :=
      ⟨(z ≫ G.map T.mor₂) ≫ inv (α.app T.obj₃),
        by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
    have hu0 : u ≫ F.map T.mor₃ = 0 := by
      apply (cancel_mono (α.app (T.obj₁⟦(1 : ℤ)⟧))).mp
      rw [Category.assoc, nat₃, ← Category.assoc, huα, Category.assoc,
        ← Functor.map_comp, Pretriangulated.comp_distTriang_mor_zero₂₃ T hT,
        Functor.map_zero, Limits.comp_zero, Limits.zero_comp]
    obtain ⟨v, hv⟩ := (F.mapTriangle.obj T.rotate).coyoneda_exact₂ hFRT u hu0
    obtain ⟨v, hv'⟩ : ∃ v : X ⟶ F.obj T.obj₂, u = v ≫ F.map T.mor₂ := ⟨v, hv⟩
    have hdiff : (z - v ≫ α.app T.obj₂) ≫ G.map T.mor₂ = 0 := by
      rw [Preadditive.sub_comp]
      have h1 : (v ≫ α.app T.obj₂) ≫ G.map T.mor₂ = z ≫ G.map T.mor₂ := by
        rw [Category.assoc, ← nat₂, ← Category.assoc, ← hv', huα]
      rw [h1, sub_self]
    obtain ⟨s, hs⟩ :=
      (G.mapTriangle.obj T).coyoneda_exact₂ hGT (z - v ≫ α.app T.obj₂) hdiff
    have hs' : z - v ≫ α.app T.obj₂ = s ≫ G.map T.mor₁ := hs
    obtain ⟨s', hs'α⟩ : ∃ s' : X ⟶ F.obj T.obj₁, s' ≫ α.app T.obj₁ = s :=
      ⟨s ≫ inv (α.app T.obj₁),
        by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
    refine ⟨v + s' ≫ F.map T.mor₁, ?_⟩
    rw [Preadditive.add_comp, Category.assoc, nat₁, ← Category.assoc, hs'α, ← hs']
    abel
  obtain ⟨r, hr⟩ := hsurj (𝟙 (G.obj T.obj₂))
  have hαr : α.app T.obj₂ ≫ r = 𝟙 (F.obj T.obj₂) := by
    apply hinj
    rw [Category.assoc, hr, Category.comp_id, Category.id_comp]
  exact ⟨⟨r, hαr, hr⟩⟩

/-- Finite-amplitude step of the way-out argument: if a natural transformation
between triangulated functors out of a derived category is invertible on every
object concentrated in a single degree whose homology lies in `Q`, it is invertible
on every object of finite amplitude `d` with homology in `Q`. -/
private theorem dmBaseChangeBoundedInduction
    {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory C]
    {D : Type uD} [Category.{vD} D] [CategoryTheory.Limits.HasZeroObject D]
    [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D]
    {Q : ObjectProperty C} [Q.IsClosedUnderIsomorphisms]
    (hQzero : ∀ X : C, CategoryTheory.Limits.IsZero X → Q X)
    {F G : DerivedCategory C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
    [F.IsTriangulated] [G.IsTriangulated]
    (α : F ⟶ G)
    (hOne : ∀ (A : DerivedCategory C) (n : ℤ), A.IsGE n → A.IsLE n →
      (∀ i : ℤ, Q ((DerivedCategory.homologyFunctor C i).obj A)) → IsIso (α.app A)) :
    ∀ (d : ℕ) (n : ℤ) (A : DerivedCategory C), A.IsGE n → A.IsLE (n + (d : ℤ)) →
      (∀ i : ℤ, Q ((DerivedCategory.homologyFunctor C i).obj A)) → IsIso (α.app A) := by
  intro d
  induction d with
  | zero =>
    intro n A hGE hLE hQ
    have hLE' : A.IsLE n := by simpa using hLE
    exact hOne A n hGE hLE' hQ
  | succ d ih =>
    intro n A hGE hLE hQ
    haveI : A.IsGE n := hGE
    have hLEc : A.IsLE (n + (d : ℤ) + 1) := by
      have hcast : n + ((d + 1 : ℕ) : ℤ) = n + (d : ℤ) + 1 := by push_cast; ring
      rwa [hcast] at hLE
    haveI : A.IsLE (n + (d : ℤ) + 1) := hLEc
    -- Homology in `Q` for a shifted object, via the homology shift sequence.
    have hQshift : ∀ (X : DerivedCategory C) (s i : ℤ),
        (∀ j : ℤ, Q ((DerivedCategory.homologyFunctor C j).obj X)) →
        Q ((DerivedCategory.homologyFunctor C i).obj (X⟦s⟧)) := by
      intro X s i hX
      have e : (DerivedCategory.homologyFunctor C i).obj (X⟦s⟧) ≅
          (DerivedCategory.homologyFunctor C (s + i)).obj X :=
        ((DerivedCategory.homologyFunctor C 0).shiftIso s i (s + i) rfl).app X
      exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso e.symm (hX (s + i))
    -- Homology in `Q` for the upper truncation: iso in low degrees, zero above.
    have hQL : ∀ i : ℤ, Q ((DerivedCategory.homologyFunctor C i).obj
        ((DerivedCategory.TStructure.t.truncLT (n + (d : ℤ) + 1)).obj A)) := by
      intro i
      by_cases hi : i < n + (d : ℤ) + 1
      · haveI : IsIso ((DerivedCategory.homologyFunctor C i).map
            ((DerivedCategory.TStructure.t.truncLTι (n + (d : ℤ) + 1)).app A)) :=
          DerivedCategory.isIso_homologyFunctor_map_truncLTι_app A hi
        exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
          (asIso ((DerivedCategory.homologyFunctor C i).map
            ((DerivedCategory.TStructure.t.truncLTι (n + (d : ℤ) + 1)).app A))).symm
          (hQ i)
      · apply hQzero
        exact DerivedCategory.isZero_of_isLE _ (n + (d : ℤ)) i (by omega)
    -- Homology in `Q` for the lower truncation: iso in high degrees, zero below.
    have hQR : ∀ i : ℤ, Q ((DerivedCategory.homologyFunctor C i).obj
        ((DerivedCategory.TStructure.t.truncGE (n + (d : ℤ) + 1)).obj A)) := by
      intro i
      by_cases hi : n + (d : ℤ) + 1 ≤ i
      · haveI : IsIso ((DerivedCategory.homologyFunctor C i).map
            ((DerivedCategory.TStructure.t.truncGEπ (n + (d : ℤ) + 1)).app A)) :=
          DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app A hi
        exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
          (asIso ((DerivedCategory.homologyFunctor C i).map
            ((DerivedCategory.TStructure.t.truncGEπ (n + (d : ℤ) + 1)).app A)))
          (hQ i)
      · apply hQzero
        exact DerivedCategory.isZero_of_isGE _ (n + (d : ℤ) + 1) i (by omega)
    have hLGE : ((DerivedCategory.TStructure.t.truncLT (n + (d : ℤ) + 1)).obj A).IsGE n :=
      inferInstance
    have hLLE : ((DerivedCategory.TStructure.t.truncLT (n + (d : ℤ) + 1)).obj A).IsLE
        (n + (d : ℤ)) := inferInstance
    have hRGE : ((DerivedCategory.TStructure.t.truncGE (n + (d : ℤ) + 1)).obj A).IsGE
        (n + (d : ℤ) + 1) := inferInstance
    have hRLE : ((DerivedCategory.TStructure.t.truncGE (n + (d : ℤ) + 1)).obj A).IsLE
        (n + (d : ℤ) + 1) := inferInstance
    haveI := hLGE
    haveI := hLLE
    haveI := hRGE
    haveI := hRLE
    have hL1GE : (((DerivedCategory.TStructure.t.truncLT (n + (d : ℤ) + 1)).obj A)⟦(1 : ℤ)⟧).IsGE
        (n - 1) :=
      DerivedCategory.TStructure.t.isGE_shift _ n 1 (n - 1) (by ring)
    have hL1LE : (((DerivedCategory.TStructure.t.truncLT (n + (d : ℤ) + 1)).obj A)⟦(1 : ℤ)⟧).IsLE
        (n - 1 + (d : ℤ)) :=
      DerivedCategory.TStructure.t.isLE_shift _ (n + (d : ℤ)) 1 (n - 1 + (d : ℤ)) (by ring)
    have hRm1GE : (((DerivedCategory.TStructure.t.truncGE (n + (d : ℤ) + 1)).obj A)⟦(-1 : ℤ)⟧).IsGE
        (n + (d : ℤ) + 1 + 1) :=
      DerivedCategory.TStructure.t.isGE_shift _ (n + (d : ℤ) + 1) (-1)
        (n + (d : ℤ) + 1 + 1) (by ring)
    have hRm1LE : (((DerivedCategory.TStructure.t.truncGE (n + (d : ℤ) + 1)).obj A)⟦(-1 : ℤ)⟧).IsLE
        (n + (d : ℤ) + 1 + 1) :=
      DerivedCategory.TStructure.t.isLE_shift _ (n + (d : ℤ) + 1) (-1)
        (n + (d : ℤ) + 1 + 1) (by ring)
    have h1 := ih n _ hLGE hLLE hQL
    have h1s := ih (n - 1) _ hL1GE hL1LE (fun i => hQshift _ 1 i hQL)
    have h3 := hOne _ (n + (d : ℤ) + 1) hRGE hRLE hQR
    have h3m := hOne _ (n + (d : ℤ) + 1 + 1) hRm1GE hRm1LE
      (fun i => hQshift _ (-1) i hQR)
    have hT := DerivedCategory.TStructure.t.triangleLTGE_distinguished
      (n + (d : ℤ) + 1) A
    exact dmBaseChangeIsoMiddleOfTriangle α
      ((DerivedCategory.TStructure.t.triangleLTGE (n + (d : ℤ) + 1)).obj A) hT
      h1 h3 h1s h3m

/-- Abstract bounded-above way-out extension: let `α : F ⟶ G` be a natural
transformation between triangulated functors between derived categories. Assume
`α` is invertible on objects concentrated in one degree with cohomology in `Q`,
and `F` and `G` send `Q`-complexes bounded above by `n` to complexes bounded
above by `n + dF` and `n + dG`. Then `α` is invertible on every bounded-above
complex with cohomology in `Q`. -/
private theorem dmBaseChangeBoundedAboveWayOut
    {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory C]
    {E : Type uD} [Category.{vD} E] [Abelian E] [HasDerivedCategory E]
    {Q : ObjectProperty C} [Q.IsClosedUnderIsomorphisms]
    (hQzero : ∀ X : C, CategoryTheory.Limits.IsZero X → Q X)
    {F G : DerivedCategory C ⥤ DerivedCategory E}
    [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    (α : F ⟶ G)
    (dF dG : ℤ)
    (hF : ∀ (A : DerivedCategory C) (n : ℤ),
      (∀ i : ℤ, Q ((DerivedCategory.homologyFunctor C i).obj A)) →
      A.IsLE n → (F.obj A).IsLE (n + dF))
    (hG : ∀ (A : DerivedCategory C) (n : ℤ),
      (∀ i : ℤ, Q ((DerivedCategory.homologyFunctor C i).obj A)) →
      A.IsLE n → (G.obj A).IsLE (n + dG))
    (hOne : ∀ (A : DerivedCategory C) (n : ℤ), A.IsGE n → A.IsLE n →
      (∀ i : ℤ, Q ((DerivedCategory.homologyFunctor C i).obj A)) → IsIso (α.app A))
    (A : DerivedCategory C)
    (hAUpper : DerivedCategory.TStructure.t.minus A)
    (hAQC : ∀ i : ℤ, Q ((DerivedCategory.homologyFunctor C i).obj A)) :
    IsIso (α.app A) := by
  obtain ⟨b, hb⟩ : ∃ b : ℤ, A.IsLE b := hAUpper
  rw [DerivedCategory.isIso_iff]
  intro i
  let m : ℤ := min b (i - max dF dG)
  have hmb : m ≤ b := min_le_left _ _
  have hmi : m + max dF dG ≤ i := by
    have h : m ≤ i - max dF dG := min_le_right _ _
    omega
  have hFlt : m - 1 + dF < i := by
    have h : dF ≤ max dF dG := le_max_left _ _
    omega
  have hGlt : m - 1 + dG < i := by
    have h : dG ≤ max dF dG := le_max_right _ _
    omega
  have hQL : ∀ j : ℤ, Q ((DerivedCategory.homologyFunctor C j).obj
      ((DerivedCategory.TStructure.t.truncLT m).obj A)) := by
    intro j
    by_cases hj : j < m
    · haveI : IsIso ((DerivedCategory.homologyFunctor C j).map
          ((DerivedCategory.TStructure.t.truncLTι m).app A)) :=
        DerivedCategory.isIso_homologyFunctor_map_truncLTι_app A hj
      exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
        (asIso ((DerivedCategory.homologyFunctor C j).map
          ((DerivedCategory.TStructure.t.truncLTι m).app A))).symm
        (hAQC j)
    · apply hQzero
      exact DerivedCategory.isZero_of_isLE _ (m - 1) j (by omega)
  have hQR : ∀ j : ℤ, Q ((DerivedCategory.homologyFunctor C j).obj
      ((DerivedCategory.TStructure.t.truncGE m).obj A)) := by
    intro j
    by_cases hj : m ≤ j
    · haveI : IsIso ((DerivedCategory.homologyFunctor C j).map
          ((DerivedCategory.TStructure.t.truncGEπ m).app A)) :=
        DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app A hj
      exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
        (asIso ((DerivedCategory.homologyFunctor C j).map
          ((DerivedCategory.TStructure.t.truncGEπ m).app A)))
        (hAQC j)
    · apply hQzero
      exact DerivedCategory.isZero_of_isGE _ m j (by omega)
  have hGELE : ((DerivedCategory.TStructure.t.truncGE m).obj A).IsLE b := by
    rw [DerivedCategory.isLE_iff]
    intro j hj
    have hjm : m ≤ j := le_trans hmb (le_of_lt hj)
    haveI : IsIso ((DerivedCategory.homologyFunctor C j).map
        ((DerivedCategory.TStructure.t.truncGEπ m).app A)) :=
      DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app A hjm
    exact (DerivedCategory.isZero_of_isLE A b j hj).of_iso
      (asIso ((DerivedCategory.homologyFunctor C j).map
        ((DerivedCategory.TStructure.t.truncGEπ m).app A))).symm
  have hGE : IsIso (α.app ((DerivedCategory.TStructure.t.truncGE m).obj A)) := by
    have hmcast : m + ((b - m).toNat : ℤ) = b := by omega
    have hGELEnat : ((DerivedCategory.TStructure.t.truncGE m).obj A).IsLE
        (m + ((b - m).toNat : ℤ)) := by
      rw [hmcast]
      exact hGELE
    exact dmBaseChangeBoundedInduction (Q := Q) hQzero α hOne (b - m).toNat m
      ((DerivedCategory.TStructure.t.truncGE m).obj A) inferInstance hGELEnat hQR
  -- The mapped triangles are distinguished, and their first terms are bounded above.
  let T := (DerivedCategory.TStructure.t.triangleLTGE m).obj A
  have hT : T ∈ distTriang (DerivedCategory C) :=
    DerivedCategory.TStructure.t.triangleLTGE_distinguished m A
  let TF := F.mapTriangle.obj T
  let TG := G.mapTriangle.obj T
  have hTF : TF ∈ distTriang (DerivedCategory E) := F.map_distinguished T hT
  have hTG : TG ∈ distTriang (DerivedCategory E) := G.map_distinguished T hT
  have hFLE : TF.obj₁.IsLE (m - 1 + dF) := by
    change (F.obj ((DerivedCategory.TStructure.t.truncLT m).obj A)).IsLE (m - 1 + dF)
    exact hF _ (m - 1) hQL inferInstance
  have hGLE : TG.obj₁.IsLE (m - 1 + dG) := by
    change (G.obj ((DerivedCategory.TStructure.t.truncLT m).obj A)).IsLE (m - 1 + dG)
    exact hG _ (m - 1) hQL inferInstance
  have hFπ : IsIso ((DerivedCategory.homologyFunctor E i).map
      (F.map ((DerivedCategory.TStructure.t.truncGEπ m).app A))) := by
    have h := Stacks.DerivedCategory.isIso_homologyMap_mor₂_of_isLE₁ TF hTF i
      (m - 1 + dF) hFLE hFlt
    exact h
  have hGπ : IsIso ((DerivedCategory.homologyFunctor E i).map
      (G.map ((DerivedCategory.TStructure.t.truncGEπ m).app A))) := by
    have h := Stacks.DerivedCategory.isIso_homologyMap_mor₂_of_isLE₁ TG hTG i
      (m - 1 + dG) hGLE hGlt
    exact h
  have hnat := α.naturality ((DerivedCategory.TStructure.t.truncGEπ m).app A)
  have hnatH := congrArg (fun f => (DerivedCategory.homologyFunctor E i).map f) hnat
  simp only [Functor.map_comp] at hnatH
  haveI : IsIso (α.app ((DerivedCategory.TStructure.t.truncGE m).obj A)) := hGE
  haveI : IsIso ((DerivedCategory.homologyFunctor E i).map
      (α.app ((DerivedCategory.TStructure.t.truncGE m).obj A))) :=
    Functor.map_isIso _ _
  have hcomp : IsIso ((DerivedCategory.homologyFunctor E i).map
      (F.map ((DerivedCategory.TStructure.t.truncGEπ m).app A)) ≫
      (DerivedCategory.homologyFunctor E i).map
        (α.app ((DerivedCategory.TStructure.t.truncGE m).obj A))) :=
    inferInstance
  exact IsIso.of_isIso_fac_right (f := (DerivedCategory.homologyFunctor E i).map
      (G.map ((DerivedCategory.TStructure.t.truncGEπ m).app A))) (g :=
      (DerivedCategory.homologyFunctor E i).map (α.app A)) (h :=
      (DerivedCategory.homologyFunctor E i).map
        (F.map ((DerivedCategory.TStructure.t.truncGEπ m).app A)) ≫
      (DerivedCategory.homologyFunctor E i).map
        (α.app ((DerivedCategory.TStructure.t.truncGE m).obj A)))
    hnatH.symm

/-- For one ringed-topos morphism `φ`, the total left derived pullback and the
unbounded total direct image carry shift-commuting and triangulated structures,
unpacked from `ringedToposTotalLeftPullback_structures` and
`unboundedTotalDirectImage_isTriangulated` together with
`unboundedTotalDirectImageCommShift`. -/
private theorem dmBaseChangeTriangulatedPair
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))] :
    ∃ c : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R S φ).CommShift ℤ,
    ∃ d : (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ).CommShift ℤ,
      letI := c
      letI := d
      (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R S φ).IsTriangulated ∧
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ).IsTriangulated := by
  obtain ⟨⟨c0, t0⟩, -, -⟩ :=
    CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures R S φ
  obtain ⟨hAdd, hDer, t1⟩ :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage_isTriangulated φ
  letI := hAdd
  refine ⟨c0, unboundedTotalDirectImageCommShift φ, ?_, ?_⟩
  · letI : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R S φ).CommShift ℤ := c0
    exact ⟨fun T hT => t0.map_distinguished T hT⟩
  · letI : (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ).CommShift ℤ :=
      unboundedTotalDirectImageCommShift φ
    exact ⟨fun T hT => t1.map_distinguished T hT⟩

/-- Bounded form of the flat base-change way-out lemma: if the comparison is invertible
on single quasi-coherent sheaves, it is invertible on a complex of finite amplitude
(≥ n and ≤ m) with quasi-coherent cohomology. -/
private theorem dmFlatBaseChangeBounded
    {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g))
    (hSingle :
      ∀ (n : ℤ) (M : SheafOfModules.{u + 1} (O(X))), M.IsQuasicoherent →
        IsIso ((dmDerivedBaseChangeComparison f g hX hS hT hP).app
          ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj M)))
    (A : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(X))))
    (n m : ℤ) (hAGE : A.IsGE n) (hALE : A.IsLE m)
    (hAQC : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj A).IsQuasicoherent) :
    IsIso ((dmDerivedBaseChangeComparison f g hX hS hT hP).app A) := by
  -- Shift and triangulated structures of the four constituent functors, from the
  -- abstract pair lemma applied to the four induced ringed-topos morphisms.
  obtain ⟨-, df, -, tf⟩ := dmBaseChangeTriangulatedPair
    (inducedEtaleRingedToposMorphism f hS hX)
  obtain ⟨cg, -, tg, -⟩ := dmBaseChangeTriangulatedPair
    (inducedEtaleRingedToposMorphism g hS hT)
  obtain ⟨cp, -, tp, -⟩ := dmBaseChangeTriangulatedPair
    (inducedEtaleRingedToposMorphism
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) hX hP)
  obtain ⟨-, dq, -, tq⟩ := dmBaseChangeTriangulatedPair
    (inducedEtaleRingedToposMorphism
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) hT hP)
  letI : (dmStackDerivedPullback g hS hT).CommShift ℤ := cg
  letI : (dmStackDerivedPullback g hS hT).IsTriangulated := tg
  letI : (dmStackDerivedPullback (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g)
      hX hP).CommShift ℤ := cp
  letI : (dmStackDerivedPullback (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g)
      hX hP).IsTriangulated := tp
  letI := df
  letI := tf
  letI := dq
  letI := tq
  -- Quasi-coherence is closed under isomorphisms and holds on zero objects.
  haveI : (SheafOfModules.isQuasicoherent (O(X))).IsClosedUnderIsomorphisms :=
    inferInstance
  haveI : CategoryTheory.Limits.HasBinaryProducts
      (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts X hX
  have hQdata : ∀ Y : SheafOfModules.{u + 1} (O(X)), CategoryTheory.Limits.IsZero Y →
      Nonempty (SheafOfModules.QuasicoherentData.{u + 1, u + 1, u + 1, u + 1} Y) :=
    fun Y hY => (Stacks.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_of_isZero
      hY).nonempty_quasicoherentData
  have hQzero : ∀ Y : SheafOfModules.{u + 1} (O(X)), CategoryTheory.Limits.IsZero Y →
      SheafOfModules.isQuasicoherent (O(X)) Y :=
    fun Y hY => (hQdata Y hY).some.isQuasicoherent
  -- The single-degree hypothesis, from the concentrated-cohomology lemma.
  have hOne : ∀ (A' : DerivedCategory (SheafOfModules.{u + 1} (O(X)))) (n' : ℤ),
      A'.IsGE n' → A'.IsLE n' →
      (∀ i : ℤ, SheafOfModules.isQuasicoherent (O(X))
        ((DerivedCategory.homologyFunctor _ i).obj A')) →
      IsIso ((dmDerivedBaseChangeComparison f g hX hS hT hP).app A') :=
    fun A' n' hGE hLE hQ =>
      dmFlatBaseChangeSingleCohomology f g hX hS hT hP hSingle A' n' hGE hLE hQ
  -- Enlarge the upper bound to `n + (m - n).toNat`.
  have hm : m ≤ n + ((m - n).toNat : ℤ) := by omega
  haveI : A.IsLE m := hALE
  have hLE' : A.IsLE (n + ((m - n).toNat : ℤ)) :=
    DerivedCategory.TStructure.t.isLE_of_le A m _ hm
  exact dmBaseChangeBoundedInduction (Q := SheafOfModules.isQuasicoherent (O(X)))
    hQzero (dmDerivedBaseChangeComparison f g hX hS hT hP) hOne
    (m - n).toNat n A hAGE hLE' hAQC

/-- A way-out argument extends flat base change from single quasi-coherent sheaves to
bounded-above complexes with quasi-coherent cohomology. -/
@[blueprint "dm_flat_base_change_from_singles"]
theorem dmFlatBaseChangeFromSingles
    {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g))
    (hfProper : IsProperStack f)
    (hfScheme : ∀ (V : Scheme.{u}) (v : StackInGroupoids.Hom (schemeStack V) S),
      ∃ (R : SpaceRep f v), R.space.IsRepresentable)
    (hgFlat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g)
    (hfFlat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) f)
    (hfFP : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (hXCompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology X))
    (hSCompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology S))
    (hTCompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology T))
    (hPCompact : @CompactSpace _
      (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack f g)))
    (hXDiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (hSDiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (hTDiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal T)
    (hPDiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal
      (twoFibreProductStack f g))
    (hqProper : IsProperStack (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g))
    (hqFlat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g))
    (hqFP : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g))
    (hqScheme : ∀ (V : Scheme.{u}) (v : StackInGroupoids.Hom (schemeStack V) T),
      ∃ (R : SpaceRep (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) v), R.space.IsRepresentable)
    (hSingle :
      ∀ (n : ℤ) (M : SheafOfModules.{u + 1} (O(X))), M.IsQuasicoherent →
        IsIso ((dmDerivedBaseChangeComparison f g hX hS hT hP).app
          ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj M)))
    (A : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(X))))
    (hAUpper : DerivedCategory.TStructure.t.minus A)
    (hAQC : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj A).IsQuasicoherent) :
    IsIso ((dmDerivedBaseChangeComparison f g hX hS hT hP).app A) := by
  let P := twoFibreProductStack f g
  let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
  let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  -- Structures of the four constituent functors.
  obtain ⟨cg, -, tg, -⟩ := dmBaseChangeTriangulatedPair
    (inducedEtaleRingedToposMorphism g hS hT)
  obtain ⟨cp, -, tp, -⟩ := dmBaseChangeTriangulatedPair
    (inducedEtaleRingedToposMorphism p hX hP)
  obtain ⟨-, df, -, tf⟩ := dmBaseChangeTriangulatedPair
    (inducedEtaleRingedToposMorphism f hS hX)
  obtain ⟨-, dq, -, tq⟩ := dmBaseChangeTriangulatedPair
    (inducedEtaleRingedToposMorphism q hT hP)
  let Rf := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage
    (inducedEtaleRingedToposMorphism f hS hX)
  let Rq := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage
    (inducedEtaleRingedToposMorphism q hT hP)
  let Lg := dmStackDerivedPullback g hS hT
  let Lp := dmStackDerivedPullback p hX hP
  letI : Rf.CommShift ℤ := df
  letI : Rf.IsTriangulated := tf
  letI : Rq.CommShift ℤ := dq
  letI : Rq.IsTriangulated := tq
  letI : Lg.CommShift ℤ := cg
  letI : Lg.IsTriangulated := tg
  letI : Lp.CommShift ℤ := cp
  letI : Lp.IsTriangulated := tp
  haveI : (Rf ⋙ Lg).IsTriangulated := {
    map_distinguished := fun Tr hTr => by
      have h1 : Lg.mapTriangle.obj (Rf.mapTriangle.obj Tr) ∈
          distTriang (DerivedCategory (SheafOfModules.{u + 1} (O(T)))) :=
        Lg.map_distinguished (Rf.mapTriangle.obj Tr) (Rf.map_distinguished Tr hTr)
      exact CategoryTheory.Pretriangulated.isomorphic_distinguished _
        h1 _ ((Functor.mapTriangleCompIso Rf Lg).app Tr) }
  haveI : (Lp ⋙ Rq).IsTriangulated := {
    map_distinguished := fun Tr hTr => by
      have h1 : Rq.mapTriangle.obj (Lp.mapTriangle.obj Tr) ∈
          distTriang (DerivedCategory (SheafOfModules.{u + 1} (O(T)))) :=
        Rq.map_distinguished (Lp.mapTriangle.obj Tr) (Lp.map_distinguished Tr hTr)
      exact CategoryTheory.Pretriangulated.isomorphic_distinguished _
        h1 _ ((Functor.mapTriangleCompIso Lp Rq).app Tr) }
  -- Pullbacks preserve the t-structure upper bounds.
  have hLgLE : ∀ (n : ℤ) (Y : DerivedCategory (SheafOfModules.{u + 1} (O(S)))),
      Y.IsLE n → (Lg.obj Y).IsLE n := by
    obtain ⟨-, hLE, -⟩ :=
      CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
        (structureSheafCommRing S.toSchPseudofunctor)
        (structureSheafCommRing T.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hS hT)
    exact hLE
  have hLpLE : ∀ (n : ℤ) (Y : DerivedCategory (SheafOfModules.{u + 1} (O(X)))),
      Y.IsLE n → (Lp.obj Y).IsLE n := by
    obtain ⟨-, hLE, -⟩ :=
      CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing P.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p hX hP)
    exact hLE
  -- Compactness gives smooth atlases with quasi-compact source.
  have hXqc : ∃ A' : SmoothAtlas X.toSchPseudofunctor, CompactSpace A'.U := by
    obtain ⟨A', hA'c, -⟩ := dmQuasicompactQuasiseparatedSmoothAtlas X hX hXCompact
    exact ⟨A', hA'c⟩
  have hSqc : ∃ A' : SmoothAtlas S.toSchPseudofunctor, CompactSpace A'.U := by
    obtain ⟨A', hA'c, -⟩ := dmQuasicompactQuasiseparatedSmoothAtlas S hS hSCompact
    exact ⟨A', hA'c⟩
  have hTqc : ∃ A' : SmoothAtlas T.toSchPseudofunctor, CompactSpace A'.U := by
    obtain ⟨A', hA'c, -⟩ := dmQuasicompactQuasiseparatedSmoothAtlas T hT hTCompact
    exact ⟨A', hA'c⟩
  have hPqc : ∃ A' : SmoothAtlas P.toSchPseudofunctor, CompactSpace A'.U := by
    obtain ⟨A', hA'c, -⟩ := dmQuasicompactQuasiseparatedSmoothAtlas P hP hPCompact
    exact ⟨A', hA'c⟩
  -- Representability of the base changes by schemes gives Yoneda isomorphisms.
  have hfScheme' : ∀ (V : Scheme.{u})
      (v : (schemeStack V).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor),
      ∃ (R : SpaceRep f v) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U) := by
    intro V v
    obtain ⟨R, hR⟩ := hfScheme V v
    obtain ⟨U, ⟨r⟩⟩ := hR.has_representation
    exact ⟨R, U, ⟨(Functor.representableByEquiv r).symm⟩⟩
  have hqScheme' : ∀ (V : Scheme.{u})
      (v : (schemeStack V).toSchPseudofunctor.StrongTrans T.toSchPseudofunctor),
      ∃ (R : SpaceRep q v) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U) := by
    intro V v
    obtain ⟨R, hR⟩ := hqScheme V v
    obtain ⟨U, ⟨r⟩⟩ := hR.has_representation
    exact ⟨R, U, ⟨(Functor.representableByEquiv r).symm⟩⟩
  -- Uniform upper bounds for the two direct images.
  obtain ⟨df0, -, hbound_f⟩ := dmProperDirectImageUpperBoundSmallEtale
    hX hS hXqc hSqc hXDiagonal hSDiagonal f hfProper hfFlat hfFP hfScheme'
  obtain ⟨dq0, -, hbound_q⟩ := dmProperDirectImageUpperBoundSmallEtale
    hP hT hPqc hTqc hPDiagonal hTDiagonal q hqProper hqFlat hqFP hqScheme'
  -- Upper bounds for the two composite functors.
  have hFbound : ∀ (A' : DerivedCategory (SheafOfModules.{u + 1} (O(X)))) (n : ℤ),
      (∀ i : ℤ, SheafOfModules.isQuasicoherent (O(X))
        ((DerivedCategory.homologyFunctor _ i).obj A')) →
      A'.IsLE n → ((Rf ⋙ Lg).obj A').IsLE (n + df0) := by
    intro A' n hA'Q hA'LE
    have hR : (Rf.obj A').IsLE (n + df0) := hbound_f n A' hA'Q hA'LE
    exact hLgLE (n + df0) (Rf.obj A') hR
  have hGbound : ∀ (A' : DerivedCategory (SheafOfModules.{u + 1} (O(X)))) (n : ℤ),
      (∀ i : ℤ, SheafOfModules.isQuasicoherent (O(X))
        ((DerivedCategory.homologyFunctor _ i).obj A')) →
      A'.IsLE n → ((Lp ⋙ Rq).obj A').IsLE (n + dq0) := by
    intro A' n hA'Q hA'LE
    have hLpQ : ∀ i : ℤ, SheafOfModules.isQuasicoherent (O(P))
        ((DerivedCategory.homologyFunctor _ i).obj (Lp.obj A')) :=
      dmFlatPullbackFstPreservesQcoh f g hX hS hT hP hgFlat A' hA'Q
    have hLpA' : (Lp.obj A').IsLE n := hLpLE n A' hA'LE
    exact hbound_q n (Lp.obj A') hLpQ hLpA'
  -- Quasi-coherence is closed under isomorphisms and holds on zero objects.
  haveI : (SheafOfModules.isQuasicoherent (O(X))).IsClosedUnderIsomorphisms :=
    inferInstance
  haveI : CategoryTheory.Limits.HasBinaryProducts
      (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts X hX
  have hQzero : ∀ Y : SheafOfModules.{u + 1} (O(X)), CategoryTheory.Limits.IsZero Y →
      SheafOfModules.isQuasicoherent (O(X)) Y :=
    fun Y hY => (Stacks.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_of_isZero
      hY).nonempty_quasicoherentData.some.isQuasicoherent
  have hOne : ∀ (A' : DerivedCategory (SheafOfModules.{u + 1} (O(X)))) (n : ℤ),
      A'.IsGE n → A'.IsLE n →
      (∀ i : ℤ, SheafOfModules.isQuasicoherent (O(X))
        ((DerivedCategory.homologyFunctor _ i).obj A')) →
      IsIso ((dmDerivedBaseChangeComparison f g hX hS hT hP).app A') :=
    fun A' n hGE hLE hQ =>
      dmFlatBaseChangeSingleCohomology f g hX hS hT hP hSingle A' n hGE hLE hQ
  exact dmBaseChangeBoundedAboveWayOut (Q := SheafOfModules.isQuasicoherent (O(X)))
    hQzero (dmDerivedBaseChangeComparison f g hX hS hT hP) df0 dq0
    hFbound hGbound hOne A hAUpper hAQC

end HodgeAtoms.Stack
