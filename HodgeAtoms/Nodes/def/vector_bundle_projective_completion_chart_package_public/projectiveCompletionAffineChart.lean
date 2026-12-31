module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.invertible_hom_iso_locus
import Mathlib.CategoryTheory.Sites.Subsheaf
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_subfunctor_open
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.cartesian_scheme_sections_descent.api
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_is_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_is_stack
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.helpers_2
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section ProjectiveCompletionData

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
  {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
  (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)












/-- The transition isomorphism of `E ⊕ 𝒪_X` along `f : x' ⟶ x`, followed by the projection to
`𝒪`, is the pullback of the projection followed by the transition isomorphism of `𝒪`. -/
private theorem projectiveCompletionBundle_trans_snd
    {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x) :
    (stackFiniteLocallyFree_trans (projectiveCompletionBundle X E) f).hom ≫
        (biprod.snd : (projectiveCompletionBundle X E).pullback x' ⟶
          (stackFiniteLocallyFree_unit X.X).pullback x') =
      (FiniteLocallyFreeSheaf.pullback f.base).map
          (biprod.snd : (projectiveCompletionBundle X E).pullback x ⟶
            (stackFiniteLocallyFree_unit X.X).pullback x) ≫
        (finiteLocallyFree_trivialPullbackIso f.base).hom := by
  have hF : stackFiniteLocallyFree_trans (projectiveCompletionBundle X E) f =
      finiteLocallyFree_pullbackBiprodIso f.base (E.pullback x)
          ((stackFiniteLocallyFree_unit X.X).pullback x) ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans E f)
          (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f) :=
    stackFiniteLocallyFree_trans_ofTrans _ _ _ _ f
  have hU : stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit X.X) f =
      finiteLocallyFree_trivialPullbackIso f.base :=
    stackFiniteLocallyFree_trans_ofTrans _ (fun f => finiteLocallyFree_trivialPullbackIso f.base)
      (fun y => finiteLocallyFree_trivialPullbackIso_id y.base)
      (fun f g => finiteLocallyFree_trivialPullbackIso_comp f.base g.base) f
  rw [hF]
  simp only [finiteLocallyFree_pullbackBiprodIso, Iso.trans_hom, Functor.mapBiprod_hom,
    biprod.mapIso_hom]
  have key : ∀ {C : Type (u + 1)} [Category.{u} C] [HasZeroMorphisms C] {P A B A' B' : C}
      [HasBinaryBiproduct A B] [HasBinaryBiproduct A' B'] (a : P ⟶ A) (b : P ⟶ B)
      (g₁ : A ⟶ A') (g₂ : B ⟶ B'), (biprod.lift a b ≫ biprod.map g₁ g₂) ≫ biprod.snd = b ≫ g₂ := by
    intros; simp
  refine (key _ _ _ _).trans ?_
  rw [hU]
  rfl

/-- Moving `eqToHom` factors across a commutative square. -/
private theorem eqToHom_comp_square {C : Type*} [Category C] {A A' B B' W Z : C}
    (e : A' = A) (e₂ : B' = B) (T : A' ⟶ W) (s : W ⟶ Z) (M : A ⟶ B) (R : B' ⟶ Z)
    (h : T ≫ s = (eqToHom e ≫ M ≫ eqToHom e₂.symm) ≫ R) :
    (eqToHom e.symm ≫ T) ≫ s = M ≫ eqToHom e₂.symm ≫ R := by
  subst e
  subst e₂
  simpa using h

/-- Transport of `IsIso` along a square whose horizontal sides are isomorphisms. -/
private theorem isIso_of_isIso_map_comp_iso {C D : Type*} [Category C] [Category D] {A B : C}
    {A' B' : D} (a : A ⟶ B) (a' : A' ⟶ B') (F : C ⥤ D) (eL : F.obj A ≅ A') (eO : F.obj B ≅ B')
    (h : F.map a ≫ eO.hom = eL.hom ≫ a') (ha : IsIso a) : IsIso a' := by
  have h' : a' = eL.inv ≫ F.map a ≫ eO.hom := by rw [h]; simp
  rw [h']
  infer_instance

/-- The converse transport: if the far side is an isomorphism, so is `F.map a`. -/
private theorem isIso_map_of_isIso_comp_iso {C D : Type*} [Category C] [Category D] {A B : C}
    {A' B' : D} (a : A ⟶ B) (a' : A' ⟶ B') (F : C ⥤ D) (eL : F.obj A ≅ A') (eO : F.obj B ≅ B')
    (h : F.map a ≫ eO.hom = eL.hom ≫ a') (ha : IsIso a') : IsIso (F.map a) := by
  have h' : F.map a = eL.hom ≫ a' ≫ eO.inv := by rw [← reassoc_of% h]; simp
  rw [h']
  infer_instance

/-- If `F.map a` is an isomorphism and `F.map a` is isomorphic to `a'`, then `a'` is one. -/
private theorem isIso_of_isIso_map_comp_iso' {C D : Type*} [Category C] [Category D] {A B : C}
    {A' B' : D} (a : A ⟶ B) (a' : A' ⟶ B') (F : C ⥤ D) (eL : F.obj A ≅ A') (eO : F.obj B ≅ B')
    (h : F.map a ≫ eO.hom = eL.hom ≫ a') (ha : IsIso (F.map a)) : IsIso a' := by
  have h' : a' = eL.inv ≫ F.map a ≫ eO.hom := by rw [h]; simp
  rw [h']
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The last coordinate of the tautological inclusion commutes with arbitrary
base change of projective-bundle test points. -/
theorem projectiveCompletionCoordAAtPoint_baseChange
    {y' y : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    ∃ (eL : (Scheme.Modules.pullback f.base).obj
          ((projectiveCompletionTaut X hX E hE).line.pullback y).obj ≅
          ((projectiveCompletionTaut X hX E hE).line.pullback y').obj)
      (eO : (Scheme.Modules.pullback f.base).obj
          ((InvertibleSheaf.toFiniteLocallyFree y.base).obj (InvertibleSheaf.trivial y.base)).obj ≅
          ((InvertibleSheaf.toFiniteLocallyFree y'.base).obj (InvertibleSheaf.trivial y'.base)).obj),
      (Scheme.Modules.pullback f.base).map (projectiveCompletionCoordAAtPoint X hX E hE y) ≫ eO.hom =
        eL.hom ≫ projectiveCompletionCoordAAtPoint X hX E hE y' := by
  let F := projectiveCompletionBundle X E
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF
  let P := Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX F_et hF_et).left
  have htaut :
      ∃ (eL : (Scheme.Modules.pullback f.base).obj
          ((projectiveCompletionTaut X hX E hE).line.pullback y).obj ≅
          ((projectiveCompletionTaut X hX E hE).line.pullback y').obj),
        (Scheme.Modules.pullback f.base).map (tautologicalInclAtPoint X hX F hF y) ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (F.pullback (P.obj y))).symm ≫
          (stackFiniteLocallyFree_trans F (P.map f)).hom.hom =
        eL.hom ≫ tautologicalInclAtPoint X hX F hF y' := by
    let Taut := tautologicalLineObj X hX F_et hF_et y
    let eL : (Scheme.Modules.pullback f.base).obj Taut.obj ≅
        (tautologicalLineObj X hX F_et hF_et y').obj :=
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut)).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
          (tautologicalLineTrans X hX F_et hF_et f)
    refine ⟨eL, ?_⟩
    have hb := tautologicalInclAtPoint_baseChange X hX F hF f
    dsimp only at hb
    have key {C : Type (u + 1)} [Category.{u} C] {A B D Q : C}
        (e : A ≅ B) (u : B ⟶ D) (v : D ⟶ Q) (w : A ⟶ Q)
        (h : u ≫ v = e.inv ≫ w) : w = (e.hom ≫ u) ≫ v := by
      rw [Category.assoc, h, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact key (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut)).symm
      (tautologicalLineTrans X hX F_et hF_et f).hom.hom
      (tautologicalInclAtPoint X hX F hF y') _ hb
  have hsnd :
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (F.pullback (P.obj y))).symm ≫
        (stackFiniteLocallyFree_trans F (P.map f)).hom.hom) ≫
        (biprod.snd : F.pullback (P.obj y') ⟶ (stackFiniteLocallyFree_unit X.X).pullback (P.obj y')).hom =
      (Scheme.Modules.pullback f.base).map
        (biprod.snd : F.pullback (P.obj y) ⟶ (stackFiniteLocallyFree_unit X.X).pullback (P.obj y)).hom ≫
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            ((stackFiniteLocallyFree_unit X.X).pullback (P.obj y))).symm ≫
          (finiteLocallyFree_trivialPullbackIso f.base).hom.hom) := by
    have h : (stackFiniteLocallyFree_trans F (P.map f)).hom.hom ≫
        (biprod.snd : F.pullback (P.obj y') ⟶ (stackFiniteLocallyFree_unit X.X).pullback (P.obj y')).hom =
        ((FiniteLocallyFreeSheaf.pullback f.base).map
          (biprod.snd : F.pullback (P.obj y) ⟶ (stackFiniteLocallyFree_unit X.X).pullback (P.obj y))).hom ≫
          (finiteLocallyFree_trivialPullbackIso f.base).hom.hom :=
      congrArg (fun φ => φ.hom) (projectiveCompletionBundle_trans_snd X E (P.map f))
    have hmap := FiniteLocallyFreeSheaf.pullback_map_hom f.base
      (biprod.snd : F.pullback (P.obj y) ⟶ (stackFiniteLocallyFree_unit X.X).pullback (P.obj y))
    rw [hmap] at h
    exact eqToHom_comp_square _
      (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
        ((stackFiniteLocallyFree_unit X.X).pullback (P.obj y))) _ _ _ _ h
  obtain ⟨eL, htaut⟩ := htaut
  let eO : (Scheme.Modules.pullback f.base).obj
      ((InvertibleSheaf.toFiniteLocallyFree y.base).obj (InvertibleSheaf.trivial y.base)).obj ≅
      ((InvertibleSheaf.toFiniteLocallyFree y'.base).obj (InvertibleSheaf.trivial y'.base)).obj :=
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
      ((stackFiniteLocallyFree_unit X.X).pullback (P.obj y)))).symm ≪≫
    (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
      (finiteLocallyFree_trivialPullbackIso f.base)
  refine ⟨eL, eO, ?_⟩
  change (Scheme.Modules.pullback f.base).map
      (tautologicalInclAtPoint X hX F hF y ≫
        (biprod.snd : F.pullback (P.obj y) ⟶ (stackFiniteLocallyFree_unit X.X).pullback (P.obj y)).hom) ≫
      eO.hom =
    eL.hom ≫ tautologicalInclAtPoint X hX F hF y' ≫
      (biprod.snd : F.pullback (P.obj y') ⟶ (stackFiniteLocallyFree_unit X.X).pullback (P.obj y')).hom
  erw [Functor.map_comp, Category.assoc]
  have heO : eO.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
        ((stackFiniteLocallyFree_unit X.X).pullback (P.obj y))).symm ≫
      (finiteLocallyFree_trivialPullbackIso f.base).hom.hom := rfl
  rw [heO]
  erw [← hsnd]
  have h2 := htaut =≫ (biprod.snd : F.pullback (P.obj y') ⟶
    (stackFiniteLocallyFree_unit X.X).pullback (P.obj y')).hom
  exact h2

private theorem projectiveCompletionCoordAAtPoint_naturality
    {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x)
    (s : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x)) :
    let F := projectiveCompletionBundle X E
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF
    let s' := (stackProjectiveBundleSections hX F_et hF_et).map f.op s
    let y := projectiveCompletionPointOfSection X hX E hE x s
    let y' := projectiveCompletionPointOfSection X hX E hE x' s'
    ∃ (eL : (Scheme.Modules.pullback f.base).obj
          ((projectiveCompletionTaut X hX E hE).line.pullback y).obj ≅
          ((projectiveCompletionTaut X hX E hE).line.pullback y').obj)
      (eO : (Scheme.Modules.pullback f.base).obj
          ((InvertibleSheaf.toFiniteLocallyFree y.base).obj (InvertibleSheaf.trivial y.base)).obj ≅
          ((InvertibleSheaf.toFiniteLocallyFree y'.base).obj (InvertibleSheaf.trivial y'.base)).obj),
      (Scheme.Modules.pullback f.base).map (projectiveCompletionCoordAAtPoint X hX E hE y) ≫ eO.hom =
        eL.hom ≫ projectiveCompletionCoordAAtPoint X hX E hE y' := by
  intro F F_et hF hF_et s' y y'
  -- Step 1: Naturality of `tautologicalInclAtPoint` along `f`
  have htaut :
      ∃ (eL : (Scheme.Modules.pullback f.base).obj
          ((projectiveCompletionTaut X hX E hE).line.pullback y).obj ≅
          ((projectiveCompletionTaut X hX E hE).line.pullback y').obj),
        (Scheme.Modules.pullback f.base).map (tautologicalInclAtPoint X hX F hF y) ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (F.pullback x)).symm ≫
          (stackFiniteLocallyFree_trans F f).hom.hom =
        eL.hom ≫ tautologicalInclAtPoint X hX F hF y' :=
    projectiveCompletionTautInclAtPoint_naturality X hX E hE f s
  -- Step 2: Compatibility of `stackFiniteLocallyFree_trans F f` with `biprod.snd`
  have hsnd :
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (F.pullback x)).symm ≫
        (stackFiniteLocallyFree_trans F f).hom.hom) ≫
        (biprod.snd : F.pullback x' ⟶ (stackFiniteLocallyFree_unit X.X).pullback x').hom =
      (Scheme.Modules.pullback f.base).map
        (biprod.snd : F.pullback x ⟶ (stackFiniteLocallyFree_unit X.X).pullback x).hom ≫
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            ((stackFiniteLocallyFree_unit X.X).pullback x)).symm ≫
          (finiteLocallyFree_trivialPullbackIso f.base).hom.hom) := by
    have h : (stackFiniteLocallyFree_trans F f).hom.hom ≫
        (biprod.snd : F.pullback x' ⟶ (stackFiniteLocallyFree_unit X.X).pullback x').hom =
        ((FiniteLocallyFreeSheaf.pullback f.base).map
          (biprod.snd : F.pullback x ⟶ (stackFiniteLocallyFree_unit X.X).pullback x)).hom ≫
          (finiteLocallyFree_trivialPullbackIso f.base).hom.hom :=
      congrArg (fun φ => φ.hom) (projectiveCompletionBundle_trans_snd X E f)
    rw [FiniteLocallyFreeSheaf.pullback_map_hom] at h
    exact eqToHom_comp_square _
      (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
        ((stackFiniteLocallyFree_unit X.X).pullback x)) _ _ _ _ h
  obtain ⟨eL, htaut⟩ := htaut
  let eO : (Scheme.Modules.pullback f.base).obj
      ((InvertibleSheaf.toFiniteLocallyFree y.base).obj (InvertibleSheaf.trivial y.base)).obj ≅
      ((InvertibleSheaf.toFiniteLocallyFree y'.base).obj (InvertibleSheaf.trivial y'.base)).obj :=
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
      ((stackFiniteLocallyFree_unit X.X).pullback x))).symm ≪≫
    (Scheme.Modules.isFiniteLocallyFree y'.base).ι.mapIso
      (finiteLocallyFree_trivialPullbackIso f.base)
  refine ⟨eL, eO, ?_⟩
  change (Scheme.Modules.pullback f.base).map
      (tautologicalInclAtPoint X hX F hF y ≫
        (biprod.snd : F.pullback x ⟶ (stackFiniteLocallyFree_unit X.X).pullback x).hom) ≫
      eO.hom =
    eL.hom ≫ tautologicalInclAtPoint X hX F hF y' ≫
      (biprod.snd : F.pullback x' ⟶ (stackFiniteLocallyFree_unit X.X).pullback x').hom
  erw [Functor.map_comp, Category.assoc]
  have heO : eO.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
        ((stackFiniteLocallyFree_unit X.X).pullback x)).symm ≫
      (finiteLocallyFree_trivialPullbackIso f.base).hom.hom := rfl
  rw [heO]
  erw [← hsnd]
  have h2 := htaut =≫ (biprod.snd : F.pullback x' ⟶ (stackFiniteLocallyFree_unit X.X).pullback x').hom
  exact h2

theorem projectiveCompletionInAffineChart_pullback
    {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x)
    (s : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x))
    (hs : projectiveCompletionInAffineChart X hX E hE x s) :
    projectiveCompletionInAffineChart X hX E hE x'
      ((stackProjectiveBundleSections hX
        (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
        (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
          (stackFiniteLocallyFree_biprod_unit_rank E hE))).map f.op s) := by
  obtain ⟨eL, eO, hcomm⟩ := projectiveCompletionCoordAAtPoint_naturality X hX E hE f s
  exact isIso_of_isIso_map_comp_iso _ _ _ eL eO hcomm hs

/-- The subpresheaf of `stackProjectiveBundleSections` cutting out the standard affine chart
`U ⊆ P` where `a : L ⟶ 𝒪_P` is an isomorphism. -/
def projectiveCompletionAffineChartSections :
    Subfunctor (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))) :=
  (Subfunctor.mk
    (F := stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE)))
    (fun x => { s | projectiveCompletionInAffineChart X hX E hE x.unop s })
    (fun f _ hs => projectiveCompletionInAffineChart_pullback X hX E hE f.unop _ hs))

theorem projectiveCompletionAffineChartSections_isSheaf :
    Presieve.IsSheaf
      ((Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).inducedTopology
        Scheme.fppfTopology.{u})
      (projectiveCompletionAffineChartSections X hX E hE).toFunctor := by
  let F := projectiveCompletionBundle X E
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF
  have hSec : Presieve.IsSheaf
      ((Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).inducedTopology
        Scheme.fppfTopology.{u})
      (stackProjectiveBundleSections hX F_et hF_et) :=
    cartesianSchemeSections_isSheaf (projectiveBundleTestFun hX F_et hF_et)
      (projectiveBundleTestπ hX F_et hF_et)
      (fun a => projectiveBundleTestMap_isPullback hX F_et hF_et a)
  rw [(projectiveCompletionAffineChartSections X hX E hE).isSheaf_iff hSec]
  intro x_op s hs_cov
  let x := x_op.unop
  let y := projectiveCompletionPointOfSection X hX E hE x s
  let a_y := projectiveCompletionCoordAAtPoint X hX E hE y
  -- From `hs_cov`, for every point `t : x.base`, there is `f : x' ⟶ x` with `t ∈ Set.range f.base`
  -- and `IsIso ((Scheme.Modules.pullback f.base).map a_y)`.
  have hloc : ∀ t : x.base, ∃ (T' : Scheme.{u}) (g : T' ⟶ x.base),
      t ∈ Set.range g ∧ IsIso ((Scheme.Modules.pullback g).map a_y) := by
    intro t
    have hcov_base :
        ((projectiveCompletionAffineChartSections X hX E hE).sieveOfSection s).functorPushforward
          (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor) ∈
        Scheme.fppfTopology.{u} x.base :=
      (CoverPreserving.of_isContinuous (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor)
        _ Scheme.fppfTopology.{u}).cover_preserve hs_cov
    obtain ⟨Y, g, hg, ht⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hcov_base t
    rcases hg with ⟨x', f, k, hf, rfl⟩
    have hf_iso : projectiveCompletionInAffineChart X hX E hE x'
        ((stackProjectiveBundleSections hX F_et hF_et).map f.op s) := hf
    obtain ⟨eL, eO, hcomm⟩ := projectiveCompletionCoordAAtPoint_naturality X hX E hE f s
    have hpb : IsIso ((Scheme.Modules.pullback f.base).map a_y) :=
      isIso_map_of_isIso_comp_iso _ _ _ eL eO hcomm hf_iso
    obtain ⟨z, hz⟩ := ht
    exact ⟨x'.base, f.base, ⟨k z, by rw [← hz]; rfl⟩, hpb⟩
  -- Now `a_y : L_y ⟶ 𝒪_{x.base}` is a morphism between invertible sheaves whose pullback along
  -- a jointly surjective family of scheme morphisms is an isomorphism; hence `a_y` is an iso.
  change IsIso a_y
  have hinv : SheafOfModules.isInvertible x.base
      ((projectiveCompletionTaut X hX E hE).line.pullback y).obj := by
    change SheafOfModules.isInvertible _ (tautologicalLineObj X hX F_et hF_et y).obj
    unfold tautologicalLineObj
    erw [FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact ((InvertibleSheaf.pullback _).obj (schemeTautologicalLine _)).property
  let Lp : InvertibleSheaf x.base :=
    ⟨((projectiveCompletionTaut X hX E hE).line.pullback y).obj, hinv⟩
  obtain ⟨W, hW⟩ := invertibleSheaf_hom_to_trivial_isoLocus Lp a_y
  have hall : ∀ t : x.base, t ∈ (W : Set x.base) := fun t => by
    obtain ⟨T', g, ht, hg⟩ := hloc t
    exact (hW g).1 hg ht
  have h1 : IsIso ((Scheme.Modules.pullback (𝟙 x.base)).map a_y) :=
    (hW (𝟙 x.base)).2 (fun t _ => hall t)
  exact isIso_of_isIso_map_comp_iso' a_y a_y _ ((Scheme.Modules.pullbackId x.base).app _)
    ((Scheme.Modules.pullbackId x.base).app _)
    ((Scheme.Modules.pullbackId x.base).hom.naturality a_y) h1

/-- The standard affine chart `U ⊆ P_X(E ⊕ 𝒪_X)` where `a : L ⟶ 𝒪_P` is an isomorphism. -/
def projectiveCompletionAffineChart : StackOver S := by
  let K := Scheme.fppfTopology.{u}
  let SecU := (projectiveCompletionAffineChartSections X hX E hE).toFunctor
  let PU := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} SecU
  have hP := totalStack_isStack K X.X.toSchPseudofunctor PU X.X.isGroupoid
    (fun x => isGroupoid SecU x) X.X.isStack
    (presheafPseudofunctor_isStack _ SecU (projectiveCompletionAffineChartSections_isSheaf X hX E hE))
  let UStack : StackInGroupoids.{u} := ⟨totalStack PU, hP.1, hP.2⟩
  exact ⟨UStack, (totalStackProj PU).vcomp X.toBase⟩

/-- The natural inclusion of the affine-chart section subpresheaf into all projective-bundle
sections. -/
def projectiveCompletionAffineChartSectionsIncl :
    (projectiveCompletionAffineChartSections X hX E hE).toFunctor ⟶
      stackProjectiveBundleSections hX
        (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
        (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
          (stackFiniteLocallyFree_biprod_unit_rank E hE)) :=
  (projectiveCompletionAffineChartSections X hX E hE).ι

theorem projectiveCompletionAffineChartIncl_toBase :
    (totalStackPresheafMap (projectiveCompletionAffineChartSectionsIncl X hX E hE)).vcomp
        (projectiveCompletionProjPair X hX E hE).1.toBase =
      (projectiveCompletionAffineChart X hX E hE).toBase := by
  rfl

/-- The canonical open immersion `U ⟶ P` of the standard affine chart into `P_X(E ⊕ 𝒪_X)`. -/
def projectiveCompletionAffineChartIncl :
    StackOver.Hom (projectiveCompletionAffineChart X hX E hE)
      (projectiveCompletionProjPair X hX E hE).1 :=
  CategoryTheory.Over.homMk (totalStackPresheafMap (projectiveCompletionAffineChartSectionsIncl X hX E hE))
    (projectiveCompletionAffineChartIncl_toBase X hX E hE)


















theorem projectiveCompletionAffineChartIncl_isOpen :
    representableOpenImmersion
      (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor
      (projectiveCompletionAffineChart X hX E hE).X.toSchPseudofunctor
      (projectiveCompletionAffineChartIncl X hX E hE).left := by
  refine totalStackSubfunctor_representableOpenImmersion X.X.isGroupoid _
    (projectiveCompletionAffineChartSections X hX E hE) (fun x s => ?_)
  let F := projectiveCompletionBundle X E
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1)
    (stackFiniteLocallyFree_biprod_unit_rank E hE)
  let y := projectiveCompletionPointOfSection X hX E hE x s
  let a_y := projectiveCompletionCoordAAtPoint X hX E hE y
  have hinv : SheafOfModules.isInvertible x.base
      ((projectiveCompletionTaut X hX E hE).line.pullback y).obj := by
    change SheafOfModules.isInvertible _ (tautologicalLineObj X hX F_et hF_et y).obj
    unfold tautologicalLineObj
    erw [FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact ((InvertibleSheaf.pullback _).obj (schemeTautologicalLine _)).property
  let Lp : InvertibleSheaf x.base :=
    ⟨((projectiveCompletionTaut X hX E hE).line.pullback y).obj, hinv⟩
  obtain ⟨W, hW⟩ := invertibleSheaf_hom_to_trivial_isoLocus Lp a_y
  refine ⟨W, fun {x'} f => ?_⟩
  obtain ⟨eL, eO, hcomm⟩ := projectiveCompletionCoordAAtPoint_naturality X hX E hE f s
  constructor
  · intro hf
    exact (hW f.base).1 (isIso_map_of_isIso_comp_iso _ _ _ eL eO hcomm hf)
  · intro h
    exact isIso_of_isIso_map_comp_iso' _ _ _ eL eO hcomm ((hW f.base).2 h)









end ProjectiveCompletionData

end HodgeAtoms.Stack
