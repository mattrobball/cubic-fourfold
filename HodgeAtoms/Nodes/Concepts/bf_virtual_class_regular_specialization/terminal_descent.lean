module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_local
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_criterion
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.exists_through
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.closed_substack
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_line_comparison
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.globalTwoTermPresentation.with_dual.api

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fixed_presentation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.point_transport

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.identified_terms

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frame
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frame.api

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_independent

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_independent

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.terminal_descent.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.terminal_frame
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks


/-- A point mapping into an image object up to isomorphism comes from
the source up to an isomorphism over the identity. -/
theorem regularSpecialization_pointFactor {X Y : StackInGroupoids.{0}}
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (y : Y.toSchPseudofunctor.CoGrothendieck) (z x : X.toSchPseudofunctor.CoGrothendieck)
    (u : (Pseudofunctor.CoGrothendieck.map g).obj y ⟶ z) [IsIso u] (φ : x ⟶ z) :
    ∃ (a : Y.toSchPseudofunctor.obj ⟨op x.base⟩)
      (ψ : (⟨x.base, a⟩ : Y.toSchPseudofunctor.CoGrothendieck) ⟶ y)
      (θ : (Pseudofunctor.CoGrothendieck.map g).obj ⟨x.base, a⟩ ⟶ x),
      θ.base = 𝟙 x.base ∧ θ ≫ φ = (Pseudofunctor.CoGrothendieck.map g).map ψ ≫ u := by
  let f : x.base ⟶ y.base := (φ ≫ inv u).base
  let ψ := restrictPointMap y f
  let G := Pseudofunctor.CoGrothendieck.map g
  obtain ⟨α, ha, ka⟩ := exists_restrictPoint_iso (φ ≫ inv u)
  obtain ⟨β, hb, kb⟩ := exists_restrictPoint_iso (G.map ψ)
  refine ⟨(restrictPoint y f).fiber, ψ, β.inv ≫ α.hom, ?_, ?_⟩
  · change β.inv.base ≫ α.hom.base = 𝟙 x.base
    have hh : β.inv.base ≫ β.hom.base = 𝟙 x.base := congrArg (fun t => t.base) β.inv_hom_id
    rw [ka]
    rw [kb] at hh
    exact hh
  · change α.hom ≫ φ ≫ inv u = restrictPointMap (G.obj y) f at ha
    have aux {D : Type 1} [Category.{0} D] {A B C Z : D} (a : A ≅ B) (b : A ≅ C)
        (v : B ⟶ Z) {Y : D} (w : C ⟶ Y) (i : Y ⟶ Z) [IsIso i]
        (h : a.hom ≫ v ≫ inv i = b.hom ≫ w) : (b.inv ≫ a.hom) ≫ v = w ≫ i := by
      rw [Category.assoc, Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact aux α β φ (G.map ψ) u (ha.trans hb.symm)

/-- Every frame obtained by a flat chart square is a pulled frame. -/
theorem regularSpecialization_squareFrame
    {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
    (M₁ : StackFiniteLocallyFreeModule X.X)
    (P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ P.neg.dual)
    (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → M₁.carrier.val.obj (op c.point)), Prop)
    (frame : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation P.differential
      (P.iso.hom ≫ E.morphism) M₁ b₁ c w s)
    (c : RelativeConeEmbeddingChart p'.left) (n : ℕ)
    (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → (stackFiniteLocallyFree_pullback g.left M₁).carrier.val.obj (op c.point))
    (hf : SquareFrame (N := M₁) e Good c n w s) :
    IsPulledConormalFrame g.left i.left e hX.1 hX'.1 hB.1 hB'.1 E.presentation F.presentation
      P E.morphism M₁ b₁ c w s := by
  apply (isPulledConormalFrame_iff g.left i.left e hX.1 hX'.1 hB.1 hB'.1
    E.presentation F.presentation P E.morphism M₁ b₁ c w s).mpr
  obtain ⟨W, sq, w, s, hG, rfl, rfl⟩ := (squareFrame_iff (N := M₁) (Good := Good) (e := e)).mp hf
  exact IsConormalFrame.map_square hX.1 hX'.1 hB.1 hB'.1 E.presentation F.presentation P E.morphism M₁ b₁ sq w s (frame _ _ _ _ hG)

/-- A terminal comparison square forces the local equation at the
specified arrow into the original chart. -/
theorem regularSpecialization_terminalDescent
    {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (lift : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{1, 0} p.left i.left g.left p'.left e))
    (baseFlat : IsRepresentableWith (HoldsViaSome @Flat) i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
    (geometry' : F.ConeHypotheses hX' hB' p' r₁ r₀)
    (compatible : E.IsBaseChangeCompatible F g.left i.left e)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ P.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre P.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))))
    (V₁' : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r₁
      (stackFiniteLocallyFree_pullback g.left M₁))
    (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → M₁.carrier.val.obj (op c.point)), Prop)
    (frame : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation P.differential
      (P.iso.hom ≫ E.morphism) M₁ b₁ c w s)
    (hGood : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
      ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point)) 
    (W : RelativeConeEmbeddingChart p.left) (n : ℕ)
    (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
    (s : Fin n → M₁.carrier.val.obj (op W.point)) (hw : Good W n w s)
    (C : RelativeConeEmbeddingChart p'.left) (sq : RelativeChartSquare (g := g.left) (i := i.left) e W C)
    (ht : IsTerminal C.point) (hi : IsIso sq.h)
    (x : X.X.toSchPseudofunctor.CoGrothendieck) (m : M₁.carrier.val.obj (op x))
    (φ : x ⟶ W.point) (hm : conePointSieve δ Good x m ∈ Scheme.fppfTopology x.base) :
    ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
      ConePointEquationAt W w δ s (restrictPointMap x f ≫ φ)
        (M₁.carrier.val.map (restrictPointMap x f).op m) := by
  have : IsIso sq.pointMap.base := by rw [regularSpecialization_pointMapBase sq]; exact hi
  have : IsIso sq.pointMap.fiber := (X.X.isGroupoid _).all_isIso _
  have : IsIso sq.pointMap := coGrothendieck_hom_isIso_of_components _
  obtain ⟨a, ψ, θ, hθ, hφ⟩ := regularSpecialization_pointFactor g.left C.point W.point x sq.pointMap φ
  let y : X'.X.toSchPseudofunctor.CoGrothendieck := ⟨x.base, a⟩
  let G := Pseudofunctor.CoGrothendieck.map g.left
  have charts := exists_chartSquare_point_of_flat lift baseFlat
  have hf := regularSpecialization_squareFrame hX hX' hB hB' p p' g i e E F M₁ P b₁ Good frame
  have hc := (squareFrame_iff (N := M₁) (Good := Good) (e := e) (c' := C) (n := n)
    (w' := fun k => sq.conormalSection (w k)) (s' := fun k => M₁.carrier.val.map sq.pointMap.op (s k))).mpr
      ⟨W, sq, w, s, hw, rfl, rfl⟩
  have htst := regularSpecialization_terminalFrame hX hX' hB hB' p p' g i e E F geometry' compatible
    M₁ M₀ δ P b₀ b₁ hb V₁' (SquareFrame e Good) hf (exists_squareFrame (N := M₁) charts Good hGood)
    C n _ _ (hf _ _ _ _ hc) ht y (M₁.carrier.val.map θ.op m) ψ
  have h := Scheme.fppfTopology.pullback_stable θ.base hm
  rw [← conePointSieve_pullback (δ := δ) (Good := Good) θ m] at h
  obtain ⟨R, hR, hlocal⟩ := htst.mp ((conePointSieve_square_iff charts δ Good y _).mpr h)
  refine ⟨R, hR, ?_⟩
  intro T f hf'
  let t := G.map (restrictPointMap y f) ≫ θ
  have kt : t.base = f := by change f ≫ θ.base = f; rw [hθ, Category.comp_id]
  have hs := exists_restrictPoint_section t
  rw [kt] at hs
  obtain ⟨σ, hσ⟩ := hs
  have eqn := (conePointEquationAt_square sq w δ s (restrictPointMap y f ≫ ψ) _).mp (hlocal f hf')
  have k : G.map (restrictPointMap y f ≫ ψ) ≫ sq.pointMap = t ≫ φ := by
    calc
      _ = (G.map (restrictPointMap y f) ≫ G.map ψ) ≫ sq.pointMap :=
        congrArg (fun u => u ≫ sq.pointMap) (G.map_comp (restrictPointMap y f) ψ)
      _ = G.map (restrictPointMap y f) ≫ G.map ψ ≫ sq.pointMap := Category.assoc _ _ _
      _ = G.map (restrictPointMap y f) ≫ θ ≫ φ :=
        congrArg (fun u => G.map (restrictPointMap y f) ≫ u) hφ.symm
      _ = _ := (Category.assoc _ _ _).symm
  have ktm : ConePointEquationAt W w δ s (t ≫ φ) (M₁.carrier.val.map t.op m) := by
    rw [← k]
    have km : M₁.carrier.val.map t.op m =
        M₁.carrier.val.map (G.map (restrictPointMap y f)).op (M₁.carrier.val.map θ.op m) :=
      PresheafOfModules.map_comp_apply M₁.carrier.val θ.op (G.map (restrictPointMap y f)).op m
    rw [km]
    exact eqn
  have km : M₁.carrier.val.map (σ ≫ t).op m =
      M₁.carrier.val.map σ.op (M₁.carrier.val.map t.op m) :=
    PresheafOfModules.map_comp_apply M₁.carrier.val t.op σ.op m
  let D := fun (l : restrictPoint x f ⟶ W.point) (v : M₁.carrier.val.obj (op (restrictPoint x f))) =>
    ConePointEquationAt W w δ s l v
  have kl : σ ≫ t ≫ φ = restrictPointMap x f ≫ φ :=
    (Category.assoc σ t φ).symm.trans (congrArg (fun a => a ≫ φ) hσ)
  have kv : M₁.carrier.val.map σ.op (M₁.carrier.val.map t.op m) =
      M₁.carrier.val.map (restrictPointMap x f).op m :=
    km.symm.trans (congrArg (fun l : restrictPoint x f ⟶ x =>
      (M₁.carrier.val.map l.op m : M₁.carrier.val.obj (op (restrictPoint x f)))) hσ)
  exact Eq.mp (congrArg₂ D kl kv) (ktm.restrict σ)

end HodgeAtoms.Stack
