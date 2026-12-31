module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.plain_incidence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.regular_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.cartesian_helpers
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom
/-- Isomorphic maps of stacks, after forgetting the base. -/
local notation "Two(" A "," B ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X A) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X B))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- Two stacks Cartesian over the same pair of maps are equivalent over the
base, compatibly with both projections. -/
theorem bigJFixed_cartesian_compare {P P' X C : StackOver S} {E : StackInGroupoids}
    (x : Hom P X) (y : Hom P C) (x' : Hom P' X) (y' : Hom P' C)
    {r : StackInGroupoids.Hom X.X E} {s : StackInGroupoids.Hom C.X E}
    (h : IsTwoCartesian x.left y.left r s) (h' : IsTwoCartesian x'.left y'.left r s) :
    ∃ τ : Hom P P', τ.left.IsFiberwiseEquiv ∧
      Two(P,X; τ.left.vcomp x'.left, x.left) ∧ Two(P,C; τ.left.vcomp y'.left, y.left) := by
  obtain ⟨τ, he, ⟨i, hi⟩, hx⟩ := exists_equiv_over_of_isTwoCartesian x.left y x'.left y' h h'
  exact ⟨τ, he, hx, nonempty_iso_of_modification_isIso i hi⟩

/-- Replacing the source of a test by an equivalent stack replaces its base
change by an equivalent stack. -/
theorem bigJFixed_cut_compare {P P' Y B : StackOver S} (τ : Hom P P')
    (he : τ.left.IsFiberwiseEquiv) (g : Hom P' B) (j : Hom Y B) :
    ∃ A : Hom (StackOver.twoFibreProduct (cmp τ g) j) (StackOver.twoFibreProduct g j),
      A.left.IsFiberwiseEquiv ∧
      Two(StackOver.twoFibreProduct (cmp τ g) j,P';
        A.left.vcomp (StackOver.twoFibreProductFst g j).left,
        (StackOver.twoFibreProductFst (cmp τ g) j).left.vcomp τ.left) := by
  have h := isTwoCartesian_swap (twoFibreProduct_cartesian (cmp τ g) j)
  have h₁ := isTwoCartesian_postcomp_left_of_equiv (e := τ.left) (bot' := g.left) h
    (fun V => (StackInGroupoids.Hom.isFiberwiseEquiv_iff τ.left).mp he V.as.unop) rfl
  obtain ⟨A, hA, -, hπ⟩ := bigJFixed_cartesian_compare
    (StackOver.twoFibreProductSnd (cmp τ g) j) (cmp (StackOver.twoFibreProductFst (cmp τ g) j) τ)
    (StackOver.twoFibreProductSnd g j) (StackOver.twoFibreProductFst g j) h₁
    (isTwoCartesian_swap (twoFibreProduct_cartesian g j))
  exact ⟨A, hA, hπ⟩

/-- Isomorphic maps to a stack have the same evaluation in a scheme. -/
theorem bigJFixed_same_evaluation {P X : StackOver S} {Y : Over S}
    (a b : StackInGroupoids.Hom P.X X.X) (σ : Two(P,X; a, b)) (β : Hom X (schemeOverStack Y)) :
    a.vcomp β.left = b.vcomp β.left := by
  obtain ⟨σ⟩ := σ
  exact hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso (B := SchPseudofunctor) σ β.left)

/-- Four comparison cells combine when three equivalences are composed. -/
theorem bigJFixed_compose_cells {Q Q₀ M₀ M P P₀ X : StackOver S}
    (A : Hom Q Q₀) (L : Hom Q₀ M₀) (E : Hom M₀ M) (w : Hom M X) (w₀ : Hom M₀ X)
    (π : Hom Q P) (τ : Hom P P₀) (π₀ : Hom Q₀ P₀) (x₀ : Hom P₀ X) (x : Hom P X)
    (h₁ : Two(M₀,X; E.left.vcomp w.left, w₀.left))
    (h₂ : Two(Q₀,X; L.left.vcomp w₀.left, π₀.left.vcomp x₀.left))
    (h₃ : Two(Q,P₀; A.left.vcomp π₀.left, π.left.vcomp τ.left))
    (h₄ : Two(P,X; τ.left.vcomp x₀.left, x.left)) :
    Two(Q,X; (cmp (cmp A L) E).left.vcomp w.left, π.left.vcomp x.left) := by
  obtain ⟨h₁⟩ := h₁
  obtain ⟨h₂⟩ := h₂
  obtain ⟨h₃⟩ := h₃
  obtain ⟨h₄⟩ := h₄
  have key {a b c d e f g : SchPseudofunctor} (A : a ⟶ b) (L : b ⟶ c) (E : c ⟶ d) (w : d ⟶ e)
      (w₀ : c ⟶ e) (π : a ⟶ f) (τ : f ⟶ g) (π₀ : b ⟶ g) (x₀ : g ⟶ e) (x : f ⟶ e)
      (h₁ : E ≫ w ≅ w₀) (h₂ : L ≫ w₀ ≅ π₀ ≫ x₀) (h₃ : A ≫ π₀ ≅ π ≫ τ) (h₄ : τ ≫ x₀ ≅ x) :
      Nonempty (((A ≫ L) ≫ E) ≫ w ≅ π ≫ x) :=
    ⟨Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ h₁ ≪≫
      Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ h₂ ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso h₃ _ ≪≫
      Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ h₄⟩
  exact key A.left L.left E.left w.left w₀.left π.left τ.left π₀.left x₀.left x.left h₁ h₂ h₃ h₄

/-- A pair of evaluations on a product of stacks gives a test to the square of
`Y` whose cut by the diagonal is equivalent to the matching stack. -/
theorem bigJFixed_plain_equivalence {Y : Over S} {P X C M : StackOver S}
    (x : Hom P X) (y : Hom P C) (xy : IsTwoCartesian x.left y.left X.toBase C.toBase)
    (w : Hom M X) (v : Hom M C)
    (β : Hom X (schemeOverStack Y)) (c : Hom C (schemeOverStack Y))
    (mc : IsTwoCartesian v.left w.left c.left β.left) :
    let B := Over.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)
    ∀ (j : Hom (schemeOverStack Y) (schemeOverStack B))
      (_ : j.left = schemeStackMap (pullback.diagonal Y.hom)),
    ∃ g : Hom P (schemeOverStack B),
      (∀ V z, ((g.left.app V).toFunctor.obj z).down.as ≫ pullback.fst Y.hom Y.hom =
        ((β.left.app V).toFunctor.obj ((x.left.app V).toFunctor.obj z)).down.as) ∧
      (∀ V z, ((g.left.app V).toFunctor.obj z).down.as ≫ pullback.snd Y.hom Y.hom =
        ((c.left.app V).toFunctor.obj ((y.left.app V).toFunctor.obj z)).down.as) ∧
      let Q := StackOver.twoFibreProduct g j
      let π := StackOver.twoFibreProductFst g j
      ∃ f : Hom Q M, f.left.IsFiberwiseEquiv ∧
        Two(Q,C; f.left.vcomp v.left, π.left.vcomp y.left) ∧
        Two(Q,X; f.left.vcomp w.left, π.left.vcomp x.left) := by
  intro B j hj
  let u := toBaseHomL (schemeOverStack Y)
  let x₀ := StackOver.twoFibreProductFst (cmp β u) (cmp c u)
  let y₀ := StackOver.twoFibreProductSnd (cmp β u) (cmp c u)
  have sq : IsTwoCartesian x₀.left y₀.left X.toBase C.toBase := by
    have e₁ : (cmp β u).left = X.toBase := by
      rw [Over.comp_left,toBaseHomL_left]
      exact Over.w β
    have e₂ : (cmp c u).left = C.toBase := by
      rw [Over.comp_left,toBaseHomL_left]
      exact Over.w c
    have h := twoFibreProduct_cartesian (cmp β u) (cmp c u)
    rw [e₁,e₂] at h
    exact h
  obtain ⟨τ, hτ, τx, τy⟩ := bigJFixed_cartesian_compare x y x₀ y₀ xy sq
  let p₀ : B ⟶ Y := Over.homMk (pullback.fst _ _) rfl
  let q₀ : B ⟶ Y := Over.homMk (pullback.snd _ _) pullback.condition.symm
  have hB : IsTwoCartesian (schemeOverStackMap p₀).left (schemeOverStackMap q₀).left
      (schemeOverStack Y).toBase (schemeOverStack Y).toBase := by
    rw [schemeOverStackMap_left,schemeOverStackMap_left]
    exact schemePullbackIsTwoCartesian (IsPullback.of_hasPullback Y.hom Y.hom)
  obtain ⟨g₀, -, -, hg₀⟩ := bigJFixed_product_map (schemeOverStackMap p₀) (schemeOverStackMap q₀)
    hB p₀ q₀ (schemeOverStackMap_left p₀) (schemeOverStackMap_left q₀) (cmp x₀ β) (cmp y₀ c)
  obtain ⟨L, hL, Lv, Lw⟩ := bigJFixed_plain_incidence c β u
    (fun V => Pseudofunctor.isDiscrete_ofPresheaf_obj.{1} (yoneda.obj S) V) j hj g₀
    (fun V z => (hg₀ V z).1) (fun V z => (hg₀ V z).2)
  obtain ⟨A, hA, Aπ⟩ := bigJFixed_cut_compare τ hτ g₀ j
  obtain ⟨E, hE, Ev, Ew⟩ := bigJFixed_cartesian_compare (StackOver.twoFibreProductFst c β)
    (StackOver.twoFibreProductSnd c β) v w (twoFibreProduct_cartesian c β) mc
  have ex := bigJFixed_same_evaluation _ _ τx β
  have ey := bigJFixed_same_evaluation _ _ τy c
  refine ⟨cmp τ g₀, fun V z => ?_, fun V z => ?_, cmp (cmp A L) E, ?_, ?_, ?_⟩
  · refine (hg₀ V ((τ.left.app V).toFunctor.obj z)).1.trans ?_
    exact congrArg (fun t : StackInGroupoids.Hom P.X (schemeOverStack Y).X =>
      ((t.app V).toFunctor.obj z).down.as) ex
  · refine (hg₀ V ((τ.left.app V).toFunctor.obj z)).2.trans ?_
    exact congrArg (fun t : StackInGroupoids.Hom P.X (schemeOverStack Y).X =>
      ((t.app V).toFunctor.obj z).down.as) ey
  · exact (hA.comp hL).comp hE
  · exact bigJFixed_compose_cells A L E v _ _ τ _ y₀ y Ev Lv Aπ τy
  · exact bigJFixed_compose_cells A L E w _ _ τ _ x₀ x Ew Lw Aπ τx

/-- The second comparison needed to transport the diagonal class: for a
matching stack over a smooth projective variety, the pair of evaluations and
the cut by the regular diagonal, with a proper equivalence to the matching
stack that keeps both factor projections. -/
theorem bigJFixed_plain_match (Y : SmoothProjectiveComplexVariety)
    {P X C M : StackOver S}
    (hP : IsSeparatedDMFiniteType P) (hM : IsSeparatedDMFiniteType M)
    (x : Hom P X) (y : Hom P C) (xy : IsTwoCartesian x.left y.left X.toBase C.toBase)
    (w : Hom M X) (v : Hom M C)
    (β : Hom X (schemeOverStack Y.over)) (c : Hom C (schemeOverStack Y.over))
    (mc : IsTwoCartesian v.left w.left c.left β.left) :
    let B := Over.mk (pullback.fst Y.over.hom Y.over.hom ≫ Y.over.hom)
    ∃ (hY : IsSeparatedDMFiniteType (schemeOverStack Y.over))
      (hB : IsSeparatedDMFiniteType (schemeOverStack B))
      (j : Hom (schemeOverStack Y.over) (schemeOverStack B)) (g : Hom P (schemeOverStack B)),
      j.left = schemeStackMap (pullback.diagonal Y.over.hom) ∧
      IsStackRegularClosedImmersionOfCodimension (TopologicalSpace.dim Y.over.left) j.left ∧
      (∀ V z, ((g.left.app V).toFunctor.obj z).down.as ≫ pullback.fst Y.over.hom Y.over.hom =
        ((β.left.app V).toFunctor.obj ((x.left.app V).toFunctor.obj z)).down.as) ∧
      (∀ V z, ((g.left.app V).toFunctor.obj z).down.as ≫ pullback.snd Y.over.hom Y.over.hom =
        ((c.left.app V).toFunctor.obj ((y.left.app V).toFunctor.obj z)).down.as) ∧
      let Q := StackOver.twoFibreProduct g j
      let π := StackOver.twoFibreProductFst g j
      ∃ f : Hom Q M, f.left.IsFiberwiseEquiv ∧
        IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hY hB hP j g) hM f ∧
        Nonempty ((f.left ≫ v.left : Q.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor) ≅
          π.left ≫ y.left) ∧
        Nonempty ((f.left ≫ w.left : Q.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
          π.left ≫ x.left) := by
  intro B
  obtain ⟨hY, hB, j, ej, hj⟩ := bigJFixed_regular_diagonal Y
  obtain ⟨g, g₁, g₂, f, hf, fv, fw⟩ := bigJFixed_plain_equivalence x y xy w v β c mc j ej
  exact ⟨hY, hB, j, g, ej, hj, g₁, g₂, f, hf,
    (equiv_isProper_flat_pureDimensionZero _ hM f hf).1, fv, fw⟩

end HodgeAtoms
