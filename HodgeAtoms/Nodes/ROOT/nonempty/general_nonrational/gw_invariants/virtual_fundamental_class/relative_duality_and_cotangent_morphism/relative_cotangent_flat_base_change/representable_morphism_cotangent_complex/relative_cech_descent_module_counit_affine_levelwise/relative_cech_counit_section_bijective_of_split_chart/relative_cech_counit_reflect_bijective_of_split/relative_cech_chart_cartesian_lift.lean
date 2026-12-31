module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_chart_module_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback.api

import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_chart_cartesian_lift.chart_arrow_transition_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_join

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

local notation "SmallRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option quotPrecheck false in
local notation "CechDiagram" X:arg hS:arg f:arg hf:arg a:arg =>
  strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)
set_option quotPrecheck false in
local notation "TotalRing" X:arg hS:arg f:arg hf:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf (CechDiagram X hS f hf a)

/-- Two maps to a common functor give natural comparisons on the objects
where both components are invertible, without assuming global invertibility. -/
private theorem naturalIsoFromSpan {A B : Type*} [Category* A] [Category* B]
    {F G H : A ⥤ B} (a : F ⟶ H) (b : G ⟶ H)
    (P : A → Prop) (ha : ∀ K, P K → IsIso (a.app K))
    (hb : ∀ K, P K → IsIso (b.app K)) :
    ∃ α : ∀ K, P K → (F.obj K ≅ G.obj K),
      ∀ {K K'} (φ : K ⟶ K') (h : P K) (h' : P K'),
        (α K h).hom ≫ G.map φ = F.map φ ≫ (α K' h').hom := by
  refine ⟨fun K h => @asIso _ _ _ _ (a.app K) (ha K h) ≪≫
    (@asIso _ _ _ _ (b.app K) (hb K h)).symm, ?_⟩
  intro K K' φ h h'
  let := hb K h
  let := hb K' h'
  change (a.app K ≫ inv (b.app K)) ≫ G.map φ =
    F.map φ ≫ a.app K' ≫ inv (b.app K')
  apply (cancel_mono (b.app K')).1
  rw [Category.assoc, Category.assoc, b.naturality, IsIso.inv_hom_id_assoc,
    Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, a.naturality]

open scoped Bicategory Pseudofunctor.StrongTrans

/-- A specified comparison over the base identifies the projections of the
two families whenever the endomorphism preserves the map to the base chart. -/
private theorem cechJoinBase {P A V : SchemePresheaf.{u}} {D X : SchPseudofunctor.{u}}
    (u : P ⟶ A) (h : P ⟶ P) (v : P ⟶ V)
    (d : Pseudofunctor.ofPresheaf.{u+1} A ⟶ D) (p : D ⟶ X)
    (w : Pseudofunctor.ofPresheaf.{u+1} V ⟶ X)
    (c : ofPresheafHom u ≫ d ≫ p ≅ ofPresheafHom v ≫ w) (hv : h ≫ v = v) :
    Nonempty ((ofPresheafHom u ≫ d) ≫ p ≅ (ofPresheafHom (h ≫ u) ≫ d) ≫ p) := by
  refine ⟨?_⟩
  let hh := ofPresheafHom h
  let hv' : ofPresheafHom v ≅ hh ≫ ofPresheafHom v :=
    eqToIso (congrArg ofPresheafHom hv.symm) ≪≫ Pseudofunctor.ofPresheafMapComp h v
  let hu : hh ≫ ofPresheafHom u ≅ ofPresheafHom (h ≫ u) :=
    (Pseudofunctor.ofPresheafMapComp h u).symm
  exact (α_ _ _ _) ≪≫ c ≪≫ Bicategory.whiskerRightIso hv' w ≪≫
    (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso hh c.symm ≪≫
    (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso hu (d ≫ p) ≪≫ (α_ _ _ _).symm

/-- Two chart maps with isomorphic projections to the base factor through one map to the
model of the joined level. -/
private theorem cechJoinGraph
    {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (t : H ⟶ G)
    {k k' : ℕ} {P A A' B : SchemePresheaf.{u}}
    (M : Bicategory.Equivalence (relativeCechLevel.{_, _, u, u+1} (Fin (k+k')) f t)
      (Pseudofunctor.ofPresheaf.{u+1} B))
    (N : Bicategory.Equivalence (relativeCechLevel.{_, _, u, u+1} (Fin k) f t)
      (Pseudofunctor.ofPresheaf.{u+1} A))
    (N' : Bicategory.Equivalence (relativeCechLevel.{_, _, u, u+1} (Fin k') f t)
      (Pseudofunctor.ofPresheaf.{u+1} A'))
    (u : P ⟶ A) (v : P ⟶ A')
    (c : (ofPresheafHom u ≫ N.inv) ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u}
          (f ≫ relativeCechPowerDiagonal (Fin k) G) (relativeCechPowerHom (Fin k) t) ≅
        (ofPresheafHom v ≫ N'.inv) ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u}
          (f ≫ relativeCechPowerDiagonal (Fin k') G) (relativeCechPowerHom (Fin k') t)) :
    ∃ q : P ⟶ B,
      q ≫ homOfStrongTrans
        (M.inv ≫ relativeCechReindex.{_, _, u, u+1} (Fin.castAdd (n := k) k') f t ≫ N.hom) = u ∧
      q ≫ homOfStrongTrans
        (M.inv ≫ relativeCechReindex.{_, _, u, u+1} (Fin.natAdd (m := k') k) f t ≫ N'.hom) =
          v := by
  obtain ⟨q, hq, -⟩ := relativeCechJoinSections f t M (ofPresheafHom u ≫ N.inv)
    (ofPresheafHom v ≫ N'.inv) c
  refine ⟨q, ?_, ?_⟩
  · refine relativeCechJoinFace N M (relativeCechReindex.{_, _, u, u+1}
      (Fin.castAdd (n := k) k') f t) q u (fun W x => ?_)
    obtain ⟨α, _, _⟩ := hq W x
    exact ⟨α⟩
  · refine relativeCechJoinFace N' M (relativeCechReindex.{_, _, u, u+1}
      (Fin.natAdd (m := k') k) f t) q v (fun W x => ?_)
    obtain ⟨_, β, _⟩ := hq W x
    exact ⟨β⟩

/-- Common refinement of the two lists of atlas lifts, before any
étale base change of charts. -/
private theorem cechBlockGraph
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (U0 : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U U0)
    (σ : U0.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 U0.V) :
    let D := CechDiagram X hS f hf a
    ∃ (m : SemiSimplexCategoryᵒᵖ) (i j : m ⟶ U.obj.right) (q : U.obj.left ⟶ D.obj m),
      q ≫ D.map i = U.obj.hom ∧ q ≫ D.map j = (p.liftedMap ≫ σ) ≫ U.obj.hom := by
  intro D
  let n := U.obj.right
  let k := n.unop.len + 1
  let m := op (SemiSimplexCategory.mk (k + n.unop.len))
  let i : m ⟶ n := (SemiSimplexCategory.homEquiv (n := n.unop)
    (m := m.unop) |>.symm (Fin.castAddOrderEmb k)).op
  let j : m ⟶ n := (SemiSimplexCategory.homEquiv (n := n.unop)
    (m := m.unop) |>.symm (Fin.natAddOrderEmb k)).op
  let N := (relativeCechAlgebraicSpaceModels hS f hf a n).1.2
  let M := (relativeCechAlgebraicSpaceModels hS f hf a m).1.2
  let h := p.liftedMap ≫ σ
  have hv : h.hom ≫ p.liftedMap.hom = p.liftedMap.hom := by
    have hh : h ≫ p.liftedMap = p.liftedMap := by
      dsimp only [h]
      rw [Category.assoc, hσ, Category.comp_id]
    exact congrArg InducedCategory.Hom.hom hh
  let π := TauCeti.Stack.twoFiberProduct.fst.{u+1,u}
    (f ≫ relativeCechPowerDiagonal (Fin k) S.toSchPseudofunctor)
    (relativeCechPowerHom (Fin k) a.map)
  obtain ⟨c⟩ := cechJoinBase U.obj.hom.hom h.hom p.liftedMap.hom N.inv π U0.v p.comparison hv
  obtain ⟨q, hi, hj⟩ := cechJoinGraph f a.map (k := k) (k' := k) M N N
    U.obj.hom.hom (h.hom ≫ U.obj.hom.hom) c
  exact ⟨m, i, j, ObjectProperty.homMk q, InducedCategory.hom_ext hi,
    InducedCategory.hom_ext hj⟩

open CategoryTheory.Limits in
/-- Geometry of the two blocks in the Čech diagram. Only their restrictions
along the graph of the chosen section are needed. -/
private theorem cechSplitFacePair
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (U0 : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U U0)
    (σ : U0.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 U0.V) :
    ∃ (E : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
      (d₀ d₁ : E ⟶ U) (g : U.obj.left ⟶ E.obj.left),
      g ≫ d₀.hom.left = 𝟙 U.obj.left ∧ g ≫ d₁.hom.left = p.liftedMap ≫ σ := by
  obtain ⟨m, i, j, q, hi, hj⟩ := cechBlockGraph hS f hf a U0 U p σ hσ
  let D := CechDiagram X hS f hf a
  let u := U.obj.hom
  let b := D.map i
  let P : Spaces.AlgSpace.{u} := ⟨pullback b.hom u.hom,
    isAlgebraicSpace_pullback _ _ (D.obj m).property U.obj.left.property
      (D.obj U.obj.right).property⟩
  let l : P ⟶ D.obj m := ObjectProperty.homMk (pullback.fst b.hom u.hom)
  let v : P ⟶ U.obj.left := ObjectProperty.homMk (pullback.snd b.hom u.hom)
  have hl : IsEtaleSpaceHom l :=
    isEtaleSpaceHom_of_isPullback_fst l v b u (IsPullback.of_hasPullback _ _) U.property
  have hlv : l ≫ b = v ≫ u := by
    apply InducedCategory.hom_ext
    exact pullback.condition
  let s : U.obj.left ⟶ P := ObjectProperty.homMk
    (pullback.lift q.hom (𝟙 _) (show q.hom ≫ b.hom = 𝟙 _ ≫ u.hom by
      rw [Category.id_comp]
      exact congrArg InducedCategory.Hom.hom hi))
  have hsl : s ≫ l = q := by
    apply InducedCategory.hom_ext
    exact pullback.lift_fst _ _ _
  have hsv : s ≫ v = 𝟙 U.obj.left := by
    apply InducedCategory.hom_ext
    exact pullback.lift_snd _ _ _
  let c := l ≫ D.map j
  let W : Spaces.AlgSpace.{u} := ⟨pullback c.hom u.hom,
    isAlgebraicSpace_pullback _ _ P.property U.obj.left.property (D.obj U.obj.right).property⟩
  let k : W ⟶ P := ObjectProperty.homMk (pullback.fst c.hom u.hom)
  let w : W ⟶ U.obj.left := ObjectProperty.homMk (pullback.snd c.hom u.hom)
  have hk : IsEtaleSpaceHom k :=
    isEtaleSpaceHom_of_isPullback_fst k w c u (IsPullback.of_hasPullback _ _) U.property
  have hkw : k ≫ c = w ≫ u := by
    apply InducedCategory.hom_ext
    exact pullback.condition
  have hsc : s ≫ c = (p.liftedMap ≫ σ) ≫ u := by
    dsimp only [c]
    rw [← Category.assoc, hsl]
    exact hj
  let g : U.obj.left ⟶ W := ObjectProperty.homMk
    (pullback.lift s.hom (p.liftedMap ≫ σ).hom
      (show s.hom ≫ c.hom = (p.liftedMap ≫ σ).hom ≫ u.hom from
        congrArg InducedCategory.Hom.hom hsc))
  have hgk : g ≫ k = s := by
    apply InducedCategory.hom_ext
    exact pullback.lift_fst _ _ _
  let E : SimplicialSpaceEtaleSite D :=
    ⟨⟨W, m, k ≫ l⟩, isEtaleSpaceHom_comp _ _ hk hl⟩
  let d₀ : E ⟶ U := ObjectProperty.homMk
    { left := k ≫ v, right := i
      w := by
        change (k ≫ v) ≫ u = (k ≫ l) ≫ b
        rw [Category.assoc, Category.assoc, hlv] }
  let d₁ : E ⟶ U := ObjectProperty.homMk
    { left := w, right := j
      w := by
        change w ≫ u = (k ≫ l) ≫ D.map j
        rw [Category.assoc]
        exact hkw.symm }
  refine ⟨E, d₀, d₁, g, ?_, ?_⟩
  · change g ≫ k ≫ v = 𝟙 _
    rw [← Category.assoc, hgk, hsv]
  · change g ≫ w = p.liftedMap ≫ σ
    apply InducedCategory.hom_ext
    exact pullback.lift_snd _ _ _

/-- The comparisons for the two arrows of a split lift: for the two
split-face arrows `d₀` and `d₁` from a common chart `E` to `U`, the
comparison is natural on all modules and invertible on quasi-coherent
modules and augmentation pullbacks. -/
private theorem cechChartArrowTransition
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (U0 : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U U0)
    (σ : U0.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 U0.V)
    {E : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a)}
    (d₀ d₁ : E ⟶ U) (g : U.obj.left ⟶ E.obj.left)
    (h₀ : g ≫ d₀.hom.left = 𝟙 U.obj.left)
    (h₁ : g ≫ d₁.hom.left = p.liftedMap ≫ σ) :
    (∃ t : SimplicialSpaceEtaleSite.chartModuleRestriction U ⋙
        spaceModulePullback d₀.hom.left ⟶ SimplicialSpaceEtaleSite.chartModuleRestriction E,
      ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))),
        (K.IsQuasicoherent ∨ ∃ M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)),
          K = (modulePullback (SmallRing X) (TotalRing X hS f hf a)
            (relativeCotangentAugmentation hS f hf a hX)).obj M) →
        IsIso (t.app K)) ∧
    (∃ t : SimplicialSpaceEtaleSite.chartModuleRestriction U ⋙
        spaceModulePullback d₁.hom.left ⟶ SimplicialSpaceEtaleSite.chartModuleRestriction E,
      ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))),
        (K.IsQuasicoherent ∨ ∃ M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)),
          K = (modulePullback (SmallRing X) (TotalRing X hS f hf a)
            (relativeCotangentAugmentation hS f hf a hX)).obj M) →
        IsIso (t.app K)) := by
  have key : ∀ {E' U' : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a)} (r : E' ⟶ U'),
      ∃ t : SimplicialSpaceEtaleSite.chartModuleRestriction U' ⋙
          spaceModulePullback r.hom.left ⟶ SimplicialSpaceEtaleSite.chartModuleRestriction E',
        ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))),
          (K.IsQuasicoherent ∨ ∃ M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)),
            K = (modulePullback (SmallRing X) (TotalRing X hS f hf a)
              (relativeCotangentAugmentation hS f hf a hX)).obj M) →
          IsIso (t.app K) := by
    intro E' U' r
    obtain ⟨t, ht⟩ := cechChartArrowTransition_general (D := CechDiagram X hS f hf a) r
    refine ⟨t, fun K hK => ?_⟩
    apply ht
    rcases hK with hqc | ⟨M, rfl⟩
    · exact qc_face_cartesian r.hom.right hqc
    · exact relativeCechAugmentationPullbackFaceCartesian hS f hf a hX M r.hom.right
  exact ⟨key d₀, key d₁⟩

/-- Cartesian along a split lift: for every module on the total Čech site that is
quasi-coherent or a pullback from `X`, the chart restriction at `U` is identified with
its pullback along `σ` and then along `p.liftedMap`, naturally in the module and in
morphisms between such modules. -/
@[blueprint "relative_cech_chart_cartesian_lift"]
theorem relativeCechChartCartesianLift
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (U0 : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U U0)
    (σ : U0.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 U0.V) :
    ∃ (α : ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))),
        (K.IsQuasicoherent ∨ ∃ M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)),
          K = (modulePullback (SmallRing X) (TotalRing X hS f hf a)
            (relativeCotangentAugmentation hS f hf a hX)).obj M) →
        ((spaceModulePullback p.liftedMap).obj
          ((spaceModulePullback σ).obj
            ((SimplicialSpaceEtaleSite.chartModuleRestriction U).obj K)) ≅
          (SimplicialSpaceEtaleSite.chartModuleRestriction U).obj K)),
      ∀ {K K' : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))}
        (φ : K ⟶ K')
        (hK : K.IsQuasicoherent ∨ ∃ M : SheafOfModules.{u + 1}
          (ringCatSheaf (SmallRing X)),
          K = (modulePullback (SmallRing X) (TotalRing X hS f hf a)
            (relativeCotangentAugmentation hS f hf a hX)).obj M)
        (hK' : K'.IsQuasicoherent ∨ ∃ M : SheafOfModules.{u + 1}
          (ringCatSheaf (SmallRing X)),
          K' = (modulePullback (SmallRing X) (TotalRing X hS f hf a)
            (relativeCotangentAugmentation hS f hf a hX)).obj M),
        (α K hK).hom ≫ (SimplicialSpaceEtaleSite.chartModuleRestriction U).map φ =
          (spaceModulePullback p.liftedMap).map
            ((spaceModulePullback σ).map
              ((SimplicialSpaceEtaleSite.chartModuleRestriction U).map φ)) ≫
            (α K' hK').hom := by
  obtain ⟨E, d₀, d₁, g, h₀, h₁⟩ := cechSplitFacePair hS f hf a U0 U p σ hσ
  obtain ⟨⟨t₀, ht₀⟩, ⟨t₁, ht₁⟩⟩ :=
    cechChartArrowTransition hS f hf a hX U0 U p σ hσ d₀ d₁ g h₀ h₁
  let R := SimplicialSpaceEtaleSite.chartModuleRestriction U
  let T := SimplicialSpaceEtaleSite.chartModuleRestriction E
  let L := spaceModulePullback g
  let e₀ := (spaceModulePullbackIdIso U.obj.left).symm ≪≫
    spaceModulePullbackCongr h₀.symm ≪≫ spaceModulePullbackCompIso g d₀.hom.left
  let e₁ := (spaceModulePullbackCompIso p.liftedMap σ).symm ≪≫
    spaceModulePullbackCongr h₁.symm ≪≫ spaceModulePullbackCompIso g d₁.hom.left
  let b : R ⟶ T ⋙ L := (Functor.isoWhiskerLeft R e₀).hom ≫ Functor.whiskerRight t₀ L
  let c : R ⋙ spaceModulePullback σ ⋙ spaceModulePullback p.liftedMap ⟶ T ⋙ L :=
    (Functor.isoWhiskerLeft R e₁).hom ≫ Functor.whiskerRight t₁ L
  let P := fun K : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)) =>
    K.IsQuasicoherent ∨ ∃ M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)),
      K = (modulePullback (SmallRing X) (TotalRing X hS f hf a)
        (relativeCotangentAugmentation hS f hf a hX)).obj M
  refine naturalIsoFromSpan c b P ?_ ?_
  · intro K hK
    have := ht₁ K hK
    change IsIso (e₁.hom.app (R.obj K) ≫ L.map (t₁.app K))
    infer_instance
  · intro K hK
    have := ht₀ K hK
    change IsIso (e₀.hom.app (R.obj K) ≫ L.map (t₀.app K))
    infer_instance

end HodgeAtoms.Stack
