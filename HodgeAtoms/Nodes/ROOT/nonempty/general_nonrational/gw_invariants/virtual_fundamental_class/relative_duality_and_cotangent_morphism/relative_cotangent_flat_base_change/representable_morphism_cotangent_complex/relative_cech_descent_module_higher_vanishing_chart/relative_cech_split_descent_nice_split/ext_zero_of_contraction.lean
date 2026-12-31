module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.chart_functors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.free_abelian_sheaf_elements
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.chart_inclusion_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.ext_locally_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.ext_vanishing_of_site_homotopy
import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExactnessFlat
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.UnboundedBaseChangeForAnExactLowerShriek
import TauCeti.CategoryTheory.Sites.Pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Stacks.Cohomology.SheafOfSets Stacks.Sites.Elements

namespace HodgeAtoms.Stack

universe w u

/-- The inverse image of abelian sheaves along a flat continuous functor of small sites preserves
finite limits. -/
private theorem preservesFiniteLimits_sheafPullback_small {C D : Type u} [SmallCategory C]
    [SmallCategory D] (r : C ⥤ D) (JC : GrothendieckTopology C) (JD : GrothendieckTopology D)
    [r.IsContinuous JC JD] [RepresentablyFlat r] :
    PreservesFiniteLimits (r.sheafPullback AddCommGrpCat.{u} JC JD) :=
  Stacks.Sites.LowerShriek.preservesFiniteLimits_sheafPullback_of_representablyFlat r JC JD

/-- The map of free abelian sheaves given by a map of sheaves of sets. -/
noncomputable abbrev freeAbelianSheafOnMap {C : Type u} [SmallCategory C]
    (JC : GrothendieckTopology C) {L' L : Sheaf JC (Type u)} (m : L' ⟶ L) :
    freeAbelianSheafOn JC L' ⟶ freeAbelianSheafOn JC L :=
  (Stacks.CategoryTheory.Presheaf.freeAbelianSheaf JC).map m.hom

private theorem preservesFiniteColimits_sheafPullback_small {C D : Type u} [SmallCategory C]
    [SmallCategory D] (r : C ⥤ D) (JC : GrothendieckTopology C) (JD : GrothendieckTopology D)
    [r.IsContinuous JC JD] :
    PreservesFiniteColimits (r.sheafPullback AddCommGrpCat.{u} JC JD) :=
  have := (r.sheafAdjunctionContinuous AddCommGrpCat.{u} JC JD).isLeftAdjoint
  inferInstance

private theorem additive_sheafPullback_small {C D : Type u} [SmallCategory C]
    [SmallCategory D] (r : C ⥤ D) (JC : GrothendieckTopology C) (JD : GrothendieckTopology D)
    [r.IsContinuous JC JD] :
    (r.sheafPullback AddCommGrpCat.{u} JC JD).Additive :=
  inferInstance

private theorem preservesFiniteLimits_sheafPushforward_small {C D : Type u} [SmallCategory C]
    [SmallCategory D] (r : C ⥤ D) (JC : GrothendieckTopology C) (JD : GrothendieckTopology D)
    [r.IsContinuous JC JD] :
    PreservesFiniteLimits (r.sheafPushforwardContinuous AddCommGrpCat.{u} JC JD) :=
  have := (r.sheafAdjunctionContinuous AddCommGrpCat.{u} JC JD).isRightAdjoint
  inferInstance

private theorem additive_sheafPushforward_small {C D : Type u} [SmallCategory C]
    [SmallCategory D] (r : C ⥤ D) (JC : GrothendieckTopology C) (JD : GrothendieckTopology D)
    [r.IsContinuous JC JD] :
    (r.sheafPushforwardContinuous AddCommGrpCat.{u} JC JD).Additive :=
  inferInstance

private theorem preservesFiniteColimits_sheafPushforward_small {C D : Type u} [SmallCategory C]
    [SmallCategory D] (r : C ⥤ D) (JC : GrothendieckTopology C) (JD : GrothendieckTopology D)
    [r.IsContinuous JC JD] [r.IsCocontinuous JC JD] :
    PreservesFiniteColimits (r.sheafPushforwardContinuous AddCommGrpCat.{u} JC JD) :=
  inferInstance

/-- The family over a single space `V`, sent into the diagram along a map from `V` to a chart. -/
private noncomputable abbrev chartTransfer {C : Type} [SmallCategory C] {X : Cᵒᵖ ⥤ AlgSpace.{u}}
    (V : AlgSpace.{u}) (b : Cᵒᵖ) (x : V ⟶ X.obj b) :
    SimplicialSpaceEtaleSite ((Functor.const (Discrete PUnit.{1})ᵒᵖ).obj V) ⊤ ⥤
      SimplicialSpaceEtaleSite X ⊤ :=
  chartFunctor SimplicialSpaceEtaleSite.source ((Functor.const _).obj b)
    { app := fun Y => Y.obj.hom ≫ x
      naturality := fun Y Z φ => by
        have h : φ.hom.left ≫ Z.obj.hom = Y.obj.hom := φ.hom.w.trans (Category.comp_id _)
        change φ.hom.left ≫ Z.obj.hom ≫ x = (Y.obj.hom ≫ x) ≫ X.map (𝟙 b)
        rw [X.map_id]
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x) h).trans
          (Category.comp_id _).symm) }

private theorem isContinuous_isCocontinuous_chartTransfer {C : Type} [SmallCategory C]
    {X : Cᵒᵖ ⥤ AlgSpace.{u}} (V : AlgSpace.{u}) (b : Cᵒᵖ) (x : V ⟶ X.obj b) :
    (chartTransfer (X := X) V b x).IsContinuous (SimplicialSpaceEtaleSite.topology _ ⊤)
        (SimplicialSpaceEtaleSite.topology X ⊤) ∧
      (chartTransfer (X := X) V b x).IsCocontinuous (SimplicialSpaceEtaleSite.topology _ ⊤)
        (SimplicialSpaceEtaleSite.topology X ⊤) := by
  have hP : ∀ ⦃V U W : AlgSpace.{u}⦄ (t : V ⟶ U) (q : U ⟶ W), IsEtaleSpaceHom t →
    (⊤ : MorphismProperty AlgSpace.{u}) q → (⊤ : MorphismProperty AlgSpace.{u}) (t ≫ q) :=
    fun _ _ _ _ _ _ _ => trivial
  refine isContinuous_isCocontinuous_chartFunctor _ _ _ _ (isLiftedTopology_source _ ⊤ hP) ?_
  intro a V t ht
  obtain ⟨a', φ, -, h₂⟩ := exists_isCartesianLiftOf_source hP a t ht
  exact ⟨a', φ, h₂, inferInstanceAs (IsIso (𝟙 b))⟩

/-- Cohomology classes over a sheaf of sets on the étale site of a diagram of algebraic spaces die
after a covering of a single space `V`, when the diagram contracts to an index over which `V` has a
section. -/
theorem exists_covering_ext_eq_zero_of_contraction
    {C : Type} [SmallCategory C] (X : Cᵒᵖ ⥤ AlgSpace.{u})
    [HasExt.{w} (Sheaf (SimplicialSpaceEtaleSite.topology X) AddCommGrpCat.{u + 1})]
    (L : Sheaf (SimplicialSpaceEtaleSite.topology X) (Type (u + 1)))
    (K : Sheaf (SimplicialSpaceEtaleSite.topology X) AddCommGrpCat.{u + 1})
    (K' : Sheaf (SimplicialSpaceEtaleSite.topology X ⊤) AddCommGrpCat.{u + 1})
    (θ : K ⟶ ((chartInclusion X @IsEtaleSpaceHom).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (SimplicialSpaceEtaleSite.topology X) (SimplicialSpaceEtaleSite.topology X ⊤)).obj K')
    [IsIso θ]
    (hK' : ∀ {a b : SimplicialSpaceEtaleSite X ⊤} (β : a ⟶ b), IsIso β.hom.left →
      IsIso (K'.obj.map β.op))
    (U : SimplicialSpaceEtaleSite X) (p : L.obj.obj (op U))
    (V : AlgSpace.{u}) (s : V ⟶ U.obj.left)
    (J : Cᵒᵖ ⥤ Cᵒᵖ) (ι : J ⟶ 𝟭 _) (v : J ⟶ (Functor.const _).obj U.obj.right)
    (n : ℕ) (ξ : Ext.{w} (freeAbelianSheafOn (SimplicialSpaceEtaleSite.topology X) L) K (n + 1)) :
    ∃ R ∈ etaleSpaceCoverings.{u} V, ∀ ⦃V' : AlgSpace.{u}⦄ (t : V' ⟶ V), R t →
      ∀ (L' : Sheaf (SimplicialSpaceEtaleSite.topology X) (Type (u + 1))) (m : L' ⟶ L)
        (lam : ∀ a : SimplicialSpaceEtaleSite X, L'.obj.obj (op a) → (a.obj.left ⟶ V'))
        (_ : ∀ {a b : SimplicialSpaceEtaleSite X} (r : a ⟶ b) (y : L'.obj.obj (op b)),
          lam a (L'.obj.map r.op y) = r.hom.left ≫ lam b y)
        (q : ∀ a : SimplicialSpaceEtaleSite X,
          L'.obj.obj (op a) → (a.obj.left ⟶ X.obj (J.obj a.obj.right)))
        (_ : ∀ {a b : SimplicialSpaceEtaleSite X} (r : a ⟶ b) (y : L'.obj.obj (op b)),
          q a (L'.obj.map r.op y) ≫ X.map (J.map r.hom.right) = r.hom.left ≫ q b y)
        (_ : ∀ a y, q a y ≫ X.map (ι.app a.obj.right) = a.obj.hom)
        (_ : ∀ a y, q a y ≫ X.map (v.app a.obj.right) = lam a y ≫ t ≫ s ≫ U.obj.hom)
        (_ : ∀ (a : SimplicialSpaceEtaleSite X) (y : L'.obj.obj (op a)),
          ∃ (E : SimplicialSpaceEtaleSite X) (k : a ⟶ U) (d₀ d₁ : E ⟶ U)
            (l : a.obj.left ⟶ E.obj.left) (g : J.obj a.obj.right ⟶ E.obj.right),
            L.obj.map k.op p = m.hom.app (op a) y ∧ L.obj.map d₀.op p = L.obj.map d₁.op p ∧
            q a y ≫ X.map g = l ≫ E.obj.hom ∧ l ≫ d₀.hom.left = k.hom.left ∧
            l ≫ d₁.hom.left = lam a y ≫ t ≫ s ∧
            g ≫ d₀.hom.right = ι.app a.obj.right ≫ k.hom.right ∧
            g ≫ d₁.hom.right = v.app a.obj.right),
        (Ext.mk₀ (freeAbelianSheafOnMap (SimplicialSpaceEtaleSite.topology X) m)).comp ξ
          (zero_add _) = 0 := by
  let G := SimplicialSpaceEtaleSite ((Functor.const (Discrete PUnit.{1})ᵒᵖ).obj V) ⊤
  let JG : GrothendieckTopology G := SimplicialSpaceEtaleSite.topology _ ⊤
  let JT := SimplicialSpaceEtaleSite.topology X
  let JB := SimplicialSpaceEtaleSite.topology X ⊤
  let r := chartInclusion X @IsEtaleSpaceHom
  let i : G ⥤ SimplicialSpaceEtaleSite X ⊤ := chartTransfer V U.obj.right (s ≫ U.obj.hom)
  have hi := isContinuous_isCocontinuous_chartTransfer (X := X) V U.obj.right (s ≫ U.obj.hom)
  have : i.IsContinuous JG JB := hi.1
  have : i.IsCocontinuous JG JB := hi.2
  have : RepresentablyFlat r := representablyFlat_chartInclusion X
  have : PreservesFiniteLimits (r.sheafPullback AddCommGrpCat.{u + 1} JT JB) :=
    preservesFiniteLimits_sheafPullback_small r JT JB
  have : PreservesFiniteColimits (r.sheafPullback AddCommGrpCat.{u + 1} JT JB) :=
    preservesFiniteColimits_sheafPullback_small r JT JB
  have : (r.sheafPullback AddCommGrpCat.{u + 1} JT JB).Additive :=
    additive_sheafPullback_small r JT JB
  have : (i.sheafPushforwardContinuous AddCommGrpCat.{u + 1} JG JB).Additive :=
    additive_sheafPushforward_small i JG JB
  have : PreservesFiniteColimits (i.sheafPushforwardContinuous AddCommGrpCat.{u + 1} JG JB) :=
    preservesFiniteColimits_sheafPushforward_small i JG JB
  have : PreservesFiniteLimits (i.sheafPushforwardContinuous AddCommGrpCat.{u + 1} JG JB) :=
    preservesFiniteLimits_sheafPushforward_small i JG JB
  let _ : HasExt.{u + 2} (Sheaf JG AddCommGrpCat.{u + 1}) := HasExt.standard _
  let Vt : G := ⟨⟨V, op ⟨PUnit.unit⟩, 𝟙 V⟩, trivial⟩
  let f : i.obj Vt ⟶ r.obj U := ObjectProperty.homMk
    { left := s
      right := 𝟙 _
      w := by
        change s ≫ U.obj.hom = (𝟙 V ≫ s ≫ U.obj.hom) ≫ X.map (𝟙 _)
        rw [X.map_id, Category.comp_id, Category.id_comp] }
  let ZL := freeAbelianSheafOn JT L
  let z : ((r.sheafPullback AddCommGrpCat.{u + 1} JT JB).obj ZL).obj.obj (op (r.obj U)) :=
    ((r.sheafAdjunctionContinuous AddCommGrpCat.{u + 1} JT JB).unit.app ZL).hom.app (op U)
      ((freeUnit.{u + 1} JT L.obj).app (op U) p)
  obtain ⟨gV, hgV⟩ := exists_sectionAt JG (W := Vt)
    (F := (r.sheafPullback AddCommGrpCat.{u + 1} JT JB ⋙
      i.sheafPushforwardContinuous AddCommGrpCat.{u + 1} JG JB).obj ZL)
    (((r.sheafPullback AddCommGrpCat.{u + 1} JT JB).obj ZL).obj.map f.op z)
  obtain ⟨S, hS, hz⟩ := exists_covering_ext_eq_zero JG n ((Ext.mk₀ gV).comp
    (ξ.mapExactFunctor (r.sheafPullback AddCommGrpCat.{u + 1} JT JB ⋙
      i.sheafPushforwardContinuous AddCommGrpCat.{u + 1} JG JB)) (zero_add _))
  obtain ⟨R, hR, hRS⟩ := ((isLiftedTopology_iff _ _ _).1
    (isLiftedTopology_source ((Functor.const (Discrete PUnit.{1})ᵒᵖ).obj V) ⊤
      fun _ _ _ _ _ _ _ => trivial) Vt S).1 hS
  refine ⟨R, hR, fun V' t ht L' m lam hlam q hq hqι hqv H => ?_⟩
  obtain ⟨W, φ, hφS, hφ⟩ := hRS t ht
  obtain ⟨-, e, he⟩ := (isCartesianLiftOf_iff _ _ _).1 hφ
  have hP : ∀ ⦃V U W : AlgSpace.{u}⦄ (t : V ⟶ U) (q : U ⟶ W), IsEtaleSpaceHom t →
    IsEtaleSpaceHom q → IsEtaleSpaceHom (t ≫ q) := fun _ _ _ => isEtaleSpaceHom_comp
  let _ : HasExt.{u + 2} (Sheaf (localizedTopology JT L') AddCommGrpCat.{u + 1}) := HasExt.standard _
  have hyo : ∀ {x x' : CostructuredArrow (yoneda (C := SimplicialSpaceEtaleSite X)) L'.obj}
      (ψ : x ⟶ x'), yonedaEquiv x.hom = L'.obj.map ψ.left.op (yonedaEquiv x'.hom) := fun ψ => by
    rw [← CostructuredArrow.w ψ, yonedaEquiv_naturality]
  let τj : CostructuredArrow.proj (yoneda (C := SimplicialSpaceEtaleSite X)) L'.obj ⋙
        SimplicialSpaceEtaleSite.source ⟶
      (CostructuredArrow.proj (yoneda (C := SimplicialSpaceEtaleSite X)) L'.obj ⋙
        chartIndex X _ ⋙ J) ⋙ X :=
    { app := fun x => q x.left (yonedaEquiv x.hom)
      naturality := fun x x' ψ => by
        refine (hq ψ.left (yonedaEquiv x'.hom)).symm.trans ?_
        exact congrArg (fun y => q x.left y ≫ X.map (J.map ψ.left.hom.right)) (hyo ψ).symm }
  let τq : CostructuredArrow.proj (yoneda (C := SimplicialSpaceEtaleSite X)) L'.obj ⋙
        SimplicialSpaceEtaleSite.source ⟶
      (CostructuredArrow.proj (yoneda (C := SimplicialSpaceEtaleSite X)) L'.obj ⋙
        chartIndex X _ ⋙ (Functor.const _).obj (op ⟨PUnit.unit⟩)) ⋙
          (Functor.const (Discrete PUnit.{1})ᵒᵖ).obj V :=
    { app := fun x => lam x.left (yonedaEquiv x.hom) ≫ t
      naturality := fun x x' ψ => by
        have h : lam x.left (yonedaEquiv x.hom) = ψ.left.hom.left ≫ lam x'.left (yonedaEquiv x'.hom) :=
          (congrArg (lam x.left) (hyo ψ)).trans (hlam ψ.left _)
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) h.symm)).trans
          (Category.comp_id _).symm }
  let j := chartFunctor _ _ τj
  let qf := chartFunctor _ _ τq
  have hj := isContinuous_isCocontinuous_elementsChartFunctor (X' := X) _ hP L' J τj
  have hqf := isContinuous_isCocontinuous_elementsChartFunctor
    (X' := (Functor.const (Discrete PUnit.{1})ᵒᵖ).obj V) _ hP L' _ τq
  have : j.IsContinuous (localizedTopology JT L') JB := hj.1
  have : j.IsCocontinuous (localizedTopology JT L') JB := hj.2
  have : qf.IsContinuous (localizedTopology JT L') JG := hqf.1
  have : qf.IsCocontinuous (localizedTopology JT L') JG := hqf.2
  have : PreservesFiniteColimits
      (j.sheafPushforwardContinuous AddCommGrpCat.{u + 1} (localizedTopology JT L') JB) :=
    preservesFiniteColimits_sheafPushforward_small j _ JB
  have : PreservesFiniteColimits
      (qf.sheafPushforwardContinuous AddCommGrpCat.{u + 1} (localizedTopology JT L') JG) :=
    preservesFiniteColimits_sheafPushforward_small qf _ JG
  let ι' : j ⟶ CostructuredArrow.proj (yoneda (C := SimplicialSpaceEtaleSite X)) L'.obj ⋙ r :=
    { app := fun x => ObjectProperty.homMk
        { left := 𝟙 _
          right := ι.app x.left.obj.right
          w := (Category.id_comp _).trans (hqι _ _).symm }
      naturality := fun x x' ψ => by
        apply InducedCategory.hom_ext
        apply CommaMorphism.ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact ι.naturality ψ.left.hom.right }
  let v' : j ⟶ qf ⋙ i :=
    { app := fun x => ObjectProperty.homMk
        { left := 𝟙 _
          right := v.app x.left.obj.right
          w := (Category.id_comp _).trans
            ((Category.assoc _ _ _).trans (hqv x.left (yonedaEquiv x.hom)).symm) }
      naturality := fun x x' ψ => by
        apply InducedCategory.hom_ext
        apply CommaMorphism.ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact v.naturality ψ.left.hom.right }
  have hWφ : φ.hom.left = W.obj.hom := (Category.comp_id _).symm.trans (φ.hom.w.trans (Category.comp_id _))
  let ρ : qf ⟶ (Functor.const _).obj W :=
    { app := fun x => ObjectProperty.homMk
        { left := lam x.left (yonedaEquiv x.hom) ≫ e.inv
          right := 𝟙 _
          w := by
            refine Eq.trans ?_ (Category.comp_id _).symm
            change (lam x.left (yonedaEquiv x.hom) ≫ e.inv) ≫ W.obj.hom =
              lam x.left (yonedaEquiv x.hom) ≫ t
            rw [← hWφ]
            refine (Category.assoc _ _ _).trans (congrArg (lam x.left (yonedaEquiv x.hom) ≫ ·) ?_)
            exact (congrArg (e.inv ≫ ·) he.symm).trans (e.inv_hom_id_assoc t) }
      naturality := fun x x' ψ => by
        apply InducedCategory.hom_ext
        apply CommaMorphism.ext
        · have h : lam x.left (yonedaEquiv x.hom) = ψ.left.hom.left ≫ lam x'.left (yonedaEquiv x'.hom) :=
            (congrArg (lam x.left) (hyo ψ)).trans (hlam ψ.left _)
          exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.inv) h.symm)).trans
            (Category.comp_id _).symm
        · exact Subsingleton.elim _ _ }
  refine freeAbelianSheaf_ext_eq_zero_of_homotopy JT JB JG m r j qf i ι' v' K' θ
    (fun x => hK' _ (inferInstanceAs (IsIso (𝟙 _)))) W ρ p (i.map φ ≫ f) ?_ ξ
    (freeAbelianSheafAtMap JG φ ≫ gV) ?_ ?_
  · intro x
    obtain ⟨E, k, d₀, d₁, l, g, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := H x.left (yonedaEquiv x.hom)
    refine ⟨E, k, d₀, d₁, ObjectProperty.homMk { left := l, right := g, w := h₃.symm }, h₁, h₂,
      ?_, ?_⟩
    · apply InducedCategory.hom_ext
      apply CommaMorphism.ext
      · exact h₄.trans (Category.id_comp _).symm
      · exact h₆
    · apply InducedCategory.hom_ext
      apply CommaMorphism.ext
      · refine h₅.trans ?_
        change _ = 𝟙 _ ≫ (lam x.left (yonedaEquiv x.hom) ≫ e.inv) ≫ φ.hom.left ≫ s
        have h : φ.hom.left = e.hom ≫ t := he.symm
        rw [h, Category.id_comp, Category.assoc, Category.assoc, e.inv_hom_id_assoc]
      · refine h₇.trans ?_
        change _ = v.app _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
        rw [Category.comp_id, Category.comp_id]
        exact (Category.comp_id _).symm
  · refine (sectionAt_eq JG _).symm.trans ((sectionAt_map JG φ gV).trans ?_)
    rw [hgV]
    change ((r.sheafPullback AddCommGrpCat.{u + 1} JT JB).obj ZL).obj.map (i.map φ).op
      (((r.sheafPullback AddCommGrpCat.{u + 1} JT JB).obj ZL).obj.map f.op z) = _
    rw [op_comp, Functor.map_comp]
    rfl
  · exact (Ext.mk₀_comp_mk₀_assoc _ _ _).symm.trans (hz φ hφS)

end HodgeAtoms.Stack
