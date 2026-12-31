module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.fibre_rank
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition.dimension_independence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison_public.schemeStackCartesianComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.yoneda_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stack_product_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_pullback_space_rep
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Product
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.SubschemeDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.IntegralPushforwardCylinder

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

universe u

/-- An equivalence of pseudofunctors is an equivalence on every fibre. -/
theorem isEquivalence_app_of_bicategoricalEquivalence {P Q : SchPseudofunctor.{u}}
    (e : Bicategory.Equivalence P Q) (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((e.hom.app b).toFunctor).IsEquivalence := by
  have η := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e.unit b)
  have κ := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e.counit b)
  exact (CategoryTheory.Equivalence.mk (e.hom.app b).toFunctor (e.inv.app b).toFunctor η
    κ).isEquivalence_functor

/-- A representable map from an algebraic space, read on a scheme through two equivalences
with the same target, is still representable with the same property. -/
theorem isRepresentableWith_vcomp_equivalences {X : StackInGroupoids.{u}} {V : AlgSpace.{u}}
    {W : Scheme.{u}} {P : SchPseudofunctor.{u}}
    (E : Bicategory.Equivalence (schemeStack W).toSchPseudofunctor P)
    (F : Bicategory.Equivalence (ofAlgSpace V).toSchPseudofunctor P)
    (c : (ofAlgSpace V).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    {Q : BaseHomProperty.{u}} (hc : IsRepresentableWith Q c) :
    IsRepresentableWith Q (F := (schemeStack W).toSchPseudofunctor) (G := X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.vcomp
        (F := (schemeStack W).toSchPseudofunctor) (G := (ofAlgSpace V).toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.vcomp
          (F := (schemeStack W).toSchPseudofunctor) (G := P)
          (H := (ofAlgSpace V).toSchPseudofunctor) E.hom F.inv) c) := by
  let ee : StackInGroupoids.Hom (schemeStack W) (ofAlgSpace V) :=
    Pseudofunctor.StrongTrans.vcomp (F := (schemeStack W).toSchPseudofunctor) (G := P)
      (H := (ofAlgSpace V).toSchPseudofunctor) E.hom F.inv
  have hee : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv ee := by
    refine (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff ee).mpr
      fun T => ?_
    have h1 := isEquivalence_app_of_bicategoricalEquivalence E ⟨op T⟩
    have h2 : ((F.inv.app ⟨op T⟩).toFunctor).IsEquivalence :=
      isEquivalence_app_of_bicategoricalEquivalence F.symm ⟨op T⟩
    exact Functor.isEquivalence_trans (E.hom.app ⟨op T⟩).toFunctor (F.inv.app ⟨op T⟩).toFunctor
  exact IsRepresentableWith.precomp_fiberwiseEquiv ee hee c hc

/-- Reading a chart through two equivalences, in a bicategory. -/
theorem nonempty_chart_projection_iso {C : Type*} [Bicategory C] {W P R D X U : C}
    (E : W ⟶ P) (F : Bicategory.Equivalence R P) (c : R ⟶ D) (π : D ⟶ X) (p : P ⟶ U)
    (α : U ⟶ X) (e₁ : c ≫ π ≅ F.hom ≫ (p ≫ α)) (k : W ⟶ U) (ep : E ≫ p ≅ k) :
    Nonempty (((E ≫ F.inv) ≫ c) ≫ π ≅ k ≫ α) :=
  ⟨α_ (E ≫ F.inv) c π ≪≫ Bicategory.whiskerLeftIso (E ≫ F.inv) e₁ ≪≫ α_ E F.inv _ ≪≫
    Bicategory.whiskerLeftIso E ((α_ F.inv F.hom (p ≫ α)).symm ≪≫
      Bicategory.whiskerRightIso F.counit (p ≫ α) ≪≫ λ_ (p ≫ α)) ≪≫ (α_ E p α).symm ≪≫
    Bicategory.whiskerRightIso ep α⟩

/-- **A smooth chart of a fibre product over a scheme.** Smooth charts `α` and `β` of the two
factors give a smooth chart of the fibre product by the fibre product of the chart schemes. -/
theorem exists_productChart {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X (schemeStack S)) (g : StackInGroupoids.Hom Z (schemeStack S))
    {U V : Scheme.{u}} (α : StackInGroupoids.Hom (schemeStack U) X)
    (β : StackInGroupoids.Hom (schemeStack V) Z)
    (hαs : IsRepresentableWith (HoldsViaSome @Smooth) α)
    (hαj : IsRepresentableWith (HoldsViaSome @Surjective) α)
    (hβs : IsRepresentableWith (HoldsViaSome @Smooth) β)
    (hβj : IsRepresentableWith (HoldsViaSome @Surjective) β)
    (ρ : U ⟶ S) (φ : V ⟶ S)
    (hρ : Pseudofunctor.StrongTrans.vcomp α f = schemeStackMap ρ)
    (hφ : Pseudofunctor.StrongTrans.vcomp β g = schemeStackMap φ) :
    ∃ γ : StackInGroupoids.Hom (schemeStack (pullback ρ φ)) (twoFibreProductStack f g),
      IsRepresentableWith (HoldsViaSome @Smooth) γ ∧
      IsRepresentableWith (HoldsViaSome @Surjective) γ ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack (pullback ρ φ)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp γ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (pullback.fst ρ φ)) α)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack (pullback ρ φ)).toSchPseudofunctor) (G := Z.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp γ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (pullback.snd ρ φ)) β)) := by
  obtain ⟨E, ⟨ep⟩, ⟨eq⟩⟩ :
      ∃ E : Bicategory.Equivalence (schemeStack (pullback ρ φ)).toSchPseudofunctor
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} (Pseudofunctor.StrongTrans.vcomp α f)
            (Pseudofunctor.StrongTrans.vcomp β g)),
        Nonempty (E.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} _ _ ≅
          schemeStackMap (pullback.fst ρ φ)) ∧
        Nonempty (E.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} _ _ ≅
          schemeStackMap (pullback.snd ρ φ)) := by
    rw [hρ, hφ]
    obtain ⟨E, ep, eq, -⟩ := schemeStackCartesianComparison ρ φ (pullback.snd ρ φ)
      (pullback.fst ρ φ) (IsPullback.of_hasPullback ρ φ)
    exact ⟨E, ⟨ep⟩, ⟨eq⟩⟩
  obtain ⟨R⟩ : Nonempty (SpaceRep (Pseudofunctor.StrongTrans.vcomp α f)
      (Pseudofunctor.StrongTrans.vcomp β g)) := by
    rw [hρ, hφ]
    obtain ⟨R, -⟩ := spaceRep_schemePullback ρ φ
    exact ⟨R⟩
  obtain ⟨c, e₁, e₂, -, hcs, hcj⟩ :=
    twoFibreProduct_atlasComparison_smoothSurj f g α β hαs hαj hβs hβj R
  let V' : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  have h1 := isRepresentableWith_vcomp_equivalences (V := V') E R.bicategoricalEquivalence c hcs
  have h2 := isRepresentableWith_vcomp_equivalences (V := V') E R.bicategoricalEquivalence c hcj
  obtain ⟨i₁⟩ := nonempty_chart_projection_iso (C := SchPseudofunctor.{u}) E.hom
    R.bicategoricalEquivalence c (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) _ α e₁ _ ep
  obtain ⟨i₂⟩ := nonempty_chart_projection_iso (C := SchPseudofunctor.{u}) E.hom
    R.bicategoricalEquivalence c (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) _ β e₂ _ eq
  exact ⟨_, h1, h2, ⟨i₁⟩, ⟨i₂⟩⟩

/-- A morphism in a fibre of a discrete pseudofunctor joins equal objects. -/
theorem discreteFibre_eq {P : SchemePresheaf.{u}} {T : Scheme.{u}}
    {x y : (Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨op T⟩} (h : x ⟶ y) : x = y := by
  have h' := hom_eq P (T := T) h
  exact congrArg (fun a => (⟨⟨a⟩⟩ : ULift.{u + 1} (Discrete (P.obj (op T))))) h'

/-- Two morphisms in a fibre of a discrete pseudofunctor are equal. -/
theorem discreteFibre_hom {P : SchemePresheaf.{u}} {T : Scheme.{u}}
    {x y : (Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨op T⟩} (m n : x ⟶ y) : m = n := by
  let x' : ULift.{u + 1} (Discrete (P.obj (op T))) := x
  let y' : ULift.{u + 1} (Discrete (P.obj (op T))) := y
  exact Subsingleton.elim (α := x'.down ⟶ y'.down) m n

/-- An endomorphism in a fibre of a discrete pseudofunctor is the identity. -/
theorem discreteFibre_end {P : SchemePresheaf.{u}} {T : Scheme.{u}}
    (x : (Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨op T⟩) (k : x ⟶ x) : k = 𝟙 x := by
  let x' : ULift.{u + 1} (Discrete (P.obj (op T))) := x
  exact Subsingleton.elim (α := x'.down ⟶ x'.down) k (𝟙 x)

/-- Isomorphic objects of a categorical pullback of categories with only identity arrows are
equal. -/
theorem categoricalPullback_eq_of_iso {A B C : Type*} [Category A] [Category B] [Category C]
    {F : A ⥤ C} {G : B ⥤ C}
    (hA : ∀ {a a' : A}, (a ⟶ a') → a = a') (hA₁ : ∀ (a : A) (k : a ⟶ a), k = 𝟙 a)
    (hB : ∀ {b b' : B}, (b ⟶ b') → b = b') (hB₁ : ∀ (b : B) (k : b ⟶ b), k = 𝟙 b)
    {c c' : CategoricalPullback F G} (i : c ≅ c') : c = c' := by
  obtain ⟨x, y, φ⟩ := c
  obtain ⟨x', y', φ'⟩ := c'
  obtain rfl : x = x' := hA i.hom.fst
  obtain rfl : y = y' := hB i.hom.snd
  have h := i.hom.w
  rw [hA₁ _ i.hom.fst, hB₁ _ i.hom.snd] at h
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  obtain rfl : φ = φ' := Iso.ext h.symm
  rfl

/-- The points of a representing space over two scheme stacks are the objects of the fibre
product. -/
theorem SpaceRep.objOf_bijective_of_scheme {W : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {f : (schemeStack W).toSchPseudofunctor.StrongTrans G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t)
    (b : Scheme.{u}ᵒᵖ) : Function.Bijective (R.objOf (b := b)) := by
  refine ⟨fun x y h => ?_, fun c => ⟨R.pointOf c, ?_⟩⟩
  · rw [← R.pointOf_objOf x, ← R.pointOf_objOf y, h]
  · obtain ⟨i⟩ := R.objOf_pointOf_iso c
    exact categoricalPullback_eq_of_iso
      (fun h => discreteFibre_eq (P := yoneda.obj W) (T := b.unop) h)
      (fun a k => discreteFibre_end (P := yoneda.obj W) (T := b.unop) a k)
      (fun h => discreteFibre_eq (P := yoneda.obj T) (T := b.unop) h)
      (fun a k => discreteFibre_end (P := yoneda.obj T) (T := b.unop) a k) i

/-- A map from a discrete pseudofunctor into the fibre product is a map into the representing
space. -/
theorem SpaceRep.exists_hom_of_map {U T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {α : (schemeStack U).toSchPseudofunctor ⟶ G} {t : (schemeStack T).toSchPseudofunctor ⟶ G}
    (R : SpaceRep α t) {P : SchemePresheaf.{u}}
    (m : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} α t) :
    ∃ h : P ⟶ R.space, ∀ (b : Scheme.{u}ᵒᵖ) (y : P.obj b),
      R.objOf (h.app b y) = (m.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (P.obj b)) from ⟨⟨y⟩⟩) := by
  refine ⟨homOfStrongTrans (m ≫ R.bicategoricalEquivalence.inv), fun b y => ?_⟩
  set c := (m.app ⟨b⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (P.obj b)) from ⟨⟨y⟩⟩)
    with hc
  set z := (R.bicategoricalEquivalence.inv.app ⟨b⟩).toFunctor.obj c with hz
  have h1 : (homOfStrongTrans (m ≫ R.bicategoricalEquivalence.inv)).app b y =
      Pseudofunctor.ofPresheaf.objEquiv (P := R.space) b z :=
    homOfStrongTrans_app (m ≫ R.bicategoricalEquivalence.inv) b y
  have h2 : R.objOf ((homOfStrongTrans (m ≫ R.bicategoricalEquivalence.inv)).app b y) =
      (R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.obj z := by
    rw [h1]
    exact (R.bicategoricalEquivalence_hom_app_obj b z).symm
  rw [h2]
  have κ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    R.bicategoricalEquivalence.counit ⟨b⟩)).app c
  exact categoricalPullback_eq_of_iso
    (fun h => discreteFibre_eq (P := yoneda.obj U) (T := b.unop) h)
    (fun a k => discreteFibre_end (P := yoneda.obj U) (T := b.unop) a k)
    (fun h => discreteFibre_eq (P := yoneda.obj T) (T := b.unop) h)
    (fun a k => discreteFibre_end (P := yoneda.obj T) (T := b.unop) a k) κ

/-- **The fibre of a product chart is the product of the fibres of the two charts.** -/
theorem exists_iso_pullback_fibreSpaces {S W U V T : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X (schemeStack S)) (g : StackInGroupoids.Hom Z (schemeStack S))
    (α : StackInGroupoids.Hom (schemeStack U) X) (β : StackInGroupoids.Hom (schemeStack V) Z)
    (pr₁ : W ⟶ U) (pr₂ : W ⟶ V) (ρ : U ⟶ S) (φ : V ⟶ S) (hsq : IsPullback pr₁ pr₂ ρ φ)
    (hρ : Pseudofunctor.StrongTrans.vcomp α f = schemeStackMap ρ)
    (hφ : Pseudofunctor.StrongTrans.vcomp β g = schemeStackMap φ)
    (γ : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack f g))
    (i₁ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack W).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp γ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g))
      (Pseudofunctor.StrongTrans.vcomp (schemeStackMap pr₁) α))
    (i₂ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack W).toSchPseudofunctor) (G := Z.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp γ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g))
      (Pseudofunctor.StrongTrans.vcomp (schemeStackMap pr₂) β))
    (x : (schemeStack T).toSchPseudofunctor.StrongTrans
      (twoFibreProductStack f g).toSchPseudofunctor)
    (R₁ : SpaceRep α (Pseudofunctor.StrongTrans.vcomp x
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g)))
    (R₂ : SpaceRep β (Pseudofunctor.StrongTrans.vcomp x
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)))
    (R : SpaceRep γ x) :
    ∃ e : R.space ≅ pullback R₁.toBase R₂.toBase,
      e.hom ≫ pullback.fst _ _ ≫ R₁.toBase = R.toBase ∧
      ∀ (b : Scheme.{u}ᵒᵖ) (r : R.space.obj b),
        pt (yoneda.obj W) (T := b.unop) (R.objOf r).fst ≫ pr₁ =
          pt (yoneda.obj U) (T := b.unop)
            (R₁.objOf ((e.hom ≫ pullback.fst _ _).app b r)).fst ∧
        pt (yoneda.obj W) (T := b.unop) (R.objOf r).fst ≫ pr₂ =
          pt (yoneda.obj V) (T := b.unop)
            (R₂.objOf ((e.hom ≫ pullback.snd _ _).app b r)).fst := by
  let H : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} γ x := R.bicategoricalEquivalence.hom
  let q : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶
      (schemeStack T).toSchPseudofunctor := H ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} γ x
  let w₀ : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶
      (schemeStack W).toSchPseudofunctor := H ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} γ x
  let κ : w₀ ≫ (γ : (schemeStack W).toSchPseudofunctor ⟶
        (twoFibreProductStack f g).toSchPseudofunctor) ≅
      q ≫ (x : (schemeStack T).toSchPseudofunctor ⟶
        (twoFibreProductStack f g).toSchPseudofunctor) :=
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso H (TauCeti.Stack.twoFiberProduct.iso γ x) ≪≫
      (α_ _ _ _).symm
  let θ₁ : (w₀ ≫ (schemeStackMap pr₁ : (schemeStack W).toSchPseudofunctor ⟶
        (schemeStack U).toSchPseudofunctor)) ≫ (α : (schemeStack U).toSchPseudofunctor ⟶
        X.toSchPseudofunctor) ≅
      q ≫ ((x : (schemeStack T).toSchPseudofunctor ⟶
        (twoFibreProductStack f g).toSchPseudofunctor) ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) :=
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso w₀ i₁.symm ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso κ _ ≪≫ α_ _ _ _
  let θ₂ : (w₀ ≫ (schemeStackMap pr₂ : (schemeStack W).toSchPseudofunctor ⟶
        (schemeStack V).toSchPseudofunctor)) ≫ (β : (schemeStack V).toSchPseudofunctor ⟶
        Z.toSchPseudofunctor) ≅
      q ≫ ((x : (schemeStack T).toSchPseudofunctor ⟶
        (twoFibreProductStack f g).toSchPseudofunctor) ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) :=
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso w₀ i₂.symm ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso κ _ ≪≫ α_ _ _ _
  obtain ⟨h₁, hh₁⟩ := R₁.exists_hom_of_map
    (TauCeti.Stack.twoFiberProduct.lift _ _ _ _ θ₁)
  obtain ⟨h₂, hh₂⟩ := R₂.exists_hom_of_map
    (TauCeti.Stack.twoFiberProduct.lift _ _ _ _ θ₂)
  -- the two objects attached to an object of the fibre of `γ`
  let Φ₁ : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback (γ.app ⟨b⟩).toFunctor (x.app ⟨b⟩).toFunctor →
      CategoricalPullback (α.app ⟨b⟩).toFunctor ((Pseudofunctor.StrongTrans.vcomp x
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g)).app ⟨b⟩).toFunctor := fun b c =>
    { fst := ((schemeStackMap pr₁).app ⟨b⟩).toFunctor.obj c.fst
      snd := c.snd
      iso := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp i₁ ⟨b⟩)).app c.fst).symm ≪≫
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g).app ⟨b⟩).toFunctor.mapIso c.iso }
  let Φ₂ : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback (γ.app ⟨b⟩).toFunctor (x.app ⟨b⟩).toFunctor →
      CategoricalPullback (β.app ⟨b⟩).toFunctor ((Pseudofunctor.StrongTrans.vcomp x
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)).app ⟨b⟩).toFunctor := fun b c =>
    { fst := ((schemeStackMap pr₂).app ⟨b⟩).toFunctor.obj c.fst
      snd := c.snd
      iso := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp i₂ ⟨b⟩)).app c.fst).symm ≪≫
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g).app ⟨b⟩).toFunctor.mapIso c.iso }
  have hobj : ∀ (b : Scheme.{u}ᵒᵖ) (r : R.space.obj b),
      (H.app ⟨b⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨r⟩⟩) =
        R.objOf r := fun b r => R.bicategoricalEquivalence_hom_app_obj b _
  have e₁ : ∀ b r, R₁.objOf (h₁.app b r) = Φ₁ b (R.objOf r) := fun b r => by
    rw [hh₁ b r, ← hobj b r]
    refine categoricalPullback_eq_of_iso
      (fun h => discreteFibre_eq (P := yoneda.obj U) (T := b.unop) h)
      (fun a k => discreteFibre_end (P := yoneda.obj U) (T := b.unop) a k)
      (fun h => discreteFibre_eq (P := yoneda.obj T) (T := b.unop) h)
      (fun a k => discreteFibre_end (P := yoneda.obj T) (T := b.unop) a k)
      (CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_)
    simp [θ₁, κ, Φ₁, w₀, q, TauCeti.Stack.twoFiberProduct.lift,
      TauCeti.Stack.twoFiberProduct.liftApp, TauCeti.Stack.twoFiberProduct.iso]
    erw [Category.id_comp]
    rfl
  have e₂ : ∀ b r, R₂.objOf (h₂.app b r) = Φ₂ b (R.objOf r) := fun b r => by
    rw [hh₂ b r, ← hobj b r]
    refine categoricalPullback_eq_of_iso
      (fun h => discreteFibre_eq (P := yoneda.obj V) (T := b.unop) h)
      (fun a k => discreteFibre_end (P := yoneda.obj V) (T := b.unop) a k)
      (fun h => discreteFibre_eq (P := yoneda.obj T) (T := b.unop) h)
      (fun a k => discreteFibre_end (P := yoneda.obj T) (T := b.unop) a k)
      (CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_)
    simp [θ₂, κ, Φ₂, w₀, q, TauCeti.Stack.twoFiberProduct.lift,
      TauCeti.Stack.twoFiberProduct.liftApp, TauCeti.Stack.twoFiberProduct.iso]
    erw [Category.id_comp]
    rfl
  have hbase : h₁ ≫ R₁.toBase = R.toBase := by
    ext b r
    change pt (yoneda.obj T) (T := b.unop) (R₁.objOf (h₁.app b r)).snd =
      pt (yoneda.obj T) (T := b.unop) (R.objOf r).snd
    rw [e₁]
  have hbase₂ : h₂ ≫ R₂.toBase = R.toBase := by
    ext b r
    change pt (yoneda.obj T) (T := b.unop) (R₂.objOf (h₂.app b r)).snd =
      pt (yoneda.obj T) (T := b.unop) (R.objOf r).snd
    rw [e₂]
  have inj : ∀ b : Scheme.{u}ᵒᵖ, ∀ c c' : CategoricalPullback (γ.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor, Φ₁ b c = Φ₁ b c' → Φ₂ b c = Φ₂ b c' → c = c' := by
    rintro b ⟨w, t, i⟩ ⟨w', t', i'⟩ h1 h2
    have hw1 : pt (yoneda.obj W) (T := b.unop) w ≫ pr₁ =
        pt (yoneda.obj W) (T := b.unop) w' ≫ pr₁ := by
      have z := congrArg (fun c => pt (yoneda.obj U) (T := b.unop) c.fst) h1
      exact z
    have hw2 : pt (yoneda.obj W) (T := b.unop) w ≫ pr₂ =
        pt (yoneda.obj W) (T := b.unop) w' ≫ pr₂ := by
      have z := congrArg (fun c => pt (yoneda.obj V) (T := b.unop) c.fst) h2
      exact z
    obtain rfl : w = w' := congrArg (fun a => (⟨⟨a⟩⟩ : ULift.{u + 1}
      (Discrete (b.unop ⟶ W)))) (hsq.hom_ext hw1 hw2)
    obtain rfl : t = t' := congrArg (fun c => c.snd) h1
    have k1 := eq_of_heq (CategoricalPullback.mk.inj h1).2.2
    have k2 := eq_of_heq (CategoricalPullback.mk.inj h2).2.2
    have l1 := congrArg Iso.hom k1
    have l2 := congrArg Iso.hom k2
    simp only [Iso.trans_hom, Functor.mapIso_hom] at l1 l2
    obtain rfl : i = i' := Iso.ext (CategoricalPullback.hom_ext
      ((cancel_epi _).1 l1) ((cancel_epi _).1 l2))
    rfl
  have surj : ∀ (b : Scheme.{u}ᵒᵖ) (r₁ : R₁.space.obj b) (r₂ : R₂.space.obj b),
      R₁.toBase.app b r₁ = R₂.toBase.app b r₂ →
      ∃ r : R.space.obj b, h₁.app b r = r₁ ∧ h₂.app b r = r₂ := by
    intro b r₁ r₂ hr
    obtain ⟨u₁, t, j₁, hc₁⟩ : ∃ u₁ t j₁, R₁.objOf r₁ = ⟨u₁, t, j₁⟩ := ⟨_, _, _, rfl⟩
    obtain ⟨v₁, t', j₂, hc₂⟩ : ∃ v₁ t' j₂, R₂.objOf r₂ = ⟨v₁, t', j₂⟩ := ⟨_, _, _, rfl⟩
    have ht : pt (yoneda.obj T) (T := b.unop) (R₁.objOf r₁).snd =
        pt (yoneda.obj T) (T := b.unop) (R₂.objOf r₂).snd := hr
    rw [hc₁, hc₂] at ht
    obtain rfl : t = t' := congrArg (fun a => (⟨⟨a⟩⟩ : ULift.{u + 1}
      (Discrete (b.unop ⟶ T)))) ht
    have huv : pt (yoneda.obj U) (T := b.unop) u₁ ≫ ρ =
        pt (yoneda.obj V) (T := b.unop) v₁ ≫ φ := by
      have z : ((f.app ⟨b⟩).toFunctor.obj ((α.app ⟨b⟩).toFunctor.obj u₁)) =
          (g.app ⟨b⟩).toFunctor.obj ((β.app ⟨b⟩).toFunctor.obj v₁) :=
        discreteFibre_eq (P := yoneda.obj S) (T := b.unop)
          ((f.app ⟨b⟩).toFunctor.map j₁.hom ≫
            ((x.app ⟨b⟩).toFunctor.obj t).iso.hom ≫
              (g.app ⟨b⟩).toFunctor.map j₂.inv)
      have zf : (f.app ⟨b⟩).toFunctor.obj ((α.app ⟨b⟩).toFunctor.obj u₁) =
          ((schemeStackMap ρ).app ⟨b⟩).toFunctor.obj u₁ :=
        congrArg (fun m : (schemeStack U).toSchPseudofunctor.StrongTrans
          (schemeStack S).toSchPseudofunctor => (m.app ⟨b⟩).toFunctor.obj u₁) hρ
      have zg : (g.app ⟨b⟩).toFunctor.obj ((β.app ⟨b⟩).toFunctor.obj v₁) =
          ((schemeStackMap φ).app ⟨b⟩).toFunctor.obj v₁ :=
        congrArg (fun m : (schemeStack V).toSchPseudofunctor.StrongTrans
          (schemeStack S).toSchPseudofunctor => (m.app ⟨b⟩).toFunctor.obj v₁) hφ
      exact congrArg (fun a => pt (yoneda.obj S) (T := b.unop) a) (zf.symm.trans (z.trans zg))
    obtain ⟨w, hw1, hw2⟩ : ∃ w : b.unop ⟶ W, w ≫ pr₁ = pt (yoneda.obj U) (T := b.unop) u₁ ∧
        w ≫ pr₂ = pt (yoneda.obj V) (T := b.unop) v₁ :=
      ⟨hsq.lift _ _ huv, hsq.lift_fst _ _ _, hsq.lift_snd _ _ _⟩
    obtain rfl : u₁ = ((schemeStackMap pr₁).app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ W)) from ⟨⟨w⟩⟩) :=
      congrArg (fun a => (⟨⟨a⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U)))) hw1.symm
    obtain rfl : v₁ = ((schemeStackMap pr₂).app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ W)) from ⟨⟨w⟩⟩) :=
      congrArg (fun a => (⟨⟨a⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ V)))) hw2.symm
    let wo : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩ :=
      show ULift.{u + 1} (Discrete (b.unop ⟶ W)) from ⟨⟨w⟩⟩
    let k₁ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp i₁ ⟨b⟩)).app wo
    let k₂ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp i₂ ⟨b⟩)).app wo
    let j : (γ.app ⟨b⟩).toFunctor.obj wo ≅ (x.app ⟨b⟩).toFunctor.obj t :=
      CategoricalPullback.mkIso (k₁ ≪≫ j₁) (k₂ ≪≫ j₂)
        (discreteFibre_hom (P := yoneda.obj S) (T := b.unop) _ _)
    obtain ⟨r, hr'⟩ := (R.objOf_bijective_of_scheme b).2 ⟨wo, t, j⟩
    refine ⟨r, ?_, ?_⟩
    · apply (R₁.objOf_bijective_of_scheme b).1
      rw [e₁, hr', hc₁]
      refine categoricalPullback_eq_of_iso
        (fun h => discreteFibre_eq (P := yoneda.obj U) (T := b.unop) h)
        (fun a k => discreteFibre_end (P := yoneda.obj U) (T := b.unop) a k)
        (fun h => discreteFibre_eq (P := yoneda.obj T) (T := b.unop) h)
        (fun a k => discreteFibre_end (P := yoneda.obj T) (T := b.unop) a k)
        (CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_)
      simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      exact (k₁.inv_hom_id_assoc j₁.hom).symm
    · apply (R₂.objOf_bijective_of_scheme b).1
      rw [e₂, hr', hc₂]
      refine categoricalPullback_eq_of_iso
        (fun h => discreteFibre_eq (P := yoneda.obj V) (T := b.unop) h)
        (fun a k => discreteFibre_end (P := yoneda.obj V) (T := b.unop) a k)
        (fun h => discreteFibre_eq (P := yoneda.obj T) (T := b.unop) h)
        (fun a k => discreteFibre_end (P := yoneda.obj T) (T := b.unop) a k)
        (CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_)
      simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      exact (k₂.inv_hom_id_assoc j₂.hom).symm
  have hw : h₁ ≫ R₁.toBase = h₂ ≫ R₂.toBase := hbase.trans hbase₂.symm
  let l := pullback.lift h₁ h₂ hw
  have hl₁ : l ≫ pullback.fst _ _ = h₁ := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd _ _ = h₂ := pullback.lift_snd _ _ _
  have : ∀ b, IsIso (l.app b) := fun b => by
    have P := (IsPullback.of_hasPullback R₁.toBase R₂.toBase).map
      ((CategoryTheory.evaluation _ _).obj b)
    have a1 : ∀ r, (pullback.fst R₁.toBase R₂.toBase).app b (l.app b r) = h₁.app b r :=
      fun r => by rw [← hl₁]; rfl
    have a2 : ∀ r, (pullback.snd R₁.toBase R₂.toBase).app b (l.app b r) = h₂.app b r :=
      fun r => by rw [← hl₂]; rfl
    rw [CategoryTheory.isIso_iff_bijective]
    refine ⟨fun r r' h => ?_, fun z => ?_⟩
    · apply (R.objOf_bijective_of_scheme b).1
      apply inj b
      · rw [← e₁, ← e₁, ← a1, ← a1, h]
      · rw [← e₂, ← e₂, ← a2, ← a2, h]
    · have hz : R₁.toBase.app b ((pullback.fst R₁.toBase R₂.toBase).app b z) =
          R₂.toBase.app b ((pullback.snd R₁.toBase R₂.toBase).app b z) :=
        congrArg (fun m => m.app b z) (pullback.condition (f := R₁.toBase) (g := R₂.toBase))
      obtain ⟨r, r1, r2⟩ := surj b _ _ hz
      exact ⟨r, CategoryTheory.Limits.Types.ext_of_isPullback P ((a1 r).trans r1)
        ((a2 r).trans r2)⟩
  have : IsIso l := NatIso.isIso_of_isIso_app l
  refine ⟨asIso l, ?_, fun b r => ?_⟩
  · change l ≫ pullback.fst _ _ ≫ R₁.toBase = R.toBase
    rw [← Category.assoc, hl₁, hbase]
  · change _ = pt (yoneda.obj U) (T := b.unop) (R₁.objOf ((l ≫ pullback.fst _ _).app b r)).fst ∧
      _ = pt (yoneda.obj V) (T := b.unop) (R₂.objOf ((l ≫ pullback.snd _ _).app b r)).fst
    rw [hl₁, hl₂, e₁, e₂]
    exact ⟨rfl, rfl⟩

/-- The structure map of a chart of a fibre product, read through its first projection. -/
theorem chart_vcomp_base {W U S : Scheme.{u}} {D X : SchPseudofunctor.{u}}
    (γ : (schemeStack W).toSchPseudofunctor.StrongTrans D) (p : D.StrongTrans X)
    (α : (schemeStack U).toSchPseudofunctor.StrongTrans X)
    (g : X.StrongTrans (schemeStack S).toSchPseudofunctor) (pr : W ⟶ U) (ρ : U ⟶ S)
    (i : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack W).toSchPseudofunctor) (G := X))
      (Pseudofunctor.StrongTrans.vcomp γ p)
      (Pseudofunctor.StrongTrans.vcomp (schemeStackMap pr) α))
    (hρ : Pseudofunctor.StrongTrans.vcomp (F := (schemeStack U).toSchPseudofunctor) (G := X)
      (H := (schemeStack S).toSchPseudofunctor) α g = schemeStackMap ρ) :
    Pseudofunctor.StrongTrans.vcomp (F := (schemeStack W).toSchPseudofunctor) (G := D)
        (H := (schemeStack S).toSchPseudofunctor) γ
        (Pseudofunctor.StrongTrans.vcomp p g) = schemeStackMap (pr ≫ ρ) := by
  let γ' : (schemeStack W).toSchPseudofunctor ⟶ D := γ
  let p' : D ⟶ X := p
  let α' : (schemeStack U).toSchPseudofunctor ⟶ X := α
  let g' : X ⟶ (schemeStack S).toSchPseudofunctor := g
  let q' : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    schemeStackMap pr
  have i' : γ' ≫ p' ≅ q' ≫ α' := i
  have j : γ' ≫ (p' ≫ g') ≅ q' ≫ (α' ≫ g') :=
    (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso i' g' ≪≫ α_ _ _ _
  have h := hom_schemeStack_eq_of_iso (X := schemeStack W) (S := S) j
  have hρ' : α' ≫ g' = (schemeStackMap ρ : (schemeStack U).toSchPseudofunctor ⟶
      (schemeStack S).toSchPseudofunctor) := hρ
  rw [hρ'] at h
  refine h.trans (strongTrans_eq_of_pt (P := yoneda.obj S) (fun V y => ?_))
  let y' : ULift.{u + 1} (Discrete (V ⟶ W)) := y
  change (y'.down.as ≫ pr) ≫ ρ = y'.down.as ≫ pr ≫ ρ
  rw [Category.assoc]

/-- The local dimension of a scheme locally of finite type over a field is a natural number. -/
theorem exists_nat_localDim {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f] (x : X) :
    ∃ n : ℕ, TauCeti.topologicalKrullDimAt X x = ((n : ℕ∞) : WithBot ℕ∞) := by
  rw [tauCeti_topologicalKrullDimAt_eq_stacks]
  have h1 := Stacks.AlgebraicGeometry.topologicalKrullDimAt_lt_top K f x
  have h2 := Stacks.topologicalKrullDimAt_ne_bot (X := X) x
  revert h1 h2
  generalize Stacks.topologicalKrullDimAt X x = d
  intro h1 h2
  induction d with
  | bot => exact absurd rfl h2
  | coe d =>
    induction d with
    | top => exact absurd h1 (lt_irrefl _)
    | coe n => exact ⟨n, rfl⟩

/-- **The fibre of a smooth chart at a geometric point.** It has an étale presentation smooth
over the field with a marked point, and the two local dimensions differ by the dimension of the
stack. -/
theorem exists_fibre_presentation {k : Type u} [Field k]
    (A : StackOver (Spec (CommRingCat.of k))) {a : ℤ} (hA : SmoothAlgebraicStackOfDimension A a)
    (α : SmoothAtlas A.X.toSchPseudofunctor) (hα : Smooth (A.atlasStr α))
    (L : Type u) [Field L] [IsAlgClosed L]
    (z : (schemeStack (Spec (CommRingCat.of L))).toSchPseudofunctor.StrongTrans
      A.X.toSchPseudofunctor) :
    ∃ (R : SpaceRep α.map z) (π : EtalePresentation R.space)
      (m : Spec (CommRingCat.of L) ⟶ π.U) (n e : ℕ),
      Smooth (yoneda.preimage (π.a ≫ R.toBase)) ∧
      m ≫ yoneda.preimage (π.a ≫ R.toBase) = 𝟙 _ ∧
      TauCeti.topologicalKrullDimAt α.U
        ((show Spec (CommRingCat.of L) ⟶ α.U from pt (yoneda.obj α.U) (T := Spec (CommRingCat.of L))
          (R.objOf (π.a.app (op (Spec (CommRingCat.of L))) m)).fst)
            (IsLocalRing.closedPoint L)) = ((n : ℕ∞) : WithBot ℕ∞) ∧
      TauCeti.topologicalKrullDimAt π.U (m (IsLocalRing.closedPoint L)) =
        ((e : ℕ∞) : WithBot ℕ∞) ∧
      (n : ℤ) - e = a := by
  obtain ⟨R, π, hsm⟩ := α.isSmooth.2.2 (Spec (CommRingCat.of L)) z
  obtain ⟨u, ⟨φ⟩⟩ := α.lift_geometricPoint L ((z.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of L))) from
      ⟨⟨𝟙 _⟩⟩))
  obtain ⟨ξ, hξ⟩ := (R.objOf_bijective_of_scheme (op (Spec (CommRingCat.of L)))).2
    ⟨show ULift.{u + 1} (Discrete (Spec (CommRingCat.of L) ⟶ α.U)) from ⟨⟨u⟩⟩,
      show ULift.{u + 1} (Discrete (Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of L))) from
        ⟨⟨𝟙 _⟩⟩, φ⟩
  obtain ⟨W', w, v, hw, hws, hv⟩ := π.exists_etale_surjective_lift (yonedaEquiv.symm ξ)
  obtain ⟨p₀, -⟩ := w.surjective (IsLocalRing.closedPoint L)
  obtain ⟨m', hm'⟩ := Stacks.AlgebraicGeometry.exists_lift_of_etale_of_isAlgClosed w
    (𝟙 (Spec (CommRingCat.of L))) p₀ (Subsingleton.elim (α := PrimeSpectrum L) _ _)
  let m : Spec (CommRingCat.of L) ⟶ π.U := m' ≫ v
  have hm : π.a.app (op (Spec (CommRingCat.of L))) m = ξ := by
    have h := congrArg (fun κ => κ.app (op (Spec (CommRingCat.of L))) m') hv
    change π.a.app (op (Spec (CommRingCat.of L))) (m' ≫ v) =
      R.space.map (m' ≫ w).op ξ at h
    rw [hm', op_id, R.space.map_id] at h
    exact h
  have hb : m ≫ yoneda.preimage (π.a ≫ R.toBase) = 𝟙 _ := by
    have h : (π.a ≫ R.toBase).app (op (Spec (CommRingCat.of L))) m =
        m ≫ yoneda.preimage (π.a ≫ R.toBase) := by
      conv_lhs => rw [← yoneda.map_preimage (π.a ≫ R.toBase)]
      rfl
    rw [← h]
    change R.toBase.app (op (Spec (CommRingCat.of L)))
      (π.a.app (op (Spec (CommRingCat.of L))) m) = _
    rw [hm]
    change pt (yoneda.obj (Spec (CommRingCat.of L))) (T := Spec (CommRingCat.of L))
      (R.objOf ξ).snd = _
    rw [hξ]
    rfl
  have : Smooth (A.atlasStr α) := hα
  have : Smooth (yoneda.preimage (π.a ≫ R.toBase)) := hsm
  have hu : pt (yoneda.obj α.U) (T := Spec (CommRingCat.of L))
      (R.objOf (π.a.app (op (Spec (CommRingCat.of L))) m)).fst = u := by
    rw [hm, hξ]
    rfl
  obtain ⟨n, hn⟩ := exists_nat_localDim (A.atlasStr α) (u (IsLocalRing.closedPoint L))
  obtain ⟨e, he⟩ := exists_nat_localDim (yoneda.preimage (π.a ≫ R.toBase))
    (m (IsLocalRing.closedPoint L))
  refine ⟨R, π, m, n, e, hsm, hb, by rw [hu]; exact hn, he, ?_⟩
  have hd : HasDimensionAt A { K := L, point := z } ((n : ℤ) - e) := by
    rw [hasDimensionAt_def]
    refine ⟨α, inferInstance, u, φ, R, ξ, ?_, n, e, hn, ?_, rfl⟩
    · exact ⟨eqToIso hξ⟩
    · refine ⟨π, m (IsLocalRing.closedPoint L), ?_, he⟩
      rw [← points_mk_spec_eq_schemePoint m, Points.map_mk, ← hm]
  exact hasDimensionAt_unique hA.1 hd (hA.2.2 { K := L, point := z })

/-- **The dimension of a product of smooth stacks over a field** is the sum of the dimensions, at
every geometric point. -/
theorem hasDimensionAt_twoFibreProduct_point {k : Type u} [Field k]
    {A B : StackOver (Spec (CommRingCat.of k))} {a b : ℤ}
    (hA : SmoothAlgebraicStackOfDimension A a) (hB : SmoothAlgebraicStackOfDimension B b)
    (x : GeometricPoint (StackOver.twoFibreProduct (B := Spec (CommRingCat.of k))
      (Y := ⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k)))⟩)
      (Over.homMk A.toBase (Category.comp_id _))
      (Over.homMk B.toBase (Category.comp_id _))).X) :
    HasDimensionAt (StackOver.twoFibreProduct (B := Spec (CommRingCat.of k))
      (Y := ⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k)))⟩)
      (Over.homMk A.toBase (Category.comp_id _))
      (Over.homMk B.toBase (Category.comp_id _))) x (a + b) := by
  obtain ⟨α, hα⟩ := hA.2.1
  obtain ⟨β, hβ⟩ := hB.2.1
  replace hα : Smooth (A.atlasStr α) := hα
  replace hβ : Smooth (B.atlasStr β) := hβ
  let ρ := A.atlasStr α
  let φ := B.atlasStr β
  have hρ : Pseudofunctor.StrongTrans.vcomp α.map A.toBase = schemeStackMap ρ :=
    vcomp_eq_schemeStackMap_atlasStr α
  have hφ : Pseudofunctor.StrongTrans.vcomp β.map B.toBase = schemeStackMap φ :=
    vcomp_eq_schemeStackMap_atlasStr β
  obtain ⟨γ, hγs, hγj, ⟨i₁⟩, ⟨i₂⟩⟩ := exists_productChart A.toBase B.toBase α.map β.map
    α.isSmooth α.isSurjective β.isSmooth β.isSurjective ρ φ hρ hφ
  let D : StackOver (Spec (CommRingCat.of k)) :=
    ⟨twoFibreProductStack A.toBase B.toBase, Pseudofunctor.StrongTrans.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.toBase B.toBase) A.toBase⟩
  change HasDimensionAt D x (a + b)
  let x' : (schemeStack (Spec (CommRingCat.of x.K))).toSchPseudofunctor.StrongTrans
      (twoFibreProductStack A.toBase B.toBase).toSchPseudofunctor := x.point
  obtain ⟨R₁, π₁, m₁, n₁, e₁, hs₁, hb₁, hn₁, he₁, hd₁⟩ := exists_fibre_presentation A hA α hα x.K
    (Pseudofunctor.StrongTrans.vcomp x'
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.toBase B.toBase))
  obtain ⟨R₂, π₂, m₂, n₂, e₂, hs₂, hb₂, hn₂, he₂, hd₂⟩ := exists_fibre_presentation B hB β hβ x.K
    (Pseudofunctor.StrongTrans.vcomp x'
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.toBase B.toBase))
  obtain ⟨R, -⟩ := hγs.2.2 (Spec (CommRingCat.of x.K)) x'
  obtain ⟨E, hEb, hE⟩ := exists_iso_pullback_fibreSpaces A.toBase B.toBase α.map β.map
    (pullback.fst ρ φ) (pullback.snd ρ φ) ρ φ (IsPullback.of_hasPullback ρ φ) hρ hφ γ i₁ i₂ x'
    R₁ R₂ R
  set s₁ := yoneda.preimage (π₁.a ≫ R₁.toBase) with hsd₁
  set s₂ := yoneda.preimage (π₂.a ≫ R₂.toBase) with hsd₂
  have ys₁ : yoneda.map s₁ = π₁.a ≫ R₁.toBase := yoneda.map_preimage _
  have ys₂ : yoneda.map s₂ = π₂.a ≫ R₂.toBase := yoneda.map_preimage _
  let M := pullback s₁ s₂
  let aM : yoneda.obj M ⟶ pullback R₁.toBase R₂.toBase :=
    (PreservesPullback.iso yoneda s₁ s₂).hom ≫
      pullback.map (yoneda.map s₁) (yoneda.map s₂) R₁.toBase R₂.toBase π₁.a π₂.a (𝟙 _)
        (by rw [Category.comp_id, ys₁]) (by rw [Category.comp_id, ys₂])
  have aM₁ : aM ≫ pullback.fst _ _ = yoneda.map (pullback.fst s₁ s₂) ≫ π₁.a := by
    simp [aM]
  have aM₂ : aM ≫ pullback.snd _ _ = yoneda.map (pullback.snd s₁ s₂) ≫ π₂.a := by
    simp [aM]
  have het : MorphismProperty.presheaf @Etale (aM ≫ E.inv) := by
    refine (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 ?_
    refine (MorphismProperty.cancel_left_of_respectsIso _ _ _).2 ?_
    have : (MorphismProperty.presheaf (C := Scheme.{u}) @Etale).IsStableUnderBaseChange := by
      apply CategoryTheory.MorphismProperty.relative_isStableUnderBaseChange
    exact CategoryTheory.MorphismProperty.pullbackMap (P := MorphismProperty.presheaf @Etale)
      (f := yoneda.map s₁) (g := yoneda.map s₂) (f' := R₁.toBase) (g' := R₂.toBase)
      (i₁ := π₁.a) (i₂ := π₂.a) π₁.isEtaleAtlas.etale π₂.isEtaleAtlas.etale ys₁ ys₂
  have hsu : MorphismProperty.presheaf @Surjective (aM ≫ E.inv) := by
    refine (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 ?_
    refine (MorphismProperty.cancel_left_of_respectsIso _ _ _).2 ?_
    have : (MorphismProperty.presheaf (C := Scheme.{u}) @Surjective).IsStableUnderBaseChange := by
      apply CategoryTheory.MorphismProperty.relative_isStableUnderBaseChange
    exact CategoryTheory.MorphismProperty.pullbackMap (P := MorphismProperty.presheaf @Surjective)
      (f := yoneda.map s₁) (g := yoneda.map s₂) (f' := R₁.toBase) (g' := R₂.toBase)
      (i₁ := π₁.a) (i₂ := π₂.a) π₁.isEtaleAtlas.surjective π₂.isEtaleAtlas.surjective ys₁ ys₂
  let π : EtalePresentation R.space := ⟨M, aM ≫ E.inv, ⟨het, hsu⟩⟩
  have hm12 : m₁ ≫ s₁ = m₂ ≫ s₂ := hb₁.trans hb₂.symm
  let m : Spec (CommRingCat.of x.K) ⟶ M := pullback.lift m₁ m₂ hm12
  have hm₁ : m ≫ pullback.fst s₁ s₂ = m₁ := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd s₁ s₂ = m₂ := pullback.lift_snd _ _ _
  let ξ : R.space.obj (op (Spec (CommRingCat.of x.K))) :=
    π.a.app (op (Spec (CommRingCat.of x.K))) m
  have hξ₁ : (E.hom ≫ pullback.fst _ _).app (op (Spec (CommRingCat.of x.K))) ξ =
      π₁.a.app (op (Spec (CommRingCat.of x.K))) m₁ := by
    have h : π.a ≫ E.hom ≫ pullback.fst _ _ = yoneda.map (pullback.fst s₁ s₂) ≫ π₁.a := by
      simp [π, aM₁]
    have h' := congrArg (fun κ => κ.app (op (Spec (CommRingCat.of x.K))) m) h
    change _ = π₁.a.app _ (m ≫ pullback.fst s₁ s₂) at h'
    rw [hm₁] at h'
    exact h'
  have hξ₂ : (E.hom ≫ pullback.snd _ _).app (op (Spec (CommRingCat.of x.K))) ξ =
      π₂.a.app (op (Spec (CommRingCat.of x.K))) m₂ := by
    have h : π.a ≫ E.hom ≫ pullback.snd _ _ = yoneda.map (pullback.snd s₁ s₂) ≫ π₂.a := by
      simp [π, aM₂]
    have h' := congrArg (fun κ => κ.app (op (Spec (CommRingCat.of x.K))) m) h
    change _ = π₂.a.app _ (m ≫ pullback.snd s₁ s₂) at h'
    rw [hm₂] at h'
    exact h'
  have htξ : R.toBase.app (op (Spec (CommRingCat.of x.K))) ξ = 𝟙 (Spec (CommRingCat.of x.K)) := by
    have h := congrArg (fun κ => κ.app (op (Spec (CommRingCat.of x.K))) ξ) hEb
    change R₁.toBase.app _ ((E.hom ≫ pullback.fst _ _).app _ ξ) = R.toBase.app _ ξ at h
    rw [← h, hξ₁]
    have h₁ := congrArg (fun κ => κ.app (op (Spec (CommRingCat.of x.K))) m₁) ys₁
    change m₁ ≫ s₁ = R₁.toBase.app _ (π₁.a.app _ m₁) at h₁
    exact h₁.symm.trans hb₁
  obtain ⟨u0, t0, i0, hc⟩ : ∃ u0 t0 i0, R.objOf ξ = ⟨u0, t0, i0⟩ := ⟨_, _, _, rfl⟩
  have ht0 : t0 = (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of x.K) ⟶
      Spec (CommRingCat.of x.K))) from ⟨⟨𝟙 _⟩⟩) := by
    have h : pt (yoneda.obj (Spec (CommRingCat.of x.K))) (T := Spec (CommRingCat.of x.K))
        (R.objOf ξ).snd = 𝟙 _ := htξ
    rw [hc] at h
    exact congrArg (fun a => (⟨⟨a⟩⟩ : ULift.{u + 1} (Discrete (Spec (CommRingCat.of x.K) ⟶
      Spec (CommRingCat.of x.K))))) h
  subst ht0
  let u : Spec (CommRingCat.of x.K) ⟶ pullback ρ φ :=
    pt (yoneda.obj (pullback ρ φ)) (T := Spec (CommRingCat.of x.K)) u0
  have hu : (pt (yoneda.obj (pullback ρ φ)) (T := Spec (CommRingCat.of x.K)) (R.objOf ξ).fst) =
      u := by
    rw [hc]
  obtain ⟨hu₁, hu₂⟩ := hE (op (Spec (CommRingCat.of x.K))) ξ
  rw [hξ₁, hu] at hu₁
  rw [hξ₂, hu] at hu₂
  have : Smooth ρ := hα
  have : Smooth φ := hβ
  have : Smooth s₁ := hs₁
  have : Smooth s₂ := hs₂
  have hdW : TauCeti.topologicalKrullDimAt ↥(pullback ρ φ) (u (IsLocalRing.closedPoint x.K)) =
      (((n₁ + n₂ : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [tauCeti_topologicalKrullDimAt_eq_stacks,
      Stacks.AlgebraicGeometry.topologicalKrullDimAt_pullback k ρ φ,
      ← tauCeti_topologicalKrullDimAt_eq_stacks, ← tauCeti_topologicalKrullDimAt_eq_stacks]
    have p₁ : (pullback.fst ρ φ) (u (IsLocalRing.closedPoint x.K)) =
        (show Spec (CommRingCat.of x.K) ⟶ α.U from pt (yoneda.obj α.U)
          (T := Spec (CommRingCat.of x.K))
          (R₁.objOf (π₁.a.app (op (Spec (CommRingCat.of x.K))) m₁)).fst)
            (IsLocalRing.closedPoint x.K) :=
      congrArg (fun κ : Spec (CommRingCat.of x.K) ⟶ α.U => κ (IsLocalRing.closedPoint x.K)) hu₁
    have p₂ : (pullback.snd ρ φ) (u (IsLocalRing.closedPoint x.K)) =
        (show Spec (CommRingCat.of x.K) ⟶ β.U from pt (yoneda.obj β.U)
          (T := Spec (CommRingCat.of x.K))
          (R₂.objOf (π₂.a.app (op (Spec (CommRingCat.of x.K))) m₂)).fst)
            (IsLocalRing.closedPoint x.K) :=
      congrArg (fun κ : Spec (CommRingCat.of x.K) ⟶ β.U => κ (IsLocalRing.closedPoint x.K)) hu₂
    rw [p₁, p₂, hn₁, hn₂]
    norm_cast
  have hdM : TauCeti.topologicalKrullDimAt ↥M (m (IsLocalRing.closedPoint x.K)) =
      (((e₁ + e₂ : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [tauCeti_topologicalKrullDimAt_eq_stacks,
      Stacks.AlgebraicGeometry.topologicalKrullDimAt_pullback x.K s₁ s₂,
      ← tauCeti_topologicalKrullDimAt_eq_stacks, ← tauCeti_topologicalKrullDimAt_eq_stacks]
    have p₁ : (pullback.fst s₁ s₂) (m (IsLocalRing.closedPoint x.K)) =
        m₁ (IsLocalRing.closedPoint x.K) :=
      congrArg (fun κ : Spec (CommRingCat.of x.K) ⟶ π₁.U => κ (IsLocalRing.closedPoint x.K)) hm₁
    have p₂ : (pullback.snd s₁ s₂) (m (IsLocalRing.closedPoint x.K)) =
        m₂ (IsLocalRing.closedPoint x.K) :=
      congrArg (fun κ : Spec (CommRingCat.of x.K) ⟶ π₂.U => κ (IsLocalRing.closedPoint x.K)) hm₂
    rw [p₁, p₂, he₁, he₂]
    norm_cast
  let Γ : SmoothAtlas D.X.toSchPseudofunctor :=
    { U := pullback ρ φ
      map := γ
      isSmooth := hγs
      isSurjective := hγj }
  have hstr : D.atlasStr Γ = pullback.fst ρ φ ≫ ρ := by
    have key : Γ.map.vcomp D.toBase = schemeStackMap (pullback.fst ρ φ ≫ ρ) :=
      chart_vcomp_base γ _ α.map A.toBase (pullback.fst ρ φ) ρ i₁ hρ
    exact eq_of_schemeStackMap_eq ((vcomp_eq_schemeStackMap_atlasStr (B := D) Γ).symm.trans key)
  have : LocallyOfFiniteType (D.atlasStr Γ) := by
    rw [hstr]
    infer_instance
  rw [hasDimensionAt_def]
  refine ⟨Γ, this, u, i0, R, ξ, ⟨eqToIso hc⟩, n₁ + n₂, e₁ + e₂, hdW, ?_, by push_cast; omega⟩
  refine ⟨π, m (IsLocalRing.closedPoint x.K), ?_, hdM⟩
  rw [← points_mk_spec_eq_schemePoint m, Points.map_mk]

end HodgeAtoms.Stack
