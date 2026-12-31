module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.fiberMapOfTotal
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.summand_base_change
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.comp_val
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.ext_of_cart
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.hom_ext

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

section SliceMap

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe w w' v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] {S : C}
variable {G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

set_option quotPrecheck false in
local notation "sCart[" F ", " h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : (F).obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
   let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
   (Eq.mp (congrArg (fun u => d ⟶ Subtype.val u) (SliceExtension.mk_eta a))
     (Pseudofunctor.CoGrothendieck.cartesianLift x f) : d ⟶ Subtype.val a))

/-- The total functor of a strong transformation preserves lifts along `totalProj`. -/
lemma sliceMap_isHomLift (α : G ⟶ H) {R R' : C} (h : R ⟶ R') {x y : G.CoGrothendieck} (φ : x ⟶ y)
    [Functor.IsHomLift (totalProj G) h φ] :
    Functor.IsHomLift (totalProj H) h ((Pseudofunctor.CoGrothendieck.map α).map φ) :=
  IsHomLift.of_fac (p := totalProj H) h _
    (IsHomLift.domain_eq (totalProj G) h φ)
    (IsHomLift.codomain_eq (totalProj G) h φ)
    (IsHomLift.fac (totalProj G) h φ)

/-- The strict-fibre functor `fiberMapOfTotal` gives for the total functor induced by a
strong transformation, with object compatibility by equality and vertical compatibility from
`sliceMap_isHomLift` at the identity. -/
noncomputable def sliceMapFib (α : G ⟶ H) (T : C) : (totalProj G).Fiber T ⥤ (totalProj H).Fiber T :=
  fiberMapOfTotal (Pseudofunctor.CoGrothendieck.map α) (fun _ => rfl)
    (fun φ hφ => @sliceMap_isHomLift _ _ _ _ _ α _ _ (𝟙 _) _ _ φ hφ) T

/-- The comparison from the image of a pullback to the pullback of the image. -/
noncomputable def sliceMapPsi (α : G ⟶ H) {T' T : C} (h : T' ⟶ T) (a : (totalProj G).Fiber T) :
    (sliceMapFib α T').obj ((SliceExtension.pull h).obj a) ⟶
      (SliceExtension.pull h).obj ((sliceMapFib α T).obj a) :=
  @HasFibers.inducedMap C H.CoGrothendieck _ _ (totalProj H) (HasFibers.canonical (totalProj H)) T' T
    ((sliceMapFib α T).obj a).1 ((sliceMapFib α T').obj ((SliceExtension.pull h).obj a))
    ((SliceExtension.pull h).obj ((sliceMapFib α T).obj a)) h
    sCart[H, h, (sliceMapFib α T).obj a]
    (Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj H) h
      sCart[H, h, (sliceMapFib α T).obj a])
    ((Pseudofunctor.CoGrothendieck.map α).map sCart[G, h, a])
    (sliceMap_isHomLift α h sCart[G, h, a])

private lemma sliceMapPsi_fac (α : G ⟶ H) {T' T : C} (h : T' ⟶ T) (a : (totalProj G).Fiber T) :
    (sliceMapPsi α h a).1 ≫ sCart[H, h, (sliceMapFib α T).obj a] =
      (Pseudofunctor.CoGrothendieck.map α).map sCart[G, h, a] :=
  @HasFibers.inducedMap_comp C H.CoGrothendieck _ _ (totalProj H) (HasFibers.canonical (totalProj H)) T' T
    ((sliceMapFib α T).obj a).1 ((sliceMapFib α T').obj ((SliceExtension.pull h).obj a))
    ((SliceExtension.pull h).obj ((sliceMapFib α T).obj a)) h
    sCart[H, h, (sliceMapFib α T).obj a]
    (Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj H) h
      sCart[H, h, (sliceMapFib α T).obj a])
    ((Pseudofunctor.CoGrothendieck.map α).map sCart[G, h, a])
    (sliceMap_isHomLift α h sCart[G, h, a])

private lemma sliceMapPsi_naturality (α : G ⟶ H) {T' T : C} (h : T' ⟶ T)
    {a b : (totalProj G).Fiber T} (φ : a ⟶ b) :
    (sliceMapFib α T').map ((SliceExtension.pull h).map φ) ≫ sliceMapPsi α h b =
      sliceMapPsi α h a ≫ (SliceExtension.pull h).map ((sliceMapFib α T).map φ) := by
  apply SliceExtension.ext_of_cart h sCart[H, h, (sliceMapFib α T).obj b]
  rw [SliceExtension.comp_val, SliceExtension.comp_val, Category.assoc, Category.assoc,
    sliceMapPsi_fac, SliceExtension.pullMap_fac, ← Category.assoc, sliceMapPsi_fac]
  change (Pseudofunctor.CoGrothendieck.map α).map ((SliceExtension.pull h).map φ).1 ≫ _ =
    _ ≫ (Pseudofunctor.CoGrothendieck.map α).map φ.1
  rw [← Functor.map_comp, ← Functor.map_comp, SliceExtension.pullMap_fac]

private lemma sliceMapPsi_id (α : G ⟶ H) (V : C) (a : (totalProj G).Fiber V) :
    (sliceMapFib α V).map (SliceExtension.pullIdApp a).hom =
      sliceMapPsi α (𝟙 V) a ≫ (SliceExtension.pullIdApp ((sliceMapFib α V).obj a)).hom := by
  apply SliceExtension.hom_ext
  rw [SliceExtension.comp_val, SliceExtension.pullIdApp_hom_val]
  change (Pseudofunctor.CoGrothendieck.map α).map (SliceExtension.pullIdApp a).hom.1 = _
  rw [SliceExtension.pullIdApp_hom_val]
  exact (sliceMapPsi_fac α (𝟙 V) a).symm

private lemma sliceMapPsi_comp (α : G ⟶ H) {V₀ V₁ V₂ : C} (f : V₁ ⟶ V₀) (g : V₂ ⟶ V₁)
    (a : (totalProj G).Fiber V₀) :
    (sliceMapFib α V₂).map (SliceExtension.pullCompComponent f g a).hom ≫
        sliceMapPsi α g ((SliceExtension.pull f).obj a) ≫
        (SliceExtension.pull g).map (sliceMapPsi α f a) =
      sliceMapPsi α (g ≫ f) a ≫
        (SliceExtension.pullCompComponent f g ((sliceMapFib α V₀).obj a)).hom := by
  let a' := (sliceMapFib α V₀).obj a
  have := SliceExtension.cart_comp_isStronglyCartesian f g a'
  apply SliceExtension.ext_of_cart (g ≫ f)
    (sCart[H, g, (SliceExtension.pull f).obj a'] ≫ sCart[H, f, a'])
  rw [SliceExtension.comp_val, SliceExtension.comp_val, SliceExtension.comp_val,
    Category.assoc, Category.assoc, Category.assoc,
    SliceExtension.pullCompComponent_hom_fac f g a', sliceMapPsi_fac α (g ≫ f) a]
  rw [SliceExtension.pullMap_fac_assoc, sliceMapPsi_fac]
  erw [reassoc_of% (sliceMapPsi_fac α g ((SliceExtension.pull f).obj a))]
  change (Pseudofunctor.CoGrothendieck.map α).map (SliceExtension.pullCompComponent f g a).hom.1 ≫
    _ ≫ _ = _
  rw [← SliceExtension.pullCompComponent_hom_fac f g a, Functor.map_comp, Functor.map_comp]
  rfl

/-- `CoGrothendieck.map α` preserves strongly cartesian canonical lifts over `C`: the image
of the cartesian lift of `(Over.homMk h rfl : Over.mk (h ≫ g) ⟶ Over.mk g)` at `x` is strongly cartesian for `totalProj H`
over `h`. -/
private theorem sliceMapCartMap (α : G ⟶ H) {T' T : C} (g : T ⟶ S) (h : T' ⟶ T)
    (x : G.obj ⟨op (Over.mk g)⟩) :
    Functor.IsStronglyCartesian (totalProj H) h
      ((Pseudofunctor.CoGrothendieck.map α).map
        (Pseudofunctor.CoGrothendieck.cartesianLift x ((Over.homMk h rfl : Over.mk (h ≫ g) ⟶ Over.mk g)))) := by
  haveI : Functor.IsStronglyCartesian (Pseudofunctor.CoGrothendieck.forget G)
      (Pseudofunctor.CoGrothendieck.cartesianLift x ((Over.homMk h rfl : Over.mk (h ≫ g) ⟶ Over.mk g))).base
      (Pseudofunctor.CoGrothendieck.cartesianLift x ((Over.homMk h rfl : Over.mk (h ≫ g) ⟶ Over.mk g))) :=
    Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift x _
  have h2 := Pseudofunctor.CoGrothendieck.isStronglyCartesian_map_map α
    (Pseudofunctor.CoGrothendieck.cartesianLift x ((Over.homMk h rfl : Over.mk (h ≫ g) ⟶ Over.mk g)))
  haveI : Functor.IsStronglyCartesian (Pseudofunctor.CoGrothendieck.forget H)
      ((Pseudofunctor.CoGrothendieck.forget H).map
        ((Pseudofunctor.CoGrothendieck.map α).map
          (Pseudofunctor.CoGrothendieck.cartesianLift x ((Over.homMk h rfl : Over.mk (h ≫ g) ⟶ Over.mk g)))))
      ((Pseudofunctor.CoGrothendieck.map α).map
        (Pseudofunctor.CoGrothendieck.cartesianLift x ((Over.homMk h rfl : Over.mk (h ≫ g) ⟶ Over.mk g)))) := h2
  exact HodgeAtoms.Stack.isStronglyCartesian_comp_forget
    (Pseudofunctor.CoGrothendieck.forget H)
    ((Pseudofunctor.CoGrothendieck.map α).map
      (Pseudofunctor.CoGrothendieck.cartesianLift x ((Over.homMk h rfl : Over.mk (h ≫ g) ⟶ Over.mk g))))

/-- The comparison `sliceMapPsi` factors the image of the chosen lift through the
chosen lift in `H`, and is an isomorphism in the strict fibre. The isomorphism is the
lift to the fibre of the canonical isomorphism between the domains of the two cartesian
morphisms over `h` in the total category of `H`; no groupoid assumption on `H` is needed. -/
private lemma sliceMapPsiSpecAux (α : G ⟶ H) {T' T : C} (h : T' ⟶ T)
    (a : (totalProj G).Fiber T) :
    ((sliceMapPsi α h a).1 ≫ sCart[H, h, (sliceMapFib α T).obj a] =
      (Pseudofunctor.CoGrothendieck.map α).map sCart[G, h, a]) ∧
    IsIso (sliceMapPsi α h a) := by
  haveI : Functor.IsHomLift (totalProj G) h sCart[G, h, a] :=
    (SliceExtension.cart_isStronglyCartesian h a).toIsHomLift
  haveI : Functor.IsStronglyCartesian (totalProj H) h
      ((Pseudofunctor.CoGrothendieck.map α).map sCart[G, h, a]) := by
    obtain ⟨A, hA⟩ := a
    subst hA
    obtain ⟨B, x⟩ := A
    obtain ⟨U, _, g⟩ := B
    exact sliceMapCartMap α g h x
  refine ⟨sliceMapPsi_fac α h a, ?_⟩
  exact (@HasFibers.Fib.isoMk C H.CoGrothendieck _ _ (totalProj H)
      (HasFibers.canonical (totalProj H)) T'
      ((sliceMapFib α T').obj ((SliceExtension.pull h).obj a))
      ((SliceExtension.pull h).obj ((sliceMapFib α T).obj a))
      (@Functor.IsCartesian.domainUniqueUpToIso C H.CoGrothendieck _ _ (totalProj H) T' T _ _ h
        sCart[H, h, (sliceMapFib α T).obj a]
        (Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj H) h
          sCart[H, h, (sliceMapFib α T).obj a])
        _
        ((Pseudofunctor.CoGrothendieck.map α).map sCart[G, h, a])
        (Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj H) h
          ((Pseudofunctor.CoGrothendieck.map α).map sCart[G, h, a])))
      (@Functor.IsCartesian.domainUniqueUpToIso_inv_isHomLift C H.CoGrothendieck _ _
        (totalProj H) T' T _ _ h
        sCart[H, h, (sliceMapFib α T).obj a]
        (Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj H) h
          sCart[H, h, (sliceMapFib α T).obj a])
        _
        ((Pseudofunctor.CoGrothendieck.map α).map sCart[G, h, a])
        (Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj H) h
          ((Pseudofunctor.CoGrothendieck.map α).map sCart[G, h, a])))).isIso_hom

/-- The comparison as an isomorphism, by cartesian uniqueness (`sliceMapPsiSpecAux`). -/
noncomputable def sliceMapPsiIso (α : G ⟶ H)
    {T' T : C} (h : T' ⟶ T) (a : (totalProj G).Fiber T) :
    (sliceMapFib α T').obj ((SliceExtension.pull h).obj a) ≅
      (SliceExtension.pull h).obj ((sliceMapFib α T).obj a) :=
  @asIso _ _ _ _ (sliceMapPsi α h a) (sliceMapPsiSpecAux α h a).2

noncomputable def sliceMapNat (α : G ⟶ H)
    {V V' : LocallyDiscrete Cᵒᵖ} (f : V ⟶ V') :
    (sliceExtension G).map f ≫ (sliceMapFib α V'.as.unop).toCatHom ≅
      (sliceMapFib α V.as.unop).toCatHom ≫ (sliceExtension H).map f :=
  Cat.Hom.isoMk (NatIso.ofComponents
    (app := fun a => sliceMapPsiIso α f.as.unop a)
    (naturality := fun φ => sliceMapPsi_naturality α f.as.unop φ))

/-- The strong transformation of slice extensions induced by a strong transformation. -/
noncomputable def sliceExtensionMap (α : G ⟶ H) :
    sliceExtension G ⟶ sliceExtension H where
  app V := (sliceMapFib α V.as.unop).toCatHom
  naturality f := sliceMapNat α f
  naturality_naturality {V V'} f g η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    apply Cat.Hom₂.ext
    ext a
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
      Cat.Hom₂.id_app, Cat.Hom₂.id_app, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  naturality_id V := by
    apply Cat.Hom₂.ext
    ext a
    change sliceMapPsi α (𝟙 V.as.unop) a ≫
        (SliceExtension.pullIdApp ((sliceMapFib α V.as.unop).obj a)).hom =
      (sliceMapFib α V.as.unop).map (SliceExtension.pullIdApp a).hom ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.comp_id]
    exact (sliceMapPsi_id α V.as.unop a).symm
  naturality_comp {V₀ V₁ V₂} f g := by
    apply Cat.Hom₂.ext
    ext a
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
      Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
    have hF2_inner : ((sliceExtension H).mapComp f g).hom.toNatTrans.app
          ((sliceMapFib α V₀.as.unop).obj a) =
        (SliceExtension.pullCompComponent f.as.unop g.as.unop
          ((sliceMapFib α V₀.as.unop).obj a)).hom := by
      simp only [sliceExtension, LocallyDiscrete.mkPseudofunctor_mapComp, Cat.Hom.isoMk_hom,
        NatTrans.toCatHom₂_toNatTrans, SliceExtension.pullComp_hom_app]
      rfl
    have hF2 : ((sliceMapFib α V₀.as.unop).toCatHom ◁ ((sliceExtension H).mapComp f g).hom).toNatTrans.app a =
        (SliceExtension.pullCompComponent f.as.unop g.as.unop
          ((sliceMapFib α V₀.as.unop).obj a)).hom := hF2_inner
    have hF3_inner : ((sliceExtension G).mapComp f g).hom.toNatTrans.app a =
        (SliceExtension.pullCompComponent f.as.unop g.as.unop a).hom := by
      simp only [sliceExtension, LocallyDiscrete.mkPseudofunctor_mapComp, Cat.Hom.isoMk_hom,
        NatTrans.toCatHom₂_toNatTrans]
      exact SliceExtension.pullComp_hom_app f.as.unop g.as.unop a
    have hF3 : (((sliceExtension G).mapComp f g).hom ▷ (sliceMapFib α V₂.as.unop).toCatHom).toNatTrans.app a =
        (sliceMapFib α V₂.as.unop).map (SliceExtension.pullCompComponent f.as.unop g.as.unop a).hom :=
      congrArg (sliceMapFib α V₂.as.unop).map hF3_inner
    erw [hF2, hF3]
    change sliceMapPsi α (g.as.unop ≫ f.as.unop) a ≫
        (SliceExtension.pullCompComponent f.as.unop g.as.unop
          ((sliceMapFib α V₀.as.unop).obj a)).hom =
      (sliceMapFib α V₂.as.unop).map
          (SliceExtension.pullCompComponent f.as.unop g.as.unop a).hom ≫ 𝟙 _ ≫
        sliceMapPsi α g.as.unop ((SliceExtension.pull f.as.unop).obj a) ≫ 𝟙 _ ≫
        (SliceExtension.pull g.as.unop).map (sliceMapPsi α f.as.unop a) ≫ 𝟙 _
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    exact (sliceMapPsi_comp α f.as.unop g.as.unop a).symm

private lemma sliceMap_totalComparison_map (α : G ⟶ H)
    {A B : (sliceExtension G).CoGrothendieck} (f : A ⟶ B) :
    (sliceExtensionTotalComparison H).map
        ((Pseudofunctor.CoGrothendieck.map (sliceExtensionMap α)).map f) =
      (Pseudofunctor.CoGrothendieck.map α).map ((sliceExtensionTotalComparison G).map f) := by
  change ((sliceMapFib α A.base).map f.fiber ≫ sliceMapPsi α f.base B.fiber).1 ≫
      sCart[H, f.base, (sliceMapFib α B.base).obj B.fiber] =
    (Pseudofunctor.CoGrothendieck.map α).map (f.fiber.1 ≫ sCart[G, f.base, B.fiber])
  erw [SliceExtension.comp_val, Category.assoc, sliceMapPsi_fac, Functor.map_comp]
  rfl

noncomputable def sliceMapE (α : G ⟶ H) :
    Pseudofunctor.CoGrothendieck.map (sliceExtensionMap α) ⋙ sliceExtensionTotalComparison H ≅
      sliceExtensionTotalComparison G ⋙ Pseudofunctor.CoGrothendieck.map α :=
  NatIso.ofComponents (fun A => Iso.refl ((Pseudofunctor.CoGrothendieck.map α).obj A.fiber.1))
    (fun {A B} f => by
      rw [Iso.refl_hom, Iso.refl_hom, Functor.comp_map, Functor.comp_map,
        sliceMap_totalComparison_map α f]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

private lemma sliceMapE_isHomLift (α : G ⟶ H) (x : (sliceExtension G).CoGrothendieck) :
    (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison G).obj x).base) ((sliceMapE α).hom.app x) := by
  change (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
    (𝟙 ((Pseudofunctor.CoGrothendieck.forget H).obj
      ((Pseudofunctor.CoGrothendieck.map α).obj x.fiber.1)))
    (𝟙 ((Pseudofunctor.CoGrothendieck.map α).obj x.fiber.1))
  infer_instance

/-- The component at a fibre object of the 2-morphism induced by a vertical transformation of
total functors. -/
private noncomputable def sliceMapTwo {α β : G ⟶ H}
    (e : Pseudofunctor.CoGrothendieck.map α ⟶ Pseudofunctor.CoGrothendieck.map β)
    (he : ∀ x : G.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget H).map (e.app x) = 𝟙 x.base)
    {T : C} (a : (totalProj G).Fiber T) : (sliceMapFib α T).obj a ⟶ (sliceMapFib β T).obj a :=
  ⟨e.app a.1, by
    obtain ⟨A, rfl⟩ := a
    refine IsHomLift.of_fac (p := totalProj H) _ _ rfl rfl ?_
    have h := congrArg (fun g => (Over.forget S).map g) (he A)
    exact (h.trans ((Over.forget S).map_id A.base)).symm.trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

private lemma sliceMapTwo_naturality {α β : G ⟶ H}
    (e : Pseudofunctor.CoGrothendieck.map α ⟶ Pseudofunctor.CoGrothendieck.map β)
    (he : ∀ x : G.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget H).map (e.app x) = 𝟙 x.base)
    {T' T : C} (h : T' ⟶ T) (a : (totalProj G).Fiber T) :
    sliceMapTwo e he ((SliceExtension.pull h).obj a) ≫ sliceMapPsi β h a =
      sliceMapPsi α h a ≫ (SliceExtension.pull h).map (sliceMapTwo e he a) := by
  apply SliceExtension.ext_of_cart h sCart[H, h, (sliceMapFib β T).obj a]
  rw [SliceExtension.comp_val, SliceExtension.comp_val, Category.assoc, Category.assoc,
    sliceMapPsi_fac, SliceExtension.pullMap_fac, ← Category.assoc, sliceMapPsi_fac]
  exact (e.naturality sCart[G, h, a]).symm

/-- Isomorphic total functors give isomorphic extended strong transformations. -/
private noncomputable def sliceMapIso {α β : G ⟶ H}
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (e : Pseudofunctor.CoGrothendieck.map α ≅ Pseudofunctor.CoGrothendieck.map β)
    (he : ∀ x : G.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget H).map (e.hom.app x) = 𝟙 x.base) :
    sliceExtensionMap α ≅ sliceExtensionMap β :=
  have := sliceExtension_isGroupoid hHG
  Pseudofunctor.StrongTrans.isoMk
    (fun V => Cat.Hom.isoMk (NatIso.ofComponents
      (fun a =>
        have : IsIso (sliceMapTwo e.hom he a) :=
          have := sliceExtension_isGroupoid hHG V.as.unop
          IsGroupoid.all_isIso (C := (sliceExtension H).obj ⟨op V.as.unop⟩) _
        asIso (sliceMapTwo e.hom he a))
      (fun {a b} φ => SliceExtension.hom_ext (e.hom.naturality φ.1))))
    (fun {V V'} f => by
      apply Cat.Hom₂.ext
      ext a
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
      change sliceMapTwo e.hom he ((SliceExtension.pull f.as.unop).obj a) ≫
          sliceMapPsi β f.as.unop a =
        sliceMapPsi α f.as.unop a ≫ (SliceExtension.pull f.as.unop).map (sliceMapTwo e.hom he a)
      exact sliceMapTwo_naturality e.hom he f.as.unop a)

private lemma sliceMap_naturality_hom_appAux (α : G ⟶ H) {V V' : LocallyDiscrete Cᵒᵖ} (f : V ⟶ V')
    (a : (totalProj G).Fiber V.as.unop) :
    ((sliceExtensionMap α).naturality f).hom.toNatTrans.app a = sliceMapPsi α f.as.unop a := rfl

private lemma sliceMap_appAux (α : G ⟶ H) (V : LocallyDiscrete Cᵒᵖ) :
    (sliceExtensionMap α).app V = (sliceMapFib α V.as.unop).toCatHom := rfl

private lemma sliceMap_obj_mkAux (α : G ⟶ H) {T : C} (g : T ⟶ S) (x : G.obj ⟨op (Over.mk g)⟩) :
    (((sliceExtensionMap α).app ⟨op T⟩).toFunctor.obj (SliceExtension.mk g x)) =
      SliceExtension.mk g ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x) := rfl

private lemma sliceMap_inclFibre_eqAux (α : G ⟶ H) (T : C) (g : T ⟶ S) :
    ((inclFibre (F := G) T g) ⋙ ((sliceExtensionMap α).app ⟨op T⟩).toFunctor) =
      (((α.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := H) T g)) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply Subtype.ext
  change (Pseudofunctor.CoGrothendieck.map α).map
      ((Pseudofunctor.CoGrothendieck.ι G (Over.mk g)).map f) =
    (Pseudofunctor.CoGrothendieck.ι H (Over.mk g)).map
      ((α.app ⟨op (Over.mk g)⟩).toFunctor.map f)
  ext
  · rfl
  · change ((α.app ⟨op (Over.mk g)⟩).toFunctor.map
        (f ≫ (G.mapId ⟨op (Over.mk g)⟩).inv.toNatTrans.app y) ≫
        (α.naturality (𝟙 (Over.mk g)).op.toLoc).hom.toNatTrans.app y) =
      ((α.app ⟨op (Over.mk g)⟩).toFunctor.map f ≫
        (H.mapId ⟨op (Over.mk g)⟩).inv.toNatTrans.app _) ≫ eqToHom _
    simp [Pseudofunctor.StrongTrans.naturality_id_hom_app,
      Cat.Hom.comp_toFunctor, ← CategoryTheory.Functor.map_comp_assoc]

set_option backward.isDefEq.respectTransparency false in
private lemma sliceMap_summandStrictBaseChangeAux (α : G ⟶ H)
    (hFun : ∀ (T : C) (g : T ⟶ S),
      ((inclFibre (F := G) T g) ⋙ ((sliceExtensionMap α).app ⟨op T⟩).toFunctor) =
        (((α.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := H) T g))) :
    SummandStrictBaseChange α (sliceExtensionMap α) hFun := by
  rw [summandStrictBaseChange_iff]
  intro T' T f g x
  haveI := (sliceMapPsiSpecAux α f (SliceExtension.mk g x)).2
  have hnat : ((sliceExtensionMap α).naturality f.op.toLoc).hom.toNatTrans.app
        (SliceExtension.mk g x)
      = sliceMapPsi α f (SliceExtension.mk g x) :=
    sliceMap_naturality_hom_appAux α f.op.toLoc _
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
    Pseudofunctor.StrongTrans.naturalityObjIso_hom, hnat, Functor.mapIso_hom]
  refine @SliceExtension.ext_of_cart _ _ _ _ _ _ _ _ _ f
    (sCart[H, f, (sliceMapFib α T).obj (SliceExtension.mk g x)])
    (SliceExtension.cart_isStronglyCartesian f _) _ _ ?_
  erw [SliceExtension.comp_val, SliceExtension.comp_val,
    SliceExtension.eqToHom_val, SliceExtension.eqToHom_val]
  have hcast : sCart[H, f, (sliceMapFib α T).obj (SliceExtension.mk g x)]
      = Pseudofunctor.CoGrothendieck.cartesianLift ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)
          (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)
        ≫ eqToHom (congrArg Subtype.val
          (SliceExtension.mk_eta ((sliceMapFib α T).obj (SliceExtension.mk g x)))) :=
    congrArg_cast_hom_right
      (Pseudofunctor.CoGrothendieck.cartesianLift
        ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)
        (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g))
      (congrArg Subtype.val
        (SliceExtension.mk_eta ((sliceMapFib α T).obj (SliceExtension.mk g x)))).symm
  have heB : eqToHom (congrArg Subtype.val
        (((congrArg (((sliceExtension H).map f.op.toLoc).toFunctor.obj)
            (Functor.congr_obj (hFun T g) x)).trans
          (sliceExtension_map_obj (F := H) f
            (SliceExtension.mk g ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)))).trans
          (pullObj_mk (F := H) (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)
            ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm))
      ≫ sCart[H, f, (sliceMapFib α T).obj (SliceExtension.mk g x)]
      = Pseudofunctor.CoGrothendieck.cartesianLift ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)
          (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)
        ≫ eqToHom (congrArg Subtype.val
          (SliceExtension.mk_eta ((sliceMapFib α T).obj (SliceExtension.mk g x)))) := by
    rw [hcast, ← Category.assoc]
    have hcollapse : eqToHom (congrArg Subtype.val
          (((congrArg (((sliceExtension H).map f.op.toLoc).toFunctor.obj)
              (Functor.congr_obj (hFun T g) x)).trans
            (sliceExtension_map_obj (F := H) f
              (SliceExtension.mk g ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)))).trans
            (pullObj_mk (F := H) (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)
              ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm)) = 𝟙 _ := rfl
    rw [hcollapse, Category.id_comp]
  have heA : eqToHom (congrArg Subtype.val
        (((congrArg ((sliceExtensionMap α).app ⟨op T'⟩).toFunctor.obj
            (sliceExtension_map_obj (F := G) f (SliceExtension.mk g x))).trans
          (congrArg ((sliceExtensionMap α).app ⟨op T'⟩).toFunctor.obj
            (pullObj_mk (F := G) (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g) x).symm)).trans
          (Functor.congr_obj (hFun T' (f ≫ g))
            ((G.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x))).symm)
      = 𝟙 _ := rfl
  have hcastF : sCart[G, f, SliceExtension.mk g x]
      = Pseudofunctor.CoGrothendieck.cartesianLift x
          (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)
        ≫ eqToHom (congrArg Subtype.val (SliceExtension.mk_eta (SliceExtension.mk g x))) :=
    congrArg_cast_hom_right
      (Pseudofunctor.CoGrothendieck.cartesianLift x
        (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g))
      (congrArg Subtype.val (SliceExtension.mk_eta (SliceExtension.mk g x))).symm
  have heqF : eqToHom (congrArg (Pseudofunctor.CoGrothendieck.map α).obj
        (congrArg Subtype.val (SliceExtension.mk_eta (SliceExtension.mk g x)))) = 𝟙 _ := rfl
  have heqG : eqToHom (congrArg Subtype.val
        (SliceExtension.mk_eta ((sliceMapFib α T).obj (SliceExtension.mk g x)))) = 𝟙 _ := rfl
  have hincl : ((inclFibre (F := H) T' (f ≫ g)).map
        ((α.naturality (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).hom.toNatTrans.app x)).1
      = (Pseudofunctor.CoGrothendieck.ι H (Over.mk (f ≫ g))).map
        ((α.naturality (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).hom.toNatTrans.app x) := rfl
  rw [heA]
  simp only [Category.assoc]
  rw [heB, ← hcast, (sliceMapPsiSpecAux α f (SliceExtension.mk g x)).1, hcastF,
    Functor.map_comp, eqToHom_map, heqF, hincl, hcast,
    reassoc_of% ι_map_comp_cartesianLift
      (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)
      ((α.naturality (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).hom.toNatTrans.app x)]
  rw [heqG]
  simp only [Category.assoc, Category.comp_id, Category.id_comp]
  congr 1
  apply Pseudofunctor.CoGrothendieck.Hom.ext
  · rw [Pseudofunctor.CoGrothendieck.map_map_cartesianLift_fiber]
    simp
  · rfl

/-- The component of `sliceExtensionMap α` at `V` is the strict-fibre functor `sliceMapFib α`. -/
lemma sliceMap_app (α : G ⟶ H) (V : LocallyDiscrete Cᵒᵖ) :
    (sliceExtensionMap α).app V = (sliceMapFib α V.as.unop).toCatHom :=
  sliceMap_appAux α V

/-- The component functor of `sliceExtensionMap α` sends a summand object `(g, x)` to
`(g, α(g, x))`. -/
lemma sliceMap_obj_mk (α : G ⟶ H) {T : C} (g : T ⟶ S) (x : G.obj ⟨op (Over.mk g)⟩) :
    (((sliceExtensionMap α).app ⟨op T⟩).toFunctor.obj (SliceExtension.mk g x)) =
      SliceExtension.mk g ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x) :=
  sliceMap_obj_mkAux α g x

/-- `sliceExtensionMap α` is strict on each summand as a functor. -/
lemma sliceMap_inclFibre_eq (α : G ⟶ H) (T : C) (g : T ⟶ S) :
    ((inclFibre (F := G) T g) ⋙ ((sliceExtensionMap α).app ⟨op T⟩).toFunctor) =
      (((α.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := H) T g)) :=
  sliceMap_inclFibre_eqAux α T g

/-- The directly induced transformation `sliceExtensionMap α` is base-change coherent on
summands. -/
lemma sliceMap_summandStrictBaseChange (α : G ⟶ H)
    (hFun : ∀ (T : C) (g : T ⟶ S),
      ((inclFibre (F := G) T g) ⋙ ((sliceExtensionMap α).app ⟨op T⟩).toFunctor) =
        (((α.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := H) T g))) :
    SummandStrictBaseChange α (sliceExtensionMap α) hFun :=
  sliceMap_summandStrictBaseChangeAux α hFun

/-- The component functor of `sliceExtensionMap α` preserves the structure morphism to `S`. -/
private lemma sliceMap_app_g (α : G ⟶ H) (T : C) (x : (totalProj G).Fiber T) :
    SliceExtension.g (((sliceExtensionMap α).app ⟨op T⟩).toFunctor.obj x) = SliceExtension.g x := by
  open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
  change SliceExtension.g ((sliceMapFib α T).obj x) = SliceExtension.g x
  have h1 := SliceExtension.base_eq ((sliceMapFib α T).obj x)
  have h2 := SliceExtension.base_eq x
  exact eq_of_heq (congr_arg_heq Comma.hom (h1.symm.trans h2))

end SliceMap

/-- The morphism of bundled stacks over `S` induced by a map of stacks on the slice: on the
fibre over `T` it applies the map of total categories to objects over structure maps `T ⟶ S`. -/
@[no_expose] noncomputable def StackOver.ofSliceMap {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) :
    StackOver.Hom (StackOver.ofSlice F hFG hFS) (StackOver.ofSlice H hHG hHS) :=
  StackOver.Hom.mk' (sliceExtensionMap α) (fun T x => sliceMap_app_g α T x)

/-- The canonical natural isomorphism comparing the total functor of `StackOver.ofSliceMap` with
the total functor of the given map of slice stacks under the slice comparisons. -/
noncomputable def StackOver.ofSliceMapComparison {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) :
    Pseudofunctor.CoGrothendieck.map (StackOver.ofSliceMap hFG hHG hFS hHS α).left ⋙
        sliceExtensionTotalComparison H ≅
      sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α :=
  sliceMapE α

/-- Every component of `StackOver.ofSliceMapComparison` lifts the identity morphism on the base
in `Over S`. -/
theorem StackOver.ofSliceMapComparison_vertical {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) :
    ∀ x, (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F).obj x).base)
      ((StackOver.ofSliceMapComparison hFG hHG hFS hHS α).hom.app x) :=
  sliceMapE_isHomLift α

/-- The total functor of the extended map is the total functor of the given map of slice
stacks, under the slice comparisons. -/
theorem StackOver.ofSliceMap_comparison {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) :
    ∃ e : Pseudofunctor.CoGrothendieck.map (StackOver.ofSliceMap hFG hHG hFS hHS α).left ⋙
          sliceExtensionTotalComparison H ≅
        sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α,
      ∀ x, (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F).obj x).base) (e.hom.app x) :=
  ⟨StackOver.ofSliceMapComparison hFG hHG hFS hHS α,
    StackOver.ofSliceMapComparison_vertical hFG hHG hFS hHS α⟩

/-- A vertical natural isomorphism between the total functors of two maps of slice stacks
extends to an isomorphism of the extended morphisms. -/
theorem StackOver.ofSliceMap_congr {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α β : F ⟶ H)
    (e : Pseudofunctor.CoGrothendieck.map α ≅ Pseudofunctor.CoGrothendieck.map β)
    (he : ∀ x : F.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget H).map (e.hom.app x) = 𝟙 x.base) :
    let X : TauCeti.AlgebraicGeometry.StackInGroupoids := (StackOver.ofSlice F hFG hFS).X
    let Y : TauCeti.AlgebraicGeometry.StackInGroupoids := (StackOver.ofSlice H hHG hHS).X
    let f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor :=
      (StackOver.ofSliceMap hFG hHG hFS hHS α).left
    let g : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor :=
      (StackOver.ofSliceMap hFG hHG hFS hHS β).left
    Nonempty (f ≅ g) :=
  ⟨sliceMapIso hHG e he⟩

/-- A map of stacks on the slice extends to the bundled stacks over the base scheme, with
the same map on their total categories under the slice comparisons. -/
@[blueprint "stack_over_of_slice_map"]
theorem StackOver.ofSlice_map_exists {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) :
    ∃ f : StackOver.Hom (StackOver.ofSlice F hFG hFS) (StackOver.ofSlice H hHG hHS),
      ∃ e : Pseudofunctor.CoGrothendieck.map f.left ⋙ sliceExtensionTotalComparison H ≅
          sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α,
        ∀ x, (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
          (𝟙 ((sliceExtensionTotalComparison F).obj x).base) (e.hom.app x) := by
  obtain ⟨e, he⟩ := StackOver.ofSliceMap_comparison hFG hHG hFS hHS α
  exact ⟨_, e, he⟩

end HodgeAtoms.Stack
