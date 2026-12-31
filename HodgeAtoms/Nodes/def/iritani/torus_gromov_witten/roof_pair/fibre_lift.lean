module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_gen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift
import HodgeAtoms.Nodes.«def».stack_layer.two_cell_of_faithful_total
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open TauCeti.Stack (twoFiberProduct)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false

/-- In the total category of a pseudofunctor in groupoids on the tests over a base, every arrow is
strongly cartesian over its map of tests. -/
theorem totalProj_isStronglyCartesian {C : Type*} [Category* C] {S : C}
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} (hZ : ∀ U : Over S, IsGroupoid (Z.obj ⟨op U⟩))
    {R T : C} (f : R ⟶ T) {a b : Z.CoGrothendieck} (φ : a ⟶ b) (h : (totalProj Z).IsHomLift f φ) :
    (totalProj Z).IsStronglyCartesian f φ := by
  suffices key : ∀ {a b : Z.CoGrothendieck} (φ : a ⟶ b),
      (totalProj Z).IsStronglyCartesian ((totalProj Z).map φ) φ by
    subst_hom_lift (totalProj Z) f φ
    exact key _
  clear h φ f
  intro a b φ
  refine { universal_property' := fun {a'} g φ' hφ' => ?_ }
  have hg : g ≫ φ.base.left = φ'.base.left :=
    IsHomLift.eq_of_isHomLift (totalProj Z) (g ≫ (totalProj Z).map φ) φ'
  let g' : a'.base.left ⟶ a.base.left := g
  let G : a'.base ⟶ a.base := Over.homMk g'
    ((congrArg (g' ≫ ·) (Over.w φ.base)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ b.base.hom) hg).trans (Over.w φ'.base))))
  have hG : G ≫ φ.base = φ'.base := Over.OverMorphism.ext hg
  have h₀ : (CoGrothendieck.forget Z).IsHomLift φ.base φ :=
    inferInstanceAs ((CoGrothendieck.forget Z).IsHomLift ((CoGrothendieck.forget Z).map φ) φ)
  have h₁ : (CoGrothendieck.forget Z).IsHomLift φ'.base φ' :=
    inferInstanceAs ((CoGrothendieck.forget Z).IsHomLift ((CoGrothendieck.forget Z).map φ') φ')
  have hs : (CoGrothendieck.forget Z).IsStronglyCartesian φ.base φ :=
    Functor.IsFiberedInGroupoids.isStronglyCartesian φ.base φ
  obtain ⟨χ, ⟨hχ, hχφ⟩, hu⟩ := Functor.IsStronglyCartesian.universal_property
    (CoGrothendieck.forget Z) φ.base φ G φ'.base hG.symm φ'
  have hχ' : (CoGrothendieck.forget Z).IsHomLift G χ := hχ
  have hb : G = χ.base :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ (CoGrothendieck.forget Z) _ _ G χ hχ'
  refine ⟨χ, ⟨?_, hχφ⟩, fun ψ hψ => hu ψ ⟨?_, hψ.2⟩⟩
  · have : g = (totalProj Z).map χ := congrArg (fun k => k.left) hb
    rw [this]
    infer_instance
  · have h₂ : (totalProj Z).IsHomLift g ψ := hψ.1
    have : G = ψ.base := Over.OverMorphism.ext
      (IsHomLift.eq_of_isHomLift (totalProj Z) g ψ)
    rw [this]
    exact inferInstanceAs ((CoGrothendieck.forget Z).IsHomLift ((CoGrothendieck.forget Z).map ψ) ψ)

/-- Two functors into a category over a base in which every arrow is strongly cartesian, over the
same maps of the base and with natural maps to one object over the same maps of the base, are
isomorphic over the base, compatibly with the natural maps. -/
theorem exists_natIso_of_toConst {X B : Type*} [Category* X] [Category* B] (p : X ⥤ B)
    (hp : ∀ {R T : B} (f : R ⟶ T) {a b : X} (φ : a ⟶ b), p.IsHomLift f φ → p.IsStronglyCartesian f φ)
    {E : Type*} [Category* E] (K₁ K₂ : E ⥤ X) (t : X)
    (ρ₁ : K₁ ⟶ (Functor.const _).obj t) (ρ₂ : K₂ ⟶ (Functor.const _).obj t)
    (b : E ⥤ B) {T : B} (f : ∀ x, b.obj x ⟶ T)
    (hk₁ : ∀ {x y} (k : x ⟶ y), p.IsHomLift (b.map k) (K₁.map k))
    (hk₂ : ∀ {x y} (k : x ⟶ y), p.IsHomLift (b.map k) (K₂.map k))
    (h₁ : ∀ x, p.IsHomLift (f x) (ρ₁.app x)) (h₂ : ∀ x, p.IsHomLift (f x) (ρ₂.app x)) :
    ∃ μ : K₁ ≅ K₂, ∀ x, p.IsHomLift (𝟙 (b.obj x)) (μ.hom.app x) ∧
      μ.hom.app x ≫ ρ₂.app x = ρ₁.app x := by
  have c₁ (x) := hp (f x) (ρ₁.app x) (h₁ x)
  have c₂ (x) := hp (f x) (ρ₂.app x) (h₂ x)
  let i (x) : K₁.obj x ≅ K₂.obj x :=
    Functor.IsCartesian.domainUniqueUpToIso p (f x) (ρ₂.app x) (ρ₁.app x)
  have hi (x) : p.IsHomLift (𝟙 (b.obj x)) (i x).hom :=
    Functor.IsCartesian.domainUniqueUpToIso_inv_isHomLift p (f x) (ρ₂.app x) (ρ₁.app x)
  have hf (x) : (i x).hom ≫ ρ₂.app x = ρ₁.app x :=
    Functor.IsCartesian.fac p (f x) (ρ₂.app x) (ρ₁.app x)
  have n₁ {x y} (k : x ⟶ y) : K₁.map k ≫ ρ₁.app y = ρ₁.app x :=
    (ρ₁.naturality k).trans (Category.comp_id _)
  have n₂ {x y} (k : x ⟶ y) : K₂.map k ≫ ρ₂.app y = ρ₂.app x :=
    (ρ₂.naturality k).trans (Category.comp_id _)
  refine ⟨NatIso.ofComponents i fun {x y} k => ?_, fun x => ⟨hi x, hf x⟩⟩
  have l₁ : p.IsHomLift (b.map k) (K₁.map k ≫ (i y).hom) := by
    have := hk₁ k
    have := hi y
    have := IsHomLift.comp (p := p) (b.map k) (𝟙 (b.obj y)) (K₁.map k) (i y).hom
    rwa [Category.comp_id] at this
  have l₂ : p.IsHomLift (b.map k) ((i x).hom ≫ K₂.map k) := by
    have := hk₂ k
    have := hi x
    have := IsHomLift.comp (p := p) (𝟙 (b.obj x)) (b.map k) (i x).hom (K₂.map k)
    rwa [Category.id_comp] at this
  refine Functor.IsStronglyCartesian.ext p (f y) (ρ₂.app y) (b.map k) ?_
  rw [Category.assoc, Category.assoc, hf, n₁, n₂, hf]

/-- An isomorphism whose inverse lies over an identity lies over that identity. -/
theorem isHomLift_hom_of_inv {X B : Type*} [Category* X] [Category* B] (p : X ⥤ B) {R : B} {a b : X}
    (i : a ≅ b) (h : p.IsHomLift (𝟙 R) i.inv) : p.IsHomLift (𝟙 R) i.hom :=
  @IsHomLift.lift_id_inv _ _ _ _ p R _ _ i.symm h

/-- The comparison of the total category of a slice extension with that of the original
pseudofunctor lies over the maps of tests. -/
theorem sliceExtensionTotalComparison_isHomLift {S : Scheme.{0}}
    (Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    {u v : (sliceExtension Z).CoGrothendieck} (φ : u ⟶ v) :
    (totalProj Z).IsHomLift φ.base ((sliceExtensionTotalComparison Z).map φ) :=
  IsHomLift.of_fac (p := totalProj Z) φ.base ((sliceExtensionTotalComparison Z).map φ)
    u.fiber.2 v.fiber.2 (sliceExtensionTotalComparison_map_base_left Z φ).symm

/-- Replace a functor by an equal one in a natural map. -/
theorem exists_natTrans_of_functor_eq {E X : Type*} [Category* E] [Category* X] {K₁ K₂ K₁' : E ⥤ X}
    (e : K₁' = K₁) (ρ : K₁ ⟶ K₂) : ∃ ρ' : K₁' ⟶ K₂, ∀ x, HEq (ρ'.app x) (ρ.app x) := by
  subst e
  exact ⟨ρ, fun _ => HEq.rfl⟩

/-- Two maps into a slice extension with natural maps of their total categories to one object over
the same maps of tests are isomorphic, compatibly with the natural maps. -/
theorem exists_strongTransIso_of_toConst {S : Scheme.{0}}
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} (hZ : ∀ U : Over S, IsGroupoid (Z.obj ⟨op U⟩))
    {V : SchPseudofunctor.{0}} (α β : V ⟶ sliceExtension Z) (t : Z.CoGrothendieck)
    (ρ₁ : map α ⋙ sliceExtensionTotalComparison Z ⟶ (Functor.const _).obj t)
    (ρ₂ : map β ⋙ sliceExtensionTotalComparison Z ⟶ (Functor.const _).obj t)
    (f : ∀ x : V.CoGrothendieck, x.base ⟶ t.base.left)
    (h₁ : ∀ x, (totalProj Z).IsHomLift (f x) (ρ₁.app x))
    (h₂ : ∀ x, (totalProj Z).IsHomLift (f x) (ρ₂.app x)) :
    ∃ e : α ≅ β, ∀ x : V.CoGrothendieck,
      (sliceExtensionTotalComparison Z).map ((CoGrothendieck.ι (sliceExtension Z) x.base).map
        ((e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)) ≫ ρ₂.app x = ρ₁.app x := by
  obtain ⟨μ, hμ⟩ := exists_natIso_of_toConst (totalProj Z)
    (fun f _ _ φ => totalProj_isStronglyCartesian hZ f φ) _ _ t ρ₁ ρ₂ (CoGrothendieck.forget V) f
    (fun k => sliceExtensionTotalComparison_isHomLift Z ((map α).map k))
    (fun k => sliceExtensionTotalComparison_isHomLift Z ((map β).map k)) h₁ h₂
  obtain ⟨e, he⟩ := exists_strongTransIso_of_totalComparison α β μ (fun x => (hμ x).1)
  refine ⟨e, fun x => ?_⟩
  exact (congrArg (· ≫ ρ₂.app x) ((sliceExtensionTotalComparison_map_vertical Z
    ((e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)).trans (he x.base x.fiber))).trans (hμ x).2

/-- The two comparisons in the canonical torsor map combine into one, over the identity of each
test, and the canonical map is that comparison, the 2-cell of the fibre product and the map on the
second factor. -/
theorem exists_comparison_of_canonicalGen {F' B' K : SchPseudofunctor.{0}} (qL : F' ⟶ K) (cL : B' ⟶ K)
    {D₁ D₂ T J : Type*} [Category* D₁] [Category* D₂] [Category* T] [Category* J]
    (sF : F'.CoGrothendieck ⥤ D₁) (sH : K.CoGrothendieck ⥤ D₂) (Ma : D₁ ⥤ D₂)
    (cmp : map qL ⋙ sH ≅ sF ⋙ Ma) (E : D₁ ⥤ T) (U : T ⥤ D₂) (al : Ma ≅ E ⋙ U) (t : D₂)
    (toT : map cL ⋙ sH ⟶ (Functor.const _).obj t) (p : D₂ ⥤ J) (b : F'.CoGrothendieck → J)
    (hl : ∀ x, p.IsHomLift (𝟙 (b x)) (al.inv.app (sF.obj x)) ∧
      p.IsHomLift (𝟙 (b x)) (cmp.inv.app x))
    (ρ : (map (twoFiberProduct.fst.{1, 0} qL cL) ⋙ sF ⋙ E) ⋙ U ⟶ (Functor.const _).obj t)
    (hρ : ρ = mixedCanonicalTorsorMapGen qL cL sF sH Ma cmp.inv E U al.inv t toT) :
    ∃ θ : map qL ⋙ sH ≅ (sF ⋙ E) ⋙ U, (∀ x, p.IsHomLift (𝟙 (b x)) (θ.inv.app x)) ∧
      ∀ x, ρ.app x = θ.inv.app ((map (twoFiberProduct.fst.{1, 0} qL cL)).obj x) ≫
        sH.map ((CoGrothendieck.ι K x.base).map x.fiber.iso.hom) ≫
          toT.app ((map (twoFiberProduct.snd.{1, 0} qL cL)).obj x) := by
  subst hρ
  refine ⟨cmp ≪≫ Functor.isoWhiskerLeft sF al, fun x => ?_, fun x => ?_⟩
  · have a₁ := (hl x).1
    have a₂ := (hl x).2
    have a₃ := @IsHomLift.comp _ _ _ _ p _ _ _ _ _ _ _ _ _ _ a₁ a₂
    rw [Category.id_comp] at a₃
    exact a₃
  · refine (mixedCanonicalTorsorMapGen_app qL cL sF sH Ma cmp.inv E U al.inv t toT x).trans ?_
    exact (Category.assoc _ _ _).symm

/-- A map to the first factor, a map to the second factor and a natural map to the marked object
between them lift to the 2-fibre product, with the given map as the canonical one, when maps to
the base of the fibre product are determined by natural maps to the marked object. All stacks,
functors and comparisons are variables. -/
theorem exists_fibreLift_of_torsorMap {V Q B K : SchPseudofunctor.{0}} (qL : Q ⟶ K) (cL : B ⟶ K)
    {D T : Type*} [Category* D] [Category* T] (sH : K.CoGrothendieck ⥤ D) (p : D ⥤ Scheme.{0})
    (t : D) {J : Scheme.{0}}
    (hK : ∀ (α β : V ⟶ K) (ρ₁ : map α ⋙ sH ⟶ (Functor.const _).obj t)
      (ρ₂ : map β ⋙ sH ⟶ (Functor.const _).obj t) (f : ∀ x : V.CoGrothendieck, x.base ⟶ J),
      (∀ x, p.IsHomLift (f x) (ρ₁.app x)) → (∀ x, p.IsHomLift (f x) (ρ₂.app x)) →
      ∃ e : α ≅ β, ∀ x : V.CoGrothendieck, sH.map ((CoGrothendieck.ι K x.base).map
        ((e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)) ≫ ρ₂.app x = ρ₁.app x)
    (W : Q.CoGrothendieck ⥤ T) (U : T ⥤ D)
    (toT : map cL ⋙ sH ⟶ (Functor.const _).obj t)
    (b : ∀ y : B.CoGrothendieck, y.base ⟶ J) (hT : ∀ y, p.IsHomLift (b y) (toT.app y))
    (ρ : (map (twoFiberProduct.fst.{1, 0} qL cL) ⋙ W) ⋙ U ⟶ (Functor.const _).obj t)
    (hθ : ∃ θ : map qL ⋙ sH ≅ W ⋙ U, (∀ x, p.IsHomLift (𝟙 x.base) (θ.inv.app x)) ∧
      ∀ x, ρ.app x = θ.inv.app ((map (twoFiberProduct.fst.{1, 0} qL cL)).obj x) ≫
        sH.map ((CoGrothendieck.ι K x.base).map x.fiber.iso.hom) ≫
          toT.app ((map (twoFiberProduct.snd.{1, 0} qL cL)).obj x))
    (h : V ⟶ Q) (y : V ⟶ B) (σ : (map h ⋙ W) ⋙ U ⟶ (Functor.const _).obj t)
    (hσ : ∀ x, p.IsHomLift (b ((map y).obj x)) (σ.app x)) :
    ∃ g : V ⟶ twoFiberProduct.{1, 0} qL cL,
      g ≫ twoFiberProduct.fst.{1, 0} qL cL = h ∧ g ≫ twoFiberProduct.snd.{1, 0} qL cL = y ∧
      ∀ x, HEq (ρ.app ((map g).obj x)) (σ.app x) := by
  obtain ⟨θ, hθi, hθρ⟩ := hθ
  obtain ⟨ρ₁, hρ₁⟩ := exists_natTrans_of_functor_eq (K₁' := map (h ≫ qL) ⋙ sH)
    (congrArg (· ⋙ sH) (CoGrothendieck.map_comp_eq h qL))
    (show map h ⋙ map qL ⋙ sH ⟶ (Functor.const _).obj t from Functor.whiskerLeft (map h) θ.hom ≫ σ)
  obtain ⟨ρ₂, hρ₂⟩ := exists_natTrans_of_functor_eq (K₁' := map (y ≫ cL) ⋙ sH)
    (congrArg (· ⋙ sH) (CoGrothendieck.map_comp_eq y cL))
    (show map y ⋙ map cL ⋙ sH ⟶ (Functor.const _).obj t from Functor.whiskerLeft (map y) toT)
  have e₁ (x : V.CoGrothendieck) : ρ₁.app x = θ.hom.app ((map h).obj x) ≫ σ.app x :=
    eq_of_heq (hρ₁ x)
  have e₂ (x : V.CoGrothendieck) : ρ₂.app x = toT.app ((map y).obj x) := eq_of_heq (hρ₂ x)
  have h₁ (x : V.CoGrothendieck) : p.IsHomLift (b ((map y).obj x)) (ρ₁.app x) := by
    have a₁ : p.IsHomLift (𝟙 x.base) (θ.hom.app ((map h).obj x)) :=
      isHomLift_hom_of_inv p (θ.app ((map h).obj x)) (hθi ((map h).obj x))
    have a₃ : p.IsHomLift (show x.base ⟶ J from b ((map y).obj x)) (σ.app x) := hσ x
    have a₅ := @IsHomLift.comp _ _ _ _ p _ _ _ _ _ _ _ _ _ _ a₁ a₃
    rw [Category.id_comp] at a₅
    exact (congrArg (fun j => p.IsHomLift (show x.base ⟶ J from b ((map y).obj x)) j) (e₁ x)).mpr a₅
  have h₂ (x : V.CoGrothendieck) : p.IsHomLift (b ((map y).obj x)) (ρ₂.app x) :=
    (congrArg (fun j => p.IsHomLift (show x.base ⟶ J from b ((map y).obj x)) j) (e₂ x)).mpr
      (hT ((map y).obj x))
  obtain ⟨e, he⟩ := hK (h ≫ qL) (y ≫ cL) ρ₁ ρ₂ (fun x => b ((map y).obj x)) h₁ h₂
  refine ⟨twoFiberProduct.lift.{1, 0} qL cL h y e, twoFiberProductLift_fst.{0} qL cL h y e,
    twoFiberProductLift_snd.{0} qL cL h y e, fun x => heq_of_eq ?_⟩
  refine (hθρ ((map (twoFiberProduct.lift.{1, 0} qL cL h y e)).obj x)).trans ?_
  refine (congrArg (θ.inv.app ((map h).obj x) ≫ ·)
    (((congrArg (_ ≫ ·) (e₂ x)).symm.trans (he x)).trans (e₁ x))).trans ?_
  exact Iso.inv_hom_id_app_assoc θ ((map h).obj x) (σ.app x)

/-- A map to a 2-fibre product with given projections, both over the ground scheme, is a map over
the ground scheme. -/
theorem exists_overLift_of_fibreLift {S₀ : Scheme.{0}} {V X Y Z : StackOver S₀}
    (f : StackOver.Hom X Y) (g : StackOver.Hom Z Y) (h : StackOver.Hom V X) (y : StackOver.Hom V Z)
    (P : (V.X.toSchPseudofunctor ⟶ twoFiberProduct.{1, 0} f.left g.left) → Prop)
    (H : ∃ l : V.X.toSchPseudofunctor ⟶ twoFiberProduct.{1, 0} f.left g.left,
      l ≫ twoFiberProduct.fst.{1, 0} f.left g.left = h.left ∧
      l ≫ twoFiberProduct.snd.{1, 0} f.left g.left = y.left ∧ P l) :
    ∃ l : StackOver.Hom V (StackOver.twoFibreProduct f g),
      l.left.vcomp (StackOver.twoFibreProductFst f g).left = h.left ∧
      l.left.vcomp (StackOver.twoFibreProductSnd f g).left = y.left ∧ P l.left := by
  obtain ⟨l, h₁, h₂, hP⟩ := H
  exact ⟨Over.homMk l ((strongTrans_vcomp_assoc l (twoFiberProduct.fst.{1, 0} f.left g.left)
    X.toBase).symm.trans ((congrArg (fun j => j.vcomp X.toBase) h₁).trans (Over.w h))), h₁, h₂, hP⟩

end HodgeAtoms.Stack
