module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

set_option backward.isDefEq.respectTransparency false in
private def etalePostcompMap {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    {W₁ W₂ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W₁ ⟶ W₂) :
    EtaleSiteHom
      (⟨W₁.V, W₁.v.vcomp g, compositionRepresentableEtale W₁.v g W₁.isEtale hg⟩ :
        AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (⟨W₂.V, W₂.v.vcomp g, compositionRepresentableEtale W₂.v g W₂.isEtale hg⟩ :
        AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
  let m := HodgeAtoms.Stack.ofPresheafHom f.φ.hom
  (⟨f.φ, Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) f.iso g ≪≫
    Bicategory.associator (B := SchPseudofunctor.{u}) m W₂.v g⟩ :
    EtaleSiteHom
      (⟨W₁.V, W₁.v.vcomp g, compositionRepresentableEtale W₁.v g W₁.isEtale hg⟩ :
        AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (⟨W₂.V, W₂.v.vcomp g, compositionRepresentableEtale W₂.v g W₂.isEtale hg⟩ :
        AlgebraicSpaceEtaleObject X.toSchPseudofunctor))

set_option backward.isDefEq.respectTransparency false in
private theorem etalePostcompMap_α {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    {W₁ W₂ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W₁ ⟶ W₂)
    (T : Scheme.{u}ᵒᵖ) (x : W₁.V.obj.obj T) :
    (etalePostcompMap g hg f).α T x = (g.app ⟨T⟩).toFunctor.mapIso (f.α T x) := by
  apply Iso.ext
  simp [etalePostcompMap, EtaleSiteHom.α]

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition functor `Y_et ⥤ X_et` induced by a representable étale morphism `g : Y ⟶ X`. -/
@[blueprint "HodgeAtoms.Stack.etalePostcompFunctor"]
def etalePostcompFunctor {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g) :
    AlgebraicSpaceEtaleObject Y.toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject X.toSchPseudofunctor where
  obj W := ⟨W.V, W.v.vcomp g, compositionRepresentableEtale W.v g W.isEtale hg⟩
  map {W₁ W₂} f := etalePostcompMap g hg f
  map_id W := EtaleSiteHom.ext_α rfl (fun T x => by
    have hId : ∀ {Z : SchPseudofunctor.{u}} (A : AlgebraicSpaceEtaleObject Z)
        (S : Scheme.{u}ᵒᵖ) (y : A.V.obj.obj S), (EtaleSiteHom.α (𝟙 A) S y).hom = 𝟙 _ := by
      intro Z A S y
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (𝟙 A : A ⟶ A).iso ⟨S⟩)).hom.app _ = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    refine heq_of_eq ?_
    rw [etalePostcompMap_α, Functor.mapIso_hom, hId]
    rw [hId, (g.app ⟨T⟩).toFunctor.map_id]
    rfl)
  map_comp {W₁ W₂ W₃} f₁ f₂ := EtaleSiteHom.ext_α rfl (fun T x => by
    refine heq_of_eq ?_
    rw [etalePostcompMap_α, etaleSiteHom_α_comp, Functor.mapIso_trans, Iso.trans_hom,
      etaleSiteHom_α_comp, Iso.trans_hom, etalePostcompMap_α, etalePostcompMap_α]
    rfl)

/-- Postcomposition does not change the underlying algebraic space of an étale object. -/
@[blueprint "HodgeAtoms.Stack.etalePostcompFunctor_obj_underlying"]
theorem etalePostcompFunctor_obj_underlying {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    ((etalePostcompFunctor g hg).obj W).V = W.V := by
  simp [etalePostcompFunctor]

set_option backward.isDefEq.respectTransparency false in
/-- The chart map of a postcomposed étale object is heterogeneously equal to the chart map of
the original object composed with the postcomposing morphism. -/
@[blueprint "HodgeAtoms.Stack.etalePostcompFunctor_obj_chartMap"]
theorem etalePostcompFunctor_obj_chartMap {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    HEq ((etalePostcompFunctor g hg).obj W).v (W.v.vcomp g) := by
  simp [etalePostcompFunctor]

/-- A section pair over `W` at `V` gives the corresponding arrow from the postcomposition of `W`
to `V`. -/
@[blueprint "HodgeAtoms.Stack.etalePostcompSectionPairToHom"]
def etalePostcompSectionPairToHom
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (p : ((sectionPairFunctor g hX hY).obj V).obj.obj (op W)) :
    (etalePostcompFunctor g hg).obj W ⟶ V :=
  ⟨p.1, p.2.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise isomorphism of a morphism postcomposed by `etalePostcompFunctor` is
heterogeneously equal to the image of the pointwise isomorphism of the original morphism
under the postcomposing map. -/
@[blueprint "HodgeAtoms.Stack.etalePostcompFunctor_map_α_heq"]
theorem etalePostcompFunctor_map_α_heq {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    {W₁ W₂ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W₁ ⟶ W₂)
    (T : Scheme.{u}ᵒᵖ) (x : ((etalePostcompFunctor g hg).obj W₁).V.obj.obj T) :
    HEq (((etalePostcompFunctor g hg).map f).α T x)
      ((g.app ⟨T⟩).toFunctor.mapIso
        (f.α T ((eqToHom (etalePostcompFunctor_obj_underlying g hg W₁)).hom.app T x))) := by
  simp only [etalePostcompFunctor, etalePostcompMap_α]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The underlying algebraic-space map of the chart morphism associated to a section pair
by postcomposition is heterogeneously equal to the first component of the section pair. -/
@[blueprint "HodgeAtoms.Stack.etalePostcompSectionPairToHom_φ_heq"]
theorem etalePostcompSectionPairToHom_φ_heq {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (p : ((sectionPairFunctor g hX hY).obj V).obj.obj (op W)) :
    HEq (etalePostcompSectionPairToHom hX hY g hg p).φ p.1 := by
  simp only [etalePostcompSectionPairToHom]
  exact HEq.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The forward modification of the chart morphism associated to a section pair by
postcomposition is heterogeneously equal to the inverse cell of the section pair. -/
@[blueprint "HodgeAtoms.Stack.etalePostcompSectionPairToHom_iso_hom_heq"]
theorem etalePostcompSectionPairToHom_iso_hom_heq {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (p : ((sectionPairFunctor g hX hY).obj V).obj.obj (op W)) :
    HEq (etalePostcompSectionPairToHom hX hY g hg p).iso.hom p.2.inv := by
  simp only [etalePostcompSectionPairToHom]
  exact HEq.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The object map of `etalePostcompFunctor g hg`: an étale algebraic space `W → Y` goes to the
composite `W → Y → X`. -/
theorem etalePostcompFunctor_obj {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    (etalePostcompFunctor g hg).obj W =
      (⟨W.V, W.v.vcomp g, compositionRepresentableEtale W.v g W.isEtale hg⟩ :
        AlgebraicSpaceEtaleObject X.toSchPseudofunctor) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- `etalePostcompFunctor g hg` acts on underlying algebraic-space morphisms as the identity
(stated up to `HEq`, because the source and target of the two morphisms agree only
definitionally inside this file). -/
theorem etalePostcompFunctor_map_φ {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    {W₁ W₂ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W₁ ⟶ W₂) :
    HEq (EtaleSiteHom.φ ((etalePostcompFunctor g hg).map f)) (EtaleSiteHom.φ f) :=
  HEq.rfl

set_option backward.isDefEq.respectTransparency false in
/-- On every slice `Over W`, `Over.post (etalePostcompFunctor g hg)` is an equivalence of
categories. -/
@[blueprint "etale_postcomp_over_is_equivalence"]
theorem etalePostcompOver_isEquivalence
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    (Over.post (etalePostcompFunctor g hg) : Over W ⥤ Over ((etalePostcompFunctor g hg).obj W)).IsEquivalence := by
  let F := etalePostcompFunctor g hg
  have thinPresheafHom : ∀ (S : SchemePresheaf.{u}) (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (a₁ a₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S).obj b) (k l : a₁ ⟶ a₂), k = l :=
    fun _ _ a₁ a₂ k l => Subsingleton.elim (α := a₁.down ⟶ a₂.down) k l
  have etaleSiteHom_α_eq : ∀ {A B : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {k₁ k₂ : A ⟶ B} (_ : k₁ = k₂) (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
      HEq (k₁.α T x).hom (k₂.α T x).hom := by
    rintro A B k _ rfl T x; rfl
  have etaleSiteHom_α_id : ∀ (A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T), (EtaleSiteHom.α (𝟙 A) T x).hom = 𝟙 _ := by
    intro A T x
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (𝟙 A : A ⟶ A).iso ⟨T⟩)).hom.app _ = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have etalePostcompFunctor_α : ∀ {W₁ W₂ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      (f : W₁ ⟶ W₂) (T : Scheme.{u}ᵒᵖ) (x : W₁.V.obj.obj T),
      (F.map f).α T x = (g.app ⟨T⟩).toFunctor.mapIso (f.α T x) := by
    intro W₁ W₂ f T x
    dsimp only [F, etalePostcompFunctor]
    exact etalePostcompMap_α g hg f T x
  have etale_representable_fibrewise_faithful : ∀ (b : Scheme.{u}ᵒᵖ),
      (g.app ⟨b⟩).toFunctor.Faithful := fun b => ⟨by
    intro u₁ u₂ φ₁ φ₂ h
    let t₂ := pointTrans X.toSchPseudofunctor b.unop ((g.app ⟨b⟩).toFunctor.obj u₂)
    obtain ⟨R, _⟩ := hg.2.2 b.unop t₂
    let idB : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj b.unop)).obj ⟨b⟩ :=
      ULift.up (Discrete.mk (𝟙 b.unop))
    let η₂ : (g.app ⟨b⟩).toFunctor.obj u₂ ≅ (t₂.app ⟨b⟩).toFunctor.obj idB :=
      (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨b⟩)).symm.app ((g.app ⟨b⟩).toFunctor.obj u₂)
    exact R.map_injective_of_groupoid Y.isGroupoid ⟨u₂, idB, η₂⟩ φ₁ φ₂ h⟩
  have : (Over.post F : Over W ⥤ Over (F.obj W)).Faithful := ⟨fun {Z₁ Z₂} a b hab => by
    apply Over.OverMorphism.ext
    have hleft : F.map a.left = F.map b.left := congrArg CommaMorphism.left hab
    have hφ : a.left.φ = b.left.φ := show (F.map a.left).φ = (F.map b.left).φ from
      congrArg EtaleSiteHom.φ hleft
    refine EtaleSiteHom.ext_α hφ (fun T x => ?_)
    have hα : HEq ((g.app ⟨T⟩).toFunctor.map (a.left.α T x).hom)
        ((g.app ⟨T⟩).toFunctor.map (b.left.α T x).hom) := by
      have h1 := etaleSiteHom_α_eq hleft T x
      rw [etalePostcompFunctor_α, etalePostcompFunctor_α] at h1
      exact h1
    have hφx : a.left.φ.hom.app T x = b.left.φ.hom.app T x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hφ) T) x
    have : (g.app ⟨T⟩).toFunctor.Faithful := etale_representable_fibrewise_faithful T
    have aux : ∀ {z₁ z₂ : Z₂.left.V.obj.obj T} (_ : z₁ = z₂)
        (m₁ : (Z₁.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ⟶
          (Z₂.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z₁)))
        (m₂ : (Z₁.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ⟶
          (Z₂.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z₂))),
        HEq ((g.app ⟨T⟩).toFunctor.map m₁) ((g.app ⟨T⟩).toFunctor.map m₂) → HEq m₁ m₂ := by
      rintro _ _ rfl m₁ m₂ hm
      exact heq_of_eq ((g.app ⟨T⟩).toFunctor.map_injective (eq_of_heq hm))
    exact aux hφx (a.left.α T x).hom (b.left.α T x).hom hα⟩
  have : (Over.post F : Over W ⥤ Over (F.obj W)).Full := ⟨fun {Z₁ Z₂} h => by
    have hw : h.left ≫ F.map Z₂.hom = F.map Z₁.hom := h.w
    have hφ : h.left.φ ≫ Z₂.hom.φ = Z₁.hom.φ :=
      show (h.left ≫ F.map Z₂.hom).φ = (F.map Z₁.hom).φ from congrArg EtaleSiteHom.φ hw
    have hφx : ∀ (T : Scheme.{u}ᵒᵖ) (x : Z₁.left.V.obj.obj T),
        Z₂.hom.φ.hom.app T (h.left.φ.hom.app T x) = Z₁.hom.φ.hom.app T x := fun T x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hφ) T) x
    have hcomp_α : ∀ (S : Scheme.{u}ᵒᵖ) (y : Z₁.left.V.obj.obj S),
        (g.app ⟨S⟩).toFunctor.map ((Z₁.hom.α S y).hom ≫
          (eqToIso (congrArg (fun r => (W.v.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk r)))
            (hφx S y).symm)).hom ≫
          (Z₂.hom.α S (h.left.φ.hom.app S y)).inv) = (h.left.α S y).hom := by
      intro S y
      have hw1 := etaleSiteHom_α_eq hw S y
      rw [etaleSiteHom_α_comp, Iso.trans_hom, etalePostcompFunctor_α, etalePostcompFunctor_α] at hw1
      have aux : ∀ {z₁ z₂ : W.V.obj.obj S} (hz : z₂ = z₁)
          (m_h : ((F.obj Z₁.left).v.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk y)) ⟶
            ((F.obj Z₂.left).v.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk (h.left.φ.hom.app S y))))
          (a₁ : (Z₁.left.v.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk y)) ≅
            (W.v.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk z₁)))
          (a₂ : (Z₂.left.v.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk (h.left.φ.hom.app S y))) ≅
            (W.v.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk z₂))),
          HEq (m_h ≫ (g.app ⟨S⟩).toFunctor.map a₂.hom) ((g.app ⟨S⟩).toFunctor.map a₁.hom) →
          (g.app ⟨S⟩).toFunctor.map (a₁.hom ≫
            (eqToIso (congrArg (fun r => (W.v.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk r)))
              hz.symm)).hom ≫ a₂.inv) = m_h := by
        rintro _ _ rfl m_h a₁ a₂ hm
        have hm' : m_h ≫ (g.app ⟨S⟩).toFunctor.map a₂.hom = (g.app ⟨S⟩).toFunctor.map a₁.hom :=
          eq_of_heq hm
        rw [← cancel_mono ((g.app ⟨S⟩).toFunctor.map a₂.hom), ← (g.app ⟨S⟩).toFunctor.map_comp,
          Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, hm']
        simp
      exact aux (hφx S y) (h.left.α S y).hom (Z₁.hom.α S y) (Z₂.hom.α S (h.left.φ.hom.app S y)) hw1
    let aLeft : Z₁.left ⟶ Z₂.left := EtaleSiteHom.ofComponents h.left.φ
      (fun T x => Z₁.hom.α T x ≪≫
        eqToIso (congrArg (fun r => (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk r)))
          (hφx T x).symm) ≪≫
        (Z₂.hom.α T (h.left.φ.hom.app T x)).symm)
      (fun {T T'} u x => by
        have : (g.app ⟨T'⟩).toFunctor.Faithful := etale_representable_fibrewise_faithful T'
        apply (g.app ⟨T'⟩).toFunctor.map_injective
        let g' : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor := g
        let v₁ : (ofAlgSpace Z₁.left.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor := Z₁.left.v
        let v₂ : (ofAlgSpace Z₂.left.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor := Z₂.left.v
        have hnat_h := h.left.α_naturality u x
        have hc₁ := Pseudofunctor.StrongTrans.comp_naturality_hom_app v₁ g' u.toLoc
          (ULift.up (Discrete.mk x))
        have hc₂ := Pseudofunctor.StrongTrans.comp_naturality_hom_app v₂ g' u.toLoc
          (ULift.up (Discrete.mk (h.left.φ.hom.app T x)))
        have hnatg := (g.naturality u.toLoc).hom.toNatTrans.naturality
          ((Z₁.hom.α T x).hom ≫
            (eqToIso (congrArg (fun r => (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk r)))
              (hφx T x).symm)).hom ≫
            (Z₂.hom.α T (h.left.φ.hom.app T x)).inv)
        change (g.app ⟨T'⟩).toFunctor.map ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.map _) ≫
            (g.naturality u.toLoc).hom.toNatTrans.app
              ((Z₂.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (h.left.φ.hom.app T x)))) =
          (g.naturality u.toLoc).hom.toNatTrans.app
              ((Z₁.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) ≫
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((g.app ⟨T⟩).toFunctor.map _) at hnatg
        rw [hcomp_α T x] at hnatg
        rw [(g.app ⟨T'⟩).toFunctor.map_comp, (g.app ⟨T'⟩).toFunctor.map_comp,
          (g.app ⟨T'⟩).toFunctor.map_comp]
        have hstep := hcomp_α T' (Z₁.left.V.obj.map u x)
        erw [hstep]
        simp only [Iso.trans_hom, Iso.symm_hom]
        rw [← cancel_mono ((g.naturality u.toLoc).hom.toNatTrans.app
          ((Z₂.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (h.left.φ.hom.app T x))))),
          Category.assoc, Category.assoc, Category.assoc, hnatg, ← Category.assoc]
        erw [← hc₁, ← hc₂]
        exact hnat_h)
    have ha_w : aLeft ≫ Z₂.hom = Z₁.hom := EtaleSiteHom.ext_α hφ (fun T x => by
      rw [etaleSiteHom_α_comp, etaleSiteHom_α_ofComponents]
      have aux : ∀ {z₁ z₂ : W.V.obj.obj T} (hz : z₂ = z₁)
          (a₁ : (Z₁.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
            (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z₁)))
          (a₂ : (Z₂.left.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (h.left.φ.hom.app T x))) ≅
            (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z₂))),
          HEq ((a₁.hom ≫
            (eqToIso (congrArg (fun r => (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk r)))
              hz.symm)).hom ≫ a₂.inv) ≫ a₂.hom) a₁.hom := by
        rintro _ _ rfl a₁ a₂
        simp
      exact aux (hφx T x) (Z₁.hom.α T x) (Z₂.hom.α T (h.left.φ.hom.app T x)))
    refine ⟨Over.homMk aLeft ha_w, Over.OverMorphism.ext (EtaleSiteHom.ext_α rfl (fun T x => ?_))⟩
    refine heq_of_eq ?_
    change ((F.map aLeft).α T x).hom = (h.left.α T x).hom
    rw [etalePostcompFunctor_α, Functor.mapIso_hom, etaleSiteHom_α_ofComponents]
    exact hcomp_α T x⟩
  have : (Over.post F : Over W ⥤ Over (F.obj W)).EssSurj := ⟨fun Z' => by
    have hφ_et : IsEtaleSpaceHom Z'.hom.φ := etaleSiteHom_isEtale X hX Z'.hom
    let mapφ : (ofAlgSpace Z'.left.V).toSchPseudofunctor ⟶ (ofAlgSpace W.V).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom Z'.hom.φ.hom
    let vW : (ofAlgSpace W.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor := W.v
    let g' : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor := g
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      ⟨Z'.left.V, mapφ.vcomp W.v, compositionRepresentableEtale mapφ W.v ((isEtaleSpaceHom_iff _).1 hφ_et) W.isEtale⟩
    let zHom : Z ⟶ W := EtaleSiteHom.ofComponents Z'.hom.φ (fun _ _ => Iso.refl _)
      (fun {T T'} u x => by
        have hc := Pseudofunctor.StrongTrans.comp_naturality_hom_app mapφ vW u.toLoc
          (ULift.up (Discrete.mk x))
        change ((mapφ ≫ vW).naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) =
          𝟙 _ ≫ (W.v.app ⟨T'⟩).toFunctor.map _ ≫
            (W.v.naturality u.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk (Z'.hom.φ.hom.app T x)))
        erw [(Y.toSchPseudofunctor.map u.toLoc).toFunctor.map_id, Category.comp_id,
          Category.id_comp, hc]
        congr 2)
    have hFZ_nat : ∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : Z'.left.V.obj.obj T),
        (((F.obj Z).v).naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
          ((F.obj W).v.app ⟨T'⟩).toFunctor.map (Discrete.eqToHom
            (ConcreteCategory.congr_hom (Z'.hom.φ.hom.naturality u) x)) ≫
          (((F.obj W).v).naturality u.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (Z'.hom.φ.hom.app T x))) := by
      intro T T' u x
      have hc₁ := Pseudofunctor.StrongTrans.comp_naturality_hom_app (mapφ ≫ vW) g' u.toLoc
        (ULift.up (Discrete.mk x))
      have hc₂ := Pseudofunctor.StrongTrans.comp_naturality_hom_app mapφ vW u.toLoc
        (ULift.up (Discrete.mk x))
      have hc₃ := Pseudofunctor.StrongTrans.comp_naturality_hom_app vW g' u.toLoc
        (ULift.up (Discrete.mk (Z'.hom.φ.hom.app T x)))
      have hthin : ((mapφ.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) =
          Discrete.eqToHom (ConcreteCategory.congr_hom (Z'.hom.φ.hom.naturality u) x) :=
        thinPresheafHom W.V.obj ⟨T'⟩ _ _ _ _
      calc (((F.obj Z).v).naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))
          = (g'.app ⟨T'⟩).toFunctor.map (((mapφ ≫ vW).naturality u.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk x))) ≫
            (g'.naturality u.toLoc).hom.toNatTrans.app
              (((mapφ ≫ vW).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := hc₁
        _ = (g'.app ⟨T'⟩).toFunctor.map
              ((vW.app ⟨T'⟩).toFunctor.map ((mapφ.naturality u.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk x))) ≫
              (vW.naturality u.toLoc).hom.toNatTrans.app
                ((mapφ.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) ≫
            (g'.naturality u.toLoc).hom.toNatTrans.app
              (((mapφ ≫ vW).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by rw [hc₂]
        _ = (g'.app ⟨T'⟩).toFunctor.map
              ((vW.app ⟨T'⟩).toFunctor.map ((mapφ.naturality u.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk x)))) ≫
            ((g'.app ⟨T'⟩).toFunctor.map ((vW.naturality u.toLoc).hom.toNatTrans.app
              ((mapφ.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) ≫
            (g'.naturality u.toLoc).hom.toNatTrans.app
              (((mapφ ≫ vW).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) := by
          rw [(g'.app ⟨T'⟩).toFunctor.map_comp, Category.assoc]
        _ = ((F.obj W).v.app ⟨T'⟩).toFunctor.map (Discrete.eqToHom
              (ConcreteCategory.congr_hom (Z'.hom.φ.hom.naturality u) x)) ≫
            (((F.obj W).v).naturality u.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk (Z'.hom.φ.hom.app T x))) := by
          rw [hthin]
          exact congrArg (_ ≫ ·) hc₃.symm
    let eHom : F.obj Z ⟶ Z'.left := EtaleSiteHom.ofComponents (𝟙 Z'.left.V)
      (fun T x => (Z'.hom.α T x).symm)
      (fun {T T'} u x => by
        have hnat := Z'.hom.α_naturality u x
        have hid : ∀ (m : (ULift.up (Discrete.mk (Z'.left.V.obj.map u x)) :
            (ofAlgSpace Z'.left.V).toSchPseudofunctor.obj ⟨T'⟩) ⟶
              ULift.up (Discrete.mk (Z'.left.V.obj.map u x))),
            (Z'.left.v.app ⟨T'⟩).toFunctor.map m = 𝟙 _ := fun m => by
          rw [thinPresheafHom Z'.left.V.obj ⟨T'⟩ _ _ m (𝟙 _), (Z'.left.v.app ⟨T'⟩).toFunctor.map_id]
        change (((F.obj Z).v).naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (Z'.hom.α T x).inv =
          (Z'.hom.α T' (Z'.left.V.obj.map u x)).inv ≫
            (Z'.left.v.app ⟨T'⟩).toFunctor.map _ ≫
            (Z'.left.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))
        rw [hid, Category.id_comp, hFZ_nat u x, ← cancel_epi (Z'.hom.α T' (Z'.left.V.obj.map u x)).hom,
          Iso.hom_inv_id_assoc,
          ← cancel_mono ((X.toSchPseudofunctor.map u.toLoc).toFunctor.map (Z'.hom.α T x).hom),
          Category.assoc, Category.assoc, Category.assoc,
          ← (X.toSchPseudofunctor.map u.toLoc).toFunctor.map_comp,
          Iso.inv_hom_id, (X.toSchPseudofunctor.map u.toLoc).toFunctor.map_id]
        erw [Category.comp_id]
        exact hnat.symm)
    let eInv : Z'.left ⟶ F.obj Z := EtaleSiteHom.ofComponents (𝟙 Z'.left.V)
      (fun T x => Z'.hom.α T x)
      (fun {T T'} u x => by
        have hnat := Z'.hom.α_naturality u x
        have hid : ∀ (m : (ULift.up (Discrete.mk (Z'.left.V.obj.map u x)) :
            (ofAlgSpace Z'.left.V).toSchPseudofunctor.obj ⟨T'⟩) ⟶
              ULift.up (Discrete.mk (Z'.left.V.obj.map u x))),
            ((F.obj Z).v.app ⟨T'⟩).toFunctor.map m = 𝟙 _ := fun m => by
          rw [thinPresheafHom Z'.left.V.obj ⟨T'⟩ _ _ m (𝟙 _), ((F.obj Z).v.app ⟨T'⟩).toFunctor.map_id]
        erw [hid, Category.id_comp, hFZ_nat u x]
        exact hnat)
    have he_w : eHom ≫ Z'.hom = F.map zHom := EtaleSiteHom.ext_α (Category.id_comp _) (fun T x => by
      refine heq_of_eq ?_
      rw [etaleSiteHom_α_comp, Iso.trans_hom, etaleSiteHom_α_ofComponents, etalePostcompFunctor_α]
      change (Z'.hom.α T x).inv ≫ (Z'.hom.α T x).hom = (g.app ⟨T⟩).toFunctor.map (zHom.α T x).hom
      rw [etaleSiteHom_α_ofComponents]
      change (Z'.hom.α T x).inv ≫ (Z'.hom.α T x).hom = (g.app ⟨T⟩).toFunctor.map (𝟙 _)
      rw [Iso.inv_hom_id, (g.app ⟨T⟩).toFunctor.map_id]
      rfl)
    refine ⟨Over.mk zHom, ⟨Over.isoMk
      { hom := eHom
        inv := eInv
        hom_inv_id := EtaleSiteHom.ext_α (Category.id_comp _) (fun T x => by
          refine heq_of_eq ?_
          rw [etaleSiteHom_α_comp, Iso.trans_hom, etaleSiteHom_α_ofComponents,
            etaleSiteHom_α_ofComponents, etaleSiteHom_α_id]
          exact Iso.inv_hom_id _)
        inv_hom_id := EtaleSiteHom.ext_α (Category.id_comp _) (fun T x => by
          refine heq_of_eq ?_
          rw [etaleSiteHom_α_comp, Iso.trans_hom, etaleSiteHom_α_ofComponents,
            etaleSiteHom_α_ofComponents, etaleSiteHom_α_id]
          exact Iso.hom_inv_id _) } he_w⟩⟩⟩
  exact {}

set_option backward.isDefEq.respectTransparency false in
/-- The postcomposition functor `etalePostcompFunctor g hg` preserves and reflects covering sieves. -/
@[blueprint "HodgeAtoms.Stack.etalePostcomp_mem_topology_iff"]
theorem etalePostcomp_mem_topology_iff
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (S : Sieve W) :
    S ∈ etaleTopology Y.toSchPseudofunctor W ↔
      S.functorPushforward (etalePostcompFunctor g hg) ∈
        etaleTopology X.toSchPseudofunctor ((etalePostcompFunctor g hg).obj W) := by
  let F := etalePostcompFunctor g hg
  have : (etalePrecoverage Y.toSchPseudofunctor).IsStableUnderComposition :=
    etalePrecoverage_stableComposition _
  have : (etalePrecoverage Y.toSchPseudofunctor).IsStableUnderBaseChange :=
    etalePrecoverage_stableBaseChange _
  have : (etalePrecoverage Y.toSchPseudofunctor).HasPullbacks :=
    etalePrecoverage_hasPullbacks _
  have : (etalePrecoverage Y.toSchPseudofunctor).HasIsos :=
    etalePrecoverage_hasIsos _
  have : (etalePrecoverage X.toSchPseudofunctor).IsStableUnderComposition :=
    etalePrecoverage_stableComposition _
  have : (etalePrecoverage X.toSchPseudofunctor).IsStableUnderBaseChange :=
    etalePrecoverage_stableBaseChange _
  have : (etalePrecoverage X.toSchPseudofunctor).HasPullbacks :=
    etalePrecoverage_hasPullbacks _
  have : (etalePrecoverage X.toSchPseudofunctor).HasIsos :=
    etalePrecoverage_hasIsos _
  rw [etaleTopology, etaleTopology,
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition,
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition]
  constructor
  · rintro ⟨R, hR, hRS⟩
    let R' : Presieve (F.obj W) := fun Z' f =>
      ∃ (Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (a : Z ⟶ W),
        R a ∧ ∃ e : Z' = F.obj Z, f = eqToHom e ≫ F.map a
    refine ⟨R', ⟨?_, ?_⟩, ?_⟩
    · rintro Z' f ⟨Z, a, ha, rfl, rfl⟩
      rw [eqToHom_refl, Category.id_comp]
      exact hR.1 a ha
    · intro x
      obtain ⟨Z, a, ha, y, hy⟩ := hR.2 x
      exact ⟨F.obj Z, F.map a, ⟨Z, a, ha, rfl, (Category.id_comp _).symm⟩, y, hy⟩
    · rintro Z' f ⟨Z, a, ha, rfl, rfl⟩
      rw [eqToHom_refl, Category.id_comp]
      exact ⟨Z, a, 𝟙 (F.obj Z), hRS Z a ha, (Category.id_comp _).symm⟩
  · rintro ⟨R', hR', hR'S⟩
    have hEq := etalePostcompOver_isEquivalence hX g hg W
    let E := (Over.post F : Over W ⥤ Over (F.obj W)).asEquivalence
    let R : Presieve W := fun Z a =>
      ∃ (Z' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (f : Z' ⟶ F.obj W),
        R' f ∧ ∃ (e : F.obj Z ≅ Z'), e.hom ≫ f = F.map a
    refine ⟨R, ⟨?_, ?_⟩, ?_⟩
    · rintro Z a _
      exact etaleSiteHom_isEtale Y hY a
    · intro x
      obtain ⟨Z', f, hf, y, hy⟩ := hR'.2 x
      let Z := E.inverse.obj (Over.mk f)
      let eOver : (Over.post F).obj Z ≅ Over.mk f := E.counitIso.app (Over.mk f)
      let e : F.obj Z.left ≅ Z' := Over.forget _ |>.mapIso eOver
      have he : e.hom ≫ f = F.map Z.hom := eOver.hom.w
      refine ⟨Z.left, Z.hom, ⟨Z', f, hf, e, he⟩, Points.map e.inv.φ.hom y, ?_⟩
      have hφ_eq : Z.hom.φ = e.hom.φ ≫ f.φ := (congrArg EtaleSiteHom.φ he).symm
      have hinv : e.inv.φ.hom ≫ e.hom.φ.hom = 𝟙 Z'.V.obj :=
        congrArg InducedCategory.Hom.hom (congrArg EtaleSiteHom.φ e.inv_hom_id)
      calc Points.map Z.hom.φ.hom (Points.map e.inv.φ.hom y)
          = Points.map (e.inv.φ.hom ≫ Z.hom.φ.hom) y := (pointsMap_comp _ _ _).symm
        _ = Points.map ((e.inv.φ.hom ≫ e.hom.φ.hom) ≫ f.φ.hom) y := by
            rw [hφ_eq]; rfl
        _ = Points.map f.φ.hom y := by rw [hinv, Category.id_comp]
        _ = x := hy
    · rintro Z a ⟨Z', f, hf, e, he⟩
      obtain ⟨Z₀, s, k, hs, hks⟩ := hR'S Z' f hf
      have hOver : (Over.post F).obj (Over.mk a) ⟶ (Over.post F).obj (Over.mk s) :=
        Over.homMk (e.hom ≫ k) (by
          change (e.hom ≫ k) ≫ F.map s = F.map a
          rw [Category.assoc, ← hks, he])
      let l := (Over.post F).preimage hOver
      have hl : l.left ≫ s = a := l.w
      rw [← hl]
      exact S.downward_closed hs l.left

set_option backward.isDefEq.respectTransparency false in
/-- `etalePostcompFunctor g hg` is continuous for the small étale topologies. -/
@[blueprint "HodgeAtoms.Stack.etalePostcomp_isContinuous"]
theorem etalePostcomp_isContinuous
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g) :
    (etalePostcompFunctor g hg).IsContinuous
      (etaleTopology Y.toSchPseudofunctor) (etaleTopology X.toSchPseudofunctor) := by
  have typeFunctor_map_comp_apply : ∀ {E : Type (u + 1)} [Category.{u + 1} E] (G : E ⥤ Type (u + 1))
      {X₀ Y₀ Z₀ : E} (f : X₀ ⟶ Y₀) (g : Y₀ ⟶ Z₀) (x : G.obj X₀),
      G.map g (G.map f x) = G.map (f ≫ g) x := by
    intro E _ G X₀ Y₀ Z₀ f g' x; rw [G.map_comp]; rfl
  let F := etalePostcompFunctor g hg
  refine ⟨fun G => ?_⟩
  intro W S hS x hx
  have hS' : S.functorPushforward F ∈ etaleTopology X.toSchPseudofunctor (F.obj W) :=
    (etalePostcomp_mem_topology_iff hX hY g hg W S).1 hS
  have hEq := etalePostcompOver_isEquivalence hX g hg W
  let x' : Presieve.FamilyOfElements G.obj (S.functorPushforward F : Presieve (F.obj W)) :=
    fun Z' f hf => G.obj.map (hf.choose_spec.choose_spec.choose).op
      (x hf.choose_spec.choose hf.choose_spec.choose_spec.choose_spec.1)
  have hx'_eval : ∀ (Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (a : Z ⟶ W)
      (ha : S a) (Z' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (k : Z' ⟶ F.obj Z)
      (hf : (S.functorPushforward F) (k ≫ F.map a)),
      x' (k ≫ F.map a) hf = G.obj.map k.op (x a ha) := by
    intro Z a ha Z' k hf
    let Z₀ := hf.choose
    let s₀ : Z₀ ⟶ W := hf.choose_spec.choose
    let k₀ : Z' ⟶ F.obj Z₀ := hf.choose_spec.choose_spec.choose
    have hs₀ : S s₀ := hf.choose_spec.choose_spec.choose_spec.1
    have hfac : k ≫ F.map a = k₀ ≫ F.map s₀ := hf.choose_spec.choose_spec.choose_spec.2
    let E := (Over.post F : Over W ⥤ Over (F.obj W)).asEquivalence
    let Z_lift := E.inverse.obj (Over.mk (k ≫ F.map a))
    let eOver : (Over.post F).obj Z_lift ≅ Over.mk (k ≫ F.map a) := E.counitIso.app _
    let m₁ : (Over.post F).obj Z_lift ⟶ (Over.post F).obj (Over.mk s₀) :=
      Over.homMk (eOver.hom.left ≫ k₀) (by
        change (eOver.hom.left ≫ k₀) ≫ F.map s₀ = F.map Z_lift.hom
        rw [Category.assoc, ← hfac]; exact eOver.hom.w)
    let m₂ : (Over.post F).obj Z_lift ⟶ (Over.post F).obj (Over.mk a) :=
      Over.homMk (eOver.hom.left ≫ k) (by
        change (eOver.hom.left ≫ k) ≫ F.map a = F.map Z_lift.hom
        rw [Category.assoc]; exact eOver.hom.w)
    let l₁ := (Over.post F).preimage m₁
    let l₂ := (Over.post F).preimage m₂
    have hl₁ : F.map l₁.left = eOver.hom.left ≫ k₀ := congrArg CommaMorphism.left ((Over.post F).map_preimage m₁)
    have hl₂ : F.map l₂.left = eOver.hom.left ≫ k := congrArg CommaMorphism.left ((Over.post F).map_preimage m₂)
    have hcomp := hx l₁.left l₂.left hs₀ ha (l₁.w.trans l₂.w.symm)
    change G.obj.map (F.map l₁.left).op (x s₀ hs₀) = G.obj.map (F.map l₂.left).op (x a ha) at hcomp
    rw [hl₁, hl₂] at hcomp
    have hmap := congrArg (G.obj.map eOver.inv.left.op) hcomp
    have hinv : eOver.inv.left ≫ eOver.hom.left = 𝟙 Z' := congrArg CommaMorphism.left eOver.inv_hom_id
    erw [typeFunctor_map_comp_apply, typeFunctor_map_comp_apply, ← op_comp, ← op_comp,
      ← Category.assoc, ← Category.assoc, hinv, Category.id_comp, Category.id_comp] at hmap
    exact hmap
  have hx' : x'.Compatible := by
    intro Z₁ Z₂ Z₃ g₁ g₂ f₁ f₂ hf₁ hf₂ heq
    let s₁ := hf₁.choose_spec.choose
    let k₁ := hf₁.choose_spec.choose_spec.choose
    have hs₁ : S s₁ := hf₁.choose_spec.choose_spec.choose_spec.1
    have hfac₁ : f₁ = k₁ ≫ F.map s₁ := hf₁.choose_spec.choose_spec.choose_spec.2
    let s₂ := hf₂.choose_spec.choose
    let k₂ := hf₂.choose_spec.choose_spec.choose
    have hs₂ : S s₂ := hf₂.choose_spec.choose_spec.choose_spec.1
    have hfac₂ : f₂ = k₂ ≫ F.map s₂ := hf₂.choose_spec.choose_spec.choose_spec.2
    let E := (Over.post F : Over W ⥤ Over (F.obj W)).asEquivalence
    let Z_lift := E.inverse.obj (Over.mk (g₁ ≫ f₁))
    let eOver : (Over.post F).obj Z_lift ≅ Over.mk (g₁ ≫ f₁) := E.counitIso.app _
    let m₁ : (Over.post F).obj Z_lift ⟶ (Over.post F).obj (Over.mk s₁) :=
      Over.homMk (eOver.hom.left ≫ g₁ ≫ k₁) (by
        change (eOver.hom.left ≫ g₁ ≫ k₁) ≫ F.map s₁ = F.map Z_lift.hom
        rw [Category.assoc, Category.assoc, ← hfac₁]; exact eOver.hom.w)
    let m₂ : (Over.post F).obj Z_lift ⟶ (Over.post F).obj (Over.mk s₂) :=
      Over.homMk (eOver.hom.left ≫ g₂ ≫ k₂) (by
        change (eOver.hom.left ≫ g₂ ≫ k₂) ≫ F.map s₂ = F.map Z_lift.hom
        rw [Category.assoc, Category.assoc, ← hfac₂, ← heq]; exact eOver.hom.w)
    let l₁ := (Over.post F).preimage m₁
    let l₂ := (Over.post F).preimage m₂
    have hl₁ : F.map l₁.left = eOver.hom.left ≫ g₁ ≫ k₁ := congrArg CommaMorphism.left ((Over.post F).map_preimage m₁)
    have hl₂ : F.map l₂.left = eOver.hom.left ≫ g₂ ≫ k₂ := congrArg CommaMorphism.left ((Over.post F).map_preimage m₂)
    have hcomp := hx l₁.left l₂.left hs₁ hs₂ (l₁.w.trans l₂.w.symm)
    change G.obj.map (F.map l₁.left).op (x s₁ hs₁) = G.obj.map (F.map l₂.left).op (x s₂ hs₂) at hcomp
    rw [hl₁, hl₂] at hcomp
    have hmap := congrArg (G.obj.map eOver.inv.left.op) hcomp
    have hinv : eOver.inv.left ≫ eOver.hom.left = 𝟙 Z₃ := congrArg CommaMorphism.left eOver.inv_hom_id
    erw [typeFunctor_map_comp_apply, typeFunctor_map_comp_apply, ← op_comp, ← op_comp,
      ← Category.assoc eOver.inv.left eOver.hom.left,
      ← Category.assoc eOver.inv.left eOver.hom.left,
      hinv, Category.id_comp, Category.id_comp,
      op_comp, op_comp, ← typeFunctor_map_comp_apply, ← typeFunctor_map_comp_apply] at hmap
    exact hmap
  obtain ⟨t, ht, huniq⟩ := (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).1 G.2 (S.functorPushforward F) hS' x' hx'
  refine ⟨t, fun Z a ha => ?_, fun t' ht' => huniq t' (fun Z' f hf => ?_)⟩
  · have hmem : (S.functorPushforward F) (𝟙 (F.obj Z) ≫ F.map a) := ⟨Z, a, 𝟙 _, ha, rfl⟩
    have h1 := ht (𝟙 (F.obj Z) ≫ F.map a) hmem
    rw [hx'_eval Z a ha (F.obj Z) (𝟙 (F.obj Z)) hmem] at h1
    simpa using h1
  · obtain ⟨Z₀, s₀, k₀, hs₀, hfac⟩ := hf
    subst hfac
    rw [hx'_eval Z₀ s₀ hs₀ Z' k₀ ⟨Z₀, s₀, k₀, hs₀, rfl⟩, op_comp]
    erw [← typeFunctor_map_comp_apply]
    exact congrArg (G.obj.map k₀.op) (ht' s₀ hs₀)

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `O_Y ≅ Fg_* O_X` between the underlying ring sheaves of the commutative-ring
structure sheaves along `etalePostcompFunctor g hg`; the module-pushforward comparisons below are
stated with these ring sheaves, and `etalePostcompRingIso` is its transport to `structureSheaf`. -/
noncomputable def etalePostcompRingCatIso
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g) :
    letI := etalePostcomp_isContinuous hX hY g hg
    ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor) ≅
      ((etalePostcompFunctor g hg).sheafPushforwardContinuous RingCat.{u + 1}
        (etaleTopology Y.toSchPseudofunctor) (etaleTopology X.toSchPseudofunctor)).obj
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) := by
  letI := etalePostcomp_isContinuous hX hY g hg
  let J_X := etaleTopology X.toSchPseudofunctor
  let J_Y := etaleTopology Y.toSchPseudofunctor
  let F := etalePostcompFunctor g hg
  have hXsheaf : Presheaf.IsSheaf J_X (structurePresheaf X.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf X)
  have hYsheaf : Presheaf.IsSheaf J_Y (structurePresheaf Y.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf Y)
  let commIso : structureSheafCommRing Y.toSchPseudofunctor ≅
      (F.sheafPushforwardContinuous CommRingCat.{u + 1} J_Y J_X).obj
        (structureSheafCommRing X.toSchPseudofunctor) :=
    ObjectProperty.isoMk _
      ((isoSheafify J_Y hYsheaf).symm ≪≫
        Functor.isoWhiskerLeft F.op (isoSheafify J_X hXsheaf))
  exact (sheafCompose J_Y (forget₂ CommRingCat RingCat.{u + 1})).mapIso commIso

set_option backward.isDefEq.respectTransparency false in
/-- Sectionwise formula for `etalePostcompRingCatIso`: composing its forward map at `W` with the
inverse sheafification comparison of `X` at `F W` gives the inverse sheafification comparison of
`Y` at `W` (stated up to `HEq`, since `(F W).V` and `W.V` agree only definitionally inside this
file). -/
theorem etalePostcompRingCatIso_inv_hom_app
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hXsheaf : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor))
    (hYsheaf : Presheaf.IsSheaf (etaleTopology Y.toSchPseudofunctor)
      (structurePresheaf Y.toSchPseudofunctor))
    (W : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ)
    (x : (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj W) :
    letI := etalePostcomp_isContinuous hX hY g hg
    HEq ((isoSheafify (etaleTopology X.toSchPseudofunctor) hXsheaf).inv.app
        (op ((etalePostcompFunctor g hg).obj W.unop))
        (((etalePostcompRingCatIso hX hY g hg).hom).hom.app W x))
      ((isoSheafify (etaleTopology Y.toSchPseudofunctor) hYsheaf).inv.app W x) := by
  letI := etalePostcomp_isContinuous hX hY g hg
  have hcancel : (isoSheafify (etaleTopology X.toSchPseudofunctor) hXsheaf).inv.app
        (op ((etalePostcompFunctor g hg).obj W.unop))
        ((isoSheafify (etaleTopology X.toSchPseudofunctor) hXsheaf).hom.app
          (op ((etalePostcompFunctor g hg).obj W.unop))
          ((isoSheafify (etaleTopology Y.toSchPseudofunctor) hYsheaf).inv.app W x)) =
      (isoSheafify (etaleTopology Y.toSchPseudofunctor) hYsheaf).inv.app W x :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (isoSheafify (etaleTopology X.toSchPseudofunctor) hXsheaf).hom_inv_id
        (op ((etalePostcompFunctor g hg).obj W.unop))) _
  exact heq_of_eq hcancel

/-- The structure presheaf at a postcomposed étale object is the structure presheaf at the
original object, since postcomposition does not change the underlying algebraic space. -/
@[blueprint "HodgeAtoms.Stack.etalePostcomp_structurePresheaf_obj"]
theorem etalePostcomp_structurePresheaf_obj
    {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    (structurePresheaf Y.toSchPseudofunctor).obj (op W) =
      (structurePresheaf X.toSchPseudofunctor).obj
        (op ((etalePostcompFunctor g hg).obj W)) := by
  show CommRingCat.of (globalFunctions W.V.obj) =
    CommRingCat.of (globalFunctions ((etalePostcompFunctor g hg).obj W).V.obj)
  congr 2

set_option backward.isDefEq.respectTransparency false in
/-- The ring isomorphism along `etalePostcompFunctor g hg` sends the sheafification of a
structure presheaf section to the sheafification of the same section at the postcomposed
object. -/
@[blueprint "HodgeAtoms.Stack.etalePostcompRingCatIso_hom_app_toSheafify"]
theorem etalePostcompRingCatIso_hom_app_toSheafify
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (r : ↥((structurePresheaf Y.toSchPseudofunctor).obj (op W))) :
    letI := etalePostcomp_isContinuous hX hY g hg
    ((etalePostcompRingCatIso hX hY g hg).hom.hom.app (op W)).hom
        ((toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor)).app (op W) r) =
      ((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app
          (op ((etalePostcompFunctor g hg).obj W))).hom
        ((eqToHom (etalePostcomp_structurePresheaf_obj g hg W)).hom r) := by
  letI := etalePostcomp_isContinuous hX hY g hg
  have hXsheaf : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf X)
  have hYsheaf : Presheaf.IsSheaf (etaleTopology Y.toSchPseudofunctor)
      (structurePresheaf Y.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf Y)
  have hnat : (etalePostcompRingCatIso hX hY g hg).hom.hom =
      ((Functor.whiskeringRight _ _ _).obj (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          ((isoSheafify (etaleTopology Y.toSchPseudofunctor) hYsheaf).inv ≫
            Functor.whiskerLeft (etalePostcompFunctor g hg).op
              (isoSheafify (etaleTopology X.toSchPseudofunctor) hXsheaf).hom) := rfl
  have keyY : ∀ (t : ↥((structurePresheaf Y.toSchPseudofunctor).obj (op W))),
      (isoSheafify (etaleTopology Y.toSchPseudofunctor) hYsheaf).inv.app (op W)
          (((toSheafify (etaleTopology Y.toSchPseudofunctor)
            (structurePresheaf Y.toSchPseudofunctor)).app (op W)).hom t) = t := by
    intro t
    have h := congrFun (congrArg (fun f => f.app (op W))
      (CategoryTheory.toSheafify_sheafifyLift (etaleTopology Y.toSchPseudofunctor)
        (𝟙 (structurePresheaf Y.toSchPseudofunctor)) hYsheaf)) t
    rw [CategoryTheory.isoSheafify_inv]
    exact h
  rw [hnat]
  simp only [NatTrans.comp_app, CategoryTheory.isoSheafify_hom,
    Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.map_comp]
  exact congrArg (fun t => ((toSheafify (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor)).app
      (op ((etalePostcompFunctor g hg).obj W))).hom
    ((eqToHom (etalePostcomp_structurePresheaf_obj g hg W)).hom t)) (keyY r)

set_option backward.isDefEq.respectTransparency false in
/-- Structure-sheaf isomorphism `O_Y ≅ Fg_* O_X` along `etalePostcompFunctor g hg`, transported
from `etalePostcompRingCatIso` along `structureSheafComparison` at `X` and at `Y`. -/
@[blueprint "HodgeAtoms.Stack.etalePostcompRingIso"]
noncomputable def etalePostcompRingIso
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g) :
    letI := etalePostcomp_isContinuous hX hY g hg
    structureSheaf Y.toSchPseudofunctor ≅
      ((etalePostcompFunctor g hg).sheafPushforwardContinuous RingCat.{u + 1}
        (etaleTopology Y.toSchPseudofunctor) (etaleTopology X.toSchPseudofunctor)).obj
        (structureSheaf X.toSchPseudofunctor) := by
  letI := etalePostcomp_isContinuous hX hY g hg
  exact (structureSheafComparison Y).symm ≪≫ etalePostcompRingCatIso hX hY g hg ≪≫
    ((etalePostcompFunctor g hg).sheafPushforwardContinuous RingCat.{u + 1}
      (etaleTopology Y.toSchPseudofunctor) (etaleTopology X.toSchPseudofunctor)).mapIso
      (structureSheafComparison X)

set_option backward.isDefEq.respectTransparency false in
/-- The postcomposition pushforward functor is left adjoint to module direct image, and its unit
at any section pair is restriction along the corresponding étale-site arrow. -/
@[blueprint "HodgeAtoms.Stack.etalePostcompModuleAdjunction_eval"]
theorem etalePostcompModuleAdjunction_eval
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g) :
    letI := etalePostcomp_isContinuous hX hY g hg
    let F := etalePostcompFunctor g hg
    let ringIso := etalePostcompRingCatIso hX hY g hg
    let L₂ := SheafOfModules.pushforward.{u + 1} (F := F) ringIso.hom
    let R := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)
    ∃ adj₂ : L₂ ⊣ R,
      ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
        (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
        (m : M.val.obj V) (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (p : ((sectionPairFunctor g hX hY).obj V.unop).obj.obj (op W)),
        ((adj₂.unit.app M).val.app V m).hom.app (op W) p =
        M.val.map (etalePostcompSectionPairToHom hX hY g hg p).op m := by
  have := etalePostcomp_isContinuous hX hY g hg
  let F := etalePostcompFunctor g hg
  let O_X := structureSheafCommRing X.toSchPseudofunctor
  let O_Y := structureSheafCommRing Y.toSchPseudofunctor
  let J_X := etaleTopology X.toSchPseudofunctor
  let J_Y := etaleTopology Y.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism g hX hY
  let ringIso := etalePostcompRingCatIso hX hY g hg
  let L₂ := SheafOfModules.pushforward.{u + 1} (F := F) ringIso.hom
  let R := Sheaf.moduleDirectImage φ
  have presheafOfModules_map_comp_apply : ∀ {E : Type (u + 1)} [Category.{u + 1} E]
      {R' : Eᵒᵖ ⥤ RingCat.{u + 1}} (B : PresheafOfModules.{u + 1} R')
      {U₀ V₀ W₀ : Eᵒᵖ} (f : U₀ ⟶ V₀) (g' : V₀ ⟶ W₀) (b : B.obj U₀),
      B.map g' (B.map f b) = B.map (f ≫ g') b := by
    intro E _ R' B U₀ V₀ W₀ f g' b
    exact (ConcreteCategory.congr_hom (B.map_comp f g') b).symm
  have presheafOfModules_map_id_apply : ∀ {E : Type (u + 1)} [Category.{u + 1} E]
      {R' : Eᵒᵖ ⥤ RingCat.{u + 1}} (B : PresheafOfModules.{u + 1} R')
      {U₀ : Eᵒᵖ} (b : B.obj U₀), B.map (𝟙 U₀) b = b := by
    intro E _ R' B U₀ b
    exact ConcreteCategory.congr_hom (B.map_id _) b
  have etaleSiteHom_α_hom : ∀ {Z : SchPseudofunctor.{u}} {U V : AlgebraicSpaceEtaleObject Z}
      (f : U ⟶ V) (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T),
      (f.α T x).hom = (f.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := by
    intro Z U V f T x
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp f.iso ⟨T⟩)).hom.app _ = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have etalePostcompFunctor_α : ∀ {W₁ W₂ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      (f : W₁ ⟶ W₂) (T : Scheme.{u}ᵒᵖ) (x : W₁.V.obj.obj T),
      (F.map f).α T x = (g.app ⟨T⟩).toFunctor.mapIso (f.α T x) := by
    intro W₁ W₂ f T x
    dsimp only [F, etalePostcompFunctor]
    exact etalePostcompMap_α g hg f T x
  let sectionPairToHom : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor},
      ((sectionPairFunctor g hX hY).obj V).obj.obj (op W) → (F.obj W ⟶ V) :=
    fun s => ⟨s.1, s.2.symm⟩
  have sectionPairToHom_injective : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      {s₁ s₂ : ((sectionPairFunctor g hX hY).obj V).obj.obj (op W)},
      sectionPairToHom s₁ = sectionPairToHom s₂ → s₁ = s₂ := by
    intro V W s₁ s₂ h
    rcases s₁ with ⟨φ₁, i₁⟩
    rcases s₂ with ⟨φ₂, i₂⟩
    have h1 : (⟨φ₁, i₁.symm⟩ : F.obj W ⟶ V) = ⟨φ₂, i₂.symm⟩ := h
    have hφ : φ₁ = φ₂ := congrArg EtaleSiteHom.φ h1
    subst hφ
    have hi : i₁.symm = i₂.symm := by injection h1
    have hi' : i₁ = i₂ := by simpa using congrArg Iso.symm hi
    subst hi'
    rfl
  let sectionPairId (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
      ((sectionPairFunctor g hX hY).obj (F.obj W)).obj.obj (op W) :=
    ⟨𝟙 W.V, (EtaleSiteHom.iso (𝟙 (F.obj W))).symm⟩
  have sectionPairToHom_id : ∀ (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor),
      sectionPairToHom (sectionPairId W) = 𝟙 (F.obj W) := fun W =>
    EtaleSiteHom.ext_α rfl (fun T x => by
      refine heq_of_eq ?_
      rw [etaleSiteHom_α_hom, etaleSiteHom_α_hom]
      rfl)
  have sectionPairToHom_restrict : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {W₁ W₂ : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ} (a : W₁ ⟶ W₂)
      (s : ((sectionPairFunctor g hX hY).obj V).obj.obj W₁),
      sectionPairToHom (((sectionPairFunctor g hX hY).obj V).obj.map a s) =
        F.map a.unop ≫ sectionPairToHom s := by
    intro V W₁ W₂ a s
    exact EtaleSiteHom.ext_α rfl (fun T x => by
      refine heq_of_eq ?_
      rw [etaleSiteHom_α_comp, Iso.trans_hom, etalePostcompFunctor_α, etaleSiteHom_α_hom,
        etaleSiteHom_α_hom]
      rfl)
  have sectionPairToHom_postcomp : ∀ {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (k : V ⟶ V') {W : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ}
      (s : ((sectionPairFunctor g hX hY).obj V).obj.obj W),
      sectionPairToHom (((sectionPairFunctor g hX hY).map k).hom.app W s) =
        sectionPairToHom s ≫ k := by
    intro V V' k W s
    exact EtaleSiteHom.ext_α rfl (fun T x => by
      refine heq_of_eq ?_
      rw [etaleSiteHom_α_comp, Iso.trans_hom, etaleSiteHom_α_hom, etaleSiteHom_α_hom]
      rfl)
  let directImageEval : ∀ {N : SheafOfModules.{u + 1} (ringCatSheaf O_Y)}
      {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor},
      (R.obj N).val.obj (op V) →
      (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) →
      ((sectionPairFunctor g hX hY).obj V).obj.obj (op W) → N.val.obj (op W) :=
    fun {N V} t W s =>
      (show (sectionPairFunctor g hX hY).obj V ⟶
        (SheafOfModules.toSheaf (ringCatSheaf O_Y) ⋙
          sheafCompose J_Y (forget AddCommGrpCat.{u + 1})).obj N
        from t).hom.app (op W) s
  have sectionPair_ringEval : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (r : (ringCatSheaf O_X).obj.obj (op V))
      (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s : ((sectionPairFunctor g hX hY).obj V).obj.obj (op W)),
      (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv O_X O_Y
          φ.structureMap).hom.app (op V) r).hom.app (op W) s =
        ringIso.inv.hom.app (op W)
          ((ringCatSheaf O_X).obj.map (sectionPairToHom s).op r) := by
    intro V r W s
    have hXsheaf : Presheaf.IsSheaf J_X (structurePresheaf X.toSchPseudofunctor) :=
      Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
        (structurePresheaf_isSheaf X)
    have hYsheaf : Presheaf.IsSheaf J_Y (structurePresheaf Y.toSchPseudofunctor) :=
      Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
        (structurePresheaf_isSheaf Y)
    let r₀ : globalFunctions V.V.obj := ((isoSheafify J_X hXsheaf).inv.app (op V)) r
    have hr : r = ((sheafificationAdjunction J_X CommRingCat.{u + 1}).unit.app
        (structurePresheaf X.toSchPseudofunctor)).app (op V) r₀ := by
      change r = ((isoSheafify J_X hXsheaf).hom.app (op V))
        (((isoSheafify J_X hXsheaf).inv.app (op V)) r)
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (isoSheafify J_X hXsheaf).inv_hom_id (op V)) r).symm
    rw [hr]
    have hstr : ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv O_X O_Y
        φ.structureMap) = structureSheafRingMap g hX hY :=
      Equiv.apply_symm_apply _ _
    have hLHS : (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv O_X O_Y
          φ.structureMap).hom.app (op V)
          (((sheafificationAdjunction J_X CommRingCat.{u + 1}).unit.app
            (structurePresheaf X.toSchPseudofunctor)).app (op V) r₀)).hom.app (op W) s =
        ((sheafificationAdjunction J_Y CommRingCat.{u + 1}).unit.app
          (structurePresheaf Y.toSchPseudofunctor)).app (op W) (globalFunctionsMap s.1.hom r₀) := by
      rw [hstr]
      let T := (Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hX hY)).obj O_Y
      let η : structurePresheaf X.toSchPseudofunctor ⟶ T.obj := {
        app := fun U =>
          @CommRingCat.ofHom ((structurePresheaf X.toSchPseudofunctor).obj U) (T.obj.obj U)
            ((structurePresheaf X.toSchPseudofunctor).obj U).commRing (T.obj.obj U).commRing {
          toFun := sectionwiseValue g hX hY U.unop
          map_one' := (sectionwiseRingLaws g hX hY).1 U.unop |>.2.1
          map_mul' := (sectionwiseRingLaws g hX hY).1 U.unop |>.2.2.2
          map_zero' := (sectionwiseRingLaws g hX hY).1 U.unop |>.1
          map_add' := (sectionwiseRingLaws g hX hY).1 U.unop |>.2.2.1 }
        naturality := by
          intro U U' f
          ext q
          exact ((sectionwiseRingLaws g hX hY).2 U.unop U'.unop f.unop q).symm }
      have htri : ((sheafificationAdjunction J_X CommRingCat.{u + 1}).homEquiv
          (structurePresheaf X.toSchPseudofunctor) T) (structureSheafRingMap g hX hY) = η := by
        dsimp only [structureSheafRingMap]
        exact Equiv.apply_symm_apply _ η
      exact congrArg (fun (k : structurePresheaf X.toSchPseudofunctor ⟶ T.obj) =>
        (k.app (op V) r₀).hom.app (op W) s) htri
    rw [hLHS]
    have hnatX : O_X.obj.map (sectionPairToHom s).op
        ((isoSheafify J_X hXsheaf).hom.app (op V) r₀) =
        (isoSheafify J_X hXsheaf).hom.app (op (F.obj W)) (globalFunctionsMap s.1.hom r₀) :=
      (ConcreteCategory.congr_hom
        ((isoSheafify J_X hXsheaf).hom.naturality (sectionPairToHom s).op) r₀).symm
    change _ = ((isoSheafify J_Y hYsheaf).hom.app (op W))
      (((isoSheafify J_X hXsheaf).inv.app (op (F.obj W)))
        ((O_X.obj.map (sectionPairToHom s).op) (((isoSheafify J_X hXsheaf).hom.app (op V)) r₀)))
    rw [hnatX]
    have hcancel : (isoSheafify J_X hXsheaf).inv.app (op (F.obj W))
        ((isoSheafify J_X hXsheaf).hom.app (op (F.obj W)) (globalFunctionsMap s.1.hom r₀)) =
        globalFunctionsMap s.1.hom r₀ :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (isoSheafify J_X hXsheaf).hom_inv_id (op (F.obj W)))
        (globalFunctionsMap s.1.hom r₀)
    rw [hcancel]
    rfl
  have sectionPair_directImage_add : ∀ {N : SheafOfModules.{u + 1} (ringCatSheaf O_Y)}
      {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (t₁ t₂ : (R.obj N).val.obj (op V))
      (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s : ((sectionPairFunctor g hX hY).obj V).obj.obj (op W)),
      directImageEval (t₁ + t₂) W s =
        directImageEval t₁ W s + directImageEval t₂ W s := by
    intro N V t₁ t₂ W s
    let gm := φ.geometric
    let G := (SheafOfModules.toSheaf (ringCatSheaf O_Y) ⋙
      sheafCompose J_Y (forget AddCommGrpCat.{u + 1})).obj N
    let : @BraidedCategory (Sheaf J_X (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf J_Y (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    have : PreservesLimitsOfSize.{0, 0} gm.R := gm.adj.rightAdjoint_preservesLimits
    have : PreservesFiniteProducts gm.R := inferInstance
    let : gm.R.Braided := Functor.Braided.ofChosenFiniteProducts gm.R
    have hfst := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst gm.R G G))
        (op V)) ((t₁, t₂) : (gm.R.obj G).obj.obj (op V) × (gm.R.obj G).obj.obj (op V))
    have hsnd := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd gm.R G G))
        (op V)) ((t₁, t₂) : (gm.R.obj G).obj.obj (op V) × (gm.R.obj G).obj.obj (op V))
    have h1 : (show N.val.obj (op W) from
        (((Functor.LaxMonoidal.μ gm.R G G).hom.app (op V) (t₁, t₂)).hom.app (op W) s).1) =
        directImageEval t₁ W s :=
      ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hfst) (op W)) s
    have h2 : (show N.val.obj (op W) from
        (((Functor.LaxMonoidal.μ gm.R G G).hom.app (op V) (t₁, t₂)).hom.app (op W) s).2) =
        directImageEval t₂ W s :=
      ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hsnd) (op W)) s
    change (show N.val.obj (op W) from
        (((Functor.LaxMonoidal.μ gm.R G G).hom.app (op V) (t₁, t₂)).hom.app (op W) s).1) +
      (show N.val.obj (op W) from
        (((Functor.LaxMonoidal.μ gm.R G G).hom.app (op V) (t₁, t₂)).hom.app (op W) s).2) = _
    rw [h1, h2]
  have sectionPair_directImage_smul : ∀ {N : SheafOfModules.{u + 1} (ringCatSheaf O_Y)}
      {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (r : (ringCatSheaf O_X).obj.obj (op V))
      (t : (R.obj N).val.obj (op V))
      (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s : ((sectionPairFunctor g hX hY).obj V).obj.obj (op W)),
      directImageEval (r • t) W s =
        (ringIso.inv.hom.app (op W) ((ringCatSheaf O_X).obj.map (sectionPairToHom s).op r)) •
        directImageEval t W s := by
    intro N V r t W s
    let gm := φ.geometric
    let G := (SheafOfModules.toSheaf (ringCatSheaf O_Y) ⋙
      sheafCompose J_Y (forget AddCommGrpCat.{u + 1})).obj N
    let SR := (sheafCompose J_Y (forget CommRingCat.{u + 1})).obj O_Y
    let : @BraidedCategory (Sheaf J_X (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf J_Y (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    have : PreservesLimitsOfSize.{0, 0} gm.R := gm.adj.rightAdjoint_preservesLimits
    have : PreservesFiniteProducts gm.R := inferInstance
    let : gm.R.Braided := Functor.Braided.ofChosenFiniteProducts gm.R
    let r' : (gm.R.obj SR).obj.obj (op V) :=
      ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm).homEquiv O_X O_Y
        φ.structureMap).hom.app (op V) r
    have hfst := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst gm.R SR G))
        (op V)) ((r', t) : (gm.R.obj SR).obj.obj (op V) × (gm.R.obj G).obj.obj (op V))
    have hsnd := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd gm.R SR G))
        (op V)) ((r', t) : (gm.R.obj SR).obj.obj (op V) × (gm.R.obj G).obj.obj (op V))
    have h1 : (show (ringCatSheaf O_Y).obj.obj (op W) from
        (((Functor.LaxMonoidal.μ gm.R SR G).hom.app (op V) (r', t)).hom.app (op W) s).1) =
        r'.hom.app (op W) s :=
      ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hfst) (op W)) s
    have h2 : (show N.val.obj (op W) from
        (((Functor.LaxMonoidal.μ gm.R SR G).hom.app (op V) (r', t)).hom.app (op W) s).2) =
        directImageEval t W s :=
      ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hsnd) (op W)) s
    change (show (ringCatSheaf O_Y).obj.obj (op W) from
        (((Functor.LaxMonoidal.μ gm.R SR G).hom.app (op V) (r', t)).hom.app (op W) s).1) •
      (show N.val.obj (op W) from
        (((Functor.LaxMonoidal.μ gm.R SR G).hom.app (op V) (r', t)).hom.app (op W) s).2) = _
    rw [h1, h2]
    exact congrArg (· • _) (sectionPair_ringEval V r W s)
  let etalePushforwardMkSec : ∀ {M : SheafOfModules.{u + 1} (ringCatSheaf O_X)}
      {N : SheafOfModules.{u + 1} (ringCatSheaf O_Y)} (_ : L₂.obj M ⟶ N)
      (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ),
      M.val.obj V → (R.obj N).val.obj V := fun {M N} h V m =>
    ⟨{ app := fun W => TypeCat.ofHom fun s =>
         h.val.app W (M.val.map (sectionPairToHom s).op m)
       naturality := fun {W₁ W₂} a => by
         ext s
         have hnat_h : h.val.app W₂ (M.val.map (F.map a.unop).op
             (M.val.map (sectionPairToHom s).op m)) =
             N.val.map a (h.val.app W₁ (M.val.map (sectionPairToHom s).op m)) :=
           ConcreteCategory.congr_hom (h.val.naturality a)
             (M.val.map (sectionPairToHom s).op m)
         change h.val.app W₂ (M.val.map (sectionPairToHom
             (((sectionPairFunctor g hX hY).obj V.unop).obj.map a s)).op m) =
           N.val.map a (h.val.app W₁ (M.val.map (sectionPairToHom s).op m))
         rw [sectionPairToHom_restrict a s, op_comp,
           ← presheafOfModules_map_comp_apply M.val]
         exact hnat_h }⟩
  let toDir (M : SheafOfModules.{u + 1} (ringCatSheaf O_X))
      (N : SheafOfModules.{u + 1} (ringCatSheaf O_Y)) (h : L₂.obj M ⟶ N) : M ⟶ R.obj N :=
    { val :=
        { app := fun V =>
            ModuleCat.ofHom (R := (ringCatSheaf O_X).obj.obj V)
              (X := M.val.obj V) (Y := (R.obj N).val.obj V)
              { toFun := etalePushforwardMkSec h V
                map_add' := fun m₁ m₂ => by
                  apply InducedCategory.hom_ext; ext W s
                  change directImageEval (etalePushforwardMkSec h V (m₁ + m₂)) W.unop s =
                    directImageEval (etalePushforwardMkSec h V m₁ + etalePushforwardMkSec h V m₂) W.unop s
                  rw [sectionPair_directImage_add]
                  change h.val.app W (M.val.map (sectionPairToHom s).op (m₁ + m₂)) =
                    h.val.app W (M.val.map (sectionPairToHom s).op m₁) +
                    h.val.app W (M.val.map (sectionPairToHom s).op m₂)
                  have h1 : M.val.map (sectionPairToHom s).op (m₁ + m₂) =
                      M.val.map (sectionPairToHom s).op m₁ +
                      M.val.map (sectionPairToHom s).op m₂ :=
                    map_add (M.val.map (sectionPairToHom s).op).hom m₁ m₂
                  rw [h1]
                  exact map_add (h.val.app W).hom _ _
                map_smul' := fun r m => by
                  apply InducedCategory.hom_ext; ext W s
                  change directImageEval (etalePushforwardMkSec h V (r • m)) W.unop s =
                    directImageEval (r • etalePushforwardMkSec h V m) W.unop s
                  rw [sectionPair_directImage_smul]
                  change h.val.app W (M.val.map (sectionPairToHom s).op (r • m)) =
                    (ringIso.inv.hom.app W ((ringCatSheaf O_X).obj.map (sectionPairToHom s).op r)) •
                    h.val.app W (M.val.map (sectionPairToHom s).op m)
                  have hmap_smul := (M.val.map (sectionPairToHom s).op).hom.map_smul r m
                  have hh_smul := (h.val.app W).hom.map_smul
                    (ringIso.inv.hom.app W ((ringCatSheaf O_X).obj.map (sectionPairToHom s).op r))
                    (M.val.map (sectionPairToHom s).op m)
                  have hcancel : ringIso.hom.hom.app W
                      (ringIso.inv.hom.app W ((ringCatSheaf O_X).obj.map (sectionPairToHom s).op r)) =
                      (ringCatSheaf O_X).obj.map (sectionPairToHom s).op r :=
                    ConcreteCategory.congr_hom
                      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom ringIso.inv_hom_id) W) _
                  rw [hmap_smul, ← hh_smul]
                  exact congrArg (h.val.app W) (congrArg (· • M.val.map (sectionPairToHom s).op m)
                    hcancel.symm) }
          naturality := fun {V₁ V₂} k => by
            apply ModuleCat.hom_ext; ext m
            apply InducedCategory.hom_ext; ext W s
            change h.val.app W (M.val.map (sectionPairToHom s).op (M.val.map k m)) =
              h.val.app W (M.val.map (sectionPairToHom
                (((sectionPairFunctor g hX hY).map k.unop).hom.app W s)).op m)
            rw [sectionPairToHom_postcomp k.unop s, op_comp,
              ← presheafOfModules_map_comp_apply M.val]
            rfl } }
  have toDir_eval : ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf O_X))
      (N : SheafOfModules.{u + 1} (ringCatSheaf O_Y)) (h : L₂.obj M ⟶ N)
      (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
      (m : M.val.obj V) (W : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ)
      (p : ((sectionPairFunctor g hX hY).obj V.unop).obj.obj W),
      ((toDir M N h).val.app V m).hom.app W p =
        h.val.app W (M.val.map (sectionPairToHom p).op m) := by
    intro M N h V m W p
    change directImageEval (etalePushforwardMkSec h V m) W.unop p = _
    change h.val.app W (M.val.map (sectionPairToHom p).op m) = _
    rfl
  let toPush (M : SheafOfModules.{u + 1} (ringCatSheaf O_X))
      (N : SheafOfModules.{u + 1} (ringCatSheaf O_Y)) (f : M ⟶ R.obj N) : L₂.obj M ⟶ N :=
    { val :=
        { app := fun W =>
            ModuleCat.ofHom (R := (ringCatSheaf O_Y).obj.obj W)
              (X := (L₂.obj M).val.obj W) (Y := N.val.obj W)
              { toFun := fun m =>
                  directImageEval (f.val.app (op (F.obj W.unop)) m) W.unop (sectionPairId W.unop)
                map_add' := fun m₁ m₂ => by
                  let m₁' : M.val.obj (op (F.obj W.unop)) := m₁
                  let m₂' : M.val.obj (op (F.obj W.unop)) := m₂
                  change directImageEval (f.val.app (op (F.obj W.unop)) (m₁' + m₂')) W.unop
                      (sectionPairId W.unop) = _
                  rw [map_add, sectionPair_directImage_add]
                map_smul' := fun r m => by
                  dsimp only [RingHom.id_apply]
                  let rX : (ringCatSheaf O_X).obj.obj (op (F.obj W.unop)) :=
                    ringIso.hom.hom.app W r
                  let m' : M.val.obj (op (F.obj W.unop)) := m
                  have hsmul : f.val.app (op (F.obj W.unop)) (rX • m') =
                      rX • f.val.app (op (F.obj W.unop)) m' :=
                    (f.val.app (op (F.obj W.unop))).hom.map_smul rX m'
                  change directImageEval (f.val.app (op (F.obj W.unop)) (rX • m')) W.unop
                      (sectionPairId W.unop) = _
                  rw [hsmul, sectionPair_directImage_smul,
                    sectionPairToHom_id W.unop, op_id, (ringCatSheaf O_X).obj.map_id]
                  have hcancel : ringIso.inv.hom.app W rX = r :=
                    ConcreteCategory.congr_hom
                      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom ringIso.hom_inv_id) W) r
                  change (ringIso.inv.hom.app W rX) • _ = _
                  rw [hcancel] }
          naturality := fun {W₁ W₂} a => by
            apply ModuleCat.hom_ext; ext m
            let m' : M.val.obj (op (F.obj W₁.unop)) := m
            have hnat_f : f.val.app (op (F.obj W₂.unop)) (M.val.map (F.map a.unop).op m') =
                (R.obj N).val.map (F.map a.unop).op (f.val.app (op (F.obj W₁.unop)) m') :=
              ConcreteCategory.congr_hom (f.val.naturality (F.map a.unop).op) m'
            have hnat_pair := ConcreteCategory.congr_hom (CC := fun X => X)
              ((show (sectionPairFunctor g hX hY).obj (F.obj W₁.unop) ⟶ _ from
                f.val.app (op (F.obj W₁.unop)) m').hom.naturality a)
              (sectionPairId W₁.unop)
            have hpair_eq : ((sectionPairFunctor g hX hY).obj (F.obj W₁.unop)).obj.map a
                (sectionPairId W₁.unop) =
                ((sectionPairFunctor g hX hY).map (F.map a.unop)).hom.app W₂
                  (sectionPairId W₂.unop) := by
              apply sectionPairToHom_injective
              rw [sectionPairToHom_restrict a (sectionPairId W₁.unop),
                sectionPairToHom_postcomp (F.map a.unop) (sectionPairId W₂.unop),
                sectionPairToHom_id, sectionPairToHom_id, Category.comp_id, Category.id_comp]
            change directImageEval (f.val.app (op (F.obj W₂.unop))
                (M.val.map (F.map a.unop).op m')) W₂.unop (sectionPairId W₂.unop) =
              N.val.map a (directImageEval (f.val.app (op (F.obj W₁.unop)) m') W₁.unop
                (sectionPairId W₁.unop))
            rw [hnat_f]
            change directImageEval (f.val.app (op (F.obj W₁.unop)) m') W₂.unop
                (((sectionPairFunctor g hX hY).map (F.map a.unop)).hom.app W₂
                  (sectionPairId W₂.unop)) = _
            rw [← hpair_eq]
            exact hnat_pair } }
  let adj₁ := Sheaf.modulePullbackDirectImageAdjunction O_X O_Y φ
  let adj₂ : L₂ ⊣ R :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun M N =>
          { toFun := toDir M N
            invFun := toPush M N
            left_inv := fun h => by
              ext W m
              change h.val.app W (M.val.map (sectionPairToHom (sectionPairId W.unop)).op m) =
                h.val.app W m
              rw [sectionPairToHom_id, op_id, presheafOfModules_map_id_apply]
            right_inv := fun f => by
              ext V m
              apply InducedCategory.hom_ext; ext W s
              have hnat_f : f.val.app (op (F.obj W.unop))
                  (M.val.map (sectionPairToHom s).op m) =
                  (R.obj N).val.map (sectionPairToHom s).op (f.val.app V m) :=
                ConcreteCategory.congr_hom (f.val.naturality (sectionPairToHom s).op) m
              change directImageEval
                  (f.val.app (op (F.obj W.unop)) (M.val.map (sectionPairToHom s).op m))
                  W.unop (sectionPairId W.unop) =
                directImageEval (f.val.app V m) W.unop s
              rw [hnat_f]
              change directImageEval (f.val.app V m) W.unop
                  (((sectionPairFunctor g hX hY).map (sectionPairToHom s)).hom.app W
                    (sectionPairId W.unop)) = _
              have hpair_eq : ((sectionPairFunctor g hX hY).map
                  (sectionPairToHom s)).hom.app W (sectionPairId W.unop) = s := by
                apply sectionPairToHom_injective
                rw [sectionPairToHom_postcomp (sectionPairToHom s) (sectionPairId W.unop),
                  sectionPairToHom_id, Category.id_comp]
              rw [hpair_eq] }
        homEquiv_naturality_left_symm := fun _ _ => by ext W m; rfl
        homEquiv_naturality_right := fun _ _ => by ext V m; apply InducedCategory.hom_ext; ext W s; rfl }
  refine ⟨adj₂, ?_⟩
  intro M V m W p
  have hunit : adj₂.unit.app M = toDir M (L₂.obj M) (𝟙 (L₂.obj M)) := rfl
  have hEval :
      ((toDir M (L₂.obj M) (𝟙 (L₂.obj M))).val.app V m).hom.app (op W) p =
        M.val.map (sectionPairToHom p).op m :=
    toDir_eval M (L₂.obj M) (𝟙 (L₂.obj M)) V m (op W) p
  have hArrow : sectionPairToHom p = etalePostcompSectionPairToHom hX hY g hg p := rfl
  calc
    ((adj₂.unit.app M).val.app V m).hom.app (op W) p =
        ((toDir M (L₂.obj M) (𝟙 (L₂.obj M))).val.app V m).hom.app (op W) p := by
          rw [hunit]
          rfl
    _ = M.val.map (sectionPairToHom p).op m := hEval
    _ = M.val.map (etalePostcompSectionPairToHom hX hY g hg p).op m := by
      rw [hArrow]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison from ringed-topos module pullback to postcomposition pushforward
has adjoint evaluation equal to restriction along the arrow represented by a section pair. -/
@[blueprint "HodgeAtoms.Stack.etaleModulePullback_iso_pushforward_eval"]
theorem etaleModulePullback_iso_pushforward_eval
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g) :
    letI := etalePostcomp_isContinuous hX hY g hg
    ∃ e : Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hY) ≅
      SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor g hg)
        (etalePostcompRingCatIso hX hY g hg).hom,
      ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
        (V : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
        (m : M.val.obj V) (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (p : ((sectionPairFunctor g hX hY).obj V.unop).obj.obj (op W)),
        (((Sheaf.modulePullbackDirectImageAdjunction
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hY)).homEquiv M
          ((SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor g hg)
            (etalePostcompRingCatIso hX hY g hg).hom).obj M) (e.hom.app M)).val.app V m).hom.app
            (op W) p =
        M.val.map (etalePostcompSectionPairToHom hX hY g hg p).op m := by
  letI := etalePostcomp_isContinuous hX hY g hg
  obtain ⟨adj₂, hAdj₂⟩ := etalePostcompModuleAdjunction_eval hX hY g hg
  refine ⟨(Sheaf.modulePullbackDirectImageAdjunction
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing Y.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hX hY)).leftAdjointUniq adj₂, ?_⟩
  intro M V m W p
  have he := CategoryTheory.Adjunction.homEquiv_leftAdjointUniq_hom_app
    (Sheaf.modulePullbackDirectImageAdjunction
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hY)) adj₂ M
  rw [he]
  exact hAdj₂ M V m W p

set_option backward.isDefEq.respectTransparency false in
/-- The ringed-topos module pullback along a representable étale morphism `g : Y ⟶ X` is naturally
isomorphic to `SheafOfModules.pushforward` along `etalePostcompFunctor g hg`. -/
@[blueprint "HodgeAtoms.Stack.etaleModulePullback_iso_pushforward"]
theorem etaleModulePullback_iso_pushforward
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g) :
    letI := etalePostcomp_isContinuous hX hY g hg
    Nonempty (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hY) ≅
      SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor g hg)
        (etalePostcompRingCatIso hX hY g hg).hom) := by
  obtain ⟨e, _⟩ := etaleModulePullback_iso_pushforward_eval hX hY g hg
  exact ⟨e⟩

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition with a representable étale morphism between Deligne–Mumford stacks induces
a continuous site functor with slice equivalences, covering equivalence, structure-sheaf
isomorphism, and natural identification of ringed-topos module pullback with module pushforward. -/
@[blueprint "smooth_virtual_class_bf_open_restriction_etale_postcomp_pullback_iso"]
theorem etalePostcomp_pullback_data
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g) :
    ∃ (F : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor ⥤
          AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (hCont : F.IsContinuous (etaleTopology Y.toSchPseudofunctor)
          (etaleTopology X.toSchPseudofunctor)),
      letI := hCont
      (∀ W, (Over.post F : Over W ⥤ Over (F.obj W)).IsEquivalence) ∧
      (∀ W S, S ∈ etaleTopology Y.toSchPseudofunctor W ↔
        S.functorPushforward F ∈ etaleTopology X.toSchPseudofunctor (F.obj W)) ∧
      ∃ (ringIso : ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor) ≅
          (F.sheafPushforwardContinuous RingCat.{u + 1}
            (etaleTopology Y.toSchPseudofunctor) (etaleTopology X.toSchPseudofunctor)).obj
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))),
        Nonempty (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing Y.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hY) ≅
          SheafOfModules.pushforward.{u + 1} (F := F) ringIso.hom) :=
  ⟨etalePostcompFunctor g hg,
   etalePostcomp_isContinuous hX hY g hg,
   etalePostcompOver_isEquivalence hX g hg,
   etalePostcomp_mem_topology_iff hX hY g hg,
   etalePostcompRingCatIso hX hY g hg,
   etaleModulePullback_iso_pushforward hX hY g hg⟩

end HodgeAtoms.Stack
