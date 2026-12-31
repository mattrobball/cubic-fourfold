module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_restrict
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness_homs_cover_injective
import HodgeAtoms.Nodes.«def».stack_layer.generate_singleton_mem_fppf
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
universe u
theorem seidelGlueIso
    (Q : StackInGroupoids.{u})
    (hThin : ∀ b : Scheme.{u}ᵒᵖ, ∀ (c d : Q.toSchPseudofunctor.obj ⟨b⟩), Subsingleton (c ⟶ d))
    {W T : Scheme.{u}} (π : W ⟶ T)
    [Flat π] [LocallyOfFinitePresentation π] [Surjective π]
    {c d : Q.toSchPseudofunctor.obj ⟨op T⟩}
    (hiso : Nonempty ((Q.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj c ≅
      (Q.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj d)) :
    Nonempty (c ≅ d) := by
  classical
  obtain ⟨e⟩ := hiso
  have hpre : Q.toSchPseudofunctor.IsPrestack Scheme.fppfTopology := Q.isStack.toIsPrestack
  have hcov : Sieve.generate (Presieve.singleton π) ∈ Scheme.fppfTopology T :=
    generate_singleton_mem_fppf π
  let s : ∀ ⦃Y : Scheme.{u}⦄ (g : Y ⟶ T) (gf₁ : Y ⟶ T) (gf₂ : Y ⟶ T),
      g ≫ 𝟙 T = gf₁ → g ≫ 𝟙 T = gf₂ →
      Sieve.generate (Presieve.singleton π) g →
      ((Q.toSchPseudofunctor.map gf₁.op.toLoc).toFunctor.obj c ⟶
        (Q.toSchPseudofunctor.map gf₂.op.toLoc).toFunctor.obj d) := by
    intro Y g gf₁ gf₂ hgf₁ hgf₂ hg
    have hu_ex : ∃ u : Y ⟶ W, u ≫ π = g := by
      obtain ⟨Z, u, g₀, hg₀, hcomp⟩ := hg
      cases hg₀
      exact ⟨u, hcomp⟩
    exact Pseudofunctor.LocallyDiscreteOpToCat.pullHom e.hom hu_ex.choose gf₁ gf₂
      (by rw [hu_ex.choose_spec, ← hgf₁, Category.comp_id])
      (by rw [hu_ex.choose_spec, ← hgf₂, Category.comp_id])
  let φ_id : (Q.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj c ⟶
      (Q.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj d :=
    Pseudofunctor.IsPrestack.glue (F := Q.toSchPseudofunctor) (J := Scheme.fppfTopology)
      (f₁ := 𝟙 T) (f₂ := 𝟙 T) hcov s (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        (hThin _ _ _).allEq _ _)
  let φ : c ⟶ d :=
    (Q.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app c ≫ φ_id ≫
      (Q.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app d
  have : IsIso φ := (Q.isGroupoid T).all_isIso φ
  exact ⟨asIso φ⟩

theorem seidelLocalPair {Q : StackInGroupoids.{0}} {U : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack U) Q)
    (he : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (T : Scheme.{0}) (x y : Q.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ (V : Scheme.{0}) (v : V ⟶ T), Flat v ∧ LocallyOfFinitePresentation v ∧ Surjective v ∧
      ∃ a b : V ⟶ U,
      Nonempty ((p.app ⟨op V⟩).toFunctor.obj ⟨⟨a⟩⟩ ≅
        (Q.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj x) ∧
      Nonempty ((p.app ⟨op V⟩).toFunctor.obj ⟨⟨b⟩⟩ ≅
        (Q.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj y) := by
  obtain ⟨W,w,_,_,_,a,⟨i⟩⟩ := locallyLiftable_of_isRepresentableWith p he hs T x
  obtain ⟨V,v,_,_,_,b,⟨j⟩⟩ := locallyLiftable_of_isRepresentableWith p he hs W
    ((Q.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj y)
  let k := Cat.Hom.toNatIso (Q.toSchPseudofunctor.mapComp w.op.toLoc v.op.toLoc)
  refine ⟨V,v ≫ w,inferInstance,inferInstance,inferInstance,v ≫ a.down.as,b.down.as,
    ⟨?_⟩,⟨j ≪≫ (k.app y).symm⟩⟩
  exact (Cat.Hom.toNatIso (p.naturality v.op.toLoc)).app a ≪≫
    (Q.toSchPseudofunctor.map v.op.toLoc).toFunctor.mapIso i ≪≫ (k.app x).symm

theorem seidelAtlasDescent {Q : StackInGroupoids.{0}} {U Y : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack U) Q)
    (he : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (e : StackInGroupoids.Hom Q (schemeStack Y))
    (h : ∀ (V : Scheme.{0}) (a b : V ⟶ U),
      let A := (p.app ⟨op V⟩).toFunctor.obj ⟨⟨a⟩⟩
      let B := (p.app ⟨op V⟩).toFunctor.obj ⟨⟨b⟩⟩
      ((e.app ⟨op V⟩).toFunctor.obj A).down.as = ((e.app ⟨op V⟩).toFunctor.obj B).down.as →
      Nonempty (A ≅ B) ∧ Subsingleton (A ≅ B)) :
    ∀ T : Scheme.{0}, ∀ x y : Q.toSchPseudofunctor.obj ⟨op T⟩,
      ((e.app ⟨op T⟩).toFunctor.obj x).down.as = ((e.app ⟨op T⟩).toFunctor.obj y).down.as →
      Nonempty (x ≅ y) ∧ Subsingleton (x ⟶ y) := by
  have localize : ∀ T : Scheme.{0}, ∀ x y : Q.toSchPseudofunctor.obj ⟨op T⟩,
      ((e.app ⟨op T⟩).toFunctor.obj x).down.as = ((e.app ⟨op T⟩).toFunctor.obj y).down.as →
      ∃ (V : Scheme.{0}) (v : V ⟶ T), Flat v ∧ LocallyOfFinitePresentation v ∧ Surjective v ∧
        let F := (Q.toSchPseudofunctor.map v.op.toLoc).toFunctor
        Nonempty (F.obj x ≅ F.obj y) ∧ Subsingleton (F.obj x ≅ F.obj y) := by
    intro T x y hxy
    obtain ⟨V,v,hf,hl,hs',a,b,⟨i⟩,⟨j⟩⟩ := seidelLocalPair p he hs T x y
    obtain ⟨⟨k⟩,hu⟩ := h V a b (by
      rw [stackMapToScheme_iso e i,stackMapToScheme_iso e j,
        stackMapToScheme_restrict,stackMapToScheme_restrict,hxy])
    refine ⟨V,v,hf,hl,hs',⟨i.symm ≪≫ k ≪≫ j⟩,⟨fun l m => ?_⟩⟩
    have hh := hu.allEq (i ≪≫ l ≪≫ j.symm) (i ≪≫ m ≪≫ j.symm)
    simpa using congrArg (fun z => i.symm ≪≫ z ≪≫ j) hh
  have thin : ∀ b : Scheme.{0}ᵒᵖ, ∀ x y : Q.toSchPseudofunctor.obj ⟨b⟩, Subsingleton (x ⟶ y) := by
    intro b x y
    refine ⟨fun l m => ?_⟩
    have : IsIso l := (Q.isGroupoid b.unop).all_isIso l
    have : IsIso m := (Q.isGroupoid b.unop).all_isIso m
    obtain ⟨V,v,_,_,_,_,hu⟩ := localize b.unop x y (stackMapToScheme_iso e (asIso l))
    refine hom_ext_of_cover Q.toSchPseudofunctor Scheme.fppfTopology Q.isStack.toIsPrestack
      (fun _ : PUnit.{1} => V) (fun _ => v) ?_ l m ?_
    · rw [Sieve.ofArrows, Presieve.ofArrows_pUnit]
      exact generate_singleton_mem_fppf v
    · intro _
      let F := (Q.toSchPseudofunctor.map v.op.toLoc).toFunctor
      exact congrArg Iso.hom (hu.allEq (F.mapIso (asIso l)) (F.mapIso (asIso m)))
  intro T x y hxy
  obtain ⟨V,v,_,_,_,hi,_⟩ := localize T x y hxy
  exact ⟨seidelGlueIso Q thin v hi, thin _ x y⟩
end HodgeAtoms
