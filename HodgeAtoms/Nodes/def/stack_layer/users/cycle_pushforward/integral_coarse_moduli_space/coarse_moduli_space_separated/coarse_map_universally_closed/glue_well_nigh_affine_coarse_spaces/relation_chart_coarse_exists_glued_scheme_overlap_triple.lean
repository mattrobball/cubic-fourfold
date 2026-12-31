module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Epi
import Mathlib.AlgebraicGeometry.OpenImmersion

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The triple-overlap maps for the pairwise coarse overlaps `V i j`: from the representing
property of the overlaps and the objects over a surjective cover of `V i j` with injective
stalk maps, the pullback `V i j ×_{U i} V i k` maps to `V j k` compatibly with the two
projections. This is the triple-overlap step for
`glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlap`: base-change
the cover of `V i j` along the first projection of the pullback (still an epimorphism),
pull the objects back, apply the representing property for `(i, k)` to get an object of
`O k` over the cover, then for `(j, k)`; the resulting map factors through the open
immersion `f j k` by range inclusion, and the second equation is checked after
precomposing with the epimorphic cover. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_triple"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapTriple
    {K : Type u} {D : StackInGroupoids.{u}} {O : K → StackInGroupoids.{u}}
    (o : ∀ k, StackInGroupoids.Hom (O k) D)
    {U : K → Scheme.{u}} {w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k))}
    {V : K → K → Scheme.{u}} {f : ∀ i j, V i j ⟶ U i} {g : ∀ i j, V i j ⟶ U j}
    (hfopen : ∀ i j, IsOpenImmersion (f i j) ∧ IsOpenImmersion (g i j))
    (hrep : ∀ (i j : K) (T : Scheme.{u}) (zᵢ : (O i).toSchPseudofunctor.obj ⟨op T⟩)
        (uⱼ : T ⟶ U j),
        (∃ (zⱼ : (O j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((o i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((o j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) ↔
        ∃ v : T ⟶ V i j,
          v ≫ f i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
          v ≫ g i j = uⱼ)
    (huni : ∀ i j, ∃ (T : Scheme.{u}) (q : T ⟶ V i j), Surjective q ∧
        (∀ x, Function.Injective (q.stalkMap x)) ∧
        ∃ (zᵢ : (O i).toSchPseudofunctor.obj ⟨op T⟩)
          (zⱼ : (O j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((o i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((o j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) = q ≫ f i j ∧
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = q ≫ g i j) :
    ∀ i j k, ∃ c : pullback (f i j) (f i k) ⟶ V j k,
      c ≫ f j k = pullback.fst (f i j) (f i k) ≫ g i j ∧
      c ≫ g j k = pullback.snd (f i j) (f i k) ≫ g i k := by
  -- Transport of points along a scheme morphism, through a morphism to a scheme stack.
  have htrans : ∀ {W : StackInGroupoids.{u}} {U' T T' : Scheme.{u}}
      (h : StackInGroupoids.Hom W (schemeStack U')) (φ : T' ⟶ T)
      (z : W.toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj U')
        (((h.app ⟨op T'⟩).toFunctor.obj
          (((W.toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj z)))) =
        φ ≫ pt (yoneda.obj U') (((h.app ⟨op T⟩).toFunctor.obj z)) := by
    intro W U' T T' h φ z
    exact (hom_eq (yoneda.obj U')
      (((h.naturality φ.op.toLoc).hom).toNatTrans.app z)).trans
      (pt_map (yoneda.obj U') φ (((h.app ⟨op T⟩).toFunctor.obj z)))
  -- Transport of isomorphisms along a scheme morphism, through a morphism of stacks.
  have hiso : ∀ {W D' : StackInGroupoids.{u}} (α : StackInGroupoids.Hom W D')
      {T T' : Scheme.{u}} (φ : T' ⟶ T) (z : W.toSchPseudofunctor.obj ⟨op T⟩),
      ((α.app ⟨op T'⟩).toFunctor.obj
        (((W.toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj z))) ≅
      (((D'.toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj
        (((α.app ⟨op T⟩).toFunctor.obj z)))) := by
    intro W D' α T T' φ z
    exact ⟨(α.naturality φ.op.toLoc).hom.toNatTrans.app z,
      (α.naturality φ.op.toLoc).inv.toNatTrans.app z,
      Cat.Hom.hom_inv_id_toNatTrans_app _ z,
      Cat.Hom.inv_hom_id_toNatTrans_app _ z⟩
  -- Factor through an open immersion by range inclusion along a surjective cover.
  have hfactor : ∀ {T V V' U' : Scheme.{u}} {q : T ⟶ V} {a : V ⟶ U'} {h : V' ⟶ U'}
      {v : T ⟶ V'}, Surjective q → IsOpenImmersion h → v ≫ h = q ≫ a →
      ∃ t : V ⟶ V', t ≫ h = a ∧ q ≫ t = v := by
    intro T V V' U' q a h v hq hh hv
    haveI := hh
    haveI := hq
    have hrange : Set.range a ⊆ Set.range h := by
      rintro y ⟨x, rfl⟩
      obtain ⟨t, ht⟩ := hq.surj x
      refine ⟨v t, ?_⟩
      have hpt : (v ≫ h) t = (q ≫ a) t := by rw [hv]
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ht] at hpt
      exact hpt
    refine ⟨IsOpenImmersion.lift h a hrange, IsOpenImmersion.lift_fac h a hrange, ?_⟩
    apply (cancel_mono h).mp
    simp [hv]
  intro i j k
  obtain ⟨T, q, hqSurj, hqStalk, zi1, zj1, e1, hzi1, hzj1⟩ := huni i j
  haveI := hqSurj
  haveI : IsOpenImmersion (f i j) := (hfopen i j).1
  haveI : IsOpenImmersion (f i k) := (hfopen i k).1
  haveI : IsOpenImmersion (f j k) := (hfopen j k).1
  -- The base-changed cover of the pullback, along its first projection (an open immersion).
  haveI : Epi (pullback.snd q (pullback.fst (f i j) (f i k))) :=
    Scheme.Hom.epi_pullback_snd_of_isOpenImmersion q _ hqStalk
  haveI : Surjective (pullback.snd q (pullback.fst (f i j) (f i k))) := inferInstance
  -- The w-images of the pulled-back objects over the cover.
  have hzi' : pt (yoneda.obj (U i))
      (((w i).app ⟨op (pullback q (pullback.fst (f i j) (f i k)))⟩).toFunctor.obj
        (((O i).toSchPseudofunctor.map
          (pullback.fst q (pullback.fst (f i j) (f i k))).op.toLoc).toFunctor.obj zi1)) =
      pullback.snd q (pullback.fst (f i j) (f i k)) ≫
        pullback.fst (f i j) (f i k) ≫ f i j := by
    rw [htrans, hzi1, ← Category.assoc, pullback.condition, Category.assoc]
  have hzj' : pt (yoneda.obj (U j))
      (((w j).app ⟨op (pullback q (pullback.fst (f i j) (f i k)))⟩).toFunctor.obj
        (((O j).toSchPseudofunctor.map
          (pullback.fst q (pullback.fst (f i j) (f i k))).op.toLoc).toFunctor.obj zj1)) =
      pullback.snd q (pullback.fst (f i j) (f i k)) ≫
        pullback.fst (f i j) (f i k) ≫ g i j := by
    rw [htrans, hzj1, ← Category.assoc, pullback.condition, Category.assoc]
  have hcond : pullback.fst (f i j) (f i k) ≫ f i j =
      pullback.snd (f i j) (f i k) ≫ f i k := pullback.condition
  -- The object of O k over the cover, from the representing property for (i, k).
  obtain ⟨zk, e2, hzk⟩ := (hrep i k (pullback q (pullback.fst (f i j) (f i k)))
    (((O i).toSchPseudofunctor.map
      (pullback.fst q (pullback.fst (f i j) (f i k))).op.toLoc).toFunctor.obj zi1)
    (pullback.snd q (pullback.fst (f i j) (f i k)) ≫
      pullback.snd (f i j) (f i k) ≫ g i k)).mpr
    ⟨pullback.snd q (pullback.fst (f i j) (f i k)) ≫ pullback.snd (f i j) (f i k), by
      rw [hzi']
      simp only [Category.assoc]
      exact congrArg _ hcond.symm,
    Category.assoc _ _ _⟩
  -- The map from the cover to V j k, from the representing property for (j, k).
  obtain ⟨cT, hc1, hc2⟩ := (hrep j k (pullback q (pullback.fst (f i j) (f i k)))
    (((O j).toSchPseudofunctor.map
      (pullback.fst q (pullback.fst (f i j) (f i k))).op.toLoc).toFunctor.obj zj1)
    (pullback.snd q (pullback.fst (f i j) (f i k)) ≫
      pullback.snd (f i j) (f i k) ≫ g i k)).mp
    ⟨zk, (hiso (o j) (pullback.fst q (pullback.fst (f i j) (f i k))) zj1) ≪≫
      (((D.toSchPseudofunctor.map
        (pullback.fst q (pullback.fst (f i j) (f i k))).op.toLoc).toFunctor.mapIso e1).symm ≪≫
        (hiso (o i) (pullback.fst q (pullback.fst (f i j) (f i k))) zi1).symm) ≪≫ e2, hzk⟩
  rw [hzj'] at hc1
  -- Descend the map from the cover to the pullback, through the open immersion f j k.
  obtain ⟨c, hcf, hπc⟩ := hfactor
    (q := pullback.snd q (pullback.fst (f i j) (f i k)))
    (a := pullback.fst (f i j) (f i k) ≫ g i j) (h := f j k) (v := cT)
    inferInstance (hfopen j k).1 hc1
  refine ⟨c, hcf, ?_⟩
  apply (cancel_epi (pullback.snd q (pullback.fst (f i j) (f i k)))).mp
  rw [← Category.assoc, hπc, hc2]

end HodgeAtoms.Stack
