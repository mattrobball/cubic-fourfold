module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_bundle_vanishing
import TauCeti.CategoryTheory.Sites.ExactImageSieve
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Pretriangulated

namespace HodgeAtoms

universe w

/-- In a short complex of sheaves of modules which is exact, a section killed by the second map comes locally
from sections of the first term. -/
theorem sheafModules_exact_local_lift {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (S : ShortComplex (SheafOfModules.{w} R)) (hS : S.Exact) (V : C) (s : S.X₂.val.obj (op V))
    (hs : S.g.val.app (op V) s = 0) :
    ∃ U ∈ J V, ∀ ⦃W : C⦄ (g : W ⟶ V), U g →
      ∃ t : S.X₁.val.obj (op W), S.f.val.app (op W) t = S.X₂.val.presheaf.map g.op s := by
  have h := ((Stacks.SheafOfModules.exact_iff_toSheaf_exact R S).mpr hS).imageSieve_mem (U := V) s hs
  exact ⟨_, h, fun W g hg => hg⟩

/-- Let `A → F → E` be an exact sequence of sheaves of modules, let `b : L' ⟶ F` and let `A → F` be the composite
of `b` with a map `A ⟶ L'` which `k : L' ⟶ L` kills. If a section of `F` and the image of a section `l` of `L'` have the
same image in `E`, then the first section is locally the image of a section of `L'` with the same image as `l` in `L`. -/
theorem sheafModules_cartesian_lift {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A F E L L' : SheafOfModules.{w} R} (i : A ⟶ F) (j : F ⟶ E) (z : i ≫ j = 0)
    (hS : (ShortComplex.mk i j z).Exact) (b : L' ⟶ F) (d : A ⟶ L') (k : L' ⟶ L) (hd : d ≫ b = i) (hk : d ≫ k = 0)
    (V : C) (a : F.val.obj (op V)) (l : L'.val.obj (op V))
    (h : j.val.app (op V) a = j.val.app (op V) (b.val.app (op V) l)) :
    ∃ U ∈ J V, ∀ ⦃W : C⦄ (g : W ⟶ V), U g →
      ∃ l' : L'.val.obj (op W), b.val.app (op W) l' = F.val.presheaf.map g.op a ∧
        k.val.app (op W) l' = k.val.app (op W) (L'.val.presheaf.map g.op l) := by
  have hz : j.val.app (op V) (a - b.val.app (op V) l) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr h
  obtain ⟨U, hU, lift⟩ := sheafModules_exact_local_lift _ hS V (a - b.val.app (op V) l) hz
  refine ⟨U, hU, fun W g hg => ?_⟩
  obtain ⟨t, ht⟩ := lift g hg
  let lW : L'.val.obj (op W) := L'.val.presheaf.map g.op l
  let aW : F.val.obj (op W) := F.val.presheaf.map g.op a
  have hb : b.val.app (op W) (d.val.app (op W) t) = i.val.app (op W) t :=
    congrArg (fun q : A ⟶ F => q.val.app (op W) t) hd
  have hk' : k.val.app (op W) (d.val.app (op W) t) = 0 := congrArg (fun q : A ⟶ L => q.val.app (op W) t) hk
  have hr : b.val.app (op W) lW = F.val.presheaf.map g.op (b.val.app (op V) l) :=
    PresheafOfModules.naturality_apply b.val g.op l
  have ht' : i.val.app (op W) t = aW - b.val.app (op W) lW := by
    rw [hr]
    exact ht.trans (map_sub (F.val.presheaf.map g.op).hom a (b.val.app (op V) l))
  refine ⟨lW + d.val.app (op W) t, ?_, ?_⟩
  · rw [map_add, hb, ht']
    exact add_sub_cancel _ _
  · rw [map_add, hk', add_zero]

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option backward.isDefEq.respectTransparency false in
/-- Let `A → E → F → A[1]` and `A → L → L' → A[1]` be distinguished triangles and `β : F ⟶ L'` a map which
is compatible with the last maps of the triangles. If a class of the dual of `F`
in degree one and the image of a class `l` of the dual of `L'` have the same image in the dual of `E`, then the first
class is locally the image of a class of the dual of `L'` with the same image as `l` in the dual of `L`. -/
theorem dmStackDual_cartesian_lift
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (T : Triangle (DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))))
    (hT : T ∈ distTriang _)
    {L L' : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))}
    (β : T.obj₃ ⟶ L') (δ : L' ⟶ T.obj₁⟦(1 : ℤ)⟧) (m : L ⟶ L') (hδ : β ≫ δ = T.mor₃)
    (u' : T.obj₁ ⟶ L) (hT' : Triangle.mk u' m δ ∈ distTriang _) :
    letI := derived_monoidal_structure (FlatRing(site))
    let dual := DmStackDualComplex F hF hStk site hDM v
      (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site)))
    let H := DerivedCategory.homologyFunctor Modules(FlatRing(site)) 1
    ∀ (V : AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
      (a : (H.obj (dual.obj (op T.obj₃))).val.obj (op V)) (l : (H.obj (dual.obj (op L'))).val.obj (op V)),
      (H.map (dual.map T.mor₂.op)).val.app (op V) a =
        (H.map (dual.map T.mor₂.op)).val.app (op V) ((H.map (dual.map β.op)).val.app (op V) l) →
      ∃ U ∈ FlatTopology(F, site) V, ∀ ⦃W : AsSmall.{1} (Pseudofunctor.CoGrothendieck F)⦄ (g : W ⟶ V), U g →
        ∃ l' : (H.obj (dual.obj (op L'))).val.obj (op W),
          (H.map (dual.map β.op)).val.app (op W) l' =
            (H.obj (dual.obj (op T.obj₃))).val.presheaf.map g.op a ∧
          (H.map (dual.map m.op)).val.app (op W) l' =
            (H.map (dual.map m.op)).val.app (op W)
              ((H.obj (dual.obj (op L'))).val.presheaf.map g.op l) := by
  let := derived_monoidal_structure (FlatRing(site))
  intro dual H V a l h
  obtain ⟨w, ex⟩ := dmStackDual_triangle_exact F hF hStk site hDM v T.rotate (rot_of_distTriang T hT) 1
  obtain ⟨w', -⟩ := dmStackDual_triangle_exact F hF hStk site hDM v
    (Triangle.mk u' m δ).rotate (rot_of_distTriang _ hT') 1
  refine sheafModules_cartesian_lift (H.map (dual.map T.mor₃.op)) (H.map (dual.map T.mor₂.op)) w ex
    (H.map (dual.map β.op)) (H.map (dual.map δ.op)) (H.map (dual.map m.op)) ?_ w' V a l h
  rw [← H.map_comp, ← dual.map_comp, ← hδ, op_comp]

end HodgeAtoms
